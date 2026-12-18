#!/usr/bin/env python3
"""Enumerate every Release 19 TS of the 3GPP archive, series 21 to 38, with its official title.

Sources (all official, nothing from memory):
  * https://www.3gpp.org/ftp/Specs/latest/Rel-19/<NN>_series/ lists the latest
    Release 19 zip of every specification (version letter `j`).
  * The title and the responsible TSG are read from the cover page of the
    specification itself (first paragraphs of the .docx inside the zip), fetched
    with HTTP range requests so that only the first kilobytes of each zip are
    transferred. The scope clause is read the same way and cached under
    `.cache/` only (specification text is never committed).

Writes `.cache/specs/catalog_raw.json` (title, TSG, scope excerpt) and the
public, text-free `specs/ts_catalog.json` (ts, version, file, title, tsg).
Technical Reports (TR) are listed in `specs/ts_catalog.json` under "tr" for
information only. Usage: python3 -I tools/enumerate_ts.py [--jobs 16]
"""
import argparse
import json
import re
import struct
import sys
import time
import urllib.request
import zlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402

LATEST = "https://www.3gpp.org/ftp/Specs/latest/Rel-19"
SERIES = [21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38]
CHUNK = 262144
LIMIT = 6 * 1024 * 1024


def fetch_range(url, a, b, retries=4):
    last = None
    for i in range(retries):
        try:
            req = urllib.request.Request(url, headers={**c.UA, "Range": f"bytes={a}-{b}"})
            with urllib.request.urlopen(req, timeout=90) as r:
                return r.read()
        except Exception as e:  # noqa: BLE001
            last = e
            time.sleep(1.5 * (i + 1))
    raise RuntimeError(f"range GET {url}: {last}")


def list_latest():
    out = {}
    for s in SERIES:
        html = c.http_get(f"{LATEST}/{s}_series/").decode("utf-8", "replace")
        for url in sorted(set(re.findall(r'href="([^"]*/\d{5}(?:-\d+)?-[0-9a-z]{3}\.zip)"', html))):
            m = re.search(r"/(\d\d)(\d{3})(-\d+)?-([0-9a-z]{3})\.zip$", url)
            ts = f"{m.group(1)}.{m.group(2)}{m.group(3) or ''}"
            ver = tuple(c.B36.index(ch) if hasattr(c, "B36") else "0123456789abcdefghijklmnopqrstuvwxyz".index(ch) for ch in m.group(4))
            out[ts] = {"url": url, "version": ".".join(map(str, ver)), "file": url.rsplit("/", 1)[1]}
    return out


class Streamer:
    """Sequentially inflates a zip-in-zip (docx) from range requests."""

    def __init__(self, url):
        self.url, self.pos = url, 0
        self.buf = b""
        self.outer = None

    def _more(self):
        if self.pos >= LIMIT:
            raise EOFError("limit")
        data = fetch_range(self.url, self.pos, self.pos + CHUNK - 1)
        if not data:
            raise EOFError("eof")
        self.pos += len(data)
        return data

    def docx_bytes(self):
        """Yield decompressed docx bytes progressively."""
        d = self._more()
        sig, ver, flag, meth, mt, md, crc, cs, us, fn, ex = struct.unpack("<IHHHHHIIIHH", d[:30])
        if sig != 0x04034B50:
            raise ValueError("not a zip")
        name = d[30:30 + fn].decode("latin-1")
        if not name.lower().endswith(".docx"):
            raise ValueError("first entry is " + name)
        d = d[30 + fn + ex:]
        dec = zlib.decompressobj(-15) if meth == 8 else None
        while True:
            yield dec.decompress(d) if dec else d
            if dec and dec.eof:
                return
            d = self._more()


def inner_document(url):
    """Yield decompressed word/document.xml chunks."""
    st = Streamer(url)
    buf = b""
    gen = st.docx_bytes()
    while True:
        while len(buf) < 30:
            buf += next(gen)
        sig, ver, flag, meth, mt, md, crc, cs, us, fn, ex = struct.unpack("<IHHHHHIIIHH", buf[:30])
        if sig != 0x04034B50:
            raise ValueError("document.xml not found")
        while len(buf) < 30 + fn + ex:
            buf += next(gen)
        name = buf[30:30 + fn].decode("latin-1")
        buf = buf[30 + fn + ex:]
        if name == "word/document.xml":
            dec = zlib.decompressobj(-15) if meth == 8 else None
            while True:
                if dec:
                    yield dec.decompress(buf)
                    if dec.eof:
                        return
                else:
                    yield buf
                buf = next(gen)
        # skip another entry: need its compressed size (data descriptor => unknown)
        if flag & 8:
            dec = zlib.decompressobj(-15)
            while not dec.eof:
                if not buf:
                    buf = next(gen)
                dec.decompress(buf)
                buf = dec.unused_data if dec.eof else b""
            buf = dec.unused_data + b""
            # skip data descriptor (12 or 16 bytes, optional signature)
            while len(buf) < 16:
                buf += next(gen)
            buf = buf[16:] if buf[:4] == b"PK\x07\x08" else buf[12:]
        else:
            while len(buf) < cs:
                buf += next(gen)
            buf = buf[cs:]


PARA = re.compile(r"<w:p[ >].*?</w:p>", re.S)
TEXT = re.compile(r"<w:t(?: [^>]*)?>([^<]*)</w:t>|<w:tab/>")
STYLE = re.compile(r'<w:pStyle w:val="([^"]*)"')


def ptext(p):
    parts = []
    for m in TEXT.finditer(p):
        parts.append(m.group(1) if m.group(1) is not None else "\t")
    t = "".join(parts)
    t = t.replace("&amp;", "&").replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", '"').replace("&apos;", "'")
    return re.sub(r"\s+", " ", t).strip()


def read_cover_and_scope(url):
    xml = ""
    paras = []
    done = 0
    cover = None
    scope = None
    want_scope = False
    scope_parts = []
    for chunk in inner_document(url):
        xml += chunk.decode("utf-8", "replace")
        ps = list(PARA.finditer(xml))
        if not ps:
            continue
        last_end = ps[-1].end()
        for m in ps:
            p = m.group(0)
            st = (STYLE.search(p) or [None, ""])[1]
            t = ptext(p)
            paras.append((st, t))
            if cover is None and re.match(r"\(Release \d+\)", t):
                cover = [x[1] for x in paras if x[1]]
            if want_scope:
                if re.match(r"Heading\d|\d$", st) and t:
                    scope = " ".join(scope_parts)
                    return cover, scope
                if t and not st.startswith("TOC"):
                    scope_parts.append(t)
            elif cover is not None and re.fullmatch(r"(Heading ?1|1)", st) and re.fullmatch(r"(1\s*)?Scope", t):
                want_scope = True
            if len(" ".join(scope_parts)) > 1500:
                return cover, " ".join(scope_parts)
        xml = xml[last_end:]
    return cover, " ".join(scope_parts) or None


def cover_title(cover):
    """Split the cover paragraphs into (TSG, title)."""
    if not cover:
        return None, None
    text = " ".join(x for x in cover if x)
    text = re.sub(r"\(Release[^)]*\)\s*$", "", text)
    text = re.sub(r"^.*?3rd Generation Partnership Project\s*[;\s]*", "", text)
    text = re.sub(r"^(Technical (Specification|Report)(?! Group)\s*)+", "", text)
    m = re.match(r"(Technical Specification Group [^;]+?)\s*;\s*(.*)$", text)
    tsg, title = (m.group(1), m.group(2)) if m else (None, text)
    title = re.sub(r"\s*;\s*(;\s*)*", "; ", title).strip("; ").strip()
    return tsg, title


def read_legacy_doc(url):
    """Legacy .doc zips: download the zip and convert with LibreOffice (cover and scope)."""
    import io
    import subprocess
    import tempfile
    import zipfile
    data = c.http_get(url)
    with tempfile.TemporaryDirectory() as td:
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            name = next(n for n in z.namelist() if n.lower().endswith((".doc", ".docx")))
            (Path(td) / "in").mkdir()
            src = Path(td) / "in" / Path(name).name
            src.write_bytes(z.read(name))
        env = {"HOME": td, "PATH": "/usr/bin:/bin"}
        for fmt in ("txt:Text", "pdf"):
            subprocess.run(["soffice", "--headless", "--convert-to", fmt, "--outdir", td, str(src)],
                           check=True, capture_output=True, timeout=900, env=env)
        page1 = subprocess.run(["pdftotext", "-l", "1", str(Path(td) / (src.stem + ".pdf")), "-"],
                               check=True, capture_output=True, text=True).stdout
        lines = [re.sub(r"\s+", " ", ln).strip() for ln in (Path(td) / (src.stem + ".txt")).read_text("utf-8", "replace").splitlines()]
    cover = None
    pl = [re.sub(r"\s+", " ", ln).strip() for ln in page1.splitlines()]
    pl = [x for x in pl if x]
    for i, x in enumerate(pl):
        if re.match(r"\(Release \d+\)", x):
            cover = pl[:i + 1]
            break
    if cover is None:
        cover = pl[:12]
    lines = [ln for ln in lines if ln]
    scope = None
    hits = [i for i, ln in enumerate(lines) if re.fullmatch(r"(1\s+)?Scope", ln)]
    if hits:
        i = hits[-1]
        scope = " ".join(x for x in lines[i + 1:i + 12] if not re.match(r"\d+(\.\d+)*\s", x))[:1500]
    return cover, scope


def work(item):
    ts, info = item
    try:
        try:
            cover, scope = read_cover_and_scope(info["url"])
        except Exception:  # noqa: BLE001
            cover, scope = None, None
        if not cover:
            cover, scope = read_legacy_doc(info["url"])
        tsg, title = cover_title(cover)
        kind = "TR" if cover and re.search(r"\b3GPP TR\b", " ".join(cover[:2])) else "TS"
        return ts, {**info, "kind": kind, "tsg": tsg, "title": title, "scope": scope, "cover": cover and cover[:14], "error": None}
    except Exception as e:  # noqa: BLE001
        return ts, {**info, "tsg": None, "title": None, "scope": None, "cover": None, "error": repr(e)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--only", help="comma separated TS numbers (debug)")
    args = ap.parse_args()
    cache = c.ROOT / ".cache" / "specs" / "catalog_raw.json"
    old = json.loads(cache.read_text()) if cache.exists() else {}
    listing = list_latest()
    todo = [(ts, i) for ts, i in listing.items()
            if (not args.only or ts in args.only.split(","))
            and not (ts in old and old[ts].get("title") and old[ts].get("tsg") is not None and old[ts]["file"] == i["file"])]
    print(f"{len(listing)} Release 19 zips listed, {len(todo)} to read", file=sys.stderr)
    res = dict(old)
    with ThreadPoolExecutor(args.jobs) as ex:
        for n, (ts, r) in enumerate(ex.map(work, todo), 1):
            res[ts] = r
            if n % 50 == 0:
                print(f"  {n}/{len(todo)}", file=sys.stderr)
    res = {k: v for k, v in res.items() if k in listing}
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_text(json.dumps(res, indent=1, sort_keys=True))
    pub = [{"ts": ts, "kind": v.get("kind"), "version": v["version"], "file": v["file"], "tsg": v["tsg"], "title": v["title"]}
           for ts, v in sorted(res.items(), key=lambda kv: c.ts_key(kv[0]))]
    (c.ROOT / "specs" / "ts_catalog.json").write_text(json.dumps(pub, indent=1, ensure_ascii=False) + "\n")
    bad = [ts for ts, v in res.items() if not v.get("title")]
    print(f"catalog: {len(pub)} TS, {len(bad)} without title: {bad[:20]}", file=sys.stderr)


if __name__ == "__main__":
    main()
