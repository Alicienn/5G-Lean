#!/usr/bin/env python3
"""Convert locked 3GPP zips into per-clause Markdown and ASN.1 files.

For every entry of specs/specs.lock:
  zip -> .docx -> `pandoc -f docx -t gfm --wrap=none` -> raw/{series}/{tsnodot}/{clause}.md
  plus raw/{series}/{tsnodot}/index.json and asn1/{tsnodot}.asn

Choices (all deterministic, output is byte-identical across runs):
* Clause = heading number ("5.3.3", "4.2A.1") or annex ("A", "A.2"). A heading
  without a number is kept as text in the nearest previous clause; everything
  before the first numbered heading is the preamble, written to `0.md`.
* The table of contents (a heading called "Contents") is dropped.
* Images are dropped. Tables stay as pandoc emits them (pipe or HTML tables).
* ASN.1 is NOT taken from the pandoc output (pandoc loses the indentation).
  It is read from word/document.xml of the .docx: the text of the paragraphs
  between a paragraph that is exactly `-- ASN1START` and one that is exactly
  `-- ASN1STOP` (or the typo `-- ASN1STO`; illustrative `-- /example/ ASN1START` blocks are ignored).
  Blocks are separated by one blank line, in document order.
* Equations: many specifications (notably the physical layer series) embed
  legacy "Equation Editor 3.0" / MathType OLE objects that pandoc cannot read
  (they would silently vanish from raw/). Such documents, and legacy .doc
  files, are first re-saved as .docx by LibreOffice (`soffice --headless
  --convert-to docx`), which turns the equations into Office Math; pandoc then
  renders them as TeX math (`$...$`). ASN.1 is still read from the original
  .docx when there is one.
* When a zip holds several documents they are converted in sorted file-name
  order and concatenated.
* An up-to-date output (same zip SHA-256 recorded in index.json) is skipped
  unless --force is given.

Usage: python3 -I tools/convert_specs.py [--ts 38.331] [--wave J5] [--force] [--jobs N]
"""
import argparse
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402

PANDOC = shutil.which("pandoc") or "/usr/bin/pandoc"
SOFFICE = shutil.which("soffice") or "/usr/bin/soffice"
# Conformance test specifications of several thousand pages on which the
# LibreOffice re-save never finishes (hours); Microsoft's markitdown converts the
# original .docx in about a minute. Equations are not needed there.
MARKITDOWN_TS = {"26.118", "38.101-4", "38.141-1", "38.521-4", "38.521-5", "38.523-3"}
LEGACY_EQ = re.compile(rb'ProgID="(?:Equation\.|MathType)')


def needs_office(doc):
    """A .doc file, or a .docx with legacy equation OLE objects."""
    if doc.suffix.lower() == ".doc":
        return True
    with zipfile.ZipFile(doc) as z:
        return bool(LEGACY_EQ.search(z.read("word/document.xml")))


def office_to_docx(doc, tmp):
    """Re-save `doc` as .docx with LibreOffice (equations become Office Math)."""
    out = tmp / "office"
    prof = tmp / "office-profile"
    r = subprocess.run([SOFFICE, f"-env:UserInstallation=file://{prof}", "--headless",
                        "--convert-to", "docx:MS Word 2007 XML", "--outdir", str(out), str(doc)],
                       capture_output=True, text=True)
    res = out / (doc.stem + ".docx")
    if r.returncode or not res.exists():
        raise RuntimeError(f"soffice failed on {doc.name}: {r.stderr[-300:]}")
    return res

NUM_HEAD = re.compile(r"^(?P<n>\d+(?:\.\d+[A-Z]?)*)\s+(?P<t>\S.*)$")
ANNEX_HEAD = re.compile(r"^Annex\s+(?P<n>[A-Z])\b\s*(?:\((?P<k>normative|informative)\))?\s*:?\s*(?P<t>.*)$")
ANNEX_SUB = re.compile(r"^(?P<n>[A-Z](?:\.\d+[A-Z]?)+)\s+(?P<t>\S.*)$")
HEADING = re.compile(r"^(#{1,9})\s+(.*?)\s*#*\s*$")
IMG_MD = re.compile(r"!\[[^\]]*\]\([^)]*\)")
IMG_HTML = re.compile(r"<img\b[^>]*>")


def plain_heading(text):
    t = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)  # links
    t = re.sub(r"[*_`]", "", t)
    t = re.sub(r"\\(.)", r"\1", t)
    t = html.unescape(t).replace("\xa0", " ")
    return re.sub(r"\s+", " ", t).strip()


def split_clauses(md):
    """Return ordered list of dicts {clause,title,level,kind,lines}."""
    clauses = [{"clause": "0", "title": "", "level": 0, "kind": "", "lines": []}]
    by_id = {"0": clauses[0]}
    cur = clauses[0]
    annex_kind = {}
    dropping = False
    for line in md.split("\n"):
        m = HEADING.match(line)
        if m:
            level, text = len(m[1]), plain_heading(m[2])
            if re.fullmatch(r"(?i)(table of )?contents", text):
                dropping = True
                continue
            dropping = False
            cid = None
            mm = NUM_HEAD.match(text)
            ma = ANNEX_HEAD.match(text)
            ms = ANNEX_SUB.match(text)
            kind = ""
            if ma:
                cid, title, kind = ma["n"], ma["t"], ma["k"] or ""
                annex_kind[cid] = kind
            elif mm:
                cid, title = mm["n"], mm["t"]
            elif ms:
                cid, title = ms["n"], ms["t"]
                kind = annex_kind.get(cid.split(".")[0], "")
            if cid:
                if cid in by_id:
                    cur = by_id[cid]
                    cur["lines"].append("")
                else:
                    cur = {"clause": cid, "title": title, "level": level, "kind": kind, "lines": []}
                    clauses.append(cur)
                    by_id[cid] = cur
                continue
            # unnumbered heading: stays in the nearest previous clause
            cur["lines"].append(line)
            continue
        if dropping:
            continue
        cur["lines"].append(line)
    return clauses


def clean_lines(lines):
    out = []
    blank = 0
    for ln in lines:
        ln = IMG_HTML.sub("", IMG_MD.sub("", ln)).rstrip()
        if not ln:
            blank += 1
            if blank > 1:
                continue
        else:
            blank = 0
        out.append(ln)
    while out and not out[0]:
        out.pop(0)
    while out and not out[-1]:
        out.pop()
    return out


PARA = re.compile(r"<w:p(?:\s[^>]*)?(?<!/)>(.*?)</w:p>", re.S)
TOK = re.compile(r"<w:t(?:\s[^>]*)?>([^<]*)</w:t>|(<w:tab/>)|(<w:br/>)|(<w:noBreakHyphen/>)")
ASN_START = re.compile(r"^--\s*ASN1START\s*$")
# "ASN1STO" tolerates a typo in TS 37.483 V19 clause 9.4.8 (see ambiguities.md).
ASN_STOP = re.compile(r"^--\s*ASN1STOP?\s*$")


def docx_paragraphs(docx):
    with zipfile.ZipFile(docx) as z:
        xml = z.read("word/document.xml").decode("utf-8")
    for p in PARA.finditer(xml):
        s = []
        for m in TOK.finditer(p[1]):
            if m[1] is not None:
                s.append(html.unescape(m[1]))
            elif m[2]:
                s.append("\t")
            elif m[3]:
                s.append("\n")
            else:
                s.append("-")
        yield "".join(s).replace("\xa0", " ").replace("\r", "")


def extract_asn1(docxs):
    blocks = []
    for d in docxs:
        cur = None
        for text in docx_paragraphs(d):
            t = text.strip()
            if cur is None:
                if ASN_START.match(t):
                    cur = []
            elif ASN_STOP.match(t):
                while cur and not cur[-1].strip():
                    cur.pop()
                while cur and not cur[0].strip():
                    cur.pop(0)
                if cur:
                    blocks.append("\n".join(cur))
                cur = None
            else:
                cur.extend(x.rstrip() for x in text.split("\n"))
    return blocks


def convert_one(entry, force):
    ts = entry["ts"]
    tsn = c.nodot(ts)
    series = ts[:2]
    outdir = c.RAW / series / tsn
    idx = outdir / "index.json"
    zpath = c.CACHE_ZIP / entry["file"]
    if not zpath.exists():
        return ts, "missing-zip", 0.0, {}
    if not force and idx.exists():
        try:
            if json.loads(idx.read_text(encoding="utf-8")).get("zip_sha256") == entry["sha256"]:
                return ts, "up-to-date", 0.0, {}
        except ValueError:
            pass
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="spec_") as tmp:
        tmp = Path(tmp)
        with zipfile.ZipFile(zpath) as z:
            z.extractall(tmp)
        files = sorted(p for p in tmp.rglob("*") if p.is_file())
        docx = [p for p in files if p.suffix.lower() == ".docx"]
        if not docx:
            docx = [p for p in files if p.suffix.lower() == ".doc"]
        if not docx:
            kinds = sorted({p.suffix.lower() for p in files})
            return ts, "unsupported", 0.0, {"found": kinds}
        docx.sort(key=lambda p: p.name)
        md_parts = []
        office = []
        for d in docx:
            src = d
            if ts in MARKITDOWN_TS:
                from markitdown import MarkItDown  # pip install 'markitdown[docx]'
                md_parts.append(MarkItDown().convert(str(d)).text_content)
                continue
            if needs_office(d):
                try:
                    src = office_to_docx(d, tmp)
                except RuntimeError as e:
                    return ts, "office-error", 0.0, {"stderr": str(e)}
                office.append(d.name)
            r = subprocess.run([PANDOC, "-f", "docx", "-t", "gfm", "--wrap=none", str(src)],
                               capture_output=True, text=True, encoding="utf-8")
            if r.returncode:
                return ts, "pandoc-error", 0.0, {"stderr": r.stderr[-300:]}
            md_parts.append(r.stdout)
        asn1 = extract_asn1([d if d.suffix.lower() == ".docx" or ts in MARKITDOWN_TS
                             else tmp / "office" / (d.stem + ".docx") for d in docx])
    md = "\n\n".join(md_parts)
    clauses = split_clauses(md)

    if outdir.exists():
        shutil.rmtree(outdir)
    outdir.mkdir(parents=True)
    index = []
    for cl in clauses:
        body = clean_lines(cl["lines"])
        if cl["clause"] == "0" and not body:
            continue
        fname = f"{cl['clause']}.md"
        (outdir / fname).write_text("\n".join(body) + "\n", encoding="utf-8")
        index.append({"clause": cl["clause"], "title": cl["title"], "level": cl["level"],
                      "kind": cl["kind"], "file": fname})
    meta = {"ts": ts, "version": entry["version"], "zip_sha256": entry["sha256"],
            "docx": [d.name for d in docx], "office_converted": office, "clauses": index}
    idx.write_text(json.dumps(meta, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    apath = c.ASN1 / f"{tsn}.asn"
    if asn1:
        c.ASN1.mkdir(parents=True, exist_ok=True)
        apath.write_text("\n\n".join(asn1) + "\n", encoding="utf-8")
    elif apath.exists():
        apath.unlink()
    info = {"clauses": len(index), "asn1_blocks": len(asn1), "docx": [d.name for d in docx],
            "office": office}
    return ts, "converted", time.time() - t0, info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ts", action="append")
    ap.add_argument("--wave", action="append")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 2)
    args = ap.parse_args()
    entries = [e for e in c.load_lock()
               if (not args.wave or e["wave"] in args.wave) and (not args.ts or e["ts"] in args.ts)]
    if not entries:
        sys.exit("convert_specs: nothing selected (run lock_specs.py first)")
    unsupported, errors = [], []
    counts = {}
    with ThreadPoolExecutor(args.jobs) as ex:
        for ts, status, secs, info in ex.map(lambda e: convert_one(e, args.force), entries):
            counts[status] = counts.get(status, 0) + 1
            if status == "converted":
                extra = ""
                if len(info["docx"]) > 1:
                    extra = f" (several .docx, concatenated in sorted name order: {', '.join(info['docx'])})"
                print(f"{ts}: {info['clauses']} clauses, {info['asn1_blocks']} ASN.1 blocks, {secs:.1f}s{extra}")
            elif status == "unsupported":
                unsupported.append((ts, info["found"]))
            elif status != "up-to-date":
                errors.append((ts, status, info))
    print("summary: " + ", ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    for ts, found in unsupported:
        print(f"UNSUPPORTED {ts}: no .docx in zip (found: {', '.join(found) or 'nothing'})")
    for ts, st, info in errors:
        print(f"ERROR {ts}: {st} {info}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
