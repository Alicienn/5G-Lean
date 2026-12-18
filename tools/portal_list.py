#!/usr/bin/env python3
"""Download the official 3GPP portal specification lists for Release 19.

TS 21.205 (Release 19) says the 5G system is the set of specifications listed at
https://portal.3gpp.org/Specifications.aspx?q=1&releases=194&tech=3,4 (4G and 5G
technology tags of the portal database, Release 19, under change control).
We read that list, and the 5G-only (`tech=4`) and 4G-only (`tech=3`) sub-lists,
so that every TS carries its official technology tag.

Writes `.cache/specs/portal_lists.json` and the text-free `specs/portal_tags.json`
(`{ts: {"type", "title", "group", "tags": ["5G", "4G"]}}`).
Usage: python3 -I tools/portal_list.py
"""
import html
import json
import re
import sys
import http.cookiejar
import time
import urllib.parse
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402

BASE = ("https://portal.3gpp.org/Specifications.aspx?q=1&tbid=All&releases=194&draft=False"
        "&underCC=True&withACC=False&withBCC=False&tech={tech}&numberNYA=False&series={series}")
GRID = "dnn$ctr593$SpecificationsList$rgSpecificationList$ctl00$ctl02$ctl00$"
ROW = re.compile(r'<tr[^>]*class="[^"]*(?:rgRow|rgAltRow)[^"]*"[^>]*>(.*?)</tr>', re.S)
SERIES_IDS = range(1, 47)


def cells(row):
    return [re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]*>", " ", x))).strip()
            for x in re.findall(r"<td[^>]*>(.*?)</td>", row, re.S)]


def hidden(page):
    out = {}
    for m in re.finditer(r'<input[^>]*type="hidden"[^>]*>', page):
        n = re.search(r'name="([^"]*)"', m.group(0))
        v = re.search(r'value="([^"]*)"', m.group(0))
        if n:
            out[n.group(1)] = html.unescape(v.group(1)) if v else ""
    return out


def rows_of(page):
    return {r[0]: {"type": r[1], "title": r[2], "status": r[3], "group": r[4]} for r in map(cells, ROW.findall(page))}


class Session:
    """The grid pager is an ASP.NET postback: page p (2..10) of a result is the
    postback target ctl(2p+3) of the grid pager, posted with the first page's state."""

    def __init__(self):
        self.op = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))

    def req(self, url, data=None):
        for i in range(4):
            try:
                rq = urllib.request.Request(url, data=data, headers={"User-Agent": "curl/8", "Accept": "*/*"})
                return self.op.open(rq, timeout=120).read().decode("utf-8", "replace")
            except Exception:  # noqa: BLE001
                time.sleep(2 * (i + 1))
        raise RuntimeError(url)

    def fetch(self, tech, series):
        url = BASE.format(tech=tech, series=series)
        first = self.req(url)
        total = int(re.search(r"(\d+) specifications found", first).group(1))
        out = rows_of(first)
        for p in range(2, -(-total // 50) + 1):
            if p > 10:
                raise SystemExit(f"series {series} tech {tech}: more than 500 specifications")
            d = hidden(first)
            d["__EVENTTARGET"] = GRID + f"ctl{2 * p + 3:02d}"
            d["__EVENTARGUMENT"] = ""
            out.update(rows_of(self.req(url, urllib.parse.urlencode(d).encode())))
        if len(out) != total:
            raise SystemExit(f"tech={tech} series={series}: got {len(out)} rows, portal says {total}")
        return total, out


def fetch_all(tech):
    sess = Session()
    total = int(re.search(r"(\d+) specifications found", sess.req(BASE.format(tech=tech, series="").replace("&series=", ""))).group(1))
    out = {}
    for sid in SERIES_IDS:
        t, rows = sess.fetch(tech, sid)
        out.update(rows)
    if len(out) != total:
        raise SystemExit(f"tech={tech}: {len(out)} rows over all series, portal says {total}")
    return out


def main():
    lists = {t: fetch_all(t) for t in ("4", "3", "3,4")}
    ts_all = lists["3,4"]
    tags = {}
    for ts, v in ts_all.items():
        t = []
        if ts in lists["4"]:
            t.append("5G")
        if ts in lists["3"]:
            t.append("4G")
        tags[ts] = {**v, "tags": t}
    (c.ROOT / ".cache" / "specs").mkdir(parents=True, exist_ok=True)
    (c.ROOT / ".cache" / "specs" / "portal_lists.json").write_text(json.dumps(lists, indent=1))
    pub = {ts: {"type": v["type"], "title": v["title"], "group": v["group"], "tags": v["tags"]}
           for ts, v in sorted(tags.items(), key=lambda kv: c.ts_key(kv[0]) if re.fullmatch(r"\d\d\.\d{3}(-\d+)?", kv[0]) else (99, 0, 0))}
    (c.ROOT / "specs" / "portal_tags.json").write_text(json.dumps(pub, indent=1, ensure_ascii=False) + "\n")
    print({t: len(v) for t, v in lists.items()}, file=sys.stderr)


if __name__ == "__main__":
    main()
