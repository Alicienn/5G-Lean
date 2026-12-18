#!/usr/bin/env python3
"""Write specs/scope_summary.csv: one row per in-scope TS (ts, title, wave, version, requirements).

Reads specs/specs.lock (wave and version of every locked TS), specs/ts_catalog.json
(official titles) and build/requirements.json (extraction output; run
extract_reqs.py first). Also prints the number of TS and requirements per wave.
Usage: python3 -I tools/scope_summary.py
"""
import csv
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402


def main():
    lock = c.load_lock()
    titles = {x["ts"]: x["title"] for x in json.loads((c.ROOT / "specs" / "ts_catalog.json").read_text())}
    reqs = Counter(r["ts"] for r in json.loads((c.BUILD / "requirements.json").read_text()))
    rows = [(e["ts"], titles.get(e["ts"]) or "", e["wave"], e["version"], reqs.get(e["ts"], 0)) for e in lock]
    rows.sort(key=lambda r: c.ts_key(r[0]))
    with open(c.ROOT / "specs" / "scope_summary.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["ts", "official_title", "wave", "version", "requirements"])
        w.writerows(rows)
    per = defaultdict(lambda: [0, 0])
    for r in rows:
        per[r[2]][0] += 1
        per[r[2]][1] += r[4]
    order = sorted(per, key=lambda k: (k[1:].rstrip("abcdefghij") or "0").zfill(3) + k)
    for k in order:
        print(f"{k}: {per[k][0]} TS, {per[k][1]} requirements")
    print(f"total: {len(rows)} TS, {sum(r[4] for r in rows)} requirements; "
          f"{sum(1 for r in rows if r[4] == 0)} TS with 0 requirements")


if __name__ == "__main__":
    main()
