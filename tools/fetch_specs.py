#!/usr/bin/env python3
"""Download every zip listed in specs/specs.lock and verify its SHA-256.

Idempotent: a cached zip with the right hash is kept; a cached zip with a wrong
hash is re-downloaded once; a mismatch after download is a fatal error.
Usage: python3 -I tools/fetch_specs.py [--wave J4] [--ts 24.501] [--jobs 8]
"""
import argparse
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402


def fetch(e):
    dest = c.CACHE_ZIP / e["file"]
    if dest.exists() and c.sha256_file(dest) == e["sha256"]:
        return e["ts"], "cached", None
    c.download(e["url"], dest)
    got = c.sha256_file(dest)
    if got != e["sha256"]:
        dest.unlink()
        return e["ts"], "MISMATCH", f"expected {e['sha256']} got {got}"
    return e["ts"], "downloaded", None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--wave", action="append")
    ap.add_argument("--ts", action="append")
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    entries = [e for e in c.load_lock()
               if (not args.wave or e["wave"] in args.wave) and (not args.ts or e["ts"] in args.ts)]
    if not entries:
        sys.exit("fetch_specs: nothing selected (is specs/specs.lock present?)")
    bad = 0
    with ThreadPoolExecutor(args.jobs) as ex:
        for ts, status, msg in ex.map(fetch, entries):
            if status == "MISMATCH":
                bad += 1
                print(f"ERROR {ts}: SHA-256 mismatch: {msg}", file=sys.stderr)
    n = len(entries)
    print(f"fetch_specs: {n - bad}/{n} ok")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
