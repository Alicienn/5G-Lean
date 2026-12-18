#!/usr/bin/env python3
"""Resolve every TS of specs/scope.toml to its latest Release 19 zip.

Writes specs/specs.lock (sorted, deterministic JSON) and downloads the zips into
.cache/specs/zip/. Zips already in the cache are reused (their hash is computed
locally). Usage: python3 -I tools/lock_specs.py [--wave J4] [--jobs 8]
"""
import argparse
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402

B36 = "0123456789abcdefghijklmnopqrstuvwxyz"


def decode_version(v):
    """'j40' -> (19, 4, 0)."""
    return tuple(B36.index(ch) for ch in v)


def list_series(series):
    html = c.http_get(f"{c.ARCHIVE}/{series}_series/").decode("utf-8", "replace")
    return sorted(set(re.findall(rf"/{series}_series/(\d\d\.\d{{3}}(?:-\d+)?)\"", html)))


def expand(spec, listing):
    """Expand a scope entry to archive directory names."""
    if "-" in spec and re.fullmatch(r"\d\d\.\d{3}-\d\d\.\d{3}", spec):
        lo, hi = spec.split("-")
        lo, hi = c.ts_key(lo), c.ts_key(hi)
        return [d for d in listing if lo <= c.ts_key(d)[:2] + (0,) <= hi[:2] + (0,)]
    if spec in listing:
        return [spec]
    parts = [d for d in listing if d.startswith(spec + "-")]
    return parts


def resolve(ts, release):
    """Return the lock entry fields for the latest release-N zip, or None."""
    url_dir = f"{c.ARCHIVE}/{ts[:2]}_series/{ts}"
    html = c.http_get(url_dir).decode("utf-8", "replace")
    pat = re.compile(rf"href=\"([^\"]*/{re.escape(c.nodot(ts))}-([0-9a-z]{{3}})\.zip)\"")
    best = None
    for url, v in set(pat.findall(html)):
        ver = decode_version(v)
        if ver[0] == release and (best is None or ver > best[0]):
            best = (ver, url)
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--wave", action="append", help="restrict to a wave id")
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()

    scope = c.load_scope()
    release = scope["release"]
    waves = [w for w in scope["wave"] if not args.wave or w["id"] in args.wave]

    series = sorted({s[:2] for w in waves for s in w["specs"]})
    with ThreadPoolExecutor(args.jobs) as ex:
        listings = dict(zip(series, ex.map(list_series, series)))

    todo = {}  # ts -> wave
    for w in waves:
        for spec in w["specs"]:
            found = expand(spec, listings[spec[:2]])
            if not found:
                print(f"NOTE: {spec} ({w['id']}): no such TS in the archive; skipped")
            for ts in found:
                if ts in todo and todo[ts] != w["id"]:
                    print(f"NOTE: {ts} in waves {todo[ts]} and {w['id']}; keeping {todo[ts]}")
                else:
                    todo[ts] = w["id"]

    def one(item):
        ts, wave = item
        r = resolve(ts, release)
        if r is None:
            return ts, wave, None
        ver, url = r
        fname = url.rsplit("/", 1)[1]
        dest = c.CACHE_ZIP / fname
        if not dest.exists():
            c.download(url, dest)
        return ts, wave, {
            "ts": ts,
            "wave": wave,
            "version": ".".join(map(str, ver)),
            "file": fname,
            "url": url,
            "sha256": c.sha256_file(dest),
            "size": dest.stat().st_size,
        }

    with ThreadPoolExecutor(args.jobs) as ex:
        results = list(ex.map(one, sorted(todo.items(), key=lambda kv: c.ts_key(kv[0]))))

    entries = []
    for ts, wave, e in results:
        if e is None:
            print(f"NOTE: {ts} ({wave}): no Release {release} version; skipped")
        else:
            entries.append(e)
    if args.wave:  # partial run: keep entries of other waves
        keep = [e for e in c.load_lock() if e["wave"] not in args.wave]
        entries += keep
    entries.sort(key=lambda e: c.ts_key(e["ts"]))
    c.LOCK.parent.mkdir(parents=True, exist_ok=True)
    c.LOCK.write_text(json.dumps(entries, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    per = {}
    for e in entries:
        per[e["wave"]] = per.get(e["wave"], 0) + 1
    print(f"locked {len(entries)} TS: " + ", ".join(f"{k}={v}" for k, v in sorted(per.items())))


if __name__ == "__main__":
    main()
