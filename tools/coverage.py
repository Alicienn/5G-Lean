#!/usr/bin/env python3
"""Requirement coverage report.

Inputs : build/requirements.json (extract_reqs.py), build/links.json (Lean tool,
         {"links":[{"decl":"FiveGLean.Foo.bar","reqs":["REQ-..."]}]}; missing = empty)
Outputs: build/coverage.json and build/coverage.md (totals, per TS, per wave,
         links that reference unknown requirement ids).
Exit code 1 if any link references an unknown requirement id. Uncovered
requirements are not an error.
Usage: python3 -I tools/coverage.py
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402


def pct(a, b):
    return round(100.0 * a / b, 2) if b else 0.0


def main():
    reqs = json.loads((c.BUILD / "requirements.json").read_text(encoding="utf-8"))
    lpath = c.BUILD / "links.json"
    links = json.loads(lpath.read_text(encoding="utf-8")).get("links", []) if lpath.exists() else []
    wave_of = {e["ts"]: e["wave"] for e in c.load_lock()}
    known = {r["id"]: r for r in reqs}

    covered, unknown = set(), []
    for ln in links:
        for rid in ln.get("reqs", []):
            if rid in known:
                covered.add(rid)
            else:
                unknown.append({"decl": ln.get("decl", ""), "req": rid})
    unknown.sort(key=lambda u: (u["decl"], u["req"]))

    def tally(keyf):
        t = {}
        for r in reqs:
            k = keyf(r)
            d = t.setdefault(k, {"requirements": 0, "covered": 0})
            d["requirements"] += 1
            d["covered"] += r["id"] in covered
        for d in t.values():
            d["percent"] = pct(d["covered"], d["requirements"])
        return t

    per_ts = tally(lambda r: r["ts"])
    per_wave = tally(lambda r: wave_of.get(r["ts"], "?"))
    total = {"requirements": len(reqs), "covered": len(covered)}
    total["percent"] = pct(total["covered"], total["requirements"])
    out = {"total": total,
           "per_wave": dict(sorted(per_wave.items())),
           "per_ts": dict(sorted(per_ts.items(), key=lambda kv: c.ts_key(kv[0]))),
           "unknown_links": unknown}
    c.BUILD.mkdir(parents=True, exist_ok=True)
    (c.BUILD / "coverage.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    def table(title, rows):
        s = [f"## {title}", "", "| | requirements | covered | percent |", "|---|---:|---:|---:|"]
        s += [f"| {k} | {v['requirements']} | {v['covered']} | {v['percent']:.2f}% |" for k, v in rows]
        return s + [""]

    md = ["# Requirement coverage", "",
          f"Total: {total['covered']} / {total['requirements']} requirements covered ({total['percent']:.2f}%).", ""]
    md += table("Per wave", sorted(per_wave.items()))
    md += table("Per TS", sorted(per_ts.items(), key=lambda kv: c.ts_key(kv[0])))
    md += ["## Links to unknown requirement ids", ""]
    md += [f"- `{u['decl']}` -> `{u['req']}`" for u in unknown] or ["None."]
    (c.BUILD / "coverage.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    print(f"coverage: {total['covered']}/{total['requirements']} ({total['percent']:.2f}%), "
          f"{len(unknown)} unknown link(s)")
    sys.exit(1 if unknown else 0)


if __name__ == "__main__":
    main()
