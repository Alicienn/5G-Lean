#!/usr/bin/env python3
"""Classify every Release 19 3GPP specification as in or out of the 5G scope.

Inputs (all generated from official 3GPP sources, see enumerate_ts.py and
portal_list.py): `specs/ts_catalog.json` (every Release 19 zip of the archive,
series 21-38, with the title from the cover page) and `specs/portal_tags.json`
(the 3GPP portal technology tags of Release 19, the list referenced by TS 21.205).

Rules, applied in order, first match wins:
  1. Technical Reports (cover page "3GPP TR") are informative: out.
  2. A TS already listed in the hand-written waves of `specs/scope.toml`
     (everything above the generated marker) is in, in that wave.
  3. A TS tagged 5G in the portal is in.
  4. Otherwise out, with the reason: tagged 4G only, or no 4G/5G tag.
In-scope TS that no hand-written wave covers get a J11 extension wave from the
series and title rules in WAVE_RULES. The generated waves are written between
the markers of `specs/scope.toml`; the out-of-scope list goes to
`specs/scope_out.csv`. Usage: python3 -I tools/classify_scope.py
"""
import csv
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402

BEGIN = "# BEGIN GENERATED (tools/classify_scope.py): do not edit by hand"
END = "# END GENERATED"

J11 = {
    "J11a": "Stage 1 service requirements and release documents",
    "J11b": "Stage 2 architecture of services, enablers and legacy core (outside 23.501-23.503)",
    "J11c": "Stage 3 protocols: IMS, SEAL, V2X, ProSe, MBS, location and other NAS-adjacent protocols",
    "J11d": "Core network interfaces and APIs (stage 3, outside 29.244, 29.281, 29.500-29.599)",
    "J11e": "Media, codecs and terminal command sets",
    "J11f": "Management (OAM) and charging",
    "J11g": "UICC, USIM and smart card specifications",
    "J11h": "RAN radio requirements: RF, RRM, EMC, base station and UE minimum performance",
    "J11i": "RAN conformance testing",
    "J11j": "RAN protocols not covered by J5 to J7: positioning, multi-connectivity, sidelink, NTN and others",
}


def rf_title(t):
    return bool(re.search(r"radio transmission and reception|requirements for support of radio resource management|"
                          r"electromagnetic compatibility|base station \(BS\) conformance|radio frequency|"
                          r"repeater|multi-standard radio|performance requirements|measurement", t, re.I))


def wave_for(ts, title):
    s, n = ts.split(".")
    num = n.split("-")[0]
    if s in ("21", "22"):
        return "J11a"
    if s in ("33", "35"):
        return "J3"
    if s == "23":
        return "J11b"
    if s == "24":
        return "J11c"
    if s == "29":
        return "J11d"
    if s in ("26", "27"):
        return "J11e"
    if s in ("28", "32"):
        return "J11f"
    if s == "34":
        return "J11i"
    if s == "31":
        return "J11g"
    if s in ("37", "38"):
        if re.search(r"conformance|test", title, re.I) and num[0] == "5":
            return "J11i"
        if num[0] == "1" and (s == "38" or num.startswith("1")):
            return "J11h"
        if rf_title(title) and num[0] in "1":
            return "J11h"
        return "J11j"
    raise SystemExit(f"no wave rule for {ts}")


def expand(entry, keys):
    if re.fullmatch(r"\d\d\.\d{3}-\d\d\.\d{3}", entry):
        lo, hi = entry.split("-")
        lo, hi = c.ts_key(lo)[:2], c.ts_key(hi)[:2]
        return [k for k in keys if lo <= c.ts_key(k)[:2] <= hi]
    return [k for k in keys if k == entry or k.startswith(entry + "-")]


def main():
    catalog = {x["ts"]: x for x in json.loads((c.ROOT / "specs" / "ts_catalog.json").read_text())}
    tags = json.loads((c.ROOT / "specs" / "portal_tags.json").read_text())
    text = c.SCOPE.read_text()
    hand = text.split(BEGIN)[0].rstrip() + "\n"
    c.SCOPE.write_text(hand)  # so that load_scope sees only the hand-written part
    scope = c.load_scope()
    c.SCOPE.write_text(text)
    keys = sorted(catalog, key=c.ts_key)
    explicit = {}
    for w in scope["wave"]:
        for e in w["specs"]:
            for k in expand(e, keys):
                explicit.setdefault(k, w["id"])

    rows, ins = [], {}
    for ts in keys:
        x = catalog[ts]
        t = tags.get(ts)
        title = x["title"] or ""
        portal = "+".join(t["tags"]) if t else "none"
        kind = "TR" if x["kind"] == "TR" or (t and t["type"] == "TR") else "TS"
        if kind == "TR":
            rows.append((ts, title, portal, "technical report (informative)"))
        elif ts in explicit:
            ins[ts] = explicit[ts]
        elif t and "5G" in t["tags"]:
            ins[ts] = wave_for(ts, title)
        elif t and "4G" in t["tags"]:
            rows.append((ts, title, portal, "tagged 4G only in the 3GPP portal (LTE/EPS specification)"))
        else:
            rows.append((ts, title, portal, "no 4G or 5G technology tag in the 3GPP portal (2G, 3G or generic)"))

    gen = {w: sorted([k for k, v in ins.items() if v == w and k not in explicit], key=c.ts_key) for w in J11}
    gen["J3"] = sorted([k for k, v in ins.items() if v == "J3" and k not in explicit], key=c.ts_key)
    out = [BEGIN, ""]
    if gen["J3"]:
        out += ['[[wave]]', 'id = "J3b"', 'name = "Security: further 33-series and 35-series specifications tagged 5G"']
        out += ["specs = [", *[f'  "{k}",' for k in gen["J3"]], "]", ""]
    for w, name in J11.items():
        if gen[w]:
            out += ["[[wave]]", f'id = "{w}"', f'name = "{name}"', "specs = [", *[f'  "{k}",' for k in gen[w]], "]", ""]
    out.append(END)
    c.SCOPE.write_text(hand + "\n" + "\n".join(out) + "\n")

    with open(c.ROOT / "specs" / "scope_out.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["ts", "official_title", "portal_tags", "reason"])
        w.writerows(rows)
    print(f"in scope: {len(ins)} TS, out: {len(rows)} (of which TR: {sum(1 for r in rows if r[3].startswith('technical'))})", file=sys.stderr)


if __name__ == "__main__":
    main()
