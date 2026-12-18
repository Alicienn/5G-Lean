#!/usr/bin/env python3
"""List the 4G-only TS cited in clause 2 (normative references) of given in-scope TS.

Used to justify the J11k wave of specs/scope.toml (LTE and EPC specifications
required by NSA (EN-DC) and 4G/5G interworking): round 1 reads clause 2 of the 5G
specifications, round 2 reads clause 2 of the round 1 specifications. Only specs of
the LTE radio (36 series), the EPC/SAE architecture and security (23.216, 23.272,
23.401, 23.402, 33.401, 33.402) are kept; everything else cited (management,
charging, MBMS, V2X, ProSe, conformance) is left out.
Needs raw/ (convert_specs.py) and specs/scope_out.csv.
Usage: python3 -I tools/nsa_scope.py 37.340 38.300 38.331 ...
"""
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402


def main():
    four = {r["ts"]: r["official_title"] for r in csv.DictReader(open(c.ROOT / "specs" / "scope_out.csv"))
            if r["reason"].startswith("tagged 4G only")}
    ref = defaultdict(set)
    for s in sys.argv[1:]:
        f = c.RAW / s[:2] / c.nodot(s) / "2.md"
        if not f.exists():
            print(f"no clause 2 for {s}", file=sys.stderr)
            continue
        for m in re.finditer(r"3GPP TS (\d\d\.\d{3}(?:-\d+)?)", f.read_text(encoding="utf-8")):
            if m.group(1) in four:
                ref[m.group(1)].add(s)
    for t in sorted(ref, key=c.ts_key):
        print(f"{t}\t{four[t][:70]}\tcited by {len(ref[t])}: {', '.join(sorted(ref[t]))}")


if __name__ == "__main__":
    main()
