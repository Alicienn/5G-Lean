#!/usr/bin/env python3
"""Fail if a `@[req ...]` attribute links more than MAX_IDS requirement ids.

Project quality rule: at most 4 requirement ids per attribute (so per
declaration), and every linked requirement must really be encoded by that
declaration. Larger groups (for example the rows of a table) are split into
smaller declarations that each carry their own ids.

Usage: python3 -I tools/check_req_links.py [path ...]   (default: FiveGLean/TS38211,
FiveGLean/TS38213, FiveGLean/TS38214, FiveGLean/TS38215,
FiveGLean/TS33501, FiveGLean/TS29509, FiveGLean/TS36331 and FiveGLean/TS24526, the modules already brought
into line with the rule)
"""
import re
import sys
from pathlib import Path

MAX_IDS = 4
# Further directories checked by default.
EXTRA_ROOTS = ["TS38104", "TS38212", "TS38300", "TS38305", "TS38306", "TS38423", "TS38473"]
ATTR = re.compile(r'(?:@\[|attribute \[)req((?:\s+"[^"]*")+)\s*\]')


def main():
    base = Path(__file__).resolve().parent.parent / "FiveGLean"
    roots = [Path(p) for p in sys.argv[1:]] or [base / "TS38211", base / "TS38213", base / "TS38214", base / "TS38215", base / "TS33501", base / "TS29509", base / "TS36331", base / "TS24526"]
    bad = 0
    total = 0
    if not sys.argv[1:]:
        roots += [Path(__file__).resolve().parent.parent / "FiveGLean" / d for d in EXTRA_ROOTS]
    for root in roots:
        files = [root] if root.is_file() else sorted(root.rglob("*.lean"))
        for f in files:
            text = f.read_text(encoding="utf-8")
            for m in ATTR.finditer(text):
                ids = re.findall(r'"([^"]*)"', m.group(1))
                total += 1
                if len(ids) > MAX_IDS:
                    line = text.count("\n", 0, m.start()) + 1
                    print(f"{f}:{line}: @[req] links {len(ids)} ids (max {MAX_IDS})")
                    bad += 1
    print(f"check_req_links: {total} attributes, {bad} over the limit")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
