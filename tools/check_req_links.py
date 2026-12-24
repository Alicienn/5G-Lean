#!/usr/bin/env python3
"""Fail if a `@[req ...]` attribute links more than MAX_IDS requirement ids.

Project quality rule: at most 4 requirement ids per attribute (so per
declaration), and every linked requirement must really be encoded by that
declaration. Larger groups (for example the rows of a table) are split into
smaller declarations that each carry their own ids.

Declarations of the whole library are also counted, all their attributes together.
Those already over the limit are only warned about; a change fails when it adds one
or gives one more ids than it had at `--base` (default: origin/main).

Usage: python3 -I tools/check_req_links.py [--base REF] [path ...]   (default: FiveGLean/TS38211,
FiveGLean/TS38213, FiveGLean/TS38214, FiveGLean/TS38215,
FiveGLean/TS33501, FiveGLean/TS29509, FiveGLean/TS36331 and FiveGLean/TS24526, the modules already brought
into line with the rule)
"""
import io
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import authorship  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
MAX_IDS = 4
# Further directories checked by default.
EXTRA_ROOTS = ["TS38104", "TS38212", "TS38300", "TS38305", "TS38306", "TS38423", "TS38473"]
ATTR = re.compile(r'(?:@\[|attribute \[)req((?:\s+"[^"]*")+)\s*\]')


def linked(root):
    """{declaration: its requirement ids}, all attributes of the files under `root` together."""
    out = {}
    for f in sorted(root.rglob("*.lean")):
        text = f.read_text(encoding="utf-8")
        if "req" not in text:
            continue
        for name, (_, ids) in authorship.parse(text, lambda code: "").items():
            if ids:
                out[name] = out.get(name, frozenset()) | ids
    return out


def over_limit(now, before):
    """(new offenders, old ones) among the declarations with more than MAX_IDS ids."""
    over = {name: len(ids) for name, ids in now.items() if len(ids) > MAX_IDS}
    new = {name: n for name, n in over.items() if n > len(before.get(name, ()))}
    return new, {name: n for name, n in over.items() if name not in new}


def at_commit(ref):
    """`linked` of FiveGLean/ as it was at `ref`."""
    archive = subprocess.run(["git", "-C", str(ROOT), "archive", ref, "FiveGLean"],
                             capture_output=True, check=True).stdout
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(tmp, filter="data")
        return linked(Path(tmp) / "FiveGLean")


def check_declarations(ref):
    new, old = over_limit(linked(ROOT / "FiveGLean"), at_commit(ref))
    if old:
        worst = ", ".join(f"{name} ({n})" for name, n in sorted(old.items(), key=lambda x: -x[1])[:5])
        print(f"::warning::{len(old)} declaration(s) already link more than {MAX_IDS} ids, to be split; "
              f"the largest: {worst}")
    for name, n in sorted(new.items()):
        print(f"{name}: links {n} ids (max {MAX_IDS}): split it into declarations with their own ids")
    print(f"check_req_links: {len(old)} declarations over the limit before this change, {len(new)} new")
    return len(new)


def main():
    args, ref = sys.argv[1:], None
    if args[:1] == ["--base"]:
        ref, args = args[1], args[2:]
    elif not args:
        ref = subprocess.run(["git", "-C", str(ROOT), "merge-base", "origin/main", "HEAD"],
                             capture_output=True, check=True, encoding="utf-8").stdout.strip()
    new = check_declarations(ref) if ref else 0
    base = ROOT / "FiveGLean"
    roots = [Path(p) for p in args] or [base / "TS38211", base / "TS38213", base / "TS38214", base / "TS38215", base / "TS33501", base / "TS29509", base / "TS36331", base / "TS24526"]
    bad = 0
    total = 0
    if not args:
        roots += [base / d for d in EXTRA_ROOTS]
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
    return 1 if bad or new else 0


if __name__ == "__main__":
    sys.exit(main())
