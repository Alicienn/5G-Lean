#!/usr/bin/env python3
"""Every module under FiveGLean/ must be imported, directly or not, from FiveGLean.lean.

`lake build` and `lake exe audit` only see what the root imports: a file left out
is never compiled and its `@[req]` links are never counted, yet CI stays green.
Modules that are meant to stay apart are listed in EXCEPTIONS with the reason."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = "FiveGLean"
GENERATED = "FiveGLean.Gen."  # written by CI from the ASN.1 modules, built by FiveGLeanGen
EXCEPTIONS = {}  # {module: why it is not imported from FiveGLean.lean}

COMMENT = re.compile(r"/-.*?-/", re.S)
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»']+)", re.M)


def unreached(root=ROOT, exceptions=EXCEPTIONS):
    """(modules not reached and not excepted, exceptions that no longer apply)."""
    modules = {".".join(p.relative_to(root).with_suffix("").parts) for p in (root / LIBRARY).rglob("*.lean")}
    seen, todo = set(), [LIBRARY]
    while todo:
        name = todo.pop()
        path = root / f"{name.replace('.', '/')}.lean"
        if name in seen or not path.is_file():
            continue
        seen.add(name)
        todo += IMPORT.findall(COMMENT.sub("", path.read_text(encoding="utf-8")))
    left = {m for m in modules - seen if not m.startswith(GENERATED)}
    return sorted(left - set(exceptions)), sorted(set(exceptions) - left)


def main():
    missing, stale = unreached()
    for name in missing:
        print(f"error: {name} is not imported from {LIBRARY}.lean, so it is never built or audited")
    for name in stale:
        print(f"error: {name} is in EXCEPTIONS of tools/check_imports.py but is imported or does not exist")
    if missing or stale:
        sys.exit(1)
    print(f"check_imports: every module of {LIBRARY}/ is imported from {LIBRARY}.lean")


if __name__ == "__main__":
    main()
