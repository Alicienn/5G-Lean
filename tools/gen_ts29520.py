#!/usr/bin/env python3
"""Generate the TS 29.520 statement modules from tools/ts29520_rules/*.txt.

Each rule file gives one module FiveGLean/TS29520/<Stem>.lean. It holds one
Lean declaration per line, without any specification text.

    @<clause>                 starts a clause
    ?<cond>                   sets the condition shared by the following lines
    <nums> ? <cond>           same, for a sentence that states that condition
    <nums> R|O|S|F a [cond]   attribute shall / may / should / shall not be present
    <nums> A|X|E a,b [cond]   at least one / exactly one / not all of them
    <nums> C a source         when present, content taken from source
    <nums> T a value          when present, has this value
    <nums> V a value [cond]   has this value when cond
    <nums> D|DN|DM|DS actor action [cond]   shall / shall not / may / should
    <nums> H METHOD path      request method and resource URI
    <nums> P status cause [cond]            reply (cause `-` when none)
    <nums> W reason           not formalized (listed in the waivers)

`nums` is a comma separated list of at most four requirement numbers of the
clause. Conditions: atoms, `@a` (attribute a present), `!` negation, `&`
conjunction, `+` disjunction (binds looser), `-` always.

Usage: python3 -I tools/gen_ts29520.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MOD = ROOT / "FiveGLean" / "TS29520"
RULES = ROOT / "tools" / "ts29520_rules"
METHODS = {"GET": ".get", "POST": ".post", "PUT": ".put", "PATCH": ".patch",
           "DELETE": ".delete"}


def q(s):
    return '"' + s.replace('"', "'") + '"'


def cond(s):
    for op, ctor in (("+", "or"), ("&", "and")):
        parts = s.split(op)
        if len(parts) > 1:
            acc = cond(parts[0])
            for p in parts[1:]:
                acc = f"(.{ctor} {acc} {cond(p)})"
            return acc
    if s == "-":
        return ".tt"
    if s.startswith("!"):
        return f"(.not {cond(s[1:])})"
    if s.startswith("@"):
        return f"(.has {q(s[1:])})"
    return f"(.atom {q(s)})"


def both(ctx, own):
    if ctx == "-":
        return cond(own)
    if own == "-":
        return cond(ctx)
    return f"(.and {cond(ctx)} {cond(own)})"


def strs(xs):
    return "[" + ", ".join(q(x) for x in xs) + "]"


def emit(stem):
    name = stem[0].upper() + stem[1:]
    decls, waivers = [], []
    groups = {"Rule": {}, "Duty": {}, "Reply": {}, "Request": {}}
    clause, ctx, seen = None, "-", {}
    for ln, line in enumerate((RULES / f"{stem}.txt").read_text(encoding="utf-8").splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("@"):
            clause, ctx = line[1:].split()[0], "-"
            continue
        if line.startswith("?"):
            ctx = line[1:].strip() or "-"
            continue
        f = line.split()
        nums, kind, args = f[0].split(","), f[1], f[2:]
        if len(nums) > 4:
            sys.exit(f"{stem}:{ln}: more than four requirements")
        ids = [f"REQ-29520-{clause}-{int(n):03d}" for n in nums]
        for i in ids:
            seen.setdefault(i, ln)
        if kind == "W":
            waivers.append((ids, " ".join(args)))
            continue
        base = f"c{clause.replace('.', '_')}_{int(nums[0]):03d}"
        k = seen.setdefault(("name", base), 0)
        seen[("name", base)] = k + 1
        dname = base if k == 0 else f"{base}_{k}"

        def opt(n):
            return args[n] if len(args) > n else "-"

        if kind == "?":
            ctx = args[0]
            typ, body = "Cond", cond(ctx)
        elif kind in ("R", "O", "S", "F"):
            ctor = {"R": "required", "O": "may", "S": "should", "F": "forbidden"}[kind]
            typ, body = "Rule", f".{ctor} {q(args[0])} {both(ctx, opt(1))}"
        elif kind in ("A", "X", "E"):
            ctor = {"A": "anyOf", "X": "oneOf", "E": "exclusive"}[kind]
            typ, body = "Rule", f".{ctor} {strs(args[0].split(','))} {both(ctx, opt(1))}"
        elif kind == "C":
            typ, body = "Rule", f".content {q(args[0])} {q(args[1])}"
        elif kind == "T":
            typ, body = "Rule", f".fixed {q(args[0])} {q(args[1])}"
        elif kind == "V":
            typ, body = "Rule", f".value {q(args[0])} {q(args[1])} {both(ctx, opt(2))}"
        elif kind in ("D", "DN", "DM", "DS"):
            s = {"D": "shall", "DN": "shallNot", "DM": "may", "DS": "should"}[kind]
            typ, body = "Duty", f"⟨{q(args[0])}, {q(args[1])}, .{s}, {both(ctx, opt(2))}⟩"
        elif kind == "H":
            typ, body = "Request", f"⟨{METHODS[args[0]]}, {q(args[1])}⟩"
        elif kind == "P":
            cause = "" if args[1] == "-" else args[1]
            typ, body = "Reply", f"⟨{int(args[0])}, {q(cause)}, {both(ctx, opt(2))}⟩"
        else:
            sys.exit(f"{stem}:{ln}: unknown kind {kind}")
        attr = " ".join(f'"{i}"' for i in ids)
        decls.append(f"@[req {attr}]\ndef {dname} : {typ} := {body}")
        if typ != "Cond":
            groups[typ].setdefault(clause, []).append(dname)
    out = [f"""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29520.Rules

/-!
# TS 29.520: statements of {name}

Generated by `tools/gen_ts29520.py` from `tools/ts29520_rules/{stem}.txt`.
Edit the rule file, not this module.
-/


namespace FiveGLean.TS29520.{name}

open FiveGLean.Spec FiveGLean.TS29520
"""]
    if not decls:
        return waivers
    out += decls
    suffix = {"Rule": "rules", "Duty": "duties", "Reply": "replies", "Request": "requests"}
    for typ, g in groups.items():
        for cl, names in g.items():
            c = cl.replace(".", "_")
            out.append(f"\n/-- The {suffix[typ]} of clause {cl}. -/\ndef {suffix[typ]}_{c} : List {typ} :=\n  [{', '.join(names)}]")
    out.append(f"\nend FiveGLean.TS29520.{name}\n")
    (MOD / f"{name}.lean").write_text("\n".join(out), encoding="utf-8")
    return waivers


def main():
    for f in sorted(RULES.glob("*.txt")):
        w = emit(f.stem)
        name = f.stem[0].upper() + f.stem[1:]
        md = MOD / f"Waivers{name}.md"
        if w:
            rows = "\n".join(f"| {', '.join(i)} | {r} |" for i, r in w)
            md.write_text(f"# TS 29.520 waivers ({name})\n\nSentences with no Lean declaration.\n\n"
                          f"| Requirements | Reason |\n|---|---|\n{rows}\n", encoding="utf-8")
        elif md.exists():
            md.unlink()


if __name__ == "__main__":
    main()
