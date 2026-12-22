#!/usr/bin/env python3
"""Generate the XnAP IE handling rule tables (FiveGLean/TS38423/Rules/*.lean).

Input: tools/ts38423_rules.txt, a hand written list of the receiving and sending
sentences of TS 38.423. It contains identifiers (message and IE names) and
requirement numbers only, no specification text. Format:

    [file Mobility]                        output file and table prefix
    [recv 8.2.1.2 HandoverRequest]         clause and received message
    <nums> <S> <action> <obj> [: conds]    one rule
    [send 8.2.1.2 HandoverRequest]         clause and sent message
    <nums> <S> <ie> [: conds]              one sending obligation

<nums> is a comma separated list (at most 4) of requirement numbers of the clause,
<S> is M (shall), S (shall, if supported), D (should) or O (may). <obj> is the IE
the action applies to. conds are joined by '&': `IE`, `!IE`, `IE=v`, `IE=v1|v2`,
`@fact`, `!@fact`. Without conds a receiving rule is triggered by the presence of
<obj> (`include` rules need explicit conds) and a sending rule always applies.

    python3 -I tools/gen_xnap_rules.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "tools" / "ts38423_rules.txt"
OUT = ROOT / "FiveGLean" / "TS38423" / "Rules"
MSGS = ROOT / "FiveGLean" / "RanAp" / "Xn" / "Messages.lean"

STRENGTH = {"M": "shall", "S": "shallIfSupported", "D": "should", "O": "may"}
ACTIONS = {"store", "use", "consider", "include", "initiate", "forward", "replace",
           "release", "report", "act", "ignore"}


def norm(s):
    return re.sub(r"[^a-z0-9]", "", s.lower())


def messages():
    text = MSGS.read_text(encoding="utf-8")
    out = {}
    for block in re.split(r'\n  \{ name := "', text)[1:]:
        name = block.split('"')[0]
        out[name] = re.findall(r'\{ name := "(id-[^"]+)"', block)
    return out


def q(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def cond(c):
    c = c.strip()
    if c.startswith("!@"):
        return f".notFact {q(c[2:])}"
    if c.startswith("@"):
        return f".fact {q(c[1:])}"
    if c.startswith("!"):
        return f".absent {q(c[1:].strip())}"
    if "=" in c:
        ie, v = c.split("=", 1)
        vs = v.split("|")
        if len(vs) > 1:
            return f".oneOf {q(ie.strip())} [{', '.join(q(x.strip()) for x in vs)}]"
        return f".equals {q(ie.strip())} {q(v.strip())}"
    return f".present {q(c)}"


def cond_ie(c):
    c = c.strip()
    if c.startswith("@") or c.startswith("!@"):
        return None
    return c.lstrip("!").split("=")[0].strip()


def ident(s):
    words = re.findall(r"[A-Za-z0-9]+", s)
    return "".join(w[:1].upper() + w[1:] for w in words)[:60]


def main():
    msgs = messages()
    files = {}
    cur_file = None
    section = None
    used = set()
    seen_reqs = {}
    for ln, raw in enumerate(SRC.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("["):
            parts = line.strip("[]").split()
            if parts[0] == "file":
                cur_file = parts[1]
                files[cur_file] = {"recv": [], "send": []}
            else:
                section = (parts[0], parts[1], parts[2])
                if parts[2] not in msgs:
                    sys.exit(f"line {ln}: unknown message {parts[2]}")
            continue
        kind, clause, msg = section
        head, _, conds = line.partition(" : ")
        toks = head.split(None, 3 if kind == "recv" else 2)
        if kind == "recv":
            nums, st, act, obj = toks
            if act not in ACTIONS:
                sys.exit(f"line {ln}: unknown action {act}")
        else:
            nums, st, obj = toks
            act = "send"
        if st not in STRENGTH:
            sys.exit(f"line {ln}: unknown strength {st}")
        nums = nums.split(",")
        if len(nums) > 4:
            sys.exit(f"line {ln}: more than 4 requirements")
        reqs = [f"REQ-38423-{clause}-{int(n):03d}" for n in nums]
        for r in reqs:
            seen_reqs.setdefault(r, []).append(ln)
        clist = [c for c in conds.split("&")] if conds else []
        if not clist and kind == "recv":
            if act == "include":
                sys.exit(f"line {ln}: include rule without condition")
            clist = [obj]
        base = f"{'r' if kind == 'recv' else 's'}{clause.replace('.', '')}_{nums[0]}_{ident(obj)}"
        name = base
        k = 2
        while name in used:
            name = f"{base}_{k}"
            k += 1
        used.add(name)
        # Top level IE of the message named by the rule, checked against the ASN.1 tables.
        ids = {norm(i[3:]): i for i in msgs[msg]}
        top = []
        for c in ([obj] if kind == "send" else []) + [cond_ie(c) for c in clist]:
            if c and norm(c) in ids:
                top.append((msg, ids[norm(c)]))
        cl = ", ".join(cond(c) for c in clist)
        if kind == "recv":
            body = (f"def {name} : Rule :=\n  ⟨{q(msg)}, [{cl}], .{STRENGTH[st]}, "
                    f".{act}, {q(obj)}⟩")
        else:
            body = f"def {name} : SendRule :=\n  ⟨{q(msg)}, {q(obj)}, [{cl}], .{STRENGTH[st]}⟩"
        attr = "@[req " + " ".join(q(r) for r in reqs) + "]"
        files[cur_file][kind].append((name, attr + "\n" + body, clause, top))
    OUT.mkdir(parents=True, exist_ok=True)
    for f, parts in files.items():
        out = [f"""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38423.Rule
import FiveGLean.RanAp.Xn.Messages

/-!
# XnAP IE handling rules: {f}

Generated by `tools/gen_xnap_rules.py` from `tools/ts38423_rules.txt`. Do not edit.
-/

namespace FiveGLean.TS38423.{f}
"""]
        tops = []
        for kind, ty, tname in (("recv", "Rule", "rules"), ("send", "SendRule", "sendRules")):
            items = parts[kind]
            for name, text, _, top in items:
                out.append(text + "\n")
                tops += top
            if not items:
                continue
            chunks = [items[i:i + 40] for i in range(0, len(items), 40)]
            for i, ch in enumerate(chunks):
                out.append(f"private def {tname}{i} : List {ty} :=\n  [" +
                           ",\n   ".join(n for n, *_ in ch) + "]\n")
            out.append(f"/-- All the {'receiving' if kind == 'recv' else 'sending'} sentences of this table. -/\n"
                       f"def {tname} : List {ty} :=\n  " +
                       " ++ ".join(f"{tname}{i}" for i in range(len(chunks))) + "\n")
        tops = sorted(set(tops))
        rows = ",\n   ".join(f"({q(m)}, {q(i)})" for m, i in tops)
        out.append("-- Every top level IE named by a rule is an IE of that message in the ASN.1.\n"
                   "#guard [" + rows + "].all fun (m, i) =>\n"
                   "  ((RanAp.lookupMsg RanAp.Xn.messages m).map fun d => d.ies.any (·.name == i)) "
                   "== some true\n")
        out.append(f"end FiveGLean.TS38423.{f}\n")
        (OUT / f"{f}.lean").write_text("\n".join(out), encoding="utf-8")
        print(f, len(parts["recv"]), "receiving", len(parts["send"]), "sending", len(tops), "top-level")
    print("requirements:", len(seen_reqs))


if __name__ == "__main__":
    main()
