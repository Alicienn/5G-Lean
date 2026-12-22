#!/usr/bin/env python3
"""Generate the F1AP IE handling rule tables (FiveGLean/TS38473/Rules/*.lean).

Input: tools/ts38473_rules.txt, a hand written list of the receiving and sending
sentences of TS 38.473. It contains identifiers (message and IE names) and
requirement numbers only, no specification text. The line format is the one of
tools/gen_xnap_rules.py, whose helpers are reused:

    [file Setup]                            output file and table prefix
    [recv 8.3.1.2 UEContextSetupRequest]    clause and received message
    <nums> <S> <action> <obj> [: conds]     one rule
    [send 8.3.1.2 UEContextSetupRequest]    clause and sent message
    <nums> <S> <ie> [: conds]               one sending obligation
    [ie 9.3.1.47 QoS Flow Level]            clause and IE structure (no message check)
    <nums> <S> <ie> [: conds]               one presence or content obligation
    [ierecv 9.2.9.3 Served Cell]            clause and IE structure, receiving side
    <nums> <S> <action> <obj> [: conds]     one rule

Messages are written with their ASN.1 names, and every top level IE named by a
rule is checked against the message tables of FiveGLean/RanAp/F1/Messages.lean.

    python3 -I tools/gen_f1ap_rules.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import gen_xnap_rules as x  # noqa: E402

SRC = ROOT / "tools" / "ts38473_rules.txt"
OUT = ROOT / "FiveGLean" / "TS38473" / "Rules"
MSGS = ROOT / "FiveGLean" / "RanAp" / "F1" / "Messages.lean"


def messages():
    text = MSGS.read_text(encoding="utf-8")
    out = {}
    for block in re.split(r'\n  \{ name := "', text)[1:]:
        name = block.split('"')[0]
        out[name] = re.findall(r'\{ name := "(id-[^"]+)"', block)
    return out


def parse():
    msgs = messages()
    files, used, seen = {}, set(), {}
    cur_file, section = None, None
    for ln, raw in enumerate(SRC.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("["):
            parts = line.strip("[]").split(None, 2)
            if parts[0] == "file":
                cur_file = parts[1]
                files.setdefault(cur_file, {"recv": [], "send": []})
            else:
                section = (parts[0], parts[1], parts[2])
                if not parts[0].startswith("ie") and parts[2] not in msgs:
                    sys.exit(f"line {ln}: unknown message {parts[2]}")
            continue
        kind, clause, msg = section
        structure = kind.startswith("ie")
        kind = {"ierecv": "recv", "ie": "send"}.get(kind, kind)
        head, _, conds = line.partition(" : ")
        toks = head.split(None, 3 if kind == "recv" else 2)
        if kind == "recv":
            nums, st, act, obj = toks
            if act not in x.ACTIONS:
                sys.exit(f"line {ln}: unknown action {act}")
        else:
            nums, st, obj = toks
            act = "send"
        if st not in x.STRENGTH:
            sys.exit(f"line {ln}: unknown strength {st}")
        nums = nums.split(",")
        if len(nums) > 4:
            sys.exit(f"line {ln}: more than 4 requirements")
        reqs = [f"REQ-38473-{clause}-{int(n):03d}" for n in nums]
        for r in reqs:
            seen.setdefault(r, []).append(ln)
        clist = conds.split("&") if conds else []
        if not clist and kind == "recv":
            if act == "include":
                sys.exit(f"line {ln}: include rule without condition")
            clist = [obj]
        prefix = "r" if kind == "recv" else "s"
        base = f"{prefix}{clause.replace('.', '')}_{nums[0]}_{x.ident(obj)}"
        name, k = base, 2
        while name in used:
            name, k = f"{base}_{k}", k + 1
        used.add(name)
        top = []
        if not structure:
            ids = {x.norm(i[3:]): i for i in msgs[msg]}
            for c in ([obj] if kind == "send" else []) + [x.cond_ie(c) for c in clist]:
                if c and x.norm(c) in ids:
                    top.append((msg, ids[x.norm(c)]))
        cl = ", ".join(x.cond(c) for c in clist)
        if kind == "recv":
            body = (f"def {name} : Rule :=\n  ⟨{x.q(msg)}, [{cl}], .{x.STRENGTH[st]}, "
                    f".{act}, {x.q(obj)}⟩")
        else:
            body = (f"def {name} : SendRule :=\n  ⟨{x.q(msg)}, {x.q(obj)}, [{cl}], "
                    f".{x.STRENGTH[st]}⟩")
        attr = "@[req " + " ".join(x.q(r) for r in reqs) + "]"
        tkind = "recv" if kind == "recv" else "send"
        files[cur_file][tkind].append((name, attr + "\n" + body, top))
    return files, seen


def main():
    files, seen = parse()
    OUT.mkdir(parents=True, exist_ok=True)
    for f, parts in files.items():
        out = [f"""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38423.Rule
import FiveGLean.RanAp.F1.Messages

/-!
# F1AP IE handling rules: {f}

Generated by `tools/gen_f1ap_rules.py` from `tools/ts38473_rules.txt`. Do not edit.
The rule vocabulary (`Rule`, `SendRule`, `Policy`) is the one of the XnAP model, the two
specifications using the same sentence shapes (clause 4.1).
-/

namespace FiveGLean.TS38473.{f}

open FiveGLean.TS38423 (Rule SendRule)
"""]
        tops = []
        for kind, ty, tname in (("recv", "Rule", "rules"), ("send", "SendRule", "sendRules")):
            items = parts[kind]
            for _, text, top in items:
                out.append(text + "\n")
                tops += top
            if not items:
                continue
            chunks = [items[i:i + 40] for i in range(0, len(items), 40)]
            for i, ch in enumerate(chunks):
                out.append(f"private def {tname}{i} : List {ty} :=\n  [" +
                           ",\n   ".join(n for n, *_ in ch) + "]\n")
            what = "receiving" if kind == "recv" else "sending"
            out.append(f"/-- All the {what} sentences of this table. -/\n"
                       f"def {tname} : List {ty} :=\n  " +
                       " ++ ".join(f"{tname}{i}" for i in range(len(chunks))) + "\n")
        tops = sorted(set(tops))
        if tops:
            rows = ",\n   ".join(f"({x.q(m)}, {x.q(i)})" for m, i in tops)
            out.append("-- Every top level IE named by a rule is an IE of that message in the ASN.1.\n"
                       "#guard [" + rows + "].all fun (m, i) =>\n"
                       "  ((RanAp.lookupMsg RanAp.F1.messages m).map fun d => "
                       "d.ies.any (·.name == i)) == some true\n")
        out.append(f"end FiveGLean.TS38473.{f}\n")
        (OUT / f"{f}.lean").write_text("\n".join(out), encoding="utf-8")
        print(f, len(parts["recv"]), "receiving", len(parts["send"]), "sending", len(tops), "top-level")
    print("requirements:", len(seen))


if __name__ == "__main__":
    main()
