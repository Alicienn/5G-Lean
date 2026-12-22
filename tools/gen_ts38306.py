#!/usr/bin/env python3
"""Generate the capability constraints and the parameter catalogue of TS 38.306.

Reads raw/38/38306 (the converted specification, not committed) and tools/ts38306_rules.txt,
writes FiveGLean/TS38306/Rules/*.lean and FiveGLean/TS38306/Params.lean. Only parameter
identifiers and requirement identifiers go into the output, never sentence text.

A requirement is turned into a rule only when its whole sentence matches one of the templates
below, or when tools/ts38306_rules.txt gives its rule by hand. Every other sentence is left
unlinked. Run from the repository root:

    python3 -I tools/convert_specs.py --ts 38.306   # with libreoffice-math, as CI does
    python3 -I tools/gen_ts38306.py
"""
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402
import extract_reqs as er  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
BASE = c.RAW / "38" / "38306"
OUT = ROOT / "FiveGLean" / "TS38306"
OVERRIDES = Path(__file__).resolve().parent / "ts38306_rules.txt"

# ---------------------------------------------------------------- reading the specification


def requirements():
    """The requirements of TS 38.306 with their sentence text."""
    texts = {}
    orig = er.sentences

    def keep(u):
        for s in orig(u):
            texts[hashlib.sha256(s.encode("utf-8")).hexdigest()] = s
            yield s

    er.sentences = keep
    try:
        _, reqs = er.process_ts(BASE, recover=False)
    finally:
        er.sentences = orig
    for r in reqs:
        r["text"] = texts[r["sha256"]]
    return reqs


def table_rows(text):
    """Rows of the top level tables of a clause: (start, end, raw cells, is header row)."""
    rows, depth, row, cell = [], 0, None, None
    for m in re.finditer(r"<(/?)(table|tr|td|th)\b[^>]*>", text):
        close, tag = m[1], m[2]
        if tag == "table":
            depth += -1 if close else 1
            continue
        if depth != 1:
            continue
        if tag == "tr":
            if not close:
                row = {"start": m.start(), "cells": [], "th": False}
            elif row:
                rows.append((row["start"], m.end(), row["cells"], row["th"]))
                row = None
        elif row is not None:
            if tag == "th":
                row["th"] = True
            if not close:
                cell = m.end()
            else:
                row["cells"].append(text[cell:m.start()])
    return rows


NAME_PARA = re.compile(r"<(?:em|strong)><(?:strong|em)>(.*?)</(?:strong|em)></(?:em|strong)>", re.S)
IDENT = re.compile(r"[A-Za-z][A-Za-z0-9]*(?:-[A-Za-z0-9]+)*")


def row_names(first_cell):
    """Parameter names given in the first paragraph of the first cell."""
    para = first_cell.split("</p>")[0]
    names = []
    for m in NAME_PARA.finditer(para):
        for part in re.split(r"\s*,\s*|\s+and\s+|\s*/\s*", er.normalise(m[1])):
            part = part.strip().rstrip(",")
            if part and IDENT.fullmatch(part) and part not in names:
                names.append(part)
    return names


def locate(reqs):
    """Attach to each requirement the table row (parameter names) that contains its sentence."""
    meta = json.loads((BASE / "index.json").read_text(encoding="utf-8"))
    by_clause = {}
    for r in reqs:
        by_clause.setdefault(r["clause"], []).append(r)
    catalogue = []
    for cl in meta["clauses"]:
        cid = cl["clause"]
        text = (BASE / cl["file"]).read_text(encoding="utf-8")
        rows = table_rows(text)
        header = []
        named = []
        for start, end, cells, is_head in rows:
            if not cells:
                continue
            cols = [er.normalise(x) for x in cells]
            if is_head and cols[0].startswith(("Definitions", "Descriptions")):
                header = cols
                continue
            names = row_names(cells[0])
            named.append((start, end, names))
            if names and header[1:2] == ["Per"]:
                catalogue.append((cid, names, dict(zip(header[1:], cols[1:]))))
        todo = list(by_clause.get(cid, []))
        pos = 0
        for line in text.split("\n"):
            lo, pos = pos, pos + len(line) + 1
            t = line.strip()
            if not t or t.startswith("#"):
                continue
            off = 0
            for part in er.CELL_TAGS.split(t):
                at = line.find(part, off) if part else off
                if part:
                    off = at + len(part)
                for s in er.sentences(part):
                    if todo and hashlib.sha256(s.encode("utf-8")).hexdigest() == todo[0]["sha256"]:
                        r = todo.pop(0)
                        o = lo + max(at, 0)
                        r["names"] = next((n for a, b, n in named if a <= o < b), [])
        assert not todo, (cid, len(todo))
    return catalogue

# ---------------------------------------------------------------- formulas


def is_name(t, known):
    if not IDENT.fullmatch(t):
        return False
    return t in known or bool(re.search(r"[a-z][A-Z]|-r1\d|-v1\d", t))


def strip_item(x):
    x = x.strip()
    x = re.sub(r"^(?:also )?(?:the )?support (?:of |for )", "", x)
    return x.strip()


def split_list(s):
    toks = re.split(r"(\s*,\s*and/or\s+|\s*,\s*and\s+|\s*,\s*or\s+|\s+and/or\s+|\s+and\s+|\s+or\s+|\s*,\s*)", s)
    items = [strip_item(x) for x in toks[0::2]]
    seps = {x.strip(" ,") for x in toks[1::2]} - {""}
    return items, seps


def atom(item, known):
    m = re.fullmatch(r"(\S+) (?:for|in) NTN bands", item)
    if m and is_name(m[1], known):
        return ("hasIn", "ntn", m[1])
    return ("has", item) if is_name(item, known) else None


MARKER = re.compile(r"(?:^|\s*,?\s*and\s+|\s*,\s*)(?:at least one of(?: the following(?: features| capabilities)?)?:?|"
                    r"one or more of|any one of|any of|one of|either|at least)\s+")


def disjunction(s, known):
    items, _ = split_list(s)
    atoms = [atom(x, known) for x in items]
    if not atoms or any(a is None for a in atoms):
        return None
    return atoms[0] if len(atoms) == 1 else ("any", atoms)


def conjunction(s, known):
    items, seps = split_list(s)
    atoms = [atom(x, known) for x in items]
    if not atoms or any(a is None for a in atoms):
        return None
    if len(atoms) == 1:
        return atoms[0]
    if "and" in seps and seps <= {"and"}:
        return ("all", atoms)
    if seps and seps <= {"or", "and/or"}:
        return ("any", atoms)
    return None


def formula(s, known):
    s = s.strip().rstrip(".;").strip()
    s = re.sub(r"\s*\(see [^)]*\)", "", s)
    s = re.sub(r" in 4\.2\.7\.2$", "", s)
    s = re.sub(r" (?:for|in) (?:this|the same|the concerned) (?:band\(s\)|band combination|band|BC)$", "", s)
    m = re.fullmatch(r"(.*?) (?:in|for) at least one (FR2 )?band(?:\(s\))?(?: combination)?", s)
    if m:
        inner = formula(m[1], known)
        if inner is None:
            return None
        if m[2]:
            return ("hasIn", "fr2", inner[1]) if inner[0] == "has" else None
        return ("anywhere", inner)
    s = re.sub(r"^both\s+", "", s)
    m = MARKER.search(s)
    if m:
        head, tail = s[:m.start()], s[m.end():]
        any_part = disjunction(tail, known)
        if any_part is None:
            return None
        if not head:
            return any_part
        parts = []
        items, seps = split_list(head)
        if seps - {"and"}:
            return None
        for x in items:
            a = atom(x, known)
            if a is None:
                return None
            parts.append(a)
        return ("all", parts + [any_part])
    m = re.fullmatch(r"(.+?) (?:for|in) NTN bands and (?:the )?support (?:of|for) (.+)", s)
    if m:
        left = conjunction(m[1], known)
        right = conjunction(m[2], known)
        if left is None or right is None:
            return None
        lefts = left[1] if left[0] == "all" else [left]
        if any(a[0] != "has" for a in lefts):
            return None
        return ("all", [("hasIn", "ntn", a[1]) for a in lefts] + [right])
    return conjunction(s, known)

# ---------------------------------------------------------------- sentence templates


SUBJ = (r"(?:A |The )?UEs? (?:that |which )?(?:supporting|indicating(?: the)? support (?:of|for)|"
        r"indicates(?: the)? support(?:ing)? (?:of|for)|indicating|indicates|reporting|including|supports) "
        r"(?P<s>this feature group|this feature|this features|this capability|the feature|this parameter|"
        r"this field|this|"
        r"(?:the )?[A-Za-z][A-Za-z0-9-]*)")
PREREQ = re.compile(
    r"^" + SUBJ + r"(?P<ctx> in FR1 bands| in FR2 bands| in NTN)?,? shall (?:also |always )?"
    r"(?:(?:indicate|report|include|support|indicates) )?(?:also )?(?:the )?(?:support (?:of |for )?)?(?P<o>.+)$")
EXCLUDE = re.compile(
    r"^" + SUBJ + r" shall not (?:indicate|report) (?:the )?support (?:of |for )?(?P<o>.+)$")
PREFIX = [(re.compile(r"^For NTN(?: bands)?, "), "ntn"), (re.compile(r"^Except for NTN(?: bands)?, "), "tn")]
REPORT_IF = re.compile(
    r"^(?:If (?:the )?UE supports (?:any of )?(?P<a>.+?), (?:the )?UE shall report this capability|"
    r"The UE shall include this field if the UE supports any of (?P<b>.+?))\.$")
_SET = r"(?:A )?(?:UE|IAB-MT) shall set the capability value consistently for all "
_D3 = r"FDD-FR1 bands, all TDD-FR1 bands,?(?: and)? all TDD-FR2 bands(?: respectively)?\.?"
_D4 = (r"FDD-FR1 bands, all TDD-FR1 bands, all TDD-FR2-1 bands and all TDD-FR2-2 bands"
       r"(?: respectively)?\.?")
_NTN = r"FDD-FR1 NTN bands and all FDD-FR2 NTN bands(?: respectively)?\.?"
CONSISTENT = [
    (_SET + _D4, "duplexRange"),
    (_SET + _D3, "duplexFr"),
    (r"(?:Except for NTN bands, UE|For TN, the UE) shall set the capability value consistently for all "
     + _D3, "terrestrial"),
    (r"Except for NTN bands, UE shall set the capability value consistently for all " + _D4, "terrestrial"),
    (r"(?:For NTN, (?:the )?)?UE shall set the capability value consistently for all " + _NTN, "ntn"),
    (r"For TN, the UE shall set the capability value consistently for all FDD-FR1 bands, all TDD-FR1 bands "
     r"and all TDD-FR2 bands, associated with supported shared and non-shared spectrum respectively\.",
     "terrestrialBySpectrum"),
    (r"In each FR, the UE shall set this capability consistently for all bands for which it indicates support "
     r"of .*, and for all bands for which it indicates support of .*\.", "rangeBySpectrum"),
    (r"If the UE includes the field in an FR1 band, it shall set the same value in all FR1 bands\.", "fr1"),
    (r"If the UE includes the field in an FR2 band, it shall set the same value in all FR2 bands\.", "fr2"),
]


def subject(m, names, known):
    s = m["s"]
    if s.startswith("this") or s == "the feature":
        return names or None
    s = s.removeprefix("the ")
    return [s] if is_name(s, known) else None


def classify(r, known):
    """The rules of a sentence, or an empty list when no template matches the whole of it."""
    t, names = r["text"], r["names"]
    for pat, scope in CONSISTENT:
        if re.fullmatch(pat, t):
            return [("consistent", n, scope) for n in names]
    if re.fullmatch(r"The UE shall not set the FDD/TDD specific fields for this capability .*", t) and names:
        return [("notxdd", names)]
    if t == "This field shall be set to supported." and names:
        return [("mandatory", n) for n in names]
    m = REPORT_IF.match(t)
    if m and len(names) == 1:
        f = disjunction(m["a"] or m["b"], known)
        if f:
            alts = [f] if f[0] == "has" else f[1]
            if all(a[0] == "has" for a in alts):
                return [("requires", [a[1] for a in alts], ("has", names[0]))]
        return []
    cond = None
    for pat, cls in PREFIX:
        if pat.match(t):
            cond, t = cls, pat.sub("", t)
            t = t[0].upper() + t[1:]
    m = EXCLUDE.match(t)
    if m and not cond:
        subs = subject(m, names, known)
        f = formula(m["o"], known)
        if subs and f:
            alts = [f] if f[0] == "has" else f[1] if f[0] == "any" else []
            if alts and all(a[0] == "has" for a in alts):
                return [("excludes", subs, [a[1] for a in alts])]
        return []
    m = PREREQ.match(t)
    if m:
        subs = subject(m, names, known)
        obj = m["o"]
        extra = []
        both = re.fullmatch(r"(.+?) and shall not indicate support of (\S+?)\.", obj)
        if both and subs and is_name(both[2], known):
            obj = both[1]
            extra = [("excludes", subs, [both[2]])]
        f = formula(obj, known)
        if subs and f:
            if m["ctx"]:
                cond = {" in FR1 bands": "fr1", " in FR2 bands": "fr2", " in NTN": "ntn"}[m["ctx"]]
            if cond:
                f = ("on", cond, f)
            return [("requires", subs, f)] + extra
    return []

# ---------------------------------------------------------------- hand written rules


def parse_term(s):
    """Parse the mini syntax of the overrides: name or head(args)."""
    s = s.strip()
    m = re.fullmatch(r"([a-zA-Z]+)\((.*)\)", s, re.S)
    if not m:
        return s
    args, depth, cur = [], 0, ""
    for ch in m[2]:
        if ch == "," and depth == 0:
            args.append(cur)
            cur = ""
            continue
        depth += ch == "("
        depth -= ch == ")"
        cur += ch
    args.append(cur)
    return (m[1], [parse_term(a) for a in args])


def term_formula(t):
    if isinstance(t, str):
        return ("has", t)
    head, args = t
    if head in ("all", "any"):
        return (head, [term_formula(a) for a in args])
    if head == "anywhere":
        return ("anywhere", term_formula(args[0]))
    if head == "on":
        return ("on", args[0], term_formula(args[1]))
    if head == "in":
        return ("hasIn", args[0], args[1])
    if head == "value":
        return ("value", args[0], args[1].split("|"))
    if head == "when":
        return ("when", args[0], term_formula(args[1]))
    raise ValueError(t)


def overrides():
    """id -> list of rule terms."""
    out = {}
    if not OVERRIDES.exists():
        return out
    for line in OVERRIDES.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        rid, rule = line.split(None, 1)
        out.setdefault(f"REQ-38306-{rid}", []).append(parse_term(rule))
    return out


def override_rules(r, terms):
    out = []
    for head, args in terms:
        def subs(a):
            if a == "this":
                assert r["names"], r["id"]
                return r["names"]
            return a.split("+")
        if head == "requires":
            out.append(("requires", subs(args[0]), term_formula(args[1])))
        elif head == "requiresValue":
            for s in subs(args[0]):
                out.append(("requiresValue", s, args[1].split("|"), term_formula(args[2])))
        elif head == "excludes":
            out.append(("excludes", subs(args[0]), args[1].split("+")))
        elif head == "consistent":
            out += [("consistent", s, args[1]) for s in subs(args[0])]
        elif head == "mandatory":
            out += [("mandatory", s) for s in subs(args[0])]
        elif head == "notxdd":
            out.append(("notxdd", subs(args[0])))
        elif head in ("forbidden", "sameAcrossBc"):
            out += [(head, s) for s in subs(args[0])]
        elif head == "oneOf":
            out.append(("oneOf", args[0], args[1].split("+")))
        else:
            raise ValueError(head)
    return out

# ---------------------------------------------------------------- output


def lstr(s):
    return json.dumps(s)


def llist(xs):
    return "[" + ", ".join(xs) + "]"


def lf(f):
    k = f[0]
    if k == "has":
        return f".has {lstr(f[1])}"
    if k in ("all", "any"):
        return f".{k} {llist([lf(x) for x in f[1]])}"
    if k == "anywhere":
        return f".anywhere ({lf(f[1])})"
    if k == "on":
        return f".onBand .{f[1]} ({lf(f[2])})"
    if k == "hasIn":
        return f".hasIn .{f[1]} {lstr(f[2])}"
    if k == "value":
        return f".value {lstr(f[1])} {llist([lstr(v) for v in f[2]])}"
    if k == "when":
        return f".whenever {lstr(f[1])} ({lf(f[2])})"
    raise ValueError(f)


def lrule(x):
    k = x[0]
    if k == "requires":
        return f".requires {llist(map(lstr, x[1]))} ({lf(x[2])})"
    if k == "requiresValue":
        return f".requiresOnValue {lstr(x[1])} {llist(map(lstr, x[2]))} ({lf(x[3])})"
    if k == "excludes":
        return f".excludes {llist(map(lstr, x[1]))} {llist(map(lstr, x[2]))}"
    if k == "consistent":
        return f".consistent {lstr(x[1])} .{x[2]}"
    if k == "mandatory":
        return f".mandatory {lstr(x[1])}"
    if k == "notxdd":
        return f".notDuplexSpecific {llist(map(lstr, x[1]))}"
    if k in ("forbidden", "sameAcrossBc"):
        return f".{k} {lstr(x[1])}"
    if k == "oneOf":
        return f".oneOf .{x[1]} {llist(map(lstr, x[2]))}"
    raise ValueError(x)


def wrap(line, width=100, indent="  "):
    """Break a long Lean line after list separators."""
    out = []
    while len(line) > width:
        cut = line.rfind(", ", 0, width)
        cut2 = line.rfind(" (", 0, width)
        if cut > len(indent) + 8:
            out.append(line[:cut + 1])
            line = indent + line[cut + 2:]
        elif cut2 > len(indent) + 8:
            out.append(line[:cut2])
            line = indent + line[cut2 + 1:]
        else:
            break
    out.append(line)
    return "\n".join(out)


GROUPS = [
    ("Ue", "UE general, PDCP, RLC and MAC parameters (clauses 4.2.2 to 4.2.6)",
     lambda cl: cl.startswith(("4.2.2", "4.2.3", "4.2.4", "4.2.5", "4.2.6"))),
    ("BandA", "per band physical layer parameters (clause 4.2.7.2, first part)", None),
    ("BandB", "per band physical layer parameters (clause 4.2.7.2, second part)", None),
    ("BandC", "per band physical layer parameters (clause 4.2.7.2, third part)", None),
    ("Phy", "band combination, feature set and general physical layer parameters (clause 4.2.7)",
     lambda cl: cl.startswith("4.2.7") and cl != "4.2.7.2"),
    ("Mobility", "measurement and mobility parameters (clauses 4.2.8 to 4.2.14)",
     lambda cl: cl.startswith(("4.2.8", "4.2.9", "4.2.10", "4.2.11", "4.2.12", "4.2.13", "4.2.14"))),
    ("Features", "IAB, sidelink and later feature parameters (clauses 4.2.15 to 4.2.25)",
     lambda cl: cl.startswith("4.2.")),
    ("Other", "optional and conditionally mandatory features (clauses 5, 6, 8 and annexes)",
     lambda cl: True),
]

HEADER = """/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
"""


def group_of(r, band_part):
    cl = r["clause"]
    if cl == "4.2.7.2":
        return band_part[r["id"]]
    for name, _, pred in GROUPS:
        if pred and pred(cl):
            return name
    raise ValueError(cl)


def write_rules(done):
    ids = [r["id"] for r, _ in done if r["clause"] == "4.2.7.2"]
    size = (len(ids) + 2) // 3
    band_part = {i: ["BandA", "BandB", "BandC"][k // size] for k, i in enumerate(ids)}
    files = {}
    for r, rules in done:
        files.setdefault(group_of(r, band_part), []).append((r, rules))
    (OUT / "Rules").mkdir(parents=True, exist_ok=True)
    used = []
    for name, title, _ in GROUPS:
        items = files.get(name)
        if not items:
            continue
        used.append(name)
        out = [HEADER + "import FiveGLean.TS38306.Capability\n\n",
               f"/-!\n# TS 38.306 constraints: {title}\n\nGenerated by `tools/gen_ts38306.py`, "
               "do not edit by hand. Each declaration is the constraint of one requirement.\n-/\n\n",
               "namespace FiveGLean.TS38306.Rules\n\n"]
        decls = []
        for r, rules in items:
            base = "c" + r["id"].removeprefix("REQ-38306-").replace(".", "_").replace("-", "_")
            who = ", ".join(f"`{n}`" for n in r["names"][:2]) or f"clause {r['clause']}"
            for k, x in enumerate(rules):
                d = base if len(rules) == 1 else f"{base}{'abcdefghij'[k]}"
                decls.append(d)
                out.append(f"/-- Constraint on {who}. -/\n@[req {lstr(r['id'])}]\n"
                           f"def {d} : Rule :=\n" + wrap("  " + lrule(x), indent="    ") + "\n\n")
        chunks = [decls[i:i + 50] for i in range(0, len(decls), 50)]
        for k, ch in enumerate(chunks):
            out.append(f"/-- Part {k + 1} of the rules of this file. -/\n"
                       f"def {name[0].lower() + name[1:]}Part{k + 1} : List Rule :=\n"
                       + wrap("  " + llist(ch), indent="   ") + "\n\n")
        out.append(f"/-- All the rules of this file. -/\ndef {name[0].lower() + name[1:]} : List Rule :=\n"
                   + wrap("  " + " ++ ".join(f"{name[0].lower() + name[1:]}Part{k + 1}" for k in range(len(chunks))), indent="    ")
                   + "\n\nend FiveGLean.TS38306.Rules\n")
        (OUT / "Rules" / f"{name}.lean").write_text("".join(out), encoding="utf-8")
    lists = [n[0].lower() + n[1:] for n in used]
    agg = (HEADER + "".join(f"import FiveGLean.TS38306.Rules.{n}\n" for n in used)
           + "\n/-!\n# All constraints between capabilities of TS 38.306\n\n"
           "Generated by `tools/gen_ts38306.py`, do not edit by hand.\n-/\n\n"
           "namespace FiveGLean.TS38306.Rules\n\n"
           "/-- Every constraint formalized from the specification. -/\ndef all : List Rule :=\n"
           + wrap("  " + " ++ ".join(lists), indent="    ") + "\n\nend FiveGLean.TS38306.Rules\n")
    (OUT / "Rules.lean").write_text(agg, encoding="utf-8")


LEVELS = {"UE": "ue", "Band": "band", "BC": "bc", "FS": "fs", "FSPC": "fspc", "IAB-MT": "iabMt"}


def write_params(catalogue):
    seen, rows = set(), []
    for cid, names, cols in catalogue:
        for n in names:
            per = LEVELS.get(cols.get("Per", ""), "other")
            m = {"Yes": "yes", "No": "no", "CY": "conditional"}.get(cols.get("M", ""), "other")
            x = cols.get("FDD-TDD DIFF", cols.get("FDD-TDD", ""))
            y = next((v for k, v in cols.items() if k.startswith("FR1-FR2")), "")
            diff = lambda v: "true" if v.startswith("Yes") else "false"
            row = (n, per, m, diff(x), diff(y))
            if row not in seen:
                seen.add(row)
                rows.append(row)
    out = [HEADER + "import FiveGLean.TS38306.Capability\n\n",
           "/-!\n# The catalogue of UE radio access capability parameters (clause 4.2)\n\n"
           "Generated by `tools/gen_ts38306.py` from the columns \"Per\", \"M\", \"FDD-TDD DIFF\" and\n"
           "\"FR1-FR2 DIFF\" of the tables, do not edit by hand.\n-/\n\n"
           "namespace FiveGLean.TS38306\n\n"
           "/-- The level a parameter is signalled at. -/\ninductive Level where\n"
           "  | ue\n  | band\n  | bc\n  | fs\n  | fspc\n  | iabMt\n  | other\n  deriving DecidableEq, Repr\n\n"
           "/-- The \"M\" column. -/\ninductive Mandatory where\n  | yes\n  | no\n  | conditional\n  | other\n"
           "  deriving DecidableEq, Repr\n\n"
           "/-- One row of the parameter tables. -/\nstructure Param where\n"
           "  /-- Parameter name. -/\n  name : Name\n  /-- Signalling level. -/\n  per : Level\n"
           "  /-- Mandatory or optional. -/\n  mandatory : Mandatory\n"
           "  /-- May differ between FDD and TDD. -/\n  fddTdd : Bool\n"
           "  /-- May differ between FR1 and FR2. -/\n  fr1Fr2 : Bool\n  deriving DecidableEq, Repr\n\n"]
    chunks = [rows[i:i + 60] for i in range(0, len(rows), 60)]
    for k, ch in enumerate(chunks):
        body = ",\n   ".join(f"⟨{lstr(n)}, .{p}, .{m}, {a}, {b}⟩" for n, p, m, a, b in ch)
        out.append(f"/-- Parameter rows, part {k + 1}. -/\ndef params{k + 1} : List Param :=\n  [{body}]\n\n")
    out.append("/-- The parameter catalogue. -/\ndef params : List Param :=\n"
               + wrap("  " + " ++ ".join(f"params{k + 1}" for k in range(len(chunks))), indent="    ")
               + "\n\nend FiveGLean.TS38306\n")
    (OUT / "Params.lean").write_text("".join(out), encoding="utf-8")
    return len(rows)


def strip_tags(x):
    return er.normalise(re.sub(r"\s*\(NOTE ?\d+\)|\s*\(Note ?\d+\)", "", er.normalise(x)))


KINDS = {"PCell": "pcell", "PSCell": "pscell", "Per serving cell": "perCell",
         "All serving cells": "allCells", "Associated serving cells": "associated",
         "Triggered serving cell": "triggered", "Triggering&Triggered serving cells": "both"}


def annex_tables():
    """The tables of annex A: {"a1": [(name, kind)], ..., "a4": [(name, uu, pc5)]}."""
    text = (BASE / "A.md").read_text(encoding="utf-8")
    parts = re.split(r"(?m)^# (A\.\d):.*$", text)
    out = {}
    for label, body in zip(parts[1::2], parts[2::2]):
        key = label.lower().replace(".", "")
        rows = []
        for _, _, cells, _ in table_rows(body):
            vals = [strip_tags(x) for x in cells]
            if len(vals) == 2 and vals[1] in KINDS:
                rows += [(n.strip(), KINDS[vals[1]]) for n in vals[0].split(",")]
        for line in body.split("\n"):
            if not line.startswith("|") or re.fullmatch(r"\|[\s:|-]+\|?", line):
                continue
            vals = [x.strip() for x in line.strip().strip("|").split("|")]
            name = strip_tags(vals[0].replace("*", "").replace("\\", "")).lstrip("-")
            if key == "a4" and len(vals) == 3 and IDENT.fullmatch(name) and vals[1:] != ["", ""] \
                    and set(vals[1:]) <= {"X", ""}:
                rows.append((name, vals[1] == "X", vals[2] == "X"))
            elif key != "a4" and len(vals) == 2 and vals[1] in KINDS and IDENT.fullmatch(name):
                rows.append((name, KINDS[vals[1]]))
        out[key] = rows
    return out


def write_annex(tables):
    out = [HEADER + "import FiveGLean.TS38306.Capability\n\n",
           "/-!\n# The tables of annex A\n\nGenerated by `tools/gen_ts38306.py`, do not edit by hand.\n-/\n\n"
           "namespace FiveGLean.TS38306\n\n"
           "/-- The classification of a capability in the tables of annex A. -/\n"
           "inductive ServingKind where\n  | pcell\n  | pscell\n  | perCell\n  | allCells\n"
           "  | associated\n  | triggered\n  | both\n  deriving DecidableEq, Repr\n\n"]
    titles = {"a1": "Table A.1-1: FDD/TDD differentiated capabilities",
              "a2": "Table A.2-1: FR1/FR2 differentiated capabilities",
              "a3": "Table A.3-1: FDD/TDD differentiated sidelink capabilities",
              "a5": "Table A.5-1: capabilities differentiated in cross-carrier operation"}
    for key, title in titles.items():
        body = ",\n   ".join(f"({lstr(n)}, .{k})" for n, k in tables[key])
        out.append(f"/-- {title}. -/\ndef annex{key.upper()} : List (Name × ServingKind) :=\n  [{body}]\n\n")
    body = ",\n   ".join(f"({lstr(n)}, {str(u).lower()}, {str(p).lower()})" for n, u, p in tables["a4"])
    out.append("/-- Table A.4-1: sidelink capabilities reported in `UECapabilityInformation` (second) and in\n"
               "`UECapabilityInformationSidelink` (third). -/\n"
               f"def annexA4 : List (Name × Bool × Bool) :=\n  [{body}]\n\n")
    out.append("end FiveGLean.TS38306\n")
    (OUT / "AnnexTables.lean").write_text("".join(out), encoding="utf-8")
    return {k: len(v) for k, v in tables.items()}


def main():
    reqs = requirements()
    catalogue = locate(reqs)
    known = {n for r in reqs for n in r["names"]} | {n for _, ns, _ in catalogue for n in ns}
    hand = overrides()
    unknown = set(hand) - {r["id"] for r in reqs}
    assert not unknown, unknown
    done = []
    for r in reqs:
        rules = override_rules(r, hand[r["id"]]) if r["id"] in hand else classify(r, known)
        if rules:
            done.append((r, rules))
    write_rules(done)
    n = write_params(catalogue)
    print(write_annex(annex_tables()))
    print(f"{len(done)} of {len(reqs)} requirements turned into rules, {n} parameter rows")
    if "--unmatched" in sys.argv:
        got = {r["id"] for r, _ in done}
        for r in reqs:
            if r["id"] not in got:
                print(r["id"][10:], ",".join(r["names"][:2]), "|", r["text"])


if __name__ == "__main__":
    main()
