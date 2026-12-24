#!/usr/bin/env python3
"""Generate FiveGLean/TS29558/Apis/*.lean from the converted TS 29.558.

The API definition clauses 8 (Edge Enabler Server) and 9 (Edge Configuration
Server) use the same tables as the SEAL APIs of TS 29.549, so the table readers
of gen_ts29549_api.py are reused and the vocabulary is the one of
`FiveGLean.TS29549`. Only identifiers and codes are emitted, never
specification prose. Each requirement sentence is linked to the declaration
built from the table row or paragraph that holds it. The conditional presence
rules of the attribute descriptions are transcribed in ts29558_rules.txt.
Sentences listed in HAND are formalized by hand in FiveGLean/TS29558/
(Constraints.lean and Procedures/).

Usage: python3 -I tools/gen_ts29558_api.py
(after fetch_specs.py and convert_specs.py --ts 29.558)
"""
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from openapi_fixes import fix  # noqa: E402
import extract_reqs as e  # noqa: E402
import gen_ts29549_api as g  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29558"
OUT = ROOT / "FiveGLean" / "TS29558" / "Apis"
RULES = Path(__file__).resolve().parent / "ts29558_rules.txt"

# Requirements formalized by hand, outside the generated modules.
HAND = {
    "8.1.5.2.3-001", "8.1.5.2.4-001", "8.1.5.2.4-002", "8.1.5.2.9-001", "8.1.5.2.10-001",
    "8.1.5.2.10-002", "8.1.5.3.7-001", "8.1.5.3.8-001", "8.1.5.3.8-002",
    "8.2.5.2.2-001", "8.2.5.2.3-001", "8.4.5.2.2-001", "8.4.5.2.3-001",
    "8.5.5.2.2-004", "8.5.5.2.2-006", "8.5.5.2.3-002", "8.5.5.2.3-003",
    "8.6.5.2.2-001", "8.6.5.2.3-008", "8.6.5.2.4-001", "8.6.5.2.6-001", "8.6.5.2.6-002",
    "8.6.5.2.6-003", "8.6.5.2.6-011", "8.6.5.2.6-012", "8.6.5.2.6-013", "8.6.5.2.13-001",
    "9.1.5.2.3-001", "9.1.5.2.3-002", "9.1.5.2.3-003", "9.1.5.2.3-004", "9.1.5.2.3-006",
    "9.1.5.2.9-001", "9.1.5.2.9-002", "9.1.5.2.9-003", "9.3.6.2.5-001",
    "9.4.6.2.4-001", "9.4.6.2.5-001",
    # The Ecas_SelectedEES API (annex 8A, which the converter keeps inside clause 8.12.7),
    # formalized in Procedures/Ecas.lean.
    *(f"8.12.7-{n:03d}" for n in range(1, 18)),
}

FILES = [("Registration", ["8.1.", "9.1."]), ("LocationIdentity", ["8.2.", "8.3."]),
         ("ClientsSessions", ["8.4.", "8.5."]), ("AcrContext", ["8.6.", "8.7."]),
         ("AcrServices", ["8.8.", "8.9.", "8.10.", "8.11.", "8.12."]),
         ("Ecs", ["9.2.", "9.3.", "9.4.", "9.5.", "9.6."])]


# Parameters of the specification being generated; gen_nef_seal_api.py overrides them.
TS = "29558"
API_PREFIX = r"(?:eees|eecs|ecas)-"
CLAUSES = ("8.", "9.")
USE_PATTERN = r"shall use the E"


def requirements():
    """{clause: [(id, sentence)]} of the API clauses, as the extractor sees them."""
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    _, reqs = e.process_ts(RAW, recover=True)
    out, files = {}, {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        files[cid] = (cl["file"], cl["title"])
        if not cid.startswith(CLAUSES):
            continue
        by = {}
        for u in e.units((RAW / cl["file"]).read_text(encoding="utf-8")):
            for s in e.sentences(u):
                by[hashlib.sha256(s.encode("utf-8")).hexdigest()] = s
        rs = [(r["id"], by[r["sha256"]]) for r in reqs if r["clause"] == cid]
        if rs:
            out[cid] = rs
    return out, files


def load_rules():
    rules = {}
    for line in RULES.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            rid, kind, cond = line.split()
            rules[f"REQ-{TS}-{rid}"] = (kind, cond)
    return rules


def attr_rules(ids, sentences, rules):
    """Lean list of the rules an attribute gets from its sentences (adds `may`)."""
    out, only = [], []
    for rid, s in zip(ids, sentences):
        if rid in rules:
            kind, cond = rules[rid]
            if kind == "only":
                only.append(cond)
            else:
                ctor = {"req": ".requiredIf", "iff": ".iff", "forbid": ".forbiddenIf",
                        "may": ".mayIf"}[kind]
                out.append(f"{ctor} {g.parse_cond(cond)}")
        elif re.search(r"feature negotiation (needs to take place|is required)", s):
            only.append("@negotiating")
    if only:
        out.append(f".onlyIf {g.parse_cond('|'.join(dict.fromkeys(only)))}")
    return g.lst(dict.fromkeys(out))


def clause(em, cid, title, text, rs, rules, api):
    rs = [(i, s) for i, s in rs if i.split(f"REQ-{TS}-")[1] not in HAND]
    tabs = g.tables(text)
    caps = [c for c, _ in tabs]
    used = set()
    n = g.ident(cid)
    if any("Data structures supported by" in c or "data structures supported by" in c for c in caps):
        api["ops"].append(g.operation(em, cid, text, rs))
        return
    for cap, rows in tabs:
        if "Definition of" in cap and "type" in cap:
            api["types"].append(g.data_type(em, cid, cap, rows, rs, rules, used))
        elif re.match(r"(Enumeration|Definition of enumeration)", cap, re.I):
            name = cap.split()[-1]
            _, body = g.body_rows(rows)
            vals = []
            for r in body:
                sents = {g.norm(s) for s in g.row_sentences(r)}
                mine = [(i, s) for i, s in rs if i not in used and g.norm(s) in sents]
                used.update(i for i, _ in mine)
                if mine:
                    vname = f"{n}_{g.clean(r[0])}"
                    em.decl(vname, "String", g.q(r[0]), [i for i, _ in mine][:4],
                            f"Value `{r[0]}` of `{name}`, clause {cid}.")
                    vals.append(vname)
                else:
                    vals.append(g.q(r[0]))
            mine_all = [i for i, s in rs if i not in used and "comply" in s]
            used.update(mine_all)
            em.decl(f"{n}_enum", "Enumeration",
                    f"{{ name := {g.q(name)}, values := {g.lst(vals)} }}",
                    mine_all, f"Enumeration `{name}`, clause {cid}.")
            api["enums"].append(f"{n}_enum")
        elif re.search(r"[Ss]imple data types", cap):
            _, body = g.body_rows(rows)
            mine = [i for i, s in rs if i not in used and "simple data types" in s]
            used.update(mine)
            em.decl(f"{n}_simple", "List (String × String)",
                    g.lst([f"({g.q(r[0])}, {g.q(r[1])})" for r in body]), mine,
                    f"Simple data types, clause {cid}.")
        elif "URI variables" in cap:
            uri = ""
            for line in text.split("\n"):
                line = re.sub(r'[*"\\]', "", line)
                m = re.search(r"(?:Resource|Callback) URI:?[^{]*(\{\S+)", line)
                if m:
                    uri = m[1].rstrip(".")
                    break
            _, body = g.body_rows(rows)
            if not uri and body and body[0][0] == "notifUri":
                uri = "{notifUri}"
            mine = [i for i, s in rs if i not in used and re.search(r"URI [Vv]ariables|Callback URI", s)]
            used.update(mine)
            em.decl(f"{n}_resource", "Resource",
                    f"{{ uri := {g.q(uri)}, variables := {g.lst([g.q(r[0]) for r in body])} }}",
                    mine[:4], f"URI and URI variables, clause {cid}.")
        elif "Supported Features" in cap:
            _, body = g.body_rows(rows)
            fs = [f"({r[0]}, {g.q(r[1])})" for r in body if r[0].isdigit()]
            mine = [i for i, s in rs if i not in used]
            used.update(mine)
            em.decl(f"{n}_features", "Features", g.lst(fs), mine[:4],
                    f"Supported features, clause {cid}.")
            api["features"].append(f"{n}_features")
        elif "Application errors" in cap or "Application Errors" in cap:
            _, body = g.body_rows(rows)
            errs = [f"⟨{g.q(r[0])}, {re.match(r'[0-9]+', r[1])[0]}⟩"
                    for r in body if r[0] and re.match(r"\d{3}", r[1])]
            mine = [i for i, s in rs if i not in used]
            used.update(mine)
            em.decl(f"{n}_errors", "List AppError", g.lst(errs), mine[:4],
                    f"Application errors, clause {cid}.")
    rest = [(i, s) for i, s in rs if i not in used]
    if not rest:
        return
    names = [(i, s) for i, s in rest
             if re.search(rf'shall be "|API URI|request URI|URI of the|shall be set as|{USE_PATTERN}', s)]
    others = [(i, s) for i, s in rest if (i, s) not in names]
    if names:
        apiname = next((m[1] for _, s in names
                        for m in [re.search(rf'shall be "({API_PREFIX}[^"]*)"', s)] if m), None)
        groups = [
            ("apiName", g.q(apiname or ""),
             [i for i, s in names if re.search(rf'"{API_PREFIX}|API URI|shall use the', s)],
             "String"),
            ("apiVersion", g.q("v1"), [i for i, s in names if '"v1"' in s], "String"),
            ("uriClauses",
             g.lst([g.q(x) for x in dict.fromkeys(
                 c for _, s in names for c in re.findall(r"clauses? (\d+(?:\.\w+)*)", s))]),
             [i for i, s in names
              if not re.search(rf'"{API_PREFIX}|"v1"|API URI|shall use the', s)], "List String")]
        for part, body, ids, typ in groups:
            if ids:
                em.decl(f"{n}_{part}", typ, body, ids[:4], f"API URI component, clause {cid}.")
                for k in range(4, len(ids), 4):
                    em.decl(f"{n}_{part}{k // 4}", typ, f"{n}_{part}", ids[k:k + 4],
                            f"Further statements on the API URI, clause {cid}.")
    for k in range(0, len(others), 4):
        chunk = others[k:k + 4]
        refs = []
        for _, s in chunk:
            refs += re.findall(r"(?:clauses?|[Tt]ables?) (\d+[A-Z]?(?:\.\w+)*(?:-\d+)?)", s)
        em.decl(f"{n}_refs{k // 4 or ''}", "List String", g.lst([g.q(x) for x in dict.fromkeys(refs)]),
                [i for i, _ in chunk], f"Provisions referenced by clause {cid}.")


def main():
    reqs, files = requirements()
    rules = load_rules()
    g.attr_rules = attr_rules
    OUT.mkdir(parents=True, exist_ok=True)
    order = [c for c in files if c.startswith(("8.", "9."))]
    linked, problems = set(), []
    for fname, prefixes in FILES:
        em = g.Emitter()
        apis = {}
        for cid in order:
            if not any((cid + ".").startswith(p) for p in prefixes):
                continue
            text = re.sub(r"<span[^>]*>|</span>", "",
                          (RAW / files[cid][0]).read_text(encoding="utf-8"))
            key = ".".join(cid.split(".")[:2])
            api = apis.setdefault(key, {"ops": [], "types": [], "enums": [], "features": []})
            rs = reqs.get(cid, [])
            if rs or "<table" in text or "\n|" in text:
                clause(em, cid, files[cid][1], text, rs, rules, api)
        for key, api in apis.items():
            n = g.ident(key)
            if api["ops"]:
                em.lines.append(f"/-- Methods and notifications of the API of clause {key}. -/")
                em.lines.append(f"def {n}_operations : List Operation :=\n  {g.lst(api['ops'])}\n")
                em.lines.append("/-- Every redirect response of this API carries a `Location` header. -/")
                em.lines.append(f"theorem {n}_redirects_located :\n    ∀ op ∈ {n}_operations, ∀ r ∈ op.responses,\n"
                                f"      r.status = 307 ∨ r.status = 308 → r.status ∈ op.located := by decide\n")
            if api["types"]:
                em.lines.append(f"/-- Data types of the API of clause {key}. -/")
                em.lines.append(f"def {n}_types : List DataType :=\n  {g.lst(api['types'])}\n")
        ns = "FiveGLean.TS29558.Apis"
        head = ("/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
                "import FiveGLean.TS29549.Framework\n\n"
                f"/-!\n# TS 29.558: Edge API definitions ({fname}, clause "
                f"{', '.join(p.rstrip('.') for p in prefixes)})\n\n"
                "Generated by `tools/gen_ts29558_api.py` from the specification tables.\n"
                "Do not edit by hand.\n-/\n\n"
                f"namespace {ns}\n\nopen FiveGLean.Spec\nopen FiveGLean.TS29549\n\n"
                "set_option maxRecDepth 4000\n\n")
        (OUT / f"{fname}.lean").write_text(fix("29.558", head + "\n".join(em.lines) + f"\nend {ns}\n"),
                                           encoding="utf-8")
        linked |= em.linked
        problems += em.problems
    linked |= {f"REQ-29558-{h}" for h in HAND}
    want = {i for rs in reqs.values() for i, _ in rs}
    missing = sorted(want - linked)
    print(f"linked {len(linked & want)}/{len(want)}; missing {len(missing)}; problems {len(problems)}")
    for m in missing:
        print("  missing", m[10:], dict(sum(reqs.values(), []))[m][:100])
    for p in problems[:20]:
        print("  ", p)


if __name__ == "__main__":
    main()
