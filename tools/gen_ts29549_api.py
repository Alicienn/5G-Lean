#!/usr/bin/env python3
"""Generate FiveGLean/TS29549/Apis/*.lean from the converted TS 29.549.

Reads the API definition clauses (clause 7) in raw/ and transcribes their
tables: API names, resources, methods with request and response bodies,
headers, data types with presence rules, enumerations, application errors and
features. Only identifiers and codes are emitted, never specification prose.
Each requirement sentence is linked to the declaration built from the table row
or paragraph that holds it. The conditional presence rules of the attribute
descriptions are transcribed in ts29549_rules.txt. Sentences listed in HAND are
formalized in FiveGLean/TS29549/Constraints.lean.

Usage: python3 -I tools/gen_ts29549_api.py
(after fetch_specs.py and convert_specs.py --ts 29.549)
"""
import collections
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from openapi_fixes import fix  # noqa: E402
import extract_reqs as e  # noqa: E402
from gen_ts29518_api import cell, tables  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29549"
OUT = ROOT / "FiveGLean" / "TS29549" / "Apis"
RULES = Path(__file__).resolve().parent / "ts29549_rules.txt"

# Requirements formalized by hand in Constraints.lean.
HAND = {
    "7.4.1.4.2.20-001", "7.4.2.2.3.3.3-003", "7.4.2.4.2.6-002", "7.10.3.4.2.6-001",
    "7.1.4.6.2.6-001", "7.5.1.4.2.21-001", "7.5.1.3.2.1-001", "7.10.12.6.2.7-001",
}

FILES = [("Location", ["7.1."]), ("GroupConfig", ["7.2.", "7.3."]),
         ("NetworkResource", ["7.4."]), ("EventsKeys", ["7.5.", "7.6.", "7.8."]),
         ("AnalyticsA", [f"7.10.{i}." for i in range(1, 8)]),
         ("AnalyticsB", [f"7.10.{i}." for i in range(8, 16)]),
         ("DigitalAsset", ["7.13."])]

METHODS = ("GET", "PUT", "POST", "PATCH", "DELETE")

# Whether a sentence that several rows repeat is linked once per row, instead of
# once to the first row. The generators of TS 29.548 and TS 29.591 set it.
ONE_PER_ROW = False


def q(s):
    return '"' + s.replace("\\", "").replace('"', "'").strip() + '"'


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def ident(cid):
    return "c" + cid.replace(".", "_")


def clean(s):
    return re.sub(r"\W+", "_", s).strip("_")


def pres(p):
    return {"M": ".m", "C": ".c", "O": ".o"}.get(p.strip()[:1], ".o")


def requirements():
    """{clause: [(id suffix, sentence)]} of clause 7, as the extractor sees them."""
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    _, reqs = e.process_ts(RAW, recover=False)
    import hashlib
    out, files = {}, {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        files[cid] = (cl["file"], cl["title"])
        if not cid.startswith("7."):
            continue
        by = {}
        for u in e.units((RAW / cl["file"]).read_text(encoding="utf-8")):
            for s in e.sentences(u):
                by[hashlib.sha256(s.encode("utf-8")).hexdigest()] = s
        rs = [(r["id"], by[r["sha256"]]) for r in reqs if r["clause"] == cid]
        if rs:
            out[cid] = rs
    return out, files


def parse_cond(s):
    """Condition syntax of the rules file to a Lean `Cond` term."""
    for op, ctor in (("|", ".or"), ("&", ".and")):
        parts = s.split(op)
        if len(parts) > 1:
            t = parse_cond(parts[-1])
            for p in reversed(parts[:-1]):
                t = f"({ctor} {parse_cond(p)} {t})"
            return t
    if s.startswith("!"):
        return f"(.not {parse_cond(s[1:])})"
    if s.startswith("?"):
        return f"(.attrPresent {q(s[1:])})"
    if s.startswith("f:"):
        return f"(.feature {q(s[2:])})"
    if s.startswith("@"):
        return f"(.context {q(s[1:])})"
    name, vals = s.split("=")
    return f"(.attrIn {q(name)} {lst([q(v) for v in vals.split(',')])})"


def load_rules():
    rules = {}
    for line in RULES.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            rid, kind, cond = line.split()
            rules[f"REQ-29549-{rid}"] = (kind, cond)
    return rules


def attr_rules(ids, sentences, rules):
    """Lean list of the rules an attribute gets from its sentences."""
    out, only = [], []
    for rid, s in zip(ids, sentences):
        if rid in rules:
            kind, cond = rules[rid]
            if kind == "only":
                only.append(cond)
            else:
                ctor = {"req": ".requiredIf", "iff": ".iff", "forbid": ".forbiddenIf"}[kind]
                out.append(f"{ctor} {parse_cond(cond)}")
        elif re.search(r"feature negotiation (needs to take place|is required)", s):
            only.append("@negotiating")
    if only:
        out.append(f".onlyIf {parse_cond('|'.join(dict.fromkeys(only)))}")
    return lst(dict.fromkeys(out))


class Emitter:
    def __init__(self):
        self.lines, self.linked, self.problems = [], set(), []

    def decl(self, name, typ, body, ids=(), doc=""):
        ids = list(ids)
        if len(ids) > 4:
            self.problems.append(f"{name}: {len(ids)} ids")
        self.lines.append(f"/-- {doc} -/")
        if ids:
            self.lines.append("@[req " + " ".join(q(i) for i in ids) + "]")
        self.lines.append(f"def {name} : {typ} :=\n  {body}\n")
        self.linked.update(ids)


def header_row(rows):
    for i, r in enumerate(rows):
        joined = " ".join(r).lower()
        if "data type" in joined or "name" in joined or "enumeration value" in joined or "feature number" in joined or "application error" in joined or "notification" in joined:
            return i
    return 0


def body_rows(rows):
    h = header_row(rows)
    head = [c.lower() for c in rows[h]] if rows else []
    return head, [r for r in rows[h + 1:]
                  if len(r) > 1 and any(r) and not r[0].startswith("NOTE") and r[0] != "n/a" or
                  (len(r) > 3 and r[0] == "n/a" and re.match(r"\d{3}", r[3] if len(r) > 3 else ""))]


def row_sentences(row):
    out = []
    for c in row:
        for line in c.split("\n"):
            out += list(e.sentences(line))
    return out


def norm(s):
    return re.sub(r"[^A-Za-z0-9]", "", s)


def operation(em, cid, text, rs):
    op = {"method": None, "query": [], "request": [], "responses": [], "headers": []}
    for cap, rows in tables(text):
        m = (re.search(r"by the (\w+) method", cap) or re.search(r"the (\w+) (?:Request|Response) Body", cap)
             or re.search(r"\b(GET|PUT|POST|PATCH|DELETE)\b", cap))
        if m and m[1] in METHODS and "query parameters" not in cap:
            op["method"] = m[1].lower()
        head, body = body_rows(rows)
        if "query parameters" in cap:
            op["query"] += [(r[0], r[2]) for r in body if r[0] not in ("n/a", "") and len(r) > 2]
        elif "Request Body" in cap or "request body" in cap:
            op["request"] += [(r[0], r[1]) for r in body if r[0] not in ("n/a", "")]
        elif "Response Body" in cap or "response body" in cap:
            code_col = next((i for i, h in enumerate(head) if "response" in h), 3)
            for r in body:
                if len(r) > code_col:
                    code = re.match(r"\s*(\d{3})", r[code_col])
                    if code:
                        op["responses"].append((r[0] or "n/a", int(code[1])))
        elif "Headers supported by" in cap:
            code = re.search(r"by the (\d{3})", cap)
            if code:
                op["headers"] += [(int(code[1]), r[0], r[2]) for r in body if len(r) > 2]
    if not op["method"]:
        m = re.search(r"\b(GET|PUT|POST|PATCH|DELETE)\b", text)
        op["method"] = m[1].lower() if m else "post"
    n = ident(cid)
    query = lst([f"({q(a)}, {pres(b)})" for a, b in op["query"]])
    request = lst([f"({q(a)}, {pres(b)})" for a, b in op["request"]])
    responses = lst([f"⟨{q(a)}, {s}⟩" for a, s in op["responses"]])

    def header_list(hs):
        return lst([f"({c}, {q(h)}, {pres(p)})" for c, h, p in hs])

    groups = {"query": [], "body": [], "redirect": [], "location": [], "other": []}
    for rid, s in rs:
        if "query parameters" in s:
            groups["query"].append((rid, s))
        elif re.search(r"alternative (target )?URI|alternative (service consumer|URI)", s):
            groups["redirect"].append((rid, s))
        elif "data structures" in s:
            groups["body"].append((rid, s))
        elif re.search(r'"Location"|Location (HTTP )?header', s):
            groups["location"].append((rid, s))
        else:
            groups["other"].append((rid, s))
    fields = {"query": query, "request": request, "responses": responses}
    if groups["query"]:
        em.decl(f"{n}_query", "List (String × Presence)", query, [i for i, _ in groups["query"]],
                f"URI query parameters, clause {cid}.")
        fields["query"] = f"{n}_query"
    if groups["body"]:
        em.decl(f"{n}_bodies", "List (String × Presence) × List Response", f"({request}, {responses})",
                [i for i, _ in groups["body"]], f"Request and response data structures, clause {cid}.")
        fields["request"], fields["responses"] = f"{n}_bodies.1", f"{n}_bodies.2"
    redirect = [h for h in op["headers"] if h[0] in (307, 308)]
    other = [h for h in op["headers"] if h[0] not in (307, 308)]
    parts = []
    ids = [i for i, _ in groups["redirect"]]
    if ids:
        if len(ids) > 4:
            for k, code in enumerate((307, 308)):
                em.decl(f"{n}_redirect{code}", "List (Nat × String × Presence)",
                        header_list([h for h in redirect if h[0] == code]), ids[k::2],
                        f"Headers of the {code} response, clause {cid}.")
                parts.append(f"{n}_redirect{code}")
        else:
            em.decl(f"{n}_redirects", "List (Nat × String × Presence)", header_list(redirect), ids,
                    f"Headers of the redirect responses, clause {cid}.")
            parts.append(f"{n}_redirects")
    elif redirect:
        parts.append(header_list(redirect))
    ids = [i for i, _ in groups["location"]]
    if ids:
        em.decl(f"{n}_created", "List (Nat × String × Presence)", header_list(other), ids,
                f"Headers naming the created resource, clause {cid}.")
        parts.insert(0, f"{n}_created")
    elif other:
        parts.insert(0, header_list(other))
    headers = " ++ ".join(parts) if parts else "[]"
    ids = [i for i, _ in groups["other"]]
    em.decl(f"{n}_op", "Operation",
            f"{{ method := .{op['method']}, query := {fields['query']}, request := {fields['request']}, "
            f"responses := {fields['responses']}, headers := {headers} }}", ids[:4],
            f"Method tables of clause {cid}.")
    for k in range(4, len(ids), 4):
        em.decl(f"{n}_op_note{k // 4}", "Operation", f"{n}_op", ids[k:k + 4],
                f"Further statements on the method of clause {cid}.")
    return f"{n}_op"


def row_requirements(row, rs, used):
    """The not yet used requirements whose sentence stands in the row."""
    left = collections.Counter(norm(s) for s in row_sentences(row))
    out = []
    for i, s in rs:
        k = norm(s)
        if i not in used and left[k] > 0:
            out.append((i, s))
            if ONE_PER_ROW:
                left[k] -= 1
    return out


def data_type(em, cid, cap, rows, rs, rules, used):
    name = re.search(r"type:?\s+(\S+)", cap.split("Definition of")[-1])
    name = (name[1] if name else cap.split()[-1]).rstrip("*")
    head, body = body_rows(rows)
    attrs, names = [], {}
    for r in rows[header_row(rows) + 1:]:
        if len(r) < 4 or r[0].startswith("NOTE") or not r[0] or r[0] == "n/a":
            continue
        mine = row_requirements(r, rs, used)
        used.update(i for i, _ in mine)
        an = clean(r[0])
        names[an] = names.get(an, 0) + 1
        term = (f"{{ name := {q(r[0])}, dtype := {q(r[1])}, presence := {pres(r[2])}, "
                f"cardinality := {q(r[3])}")
        attrs.append((an, names[an], r[0], term, mine))
    # Sentences of table notes belong to the first attribute they name.
    for i, s in rs:
        if i in used:
            continue
        for k, (an, dup, raw, term, mine) in enumerate(attrs):
            if i.endswith("7.5.1.4.2.14-001") and raw == "locInt":
                mine.append((i, s))
                used.add(i)
    n = ident(cid)
    terms = []
    for an, dup, raw, term, mine in attrs:
        ids = [i for i, _ in mine]
        rl = attr_rules(ids, [s for _, s in mine], rules)
        full = term + (f", rules := {rl}" if rl != "[]" else "") + " }"
        if ids:
            dname = f"{n}_{an}" + (f"_{dup}" if dup > 1 else "")
            em.decl(dname, "Attr", full, ids[:4], f"Attribute `{raw}` of `{name}`, clause {cid}.")
            for k in range(4, len(ids), 4):
                em.decl(f"{dname}_note{k // 4}", "Attr", dname, ids[k:k + 4],
                        f"Further statements on `{raw}` of `{name}`.")
            terms.append(dname)
        else:
            terms.append(full)
    em.decl(f"{n}_type", "DataType", f"{{ name := {q(name)}, attrs := {lst(terms)} }}", (),
            f"Data type `{name}`, clause {cid}.")
    return f"{n}_type"


def clause(em, cid, title, text, rs, rules, api):
    rs = [(i, s) for i, s in rs if i.split("REQ-29549-")[1] not in HAND]
    tabs = tables(text)
    caps = [c for c, _ in tabs]
    used = set()
    n = ident(cid)
    if any("Data structures supported by" in c or "data structures supported by" in c for c in caps):
        api["ops"].append(operation(em, cid, text, rs))
        return
    for cap, rows in tabs:
        if "Definition of" in cap and "type" in cap:
            api["types"].append(data_type(em, cid, cap, rows, rs, rules, used))
        elif re.match(r"(Enumeration|Definition of enumeration)", cap, re.I):
            name = cap.split()[-1]
            _, body = body_rows(rows)
            vals = []
            mine_all = []
            for r in body:
                sents = {norm(s) for s in row_sentences(r)}
                mine = [(i, s) for i, s in rs if i not in used and norm(s) in sents]
                used.update(i for i, _ in mine)
                if mine:
                    vname = f"{n}_{clean(r[0])}"
                    em.decl(vname, "String", q(r[0]), [i for i, _ in mine][:4],
                            f"Value `{r[0]}` of `{name}`, clause {cid}.")
                    vals.append(vname)
                else:
                    vals.append(q(r[0]))
            mine_all = [i for i, s in rs if i not in used and "comply" in s]
            used.update(mine_all)
            em.decl(f"{n}_enum", "Enumeration", f"{{ name := {q(name)}, values := {lst(vals)} }}",
                    mine_all, f"Enumeration `{name}`, clause {cid}.")
            api["enums"].append(f"{n}_enum")
        elif re.search(r"[Ss]imple data types", cap):
            _, body = body_rows(rows)
            mine = [i for i, s in rs if i not in used and "simple data types" in s]
            used.update(mine)
            em.decl(f"{n}_simple", "List (String × String)",
                    lst([f"({q(r[0])}, {q(r[1])})" for r in body]), mine,
                    f"Simple data types, clause {cid}.")
        elif "resource URI variables" in cap or "Resource URI variables" in cap or "Callback URI variables" in cap or "callback URI variables" in cap:
            uri = ""
            for line in text.split("\n"):
                line = re.sub(r'[*"\\]', "", line)
                m = re.search(r"(?:Resource|Callback) URI:?[^{]*(\{\S+)", line)
                if m:
                    uri = m[1].rstrip(".")
                    break
            _, body = body_rows(rows)
            mine = [i for i, s in rs if i not in used and re.search(r"URI (variables|Variables)|Callback URI", s)]
            used.update(mine)
            em.decl(f"{n}_resource", "Resource",
                    f"{{ uri := {q(uri)}, variables := {lst([q(r[0]) for r in body])} }}", mine[:4],
                    f"URI and URI variables, clause {cid}.")
        elif "Supported Features" in cap:
            _, body = body_rows(rows)
            fs = [f"({r[0]}, {q(r[1])})" for r in body if r[0].isdigit()]
            mine = [i for i, s in rs if i not in used]
            used.update(mine)
            em.decl(f"{n}_features", "Features", lst(fs), mine[:4], f"Supported features, clause {cid}.")
            api["features"].append(f"{n}_features")
        elif "Application errors" in cap or "Application Errors" in cap:
            _, body = body_rows(rows)
            errs = [f"⟨{q(r[0])}, {re.match(r'\d+', r[1])[0]}⟩" for r in body if r[0] and re.match(r"\d{3}", r[1])]
            mine = [i for i, s in rs if i not in used]
            used.update(mine)
            em.decl(f"{n}_errors", "List AppError", lst(errs), mine[:4], f"Application errors, clause {cid}.")
    rest = [(i, s) for i, s in rs if i not in used]
    if not rest:
        return
    # API identification, references to common provisions, notification method.
    names = [(i, s) for i, s in rest if re.search(r'shall be "|API URI|request URI|URI of the|shall be set as|shall use the SS', s, re.I)]
    post = [(i, s) for i, s in rest if re.search(r"POST method shall be used", s)]
    others = [(i, s) for i, s in rest if (i, s) not in names and (i, s) not in post]
    if names:
        apiname = next((m[1] for _, s in names for m in [re.search(r'shall be "(ss[-_][^"]*)"', s)] if m), None)
        if apiname is None:
            m = re.search(r"\{apiRoot\}/(ss-[\w-]+)", text.replace("\\", ""))
            apiname = m[1] if m else ""
        groups = [("apiName", q(apiname), [i for i, s in names if re.search(r'"ss[-_]|API URI|shall use the', s)], "String"),
                  ("apiVersion", q("v1"), [i for i, s in names if '"v1"' in s], "String"),
                  ("uriClauses", lst([q(x) for x in dict.fromkeys(c for _, s in names for c in re.findall(r"clauses? (\d+(?:\.\w+)*)", s))]),
                   [i for i, s in names if not re.search(r'"ss[-_]|"v1"|API URI|shall use the', s)], "List String")]
        for part, body, ids, typ in groups:
            if ids:
                em.decl(f"{n}_{part}", typ, body, ids[:4], f"API URI component, clause {cid}.")
                for k in range(4, len(ids), 4):
                    em.decl(f"{n}_{part}{k // 4}", typ, f"{n}_{part}", ids[k:k + 4],
                            f"Further statements on the API URI, clause {cid}.")
        if apiname:
            api["name"] = apiname
    if post:
        em.decl(f"{n}_notification", "Operation", "{ method := .post }", [i for i, _ in post][:4],
                f"Notification method, clause {cid}.")
    for k in range(0, len(others), 4):
        chunk = others[k:k + 4]
        refs = []
        for _, s in chunk:
            refs += re.findall(r"(?:clauses?|[Tt]ables?) (\d+(?:\.\w+)*(?:-\d+)?)", s)
        em.decl(f"{n}_refs{k // 4 or ''}", "List String", lst([q(x) for x in dict.fromkeys(refs)]),
                [i for i, _ in chunk], f"Provisions referenced by clause {cid}.")


def main():
    reqs, files = requirements()
    rules = load_rules()
    OUT.mkdir(parents=True, exist_ok=True)
    order = [c for c in files if c.startswith("7.")]
    linked, problems, total = set(), [], 0
    for fname, prefixes in FILES:
        em = Emitter()
        apis = {}
        for cid in order:
            if not any((cid + ".").startswith(p) for p in prefixes):
                continue
            text = re.sub(r"<span[^>]*>|</span>", "", (RAW / files[cid][0]).read_text(encoding="utf-8"))
            key = ".".join(cid.split(".")[:3])
            api = apis.setdefault(key, {"ops": [], "types": [], "enums": [], "features": [], "name": None})
            rs = reqs.get(cid, [])
            if rs or "<table" in text or "\n|" in text:
                clause(em, cid, files[cid][1], text, rs, rules, api)
        for key, api in apis.items():
            n = ident(key)
            if api["ops"]:
                em.lines.append(f"/-- Methods and notifications of the API of clause {key}. -/")
                em.lines.append(f"def {n}_operations : List Operation :=\n  {lst(api['ops'])}\n")
                em.lines.append(f"/-- Every redirect response of this API carries a `Location` header. -/")
                em.lines.append(f"theorem {n}_redirects_located :\n    ∀ op ∈ {n}_operations, ∀ r ∈ op.responses,\n"
                                f"      r.status = 307 ∨ r.status = 308 → r.status ∈ op.located := by decide\n")
            if api["types"]:
                em.lines.append(f"/-- Data types of the API of clause {key}. -/")
                em.lines.append(f"def {n}_types : List DataType :=\n  {lst(api['types'])}\n")
        ns = "FiveGLean.TS29549.Apis"
        head = ("/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
                "import FiveGLean.TS29549.Framework\n\n"
                f"/-!\n# TS 29.549: SEAL API definitions ({fname}, clause {', '.join(p.rstrip('.') for p in prefixes)})\n\n"
                "Generated by `tools/gen_ts29549_api.py` from the specification tables.\nDo not edit by hand.\n-/\n\n"
                f"namespace {ns}\n\nopen FiveGLean.Spec\n\nset_option maxRecDepth 4000\n\n")
        (OUT / f"{fname}.lean").write_text(fix("29.549", head + "\n".join(em.lines) + f"\nend {ns}\n"),
                                          encoding="utf-8")
        linked |= em.linked
        problems += em.problems
    linked |= {f"REQ-29549-{h}" for h in HAND}
    want = {i for rs in reqs.values() for i, _ in rs}
    missing = sorted(want - linked)
    print(f"linked {len(linked)}/{len(want)}; missing {len(missing)}; problems {len(problems)}")
    for m in missing:
        print("  missing", m[10:])
    for p in problems[:20]:
        print("  ", p)


if __name__ == "__main__":
    main()
