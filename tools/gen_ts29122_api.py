#!/usr/bin/env python3
"""Generate FiveGLean/TS29122/Apis/*.lean from the converted TS 29.122.

Reads clause 5 (the T8 APIs) in raw/ and transcribes its tables: API names,
resources and callbacks, methods with query parameters, request and response
bodies and headers, data types with their attributes, enumerations, features
and application errors. Only identifiers and codes are emitted, never
specification prose. A requirement is linked only to the declaration that
encodes it; what the tables cannot express is formalized by hand (kind `hand`
in ts29122_rules.txt) and the generator reports every requirement it leaves
unlinked. The conditional presence rules of the attribute descriptions are
written in ts29122_rules.txt.

Usage: python3 -I tools/gen_ts29122_api.py
(after fetch_specs.py and convert_specs.py --ts 29.122)
"""
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402
from gen_ts29518_api import tables  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29122"
OUT = ROOT / "FiveGLean" / "TS29122" / "Apis"
RULES = Path(__file__).resolve().parent / "ts29122_rules.txt"
PREFIX = "REQ-29122-"

FILES = [("Common", ["5.2."]), ("Monitoring", ["5.3."]), ("Charging", ["5.4.", "5.5."]), ("Nidd", ["5.6."]), ("Triggering", ["5.7."]),
         ("Gmd", ["5.8."]), ("Parameters", ["5.9.", "5.10.", "5.11."]),
         ("Network", ["5.12.", "5.13."]), ("AsSessionQos", ["5.14."]),
         ("SmsRacs", ["5.15.", "5.16."])]

CTOR = {"req": ".requiredIf", "iff": ".iff", "forbid": ".forbiddenIf"}


def q(s):
    s = s.replace("\\", "").replace('"', "'").replace("\xa0", " ")
    return '"' + re.sub(r"\s+", " ", s).strip() + '"'


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def ident(cid):
    return "c" + cid.replace(".", "_")


def clean(s):
    return re.sub(r"\W+", "_", s).strip("_")


def norm(s):
    return re.sub(r"[^A-Za-z0-9]", "", s)


def chunks(xs, n=4):
    return [xs[k:k + n] for k in range(0, len(xs), n)]


def presence(card):
    return ".m" if card.strip().startswith("1") else ".o"


def read(cid, files):
    text = (RAW / files[cid][0]).read_text(encoding="utf-8")
    return re.sub(r"<span[^>]*>|</span>", "", text)


def requirements():
    """{clause: [(id, sentence)]} of clause 5, and {clause: (file, title)}."""
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    _, reqs = e.process_ts(RAW)
    out, files = {}, {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        files[cid] = (cl["file"], cl["title"])
        if not cid.startswith("5."):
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
    if not RULES.exists():
        return rules
    for line in RULES.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            parts = line.split()
            rules[PREFIX + parts[0]] = (parts[1], parts[2] if len(parts) > 2 else None)
    return rules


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
    values = lst([q(v) for v in vals.split(",")])
    if name == "m":  # "monitoringType (and/or an array element of addnMonTypes)"
        return f'(.or (.attrIn "monitoringType" {values}) (.attrIn "addnMonTypes" {values}))'
    return f"(.attrIn {q(name)} {values})"


def auto_rule(sentence):
    if re.search(r"feature negotiation (needs to take place|is required)", sentence):
        return ("only", "@negotiating")
    if re.search(r"supplied by the SCEF in HTTP", sentence):
        return ("req", "@response")
    if re.search(r"[Uu][Rr][Ii] .*notification destination", sentence):
        return ("info", None)
    return None


class Emitter:
    def __init__(self):
        self.lines, self.linked, self.names = [], set(), set()

    def decl(self, name, typ, body, ids=(), doc=""):
        """One definition; more than four ids go to further theorems about it."""
        ids = list(ids)
        base, k = name, 1
        while name in self.names:
            k += 1
            name = f"{base}_{k}"
        self.names.add(name)
        self.lines.append(f"/-- {doc} -/")
        if ids[:4]:
            self.lines.append("@[req " + " ".join(q(i) for i in ids[:4]) + "]")
        self.lines.append(f"def {name} : {typ} :=\n  {body}\n")
        self.linked.update(ids[:4])
        assert len(ids) <= 4, (name, ids)
        return name

    def decls(self, name, typ, body, ids, doc):
        """Like `decl`, splitting the body into equal copies of four ids each."""
        first = self.decl(name, typ, body, ids[:4], doc)
        for k, part in enumerate(chunks(ids[4:])):
            self.lines.append(f"/-- Further statements encoded by `{first}`. -/")
            self.lines.append("@[req " + " ".join(q(i) for i in part) + "]")
            self.lines.append(f"theorem {first}_stmt{k} : {first} = {body} := rfl\n")
            self.linked.update(part)
        return first


def cells(row):
    out = []
    for c in row:
        for line in c.split("\n"):
            out += list(e.sentences(line))
    return out


def mine_of(row, rs, used):
    sents = {norm(s) for s in cells(row)}
    got = [(i, s) for i, s in rs if i not in used and norm(s) in sents]
    used.update(i for i, _ in got)
    return got


# Operations ---------------------------------------------------------------------------------

def parse_operation(tabs, text):
    op = {"method": None, "query": [], "request": [], "responses": [], "headers": []}
    for cap, rows in tabs:
        m = (re.search(r"by the (\w+) method", cap) or re.search(r"the (\w+) (?:[Rr]equest|[Rr]esponse)", cap)
             or re.search(r"\b(GET|PUT|POST|PATCH|DELETE)\b", cap))
        if m and m[1] in ("GET", "PUT", "POST", "PATCH", "DELETE"):
            op["method"] = m[1].lower()
        if "query parameters" in cap:
            for r in rows[1:]:
                if len(r) > 2 and r[0] and not re.match(r"(NOTE|none|n/a)", r[0], re.I):
                    op["query"].append((r[0], presence(r[2])))
        elif "Headers supported by" in cap:
            code = re.search(r"by the (\d{3})", cap)
            if code:
                for r in rows[1:]:
                    if len(r) > 2 and r[0] and not r[0].startswith("NOTE"):
                        op["headers"].append((int(code[1]), r[0],
                                              ".m" if r[2].strip().startswith("M") else ".c"
                                              if r[2].strip().startswith("C") else ".o"))
        elif "ata structures supported" in cap:
            section = ("request" if re.search(r"[Rr]equest [Bb]ody", cap) else
                       "response" if re.search(r"[Rr]esponse [Bb]ody", cap) else None)
            for r in rows:
                head = r[0].strip().lower()
                if head.startswith("request body"):
                    section = "request"
                    continue
                if head.startswith("response body"):
                    section = "response"
                    continue
                if not r[0] or r[0].startswith("NOTE") or r[0] == "Data type" or len(r) < 2:
                    continue
                if section == "request" and r[0] not in ("n/a", "none", "None"):
                    op["request"].append((r[0], presence(r[1])))
                elif section == "response":
                    code = next((m for c in r[2:4] for m in [re.match(r"\s*(\d{3})", c)] if m), None)
                    if code:
                        op["responses"].append((r[0], int(code[1])))
    return op


def operation(em, cid, tabs, text, rs, api):
    op = parse_operation(tabs, text)
    if not op["method"]:
        m = re.search(r"\b(GET|PUT|POST|PATCH|DELETE)\b", text)
        op["method"] = m[1].lower() if m else "post"
    n = ident(cid)
    groups = {k: [] for k in ("query", "body", "method", "redirect", "created", "other")}
    for rid, s in rs:
        if re.search(r"shall initiate the HTTP|HTTP \w+ request message|HTTP PATCH message request", s):
            groups["method"].append(rid)
        elif re.search(r"alternative (target )?URI|alternative \w+ where|alternative SC[SA]|alternative AF", s) \
                and any(c in (307, 308) for c, _, _ in op["headers"]):
            groups["redirect"].append(rid)
        elif re.search(r'construct the URI of the created|URI of the created resource|"Location" (HTTP )?header', s) \
                and any(c == 201 and h == "Location" for c, h, _ in op["headers"]):
            groups["created"].append(rid)
        elif re.search(r"(?i)data structures|response codes|response content|response body|request body|"
                       r"query parameters, request", s):
            missing = [t for t in re.findall(r"data structure of type (\w+)", s)
                       if not any(t in b for b, _ in op["responses"] + op["request"])]
            groups["other" if missing else "body"].append(rid)
        elif re.search(r"query parameter", s):
            groups["query"].append(rid)
        else:
            groups["other"].append(rid)
    query = lst([f"({q(a)}, {p})" for a, p in op["query"]])
    request = lst([f"({q(a)}, {p})" for a, p in op["request"]])
    responses = lst([f"⟨{q(a)}, {c}⟩" for a, c in op["responses"]])

    def header_list(hs):
        return lst([f"({c}, {q(h)}, {p})" for c, h, p in hs])

    method = f".{op['method']}"
    if groups["method"]:
        method = em.decls(f"{n}_method", "Method", method, groups["method"],
                          f"HTTP method of clause {cid}.")
    if groups["query"]:
        query = em.decls(f"{n}_query", "List (String × Presence)", query, groups["query"],
                         f"URI query parameters of clause {cid}.")
    if groups["body"]:
        name = em.decls(f"{n}_bodies", "List (String × Presence) × List Response",
                        f"({request}, {responses})", groups["body"],
                        f"Request and response data structures of clause {cid}.")
        request, responses = f"{name}.1", f"{name}.2"
    redirect = [h for h in op["headers"] if h[0] in (307, 308)]
    other = [h for h in op["headers"] if h[0] not in (307, 308)]
    parts = []
    if other:
        if groups["created"]:
            parts.append(em.decls(f"{n}_created", "List (Nat × String × Presence)", header_list(other),
                                  groups["created"], f"Headers of the creation response of clause {cid}."))
        else:
            parts.append(header_list(other))
    elif groups["created"]:
        groups["other"] += groups["created"]
    if redirect:
        if groups["redirect"]:
            parts.append(em.decls(f"{n}_redirects", "List (Nat × String × Presence)", header_list(redirect),
                                  groups["redirect"], f"Headers of the redirect responses of clause {cid}."))
        else:
            parts.append(header_list(redirect))
    headers = " ++ ".join(parts) if parts else "[]"
    name = em.decl(f"{n}_op", "Operation",
                   f"{{ method := {method}, query := {query}, request := {request}, "
                   f"responses := {responses}, headers := {headers} }}", (),
                   f"Method or notification of clause {cid}.")
    api["ops"].append(name)


# Data types, enumerations and the other tables ----------------------------------------------

def data_type(em, cid, title, rows, rs, rules, used, report):
    name = re.sub(r"^Type:\s*|^(Data )?[Tt]ype\s*", "", title).strip() or title
    # Some tables have a presence column P before the cardinality.
    with_p = len(rows[0]) > 2 and rows[0][2].strip() == "P"
    # A type composed of other types lists "Data type | Cardinality | Description".
    composed = rows[0][0].strip() == "Data type"
    attrs = []
    for r in rows[1:]:
        if composed and len(r) > 2 and r[0] and not r[0].startswith("NOTE"):
            attrs.append(([r[0], r[0], r[1], r[2]], mine_of(r, rs, used)))
            continue
        if len(r) < 4 or not r[0] or r[0].startswith("NOTE") or r[0] in ("n/a", "Attribute name", "Name"):
            continue
        attrs.append((r, mine_of(r, rs, used)))
    n = ident(cid)
    terms = []
    for r, mine in attrs:
        if with_p:
            pres = {"M": ".m", "C": ".c"}.get(r[2].strip()[:1], ".o")
            card = r[3]
        else:
            pres, card = presence(r[2]), r[2]
        term = (f"{{ name := {q(r[0])}, dtype := {q(r[1])}, presence := {pres}, "
                f"cardinality := {q(card)}")
        plain, only, may, ids = [], [], [], []
        for rid, s in mine:
            rule = rules.get(rid) or auto_rule(s)
            if rule is None:
                report.append((rid, r[0], s))
                continue
            kind, cond = rule
            if kind == "hand":
                continue
            ids.append(rid)
            if kind == "only":
                only.append(cond)
            elif kind == "may":
                may.append(cond)
            elif kind != "info":
                plain.append(f"{CTOR[kind]} {parse_cond(cond)}")
        if only:
            # An attribute that is required in a circumstance may be present in it.
            allowed = only + [c for k, c in (rules.get(i) or auto_rule(s) for i, s in mine
                                             if rules.get(i) or auto_rule(s)) if k in ("req", "iff")]
            plain.append(f".onlyIf {parse_cond('|'.join(dict.fromkeys(allowed)))}")
        plain += [f".mayIf {parse_cond(c)}" for c in dict.fromkeys(may)]
        rl = lst(dict.fromkeys(plain))
        full = term + (f", rules := {rl}" if plain else "") + " }"
        if ids:
            terms.append(em.decls(f"{n}_{clean(r[0])}", "Attr", full, ids,
                                  f"Attribute `{r[0].strip()}` of `{name}`, clause {cid}."))
        else:
            terms.append(full)
    refs = [i for i, s in rs if i not in used and
            re.search(r"comply with the provisions|^This type represents", s)]
    used.update(refs)
    return em.decls(f"{n}_type", "DataType", f"{{ name := {q(name)}, attrs := {lst(terms)} }}", refs,
                    f"Data type `{name}`, clause {cid}.")


def enumeration(em, cid, title, rows, rs, used, api):
    name = re.sub(r"^Enumeration:\s*", "", title).strip()
    n = ident(cid)
    vals = []
    for r in rows[1:]:
        if not r[0] or r[0].startswith("NOTE") or r[0] == "n/a":
            continue
        value = r[0].strip().strip('"“”')
        mine = mine_of(r, rs, used)
        if mine:
            vals.append(em.decls(f"{n}_{clean(value)}", "String", q(value), [i for i, _ in mine],
                                 f"Value `{value}` of `{name}`, clause {cid}."))
        else:
            vals.append(q(value))
    refs = [i for i, s in rs if i not in used and re.search(r"comply with the provisions", s)]
    used.update(refs)
    api["enums"].append(em.decls(f"{n}_enum", "Enumeration",
                                 f"{{ name := {q(name)}, values := {lst(vals)} }}", refs,
                                 f"Enumeration `{name}`, clause {cid}."))


def features(em, cid, rows, rs, used, api):
    n = ident(cid)
    fs, only5g, stmts = [], [], []
    for r in rows[1:]:
        if len(r) < 3 or not r[0].strip().isdigit():
            continue
        num, name = int(r[0]), r[1].strip()
        five = bool(re.search(r"only be supported in 5G|shall not be supported in pre-5G", " ".join(r[2:])))
        mine = mine_of(r, rs, used)
        if mine:
            item = em.decls(f"{n}_f{num}", "Nat × String", f"({num}, {q(name)})", [i for i, _ in mine],
                            f"Feature {num} of clause {cid}.")
        else:
            item = f"({num}, {q(name)})"
        fs.append(item)
        if five:
            only5g.append(num)
    api["features"].append(em.decl(f"{n}_features", "Features", lst(fs), (), f"Features of clause {cid}."))
    em.decl(f"{n}_only5G", "List Nat", lst(map(str, only5g)), (), f"Features of clause {cid} limited to 5G.")


def app_errors(em, cid, rows, rs, used):
    n = ident(cid)
    errs = []
    for r in rows[1:]:
        if len(r) < 2 or not r[0] or r[0].startswith("NOTE"):
            continue
        status = re.match(r"\s*(\d{3})", r[1])
        if not status:
            continue
        name = r[0].strip()
        term = f"⟨{q(name)}, {status[1]}⟩"
        mine = mine_of(r, rs, used)
        if mine:
            errs.append(em.decls(f"{n}_{clean(name)}", "AppError", term, [i for i, _ in mine],
                                 f"Application error `{name}`, clause {cid}."))
        else:
            errs.append(term)
    em.decl(f"{n}_errors", "List AppError", lst(errs), (), f"Application errors of clause {cid}.")


def resource(em, cid, text, rows, rs, used):
    n = ident(cid)
    plain = re.sub(r"[*\\]", "", text)
    m = re.search(r"(?:Resource|Callback) URI:\s*(\{\S+)", plain)
    if m:
        uri = m[1].rstrip(".")
    else:
        m = re.search(r'Callback URI "(\{\w+\})"', plain)
        uri = m[1] if m else ""
    variables = [r[0] for r in rows[1:] if r[0] and not r[0].startswith("NOTE")]
    mine = [i for i, s in rs if i not in used and re.search(r"URI (variables|Variables)|Callback URI", s)]
    used.update(mine)
    em.decls(f"{n}_resource", "Resource", f"{{ uri := {q(uri)}, variables := {lst(map(q, variables))} }}",
             mine, f"URI and URI variables of clause {cid}.")


def clause(em, cid, title, text, rs, rules, api, report):
    tabs = tables(text)
    caps = [c for c, _ in tabs]
    used = {i for i, _ in rs if rules.get(i, ("", None))[0] == "hand"}
    n = ident(cid)
    rest = [(i, s) for i, s in rs if i not in used]
    if any("ata structures supported by" in c for c in caps):
        before = len(em.linked)
        operation(em, cid, tabs, text, rest, api)
        used.update(em.linked)
        del before
        return [(i, s) for i, s in rs if i not in used]
    for cap, rows in tabs:
        if "Definition of" in cap and title.startswith("Type"):
            api["types"].append(data_type(em, cid, title, rows, rs, rules, used, report))
        elif title.startswith("Enumeration") and re.search(r"Enumeration", cap, re.I):
            enumeration(em, cid, title, rows, rs, used, api)
        elif re.search(r"[Ss]imple data types", cap) and "re-used" not in cap:
            body = [r for r in rows[1:] if len(r) > 1 and r[0] and not r[0].startswith("NOTE")]
            for r in body:
                mine = mine_of(r, rs, used)
                if mine:
                    em.decls(f"{n}_simple_{clean(r[0])}", "String × String",
                             f"({q(r[0])}, {q(r[1])})", [i for i, _ in mine],
                             f"Simple data type `{r[0]}`, clause {cid}.")
            mine = [i for i, s in rs if i not in used and "simple data types" in s]
            used.update(mine)
            em.decls(f"{n}_simple", "List (String × String)",
                     lst([f"({q(r[0])}, {q(r[1])})" for r in body]), mine, f"Simple data types of clause {cid}.")
        elif re.search(r"(Resource|Callback) URI variables|URI variables", cap):
            resource(em, cid, text, rows, rs, used)
        elif "Features used by" in cap:
            features(em, cid, rows, rs, used, api)
        elif re.search(r"Application [Ee]rrors", cap):
            app_errors(em, cid, rows, rs, used)
    # Prose: API identification and references to other clauses.
    left = [(i, s) for i, s in rs if i not in used]
    plain = text.replace("\\", "")
    apiname = [(i, s) for i, s in left if re.search(r'"apiName" shall be set|should have the following root', s)]
    if apiname:
        m = re.search(r'\{apiRoot\}/(3gpp-[\w-]+)/(v\d)', re.sub(r"[*]", "", plain))
        if m:
            used.update(i for i, _ in apiname)
            em.decls(f"{n}_apiName", "String × String", f"({q(m[1])}, {q(m[2])})", [i for i, _ in apiname],
                     f"API name and version of clause {cid}.")
    refs = [(i, s) for i, s in rs if i not in used and re.search(
        r"HTTP error handling shall be supported as specified|requirements in the following clauses shall apply"
        r"|^It shall comply with the provisions defined in table", s)]
    if refs:
        used.update(i for i, _ in refs)
        clauses = [c for _, s in refs for c in re.findall(r"(?:clauses?|tables?) (\d+(?:\.\w+)*(?:-\d+)?)", s)]
        em.decls(f"{n}_refs", "List String", lst([q(c) for c in dict.fromkeys(clauses)]),
                 [i for i, _ in refs], f"Provisions referenced by clause {cid}.")
    return [(i, s) for i, s in rs if i not in used]


def main():
    reqs, files = requirements()
    rules = load_rules()
    OUT.mkdir(parents=True, exist_ok=True)
    order = [c for c in files if c.startswith("5.")]
    linked, left, report, imports = set(), [], [], []
    for fname, prefixes in FILES:
        em = Emitter()
        apis = {}
        for cid in order:
            if not any((cid + ".").startswith(p) for p in prefixes):
                continue
            text = read(cid, files)
            key = ".".join(cid.split(".")[:2])
            api = apis.setdefault(key, {"ops": [], "types": [], "enums": [], "features": []})
            rs = reqs.get(cid, [])
            if rs or "<table" in text or "\n|" in text:
                left += clause(em, cid, files[cid][1], text, rs, rules, api, report) or []
        for key, api in apis.items():
            n = ident(key)
            if api["ops"]:
                em.lines.append(f"/-- Methods and notifications of the API of clause {key}. -/")
                em.lines.append(f"def {n}_operations : List Operation :=\n  {lst(api['ops'])}\n")
                em.lines.append("/-- Every redirect response of this API carries a `Location` header. -/")
                em.lines.append(f"theorem {n}_redirects_located :\n    ∀ op ∈ {n}_operations, ∀ r ∈ op.responses,\n"
                                f"      r.status = 307 ∨ r.status = 308 → r.status ∈ op.located := by decide\n")
            for part, typ, label in (("types", "DataType", "Data types"), ("enums", "Enumeration", "Enumerations"),
                                     ("features", "Features", "Feature tables")):
                if api[part]:
                    em.lines.append(f"/-- {label} of the API of clause {key}. -/")
                    em.lines.append(f"def {n}_{part} : List {typ} :=\n  {lst(api[part])}\n")
        ns = "FiveGLean.TS29122.Apis"
        head = ("/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
                "import FiveGLean.TS29122.Framework\n\n"
                f"/-!\n# TS 29.122: T8 API definitions ({fname}, clause {', '.join(p.rstrip('.') for p in prefixes)})\n\n"
                "Generated by `tools/gen_ts29122_api.py` from the specification tables.\nDo not edit by hand.\n-/\n\n"
                f"namespace {ns}\n\nopen FiveGLean.Spec FiveGLean.TS29549\n\nset_option maxRecDepth 4000\n\n")
        (OUT / f"{fname}.lean").write_text(head + "\n".join(em.lines) + f"\nend {ns}\n", encoding="utf-8")
        imports.append(f"import FiveGLean.TS29122.Apis.{fname}")
        linked |= em.linked
    want = {i for rs in reqs.values() for i, _ in rs}
    hand = {i for i, (k, _) in rules.items() if k == "hand"}
    print(f"linked {len(linked)}/{len(want)}; hand {len(hand & want)}; unlinked {len(want - linked - hand)}; "
          f"unclassified attribute sentences {len(report)}")
    json.dump({"left": [(i, s) for i, s in left if i not in linked and i not in hand], "report": report},
              open("/tmp/ts29122_left.json", "w"))


if __name__ == "__main__":
    main()
