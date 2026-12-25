#!/usr/bin/env python3
"""Generate the modules of clause 5 of TS 29.522 (NEF northbound APIs).

* FiveGLean/TS29522/Api*.lean: one record per API, resources, callbacks,
  operation tables, re-used simple types and references to other documents,
  read from the tables of raw/.
* FiveGLean/TS29522/Rules.lean: one rule per data type sentence, from the hand
  written file tools/ts29522_rules.txt.

Only identifiers, codes and numbers are emitted, never specification prose.

Rule file format, one rule per line, fields separated by `|`:
    clause|sentence numbers|kind|argument[|value[|attribute]]
The attribute is the table row holding the sentence, unless given. Kinds:
    R cond    shall be present when cond
    F cond    shall be absent when cond
    I cond    may be present only if cond
    O cond    may be present when cond
    V cond    has `value` when present and cond
    C source  conveys the named information
    K key     keys of the map
    P name    deprecated in favour of `name`
Conditions: names are sender situations, `@name` tests another attribute,
`!` negation, `&` conjunction, `+` disjunction (binds looser); `-` means always.

Usage: python3 -I tools/gen_ts29522_api.py
(after fetch_specs.py and convert_specs.py --ts 29.522)
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402
import gen_ts29518_api as g  # noqa: E402
from openapi_fixes import fix  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29522"
MOD = ROOT / "FiveGLean" / "TS29522"
RULES = ROOT / "tools" / "ts29522_rules.txt"
HEADER = "/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"


def requirements():
    """{clause: [(n, sentence)]}, with the numbering of extract_reqs."""
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    out = {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        if cid == "0" or cl["kind"] == "informative":
            continue
        n, inherit = 0, None
        for u in e.units((RAW / cl["file"]).read_text(encoding="utf-8")):
            item = bool(e.LIST_MARK.match(e.normalise(u)))
            if not item:
                inherit = None
            for s in e.sentences(u):
                m = e.KEYWORD.search(s)
                if m:
                    if s.endswith(":"):
                        inherit = m[1]
                elif not (inherit and item and not e.CONDITION.match(s) and not s.endswith(":")):
                    continue
                n += 1
                out.setdefault(cid, []).append((n, s))
    known = {r["id"] for r in e.process_ts(RAW, recover=False)[1]}
    assert {f"REQ-29522-{c}-{n:03d}" for c, v in out.items() for n, _ in v} == known
    return out


def read(cid):
    f = RAW / f"{cid}.md"
    if not f.exists():
        return ""
    t = f.read_text(encoding="utf-8")
    # caption spelling variants of the source document
    t = re.sub(r"(?m)^Tabl\s+(?=5\.)", "Table ", t)
    for a, b in (("request body", "Request Body"), ("response body", "Response Body"),
                 ("response code on", "Response Code on")):
        t = t.replace(a, b)
    return t


def q(s):
    return '"' + s.replace("\\", "").replace('"', "'") + '"'


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def cid_(cid):
    return cid.replace(".", "_")


def attr(cid, ns):
    assert 1 <= len(ns) <= 4
    return "@[req " + " ".join(f'"REQ-29522-{cid}-{n:03d}"' for n in ns) + "]\n"


def chunks(ns):
    return [ns[k:k + 4] for k in range(0, len(ns), 4)]


def api_of(cid):
    """Number of the API (the x of clause 5.x)."""
    return int(re.match(r"5\.(\d+)", cid)[1])


def apis(reqs):
    """{x: (service, apiName, version, clause)} from the clauses defining the API URI."""
    out = {}
    for f in sorted(RAW.glob("5.*.md")):
        t = f.read_text(encoding="utf-8").replace("\\", "")
        name = re.search(r'"?apiName"?[^\n]*?shall be (?:set to )?"(3gpp-[\w-]+)"', t)
        if not name:
            name = re.search(r"\{apiRoot\}/(3gpp-[\w-]+)/(v\d)", t)
        if not name:
            continue
        x = api_of(f.stem)
        if x in out:
            continue
        ver = re.search(r'"(v\d)"', t) or re.search(r"/(v\d)\b", t)
        service = re.search(r"The\s+\**(N(?:nef|mbsf)_\w+)", t)
        if not service:
            service = re.search(r"(N(?:nef|mbsf)_\w+)", t)
        api = re.search(r"(\w+)\s+API\b", t)
        out[x] = (service[1] if service else api[1], name[1], ver[1] if ver else "v1", f.stem)
    return out


def op_def(name, op):
    return (f"def {name} : Operation :=\n"
            f"  {{ method := {q(op['method'])},\n"
            f"    request := {lst(q(x) for x in op['request'])},\n"
            f"    responses := {lst(f'({q(t)}, {c})' for t, c in op['responses'])},\n"
            f"    causes := {lst(f'({c}, {q(n)})' for c, n in op['causes'])},\n"
            f"    headers := {lst(f'({c}, {q(n)}, {q(p)})' for c, n, p in op['headers'])},\n"
            f"    query := {lst(f'({q(n)}, {q(p)})' for n, p in op['query'])} }}\n")


def operation(cid, items, out, left):
    """Emit the operation of a method clause and consume its sentences."""
    op = g.parse(cid, read(cid))
    if not op["method"]:
        m = re.search(r"HTTP\s+(GET|PUT|POST|PATCH|DELETE)", read(cid))
        op["method"] = m[1].lower() if m else "post"
    # a few response tables of the source document lack the "P" column
    for cap, rows in g.tables(read(cid)):
        if "Response Body" in cap and rows and len(rows[0]) == 4:
            for r in rows[1:]:
                code = re.match(r"(\d{3})", r[2].strip()) if len(r) == 4 else None
                if code:
                    op["responses"].append((r[0], int(code[1])))
    name = f"op{cid_(cid)}"
    cats = {"tables": [], "method": [], "redirect": [], "created": [], "other": []}
    for n, s in items:
        if re.search(r"shall (additionally )?support the .*(data structure|query parameter|response)", s):
            cats["tables"].append(n)
        elif re.search(r"shall initiate the HTTP|HTTP \w+ request message", s):
            cats["method"].append(n)
        elif re.search(r"alternative (target )?URI|end point of an alternative", s) and op["responses"] and any(
                c in (307, 308) for _, c in op["responses"]):
            cats["redirect"].append(n)
        elif re.search(r'"Location" (HTTP )?header|construct the URI of the created', s) and any(c == 201 for _, c in op["responses"]):
            cats["created"].append(n)
        else:
            cats["other"].append((n, s))
    first = cats["tables"][:4]
    out.append(f"/-- Operation tables of clause {cid}. -/\n"
               + (attr(cid, first) if first else "") + op_def(name, op))
    for k, ns in enumerate(chunks(cats["tables"][4:])):
        out.append(f"/-- Request types of clause {cid}. -/\n{attr(cid, ns)}theorem {name}_tables{k} :\n"
                   f"    {name}.request = {lst(q(x) for x in op['request'])} := rfl\n")
    for k, ns in enumerate(chunks(cats["method"])):
        out.append(f"/-- Method of clause {cid}. -/\n{attr(cid, ns)}theorem {name}_method{k} :\n"
                   f"    {name}.method = {q(op['method'])} := rfl\n")
    codes = [c for _, c in op["responses"]]
    red = [c for c in (307, 308) if c in codes]
    for k, ns in enumerate(chunks(cats["redirect"])):
        out.append(f"/-- Redirections of clause {cid} carry a `Location` header. -/\n{attr(cid, ns)}"
                   f"theorem {name}_redirect{k} :\n    {lst(map(str, red))}.all (fun s => {name}.answers s) = true ∧\n"
                   f"      {name}.redirectsLocated = true := by decide\n")
    has201 = any(c == 201 and h == "Location" for c, h, _ in op["headers"])
    for k, ns in enumerate(chunks(cats["created"])):
        body = (f'{name}.answers 201 = true ∧ {name}.hasHeader 201 "Location" = true' if has201
                else f"{name}.answers 201 = true")
        out.append(f"/-- Creation answer of clause {cid}. -/\n{attr(cid, ns)}theorem {name}_created{k} :\n"
                   f"    {body} := by decide\n")
    left += [(cid, n, s) for n, s in cats["other"]]
    if not op_red_ok(op):
        print("redirect without Location header:", cid)


def op_red_ok(op):
    return all(any(h == "Location" and c2 == c for c2, h, _ in op["headers"])
               for _, c in op["responses"] if c in (307, 308))


def uri_of(cid):
    """Resource URI announced by the clause preceding a URI variables clause."""
    parts = cid.split(".")
    for sib in (parts, parts[:-1] + ["1"], parts[:-1]):
        t = read(".".join(sib)).replace("\\", "")
        m = re.search(r"\{(apiRoot|notificationDestination|\w+Uri|\w+uri)\}([^\s*\"]*)", t)
        if m:
            if m[1] == "apiRoot":
                return re.sub(r"^/[\w-]+/(v\d|<apiVersion>|\{apiVersion\})", "", m[2])
            return "{" + m[1] + "}" + m[2]
    return None


def variables_of(cid):
    for cap, rows in g.tables(read(cid)):
        if re.search(r"URI variables|URL variables", cap):
            return [r[0] for r in rows[1:] if r and r[0] not in ("Name", "")]
    return []


def references(cid, s):
    """[(ts, place)] pointed to by a sentence."""
    out = []
    for m in re.finditer(r"(clauses?|tables?)\s+([\dA-Z][\w.\-]*\d)(?:[^.;]*?of 3GPP\s*TS\s*(\d\d\.\d{3}))?",
                         s.replace("\xa0", " ")):
        out.append(((m[3] or "29.522").replace(".", ""), m[2]))
    for m in re.finditer(r"IETF\s+RFC\s+(\d+)", s):
        out.append(("RFC", m[1]))
    return list(dict.fromkeys(out))


def cond(s):
    s = s.strip()
    if s == "-":
        return ".tt"
    for op, ctor in (("+", "or"), ("&", "and")):
        parts = s.split(op)
        if len(parts) > 1:
            acc = cond(parts[0])
            for p in parts[1:]:
                acc = f"(.{ctor} {acc} {cond(p)})"
            return acc
    if s.startswith("!"):
        return f"(.not {cond(s[1:])})"
    if s.startswith("@"):
        return f"(.has {q(s[1:])})"
    return f"(.atom {q(s)})"


def attribute_of(cid, sentence):
    """The attribute (first cell) of the table row whose description holds the sentence."""
    for _, rows in g.tables(read(cid)):
        for r in rows[1:]:
            if len(r) >= 5 and any(g.norm(sentence) in g.norm(x) for x in r[1:]):
                return r[0]
    return None


def rules(reqs, used):
    out = [HEADER + """import FiveGLean.TS29522.Basic

/-!
# TS 29.522: presence rules of the data types (clause 5)

Generated by `tools/gen_ts29522_api.py` from `tools/ts29522_rules.txt`. Edit the
rule file, not this module. Sender situations are opaque atoms.
-/

namespace FiveGLean.TS29522.Rules

open FiveGLean.Spec
"""]
    groups, count = {}, {}
    if RULES.exists():
        for line in RULES.read_text(encoding="utf-8").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            f = line.split("|")
            cid, ns, kind, arg = f[0], [int(n) for n in f[1].split(",")], f[2], f[3]
            found = {attribute_of(cid, dict(reqs[cid])[n]) for n in ns}
            over = f[5] if len(f) > 5 else None
            assert over or (len(found) == 1 and None not in found), (cid, ns, found)
            a = over or found.pop()
            count[cid] = count.get(cid, 0) + 1
            name = f"r{cid_(cid)}_{count[cid]}"
            body = {"R": lambda: f".required {q(a)} {cond(arg)}",
                    "F": lambda: f".forbidden {q(a)} {cond(arg)}",
                    "I": lambda: f".onlyIf {q(a)} {cond(arg)}",
                    "O": lambda: f".may {q(a)} {cond(arg)}",
                    "V": lambda: f".value {q(a)} {q(f[4])} {cond(arg)}",
                    "C": lambda: f".content {q(a)} {q(arg)}",
                    "K": lambda: f".mapKey {q(a)} {q(arg)}",
                    "P": lambda: f".deprecated {q(a)} {q(arg)}"}[kind]()
            out.append(f"{attr(cid, ns)}def {name} : Rule := {body}")
            used.update((cid, n) for n in ns)
            groups.setdefault(cid, []).append(name)
    for cid, names in groups.items():
        out.append(f"\n/-- Rules of the data type of clause {cid}. -/\n"
                   f"def rules{cid_(cid)} : List Rule := {lst(names)}")
    out.append("\nend FiveGLean.TS29522.Rules\n")
    (MOD / "Rules.lean").write_text("\n".join(out), encoding="utf-8")


def main():
    reqs = requirements()
    clause5 = {c: v for c, v in reqs.items() if c.startswith("5.")}
    table = apis(reqs)
    used, left = set(), []
    rules(clause5, used)
    mods, groups_in = {}, {}
    for cid, items in clause5.items():
        x = api_of(cid)
        if x < 4:
            left += [(cid, n, s) for n, s in items]
            continue
        items = [(n, s) for n, s in items if (cid, n) not in used]
        if not items:
            continue
        out = mods.setdefault(x, [])
        text = read(cid)
        name = cid_(cid)
        if re.search(r"(Request|Response) Body", text) and any(
                re.search(r"(Request|Response) Body", cap) for cap, _ in g.tables(text)):
            operation(cid, items, out, left)
            continue
        cats = {"api": [], "vars": [], "types": [], "ref": [], "other": []}
        for n, s in items:
            if re.search(r"service shall use|API URI|apiName|apiVersion|URI structure|The \S* ?shall be "
                         r"(\"v\d\"|\"3gpp)", s):
                cats["api"].append(n)
            elif re.search(r"(resource )?(URI|URL) variables", s) and variables_of(cid):
                cats["vars"].append(n)
            elif re.search(r"(?i)simple data types defined in table", s):
                cats["types"].append(n)
            elif re.search(r"In addition, the requirements in the following clauses", s):
                subs = sorted({c for c in reqs if c.startswith(cid.rsplit(".", 1)[0] + ".") and c != cid})
                groups_in.setdefault(cid, subs or [cid.rsplit(".", 1)[0]])
                cats["ref"].append((n, s))
            elif references(cid, s) and re.search(
                    r"as (specified|described|defined)|comply|shall apply|shall also apply|in clause|negotiated", s):
                cats["ref"].append((n, s))
            else:
                cats["other"].append((n, s))
        if cats["api"]:
            if x not in table:
                left += [(cid, n, "api? ") for n in cats["api"]]
            else:
                for k, ns in enumerate(chunks(cats["api"])):
                    _, an, ver, _ = table[x]
                    out.append(f"/-- API name and version, clause {cid}. -/\n{attr(cid, ns)}"
                               f"theorem api{name}_{k} (root : String) :\n"
                               f"    api.uri root = root ++ \"/\" ++ {q(an)} ++ \"/\" ++ {q(ver)} := rfl\n")
        if cats["vars"]:
            uri = uri_of(cid)
            if uri is None:
                print("no URI for", cid)
                uri = ""
            ns = cats["vars"]
            out.append(f"/-- Resource or callback of clause {cid}. -/\n{attr(cid, ns[:4])}"
                       f"def res{name} : Resource :=\n  {{ uri := {q(uri)}, variables := "
                       f"{lst(q(v) for v in variables_of(cid))} }}\n")
            assert len(ns) <= 4
        if cats["types"]:
            rows = [r for cap, rs in g.tables(text) for r in rs[1:]
                    if re.search(r"[Ss]imple data types", cap) and len(r) > 1 and r[0] not in ("n/a", "")
                    and not r[0].startswith("NOTE")]
            out.append(f"/-- Simple data types of clause {cid} as (name, definition). -/\n"
                       f"{attr(cid, cats['types'])}def types{name} : List (String × String) :=\n"
                       f"  {lst(f'({q(r[0])}, {q(r[1])})' for r in rows)}\n")
        if cats["ref"]:
            groups = {}
            for n, s in cats["ref"]:
                refs = references(cid, s) or [("29522", c) for c in groups_in[cid]]
                groups.setdefault(tuple(refs), []).append(n)
            k = 0
            for refs, ns in groups.items():
                for chunk in chunks(ns):
                    out.append(f"/-- References of clause {cid}. -/\n{attr(cid, chunk)}def ref{name}_{k} : "
                               f"List Reference :=\n  {lst(f'⟨{q(a)}, {q(b)}⟩' for a, b in refs)}\n")
                    k += 1
        left += [(cid, n, s) for n, s in cats["other"]]
    for x, out in sorted(mods.items()):
        head = [HEADER + f"""import FiveGLean.TS29522.Basic

/-!
# TS 29.522 clause 5.{x}: {table[x][1] if x in table else 'API'}

Generated by `tools/gen_ts29522_api.py` from the specification tables. Do not
edit by hand. `op*` are operation tables, `res*` resources and callbacks, `ref*`
sentences that only point to another clause.
-/

namespace FiveGLean.TS29522.Api{x}

open FiveGLean.Spec
"""]
        if x in table:
            s, an, ver, c = table[x]
            head.append(f"/-- The API of clause 5.{x}. -/\ndef api : Api := ⟨{q(s)}, {q(an)}, {q(ver)}⟩\n")
        body = "\n".join(head + out) + f"\nend FiveGLean.TS29522.Api{x}\n"
        (MOD / f"Api{x:02d}.lean").write_text(fix("29.522", body), encoding="utf-8")
    idx = [HEADER] + [f"import FiveGLean.TS29522.Api{x:02d}" for x in sorted(mods)]
    ap = [f"Api{x}.api" for x in sorted(mods) if x in table]
    idx.append(f"""
/-!
# TS 29.522: the northbound APIs
-/

namespace FiveGLean.TS29522

/-- Every API of clause 5. -/
def apis : List Api :=
  {lst(ap)}

/-- The API names differ, so the first path segment identifies the API of a request. -/
theorem apiNames_nodup : (apis.map (·.name)).Nodup := by decide

end FiveGLean.TS29522
""")
    (MOD / "Apis.lean").write_text("\n".join(idx), encoding="utf-8")
    json.dump(left, open("/tmp/left.json", "w"))
    print(len(table), "apis;", len(used), "rule reqs;", len(left), "left of",
          sum(len(v) for v in clause5.values()))


if __name__ == "__main__":
    main()
