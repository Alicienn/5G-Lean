#!/usr/bin/env python3
"""Generate FiveGLean/TS29518/ApiOperations.lean from the converted TS 29.518.

Reads the resource, method and notification clauses (6.x.3 and 6.x.5) in raw/
and transcribes, per operation, the request and response data types, status
codes, application error causes, response headers and query parameters. Only
identifiers and codes are emitted, never specification prose. Each requirement
sentence of those clauses is linked to the declaration built from the table (or
paragraph) that contains it; the sentences the tables do not express are
formalized by hand in ApiBehaviour.lean and listed in HAND below.

Usage: python3 -I tools/gen_ts29518_api.py
(after fetch_specs.py and convert_specs.py --ts 29.518)
"""
import html
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402
from openapi_fixes import fix  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29518"
OUT = ROOT / "FiveGLean" / "TS29518" / "ApiOperations.lean"
CLAUSE = re.compile(r"^6\.\d\.(3|5)(\.|$)")


def cell(x):
    x = re.sub(r"<br\s*/?>|</p>", "\n", x)
    x = html.unescape(re.sub(r"<[^>]+>", "", x)).replace("\\", "")
    return x.strip()


def tables(text):
    """[(caption, rows)] of the HTML and pipe tables of a clause."""
    out, cap, lines, i = [], "", text.split("\n"), 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"Table\s+[^:]{1,40}:\s*(.*)", line.replace("\xa0", " ").strip().lstrip("*"))
        if m:
            cap = m[1]
        if line.startswith("<table"):
            j = i
            while not lines[j].startswith("</table>"):
                j += 1
            body = "\n".join(lines[i:j + 1])
            rows = [[cell(c) for c in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", r, re.S)]
                    for r in re.findall(r"<tr[^>]*>(.*?)</tr>", body, re.S)]
            out.append((cap, rows))
            i = j
        elif line.startswith("|"):
            rows = []
            while i < len(lines) and lines[i].startswith("|"):
                if not re.match(r"^\|[-+:| ]+\|$", lines[i]):
                    rows.append([cell(c) for c in lines[i].strip("|").split("|")])
                i += 1
            out.append((cap, rows))
            continue
        i += 1
    return out


def requirements():
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    _, reqs = e.process_ts(RAW, recover=False)
    text = {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        if cid == "0" or cl["kind"] == "informative" or not CLAUSE.match(cid):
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
                elif not (inherit and item and not e.CONDITION.match(s)
                          and not s.endswith(":")):
                    continue
                n += 1
                text[f"REQ-29518-{cid}-{n:03d}"] = s
    known = {r["id"] for r in reqs}
    assert set(text) <= known
    return text, {c["clause"]: c["file"] for c in meta["clauses"]}


def norm(s):
    return re.sub(r"\s+", "", e.normalise(s))


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def q(s):
    return '"' + s.replace('"', "'") + '"'


def ident(cid):
    return "c" + cid.replace(".", "_")


def parse(cid, text):
    tabs = tables(text)
    op = {"method": None, "request": [], "responses": [], "causes": [], "headers": [],
          "query": [], "rows": []}
    for cap, rows in tabs:
        m = (re.search(r"by the (\w+) method", cap) or re.search(r"the (\w+) (?:Request|Response) Body", cap)
             or re.search(r"\((POST)\)", cap) or re.search(r"(PUT|POST|GET|PATCH|DELETE)", cap))
        if m and m[1] in ("GET", "PUT", "POST", "PATCH", "DELETE"):
            op["method"] = m[1].lower()
        body = [r for r in rows[1:] if len(r) > 1 and not r[0].startswith("NOTE")]
        # An empty table is written "n/a" or "N/A"; a name can carry a note reference.
        if cap.startswith("URI query parameters"):
            op["query"] += [(re.sub(r"\s*\(NOTE[^)]*\)", "", r[0]), r[2]) for r in body
                            if r[0].lower() != "n/a" and len(r) > 3]
        elif "Request Body" in cap:
            op["request"] += [r[0] for r in body if r[0].lower() != "n/a"]
        elif "Response Body" in cap:
            for r in body:
                if len(r) < 5:
                    continue
                code = re.match(r"(\d{3})", r[3].strip())
                if not code:
                    continue
                code = int(code[1])
                op["responses"].append((r[0].split()[0] if r[0] else "", code))
                for c in re.findall(r"^\s*-?\s*([A-Z][A-Z0-9]*(?:_[A-Z0-9]+)+|UNSPECIFIED)\b", r[4], re.M):
                    if (code, c) not in op["causes"]:
                        op["causes"].append((code, c))
                op["rows"].append((code, norm(r[4])))
        elif cap.startswith("Headers supported"):
            code = re.search(r"the (\d{3}) Response", cap)
            for r in body:
                if code and len(r) >= 5 and r[0] != "Name":
                    op["headers"].append((int(code[1]), r[0], r[2]))
                    op["rows"].append((("hdr", int(code[1]), r[0]), norm(r[4])))
    return op


def main():
    reqs, files = requirements()
    by_clause = {}
    for rid, s in reqs.items():
        by_clause.setdefault(rid.rsplit("-", 1)[0][len("REQ-29518-"):], []).append((rid, s))
    out = ["""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.518: resources, methods and notifications of the Namf APIs (clause 6)

Generated by `tools/gen_ts29518_api.py` from the specification tables. Do not
edit by hand. One `Operation` per method, custom operation or notification
clause; `resource*` declarations describe the resource URIs.
-/

namespace FiveGLean.TS29518.Api

open FiveGLean.Spec

/-- Tables of one operation: data types, status codes, causes and headers. -/
structure Operation where
  method : String
  request : List String := []
  responses : List (String × Nat) := []
  causes : List (Nat × String) := []
  /-- Response headers as (status, name, presence). -/
  headers : List (Nat × String × String) := []
  /-- Query parameters as (name, presence). -/
  query : List (String × String) := []
  deriving Repr

/-- Causes that the operation lists for a status code. -/
def Operation.causesFor (op : Operation) (status : Nat) : List String :=
  (op.causes.filter (·.1 == status)).map (·.2)

/-- Whether the operation lists the status code. -/
def Operation.answers (op : Operation) (status : Nat) : Bool :=
  op.responses.any (·.2 == status)

/-- Whether the operation defines a response header for a status code. -/
def Operation.hasHeader (op : Operation) (status : Nat) (name : String) : Bool :=
  op.headers.any fun h => h.1 == status && h.2.1 == name

/-- A resource of an API: URI suffix after the API URI and URI variables. -/
structure Resource where
  uri : String
  variables : List String
  deriving Repr
"""]
    left = []
    for cid, items in by_clause.items():
        text = (RAW / files[cid]).read_text(encoding="utf-8")
        op = parse(cid, text)
        remaining = dict(items)
        name = ident(cid)

        def emit(ids, body):
            for k in range(0, len(ids), 4):
                chunk = ids[k:k + 4]
                attr = "@[req " + " ".join(q(i) for i in chunk) + "]\n"
                yield attr, chunk

        if op["method"] and (op["responses"] or op["request"]):
            struct = [r for r, s in items if re.search(r"shall support the (request|URI query|response)", s)]
            struct = struct[:4]
            attr = ("@[req " + " ".join(q(i) for i in struct) + "]\n") if struct else ""
            for i in struct:
                remaining.pop(i)
            out.append(
                f"/-- Operation tables of clause {cid}. -/\n{attr}def {name} : Operation :=\n"
                f"  {{ method := {q(op['method'])},\n"
                f"    request := {lst(q(x) for x in op['request'])},\n"
                f"    responses := {lst(f'({q(t)}, {c})' for t, c in op['responses'])},\n"
                f"    causes := {lst(f'({c}, {q(n)})' for c, n in op['causes'])},\n"
                f"    headers := {lst(f'({c}, {q(n)}, {q(p)})' for c, n, p in op['headers'])},\n"
                f"    query := {lst(f'({q(n)}, {q(p)})' for n, p in op['query'])} }}\n")
            # sentences found in a response or header description
            groups = {}
            for rid, s in list(remaining.items()):
                for key, desc in op["rows"]:
                    if norm(s) in desc:
                        groups.setdefault(key, []).append(rid)
                        remaining.pop(rid)
                        break
            for k, (key, ids) in enumerate(groups.items()):
                for j, (attr, chunk) in enumerate(emit(ids, None)):
                    tag = f"{name}_s{k}_{j}"
                    if isinstance(key, tuple):
                        _, code, hdr = key
                        out.append(f"/-- Header `{hdr}` of the {code} answer. -/\n{attr}theorem {tag} :\n"
                                   f"    {name}.hasHeader {code} {q(hdr)} = true := by decide\n")
                    else:
                        causes = [n for c, n in op["causes"] if c == key]
                        out.append(f"/-- The {key} answer and its causes. -/\n{attr}theorem {tag} :\n"
                                   f"    {name}.answers {key} = true ∧ {name}.causesFor {key} = "
                                   f"{lst(q(x) for x in causes)} := by decide\n")
        var_reqs = [r for r, s in remaining.items() if "resource URI variables" in s
                    or "callback URI variables" in s]
        if var_reqs:
            uri = re.search(r"URI:\s*\**\s*\{(\w+)\}([^\s*]*)", text.replace("\\", ""))
            vars_ = []
            for cap, rows in tables(text):
                if "URI variables" in cap:
                    vars_ = [r[0] for r in rows[1:] if r and r[0] != "Name"]
            suffix = ""
            if uri and uri[1] == "apiRoot":
                suffix = re.sub(r"^/[\w-]+/<apiVersion>", "", uri[2])
            elif uri:
                suffix = "{" + uri[1] + "}" + uri[2]
            attr = "@[req " + " ".join(q(i) for i in var_reqs[:4]) + "]\n"
            for i in var_reqs[:4]:
                remaining.pop(i)
            out.append(f"/-- Resource of clause {cid}. -/\n{attr}def resource_{name} : Resource :=\n"
                       f"  {{ uri := {q(suffix)}, variables := {lst(q(x) for x in vars_)} }}\n")
        left += [(r, s) for r, s in remaining.items()]
    out.append("end FiveGLean.TS29518.Api\n")
    OUT.write_text(fix("29.518", "\n".join(out)), encoding="utf-8")
    for r, s in left:
        print(r[10:], s[:150])
    print(len(reqs) - len(left), "linked,", len(left), "left for ApiBehaviour.lean")


if __name__ == "__main__":
    main()
