#!/usr/bin/env python3
"""Generate FiveGLean/TS29520/Api.lean and DataTypes.lean.

Api.lean holds, for each of the ten Nnwdaf APIs of clause 5, the API
description (name, application errors, features), its resources and methods
(from the specification tables) and the rules common to all 3GPP service based
APIs. Sentences are recognised at generation time from raw/29/29520; no
specification text is written. DataTypes.lean holds the attribute tables of the
data types. Sentences on individual attributes are in
tools/ts29520_rules/data*.txt (see gen_ts29520.py).

Usage: python3 -I tools/gen_ts29520_api.py
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402
import gen_ts29518_api as g  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29520"
MOD = ROOT / "FiveGLean" / "TS29520"
HEADER = """/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
"""
NAMES = ["EventsSubscription", "AnalyticsInfo", "DataManagement", "MLModelProvision",
         "MLModelTraining", "MLModelMonitor", "RoamingData", "RoamingAnalytics",
         "VFLTraining", "VFLInference"]
IDENT = ["eventsSubscription", "analyticsInfo", "dataManagement", "mlModelProvision",
         "mlModelTraining", "mlModelMonitor", "roamingData", "roamingAnalytics",
         "vflTraining", "vflInference"]


def q(s):
    return '"' + s.replace('"', "'") + '"'


def sentences():
    """{clause: [(n, sentence)]} in the order of the requirement ids."""
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    cap = {}
    real = e.hashlib.sha256

    def spy(b):
        h = real(b)
        cap[h.hexdigest()] = b.decode()
        return h

    e.hashlib.sha256 = spy
    _, reqs = e.process_ts(RAW, recover=False)
    e.hashlib.sha256 = real
    out = {}
    for r in reqs:
        out.setdefault(r["clause"], []).append((r["n"], cap[r["sha256"]]))
    return out, {c["clause"]: c["file"] for c in meta["clauses"]}


class Out:
    def __init__(self):
        self.decls, self.used = [], {}

    def add(self, clause, nums, name, kind, body, doc=None):
        for k in range(0, len(nums), 4):
            part = nums[k:k + 4]
            ids = " ".join(f'"REQ-29520-{clause}-{n:03d}"' for n in part)
            i = self.used.get(name, 0)
            self.used[name] = i + 1
            nm = name if i == 0 else f"{name}_{i}"
            d = f"/-- {doc} -/\n" if doc else ""
            self.decls.append(f"{d}@[req {ids}]\n{kind} {nm} {body}")


def table_rows(path, caption):
    if not path.exists():
        return []
    for cap, rows in g.tables(path.read_text(encoding="utf-8")):
        if caption in cap:
            return [r for r in rows[1:] if len(r) > 1 and not r[0].startswith("NOTE")
                    and r[0].strip("*") not in ("", "n/a")]
    return []


def clause_key(cid):
    return [(0, int(x)) if x.isdigit() else (1, x) for x in cid.split(".")]


def main():
    sents, files = sentences()
    out = Out()
    errors_of, unmatched = {}, []
    for i, (name, api) in enumerate(zip(NAMES, IDENT), 1):
        errs = []
        for r in table_rows(RAW / f"5.{i}.7.3.md", "Application errors"):
            code = re.match(r"\d{3}", r[1])
            if code:
                errs.append((r[0].split()[0], int(code[0]), e.normalise(r[2]) if len(r) > 2 else ""))
        errors_of[i] = errs
        feats = [(int(r[0]), r[1].split()[0]) for r in table_rows(RAW / f"5.{i}.8.md", "Supported Features")
                 if r[0].isdigit()]
        el = ", ".join(f"⟨{q(c)}, {s}, false, false, false⟩" for c, s, _ in errs)
        fl = ", ".join(f"({n}, {q(f)}, false)" for n, f in feats)
        out.decls.append(f"/-- `Nnwdaf_{name}`: name, application errors (Table 5.{i}.7.3-1) and features\n"
                         f"(Table 5.{i}.8-1). -/\ndef {api} : ApiDef :=\n"
                         f"  {{ apiName := \"nnwdaf-{name.lower()}\",\n    errors := [{el}],\n    features := [{fl}] }}")

        for cid in sorted((c for c in sents if c == f"5.{i}" or c.startswith(f"5.{i}.")), key=clause_key):
            tail = cid.split(".")[2:]
            nums = [n for n, _ in sents[cid]]
            text = dict(sents[cid])
            c = cid.replace(".", "_")
            path = RAW / files[cid]
            if tail == ["1"]:
                a = [n for n in nums if re.search(r"shall use the|API URI of|shall be \"", text[n])]
                out.add(cid, a, f"{api}_uri", "theorem",
                        f"(root : String) :\n    apiUri root {api} = root ++ \"/\" ++ {q('nnwdaf-' + name.lower())} ++ \"/\" ++ \"v1\" := rfl")
                out.add(cid, [n for n in nums if n not in a], f"{api}_resourceStructure", "theorem",
                        f"(root suffix : String) :\n    resourceUri root {api} suffix = apiUri root {api} ++ suffix := rfl")
            elif tail == ["2", "1"]:
                out.add(cid, nums, f"{api}_httpOk", "def", ": HttpBinding → Bool := httpOk")
            elif tail == ["2", "2", "2"]:
                out.add(cid, nums, f"{api}_media", "theorem",
                        "(patch : Bool) :\n    (bodyContentType true patch).mime = \"application/problem+json\" ∧\n"
                        "      (bodyContentType false false).mime = \"application/json\" := by\n"
                        "  cases patch <;> exact ⟨rfl, rfl⟩")
            elif tail == ["2", "3"]:
                out.add(cid, nums, f"{api}_headersOk", "def",
                        "(mandatory supported : List String) : Bool :=\n  mandatory.all supported.contains")
            elif tail and tail[0] == "6":
                if tail[1:] == ["3", "2"]:
                    rows = table_rows(path, "Simple data types")
                    out.add(cid, nums, f"{api}_simpleTypes", "def",
                            f": List String :=\n  [{', '.join(q(r[0]) for r in rows)}]")
                # other sentences of clause 5.x.6 are rule files
            elif tail == ["7", "1"]:
                out.add(cid, nums, f"{api}_statusOf", "def",
                        f"(cause : String) : Option Nat :=\n  errorStatus {api} cause")
            elif tail == ["7", "3"]:
                for n in nums:
                    s = text[n]
                    hit = [x for x in errs if s.rstrip(".;") in x[2]]
                    if "invalidParams" in s:
                        out.add(cid, [n], f"{api}_reportsInvalidParams", "def",
                                "(invalidParams unmet : List String) : Bool :=\n  unmet.all invalidParams.contains")
                    elif hit:
                        cause, status, _ = hit[0]
                        out.add(cid, [n], f"{api}_{cause}", "theorem",
                                f": errorStatus {api} {q(cause)} = some {status} := by decide")
                    else:
                        unmatched.append((cid, n))
            elif tail in (["8"],):
                out.add(cid, nums, f"{api}_negotiate", "def",
                        "(consumer producer : List Nat) : List Nat :=\n  FiveGLean.TS29500.negotiate consumer producer")
            elif tail == ["9"]:
                out.add(cid, nums, f"{api}_accessOk", "def",
                        "(oauth2Used tokenFromNrf : Bool) : Bool :=\n  !oauth2Used || tokenFromNrf")
            elif tail == ["5", "1"]:
                out.add(cid, nums, f"{api}_notificationsOk", "def",
                        "(ts29500Ok ts29501Ok : Bool) : Bool := ts29500Ok && ts29501Ok")
            else:
                # resources, methods, custom operations and notification operations
                op = g.parse(cid, path.read_text(encoding="utf-8"))
                title = path.read_text(encoding="utf-8")
                supports, rest = [], []
                for n in nums:
                    s = text[n]
                    if re.search(r"shall (support|be used with) the|shall be used with|shall support the request", s):
                        supports.append(n)
                    else:
                        rest.append(n)
                meth = op["method"] or {"GET": "get", "PUT": "put", "POST": "post", "PATCH": "patch",
                                        "DELETE": "delete"}.get(tail[-1], "")
                variables = [r[0] for r in table_rows(path, "Resource URI variables")]
                variables += [r[0] for r in table_rows(path, "Callback URI variables")]
                if "Resource URI variables" in title or "URI variables" in title and not op["responses"]:
                    out.add(cid, supports, f"{api}_variables_{c}", "def",
                            f": List String :=\n  [{', '.join(q(v) for v in variables)}]")
                else:
                    resp = ", ".join(f"({q(a)}, {b})" for a, b in op["responses"])
                    query = ", ".join(f"({q(a)}, {q(b)})" for a, b in op["query"])
                    out.add(cid, supports, f"{api}_op_{c}", "def",
                            f": Operation :=\n  {{ method := {q(meth)}, request := [{', '.join(q(x) for x in op['request'])}],\n"
                            f"    responses := [{resp}], query := [{query}] }}")
                for n in rest:
                    s = text[n]
                    if "set as described" in s:
                        out.add(cid, [n], f"{api}_resource_{c}", "def",
                                f"(apiRoot suffix : String) : String :=\n  resourceUri apiRoot {api} suffix")
                    elif "feature negotiation" in s:
                        out.add(cid, [n], f"{api}_suppFeatPresent", "def",
                                "(negotiationNeeded present : Bool) : Bool := !negotiationNeeded || present")
                    elif "204 No Content" in s:
                        out.add(cid, [n], f"{api}_noData_{c}", "def",
                                "(dataExists : Bool) : Nat := if dataExists then 200 else 204")
                    elif "alternative URI" in s or "Location header" in s:
                        out.add(cid, [n], f"{api}_redirectOk_{c}", "def",
                                "(status : Nat) (location : Option String) : Bool :=\n"
                                "  !(status == 307 || status == 308) || location.isSome")
                    else:
                        unmatched.append((cid, n))
    src = HEADER + """import FiveGLean.Core.Spec
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29518.ApiCommon

/-!
# TS 29.520: the ten Nnwdaf APIs (clause 5)

Generated by `tools/gen_ts29520_api.py` from the specification tables. Do not
edit by hand. The conventions common to 3GPP service based APIs are those
already formalized for the Namf APIs (`FiveGLean.TS29518.Api`).
-/

namespace FiveGLean.TS29520.Api

open FiveGLean.Spec FiveGLean.TS29518.Api

/-- Data types, status codes and query parameters of one operation. -/
structure Operation where
  method : String
  request : List String := []
  responses : List (String × Nat) := []
  /-- Query parameters as (name, presence). -/
  query : List (String × String) := []
  deriving Repr

/-- The status code of an application error of an API. -/
def errorStatus (d : ApiDef) (cause : String) : Option Nat :=
  (d.errors.find? (·.cause == cause)).map (·.statusCode)

""" + "\n\n".join(out.decls) + "\n\nend FiveGLean.TS29520.Api\n"
    (MOD / "Api.lean").write_text(src, encoding="utf-8")
    types(files)
    if unmatched:
        print("unmatched:", unmatched)


def types(files):
    decls, seen = [], set()
    for cid in sorted(files, key=clause_key):
        if not re.match(r"5\.\d+\.6\.2\.", cid):
            continue
        for cap, rows in g.tables((RAW / files[cid]).read_text(encoding="utf-8")):
            m = re.match(r"Definition of type\W+(\w+)", cap)
            if not m:
                continue
            attrs = [(r[0], re.sub(r"\s+", " ", r[1]), r[2], r[3]) for r in rows[1:]
                     if len(r) >= 5 and re.fullmatch(r"[\w\-]+", r[0])
                     and r[2] in ("M", "C", "O")]
            if not attrs:
                continue
            name = f"T{cid.split('.')[1]}_{m[1]}"
            if name in seen:
                continue
            seen.add(name)
            body = ",\n   ".join(f"⟨{q(a)}, {q(b)}, {q(c)}, {q(d)}⟩" for a, b, c, d in attrs)
            decls.append(f"/-- `{m[1]}`, clause {cid}. -/\ndef {name} : List Attr :=\n  [{body}]")
    src = HEADER + """import FiveGLean.TS29520.Rules

/-!
# TS 29.520: attribute tables of the API data types (clause 5)

Generated by `tools/gen_ts29520_api.py`. Do not edit by hand.
-/

namespace FiveGLean.TS29520.Types

""" + "\n\n".join(decls) + "\n\nend FiveGLean.TS29520.Types\n"
    (MOD / "DataTypes.lean").write_text(src, encoding="utf-8")
    print(len(decls), "types")


if __name__ == "__main__":
    main()
