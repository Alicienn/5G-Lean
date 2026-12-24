#!/usr/bin/env python3
"""Generate FiveGLean/TS29505/Ops*.lean from the resource clauses of TS 29.505 (URI variables,
methods, query parameters, request bodies, response bodies, headers and application errors).

Only identifiers of the specification tables are copied, never sentence text.
Run after fetch_specs.py, convert_specs.py and extract_reqs.py for 29.505.
Usage: python3 -I tools/gen_ts29505_resources.py
"""
import hashlib
import json
import re
import sys
from pathlib import Path

from bs4 import BeautifulSoup

sys.path.insert(0, str(Path(__file__).resolve().parent))
from openapi_fixes import fix  # noqa: E402
import extract_reqs as e  # noqa: E402
from gen_ts29519_resources import body, camel, clean, llist, lq, presence, tables  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw/29/29505"
OUT = ROOT / "FiveGLean/TS29505"

# Output files and the first resource clause number of each.
PARTS = [("OpsSubscriber", "5.2.2 to 5.2.15", 2, 15),
         ("OpsSubscriptions", "5.2.16 to 5.2.21", 16, 21),
         ("OpsData", "5.2.22 to 5.2.40", 22, 40),
         ("OpsServices", "5.2.41 to 5.2.62", 41, 62)]

# Clause 5.2.31.3.4 of the conversion also holds the PATCH of the AMF group subscription info
# (clause 5.2.19C.3.4, whose heading is missing in the document), see AMB-2950506.
SPLIT = "5.2.31.3.4"

# Resource URIs of clause 5.2 that differ from the overview table and the OpenAPI file, see
# AMB-2950504.
URI_FIXES = {"lcs-susbscription-data": "lcs-subscription-data", "{serving-plmn-id}": "{servingPlmnId}"}


def requirement_texts():
    """Requirement id -> sentence, from the converted clauses (never written to the output)."""
    store = {}
    orig = hashlib.sha256

    def sha(b):
        h = orig(b)
        store[h.hexdigest()] = b.decode()
        return h

    e.hashlib.sha256 = sha
    _, reqs = e.process_ts(RAW)
    e.hashlib.sha256 = orig
    return {r["id"]: store[r["sha256"]] for r in reqs}


def norm(s):
    return re.sub(r"\s+", " ", e.normalise(s)).strip().rstrip(".")


def codes(cell):
    m = re.match(r"(\d{3})", cell.strip())
    return int(m[1]) if m else None


def cause_names(desc):
    """Application error names listed or quoted in a response description."""
    out = []
    for m in re.finditer(r"(?<![\w-])([A-Z][A-Z0-9]+(?:_[A-Z0-9]+)+)(?![\w-])", desc):
        if m[1] not in out:
            out.append(m[1])
    return out


def response_rows(rows):
    out = []
    previous = ""
    for r in rows[1:]:
        # a data type cell spanning several rows is missing in the following rows
        if len(r) >= 3 and codes(r[2]) is not None and (len(r) < 4 or codes(r[3]) is None):
            r = [previous] + r
        if r:
            previous = r[0]
        if len(r) >= 4 and codes(r[3]) is not None:
            ty = "" if r[0].lower() in ("n/a", "") else r[0]
            out.append({"type": ty, "p": r[1], "card": r[2], "code": codes(r[3]),
                        "desc": r[4] if len(r) > 4 else ""})
    return out


def parse_method(text):
    """Table groups of a method clause; a second query table starts a second group."""
    groups = []
    for tid, cap, rows in tables(text):
        low = cap.lower()
        if "query" in low or not groups:
            groups.append({"query": [], "req": [], "reqempty": False, "resp": [], "hdr": []})
        g = groups[-1]
        hdr = rows[0] if rows else []
        if "query" in low:
            g["query"] += body(rows)
        elif "request body" in low:
            g["req"] += body(rows)
            g["reqempty"] = any(len(r) >= 4 and "shall be empty" in r[3] for r in rows)
        elif "response body" in low or (len(hdr) >= 4 and "code" in hdr[3].lower()):
            g["resp"] += response_rows(rows)
        elif "header" in low:
            code = re.search(r"\b(\d{3})\b", cap)
            g["hdr"] += [(r[0], int(code[1]) if code else 0, r) for r in body(rows)]
        else:
            print(f"unclassified table {tid}: {cap}", file=sys.stderr)
    return groups or [{"query": [], "req": [], "reqempty": False, "resp": [], "hdr": []}]


def operation_lean(name, resource, method, g):
    q = [f"⟨{lq(r[0])}, {lq(r[1])}, {presence(r[2])}, {lq(r[3])}⟩" for r in g["query"]]
    b = [f"⟨{lq(r[0])}, {presence(r[1])}, {lq(r[2] if len(r) > 2 else '')}⟩" for r in g["req"]]
    rs = [f"⟨{r['code']}, {lq(r['type'])}, {presence(r['p'])}, {lq(r['card'])}⟩" for r in g["resp"]]
    h = [f"⟨{lq(n)}, {c}, {presence(r[2])}⟩" for n, c, r in g["hdr"] if len(r) > 2]
    return (f"def {name} : Operation where\n  resource := {resource}\n  method := .{method.lower()}\n"
            f"  query := {llist(q)}\n  requestBody := {llist(b)}\n  responses := {llist(rs)}\n"
            f"  headers := {llist(h)}\n")


class Gen:
    def __init__(self):
        self.index = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
        self.titles = {c["clause"]: c["title"] for c in self.index["clauses"]}
        self.files = {c["clause"]: c["file"] for c in self.index["clauses"]}
        self.texts = requirement_texts()
        reqs = json.loads((ROOT / "build/requirements.json").read_text(encoding="utf-8"))
        self.by_clause = {}
        for r in reqs:
            if r["ts"] == "29.505":
                self.by_clause.setdefault(r["clause"], []).append(r["id"])
        self.linked = set()
        self.causes = []

    def attr(self, ids):
        self.linked.update(ids)
        return "@[req " + " ".join(lq(i) for i in ids) + "]\n" if ids else ""

    def read(self, clause):
        return (RAW / self.files[clause]).read_text(encoding="utf-8")

    def resources(self):
        out = []
        for c, title in self.titles.items():
            if re.fullmatch(r"5\.2\.\d+[A-Z]?", c) and title.startswith("Resource:"):
                out.append((c, title.split(":", 1)[1].strip()))
        return out

    def methods(self, rc):
        pat = re.escape(rc) + r"\.3\.\d+[A-Z]?"
        mcs = [c for c in self.titles if re.fullmatch(pat, c)]
        if mcs:
            return [(c, self.titles[c].split()[0]) for c in mcs]
        flat = rc + ".3"
        if flat in self.titles and any("query" in cap.lower() for _, cap, _ in tables(self.read(flat))):
            return [(flat, "GET")]
        return []

    def resource_def(self, rc, title, name):
        dc = rc + ".2"
        if dc not in self.titles or "Resource URI" not in self.read(dc):
            dc = next(c for c in self.titles
                      if c.startswith(rc + ".") and "Resource URI" in self.read(c))
        text = self.read(dc)
        uri = re.search(r"Resource URI:?\**:?\s*(.+)", text)
        uri = clean(uri[1]).replace(" ", "").replace("&lt;", "<").replace("&gt;", ">")
        uri = re.sub(r"^.*?<apiVersion>", "", uri)
        for wrong, right in URI_FIXES.items():
            uri = uri.replace(wrong, right)
        uvars = []
        for _, cap, rows in tables(text):
            if "variable" in cap.lower():
                uvars += [r[0] for r in body(rows)]
        ids = [i for i in self.by_clause.get(dc, []) if "URI variables" in self.texts[i]]
        return (f"/-- Resource {title} (clause {rc}). -/\n" + self.attr(ids) +
                f"def {name} : Resource where\n  uri := {lq(uri)}\n"
                f"  uriVars := [{', '.join(lq(v) for v in uvars)}]\n")

    def theorems(self, name, mc, method, g, ids, first_group):
        """The theorems and data that the sentences of a method clause and of its tables state."""
        out, causes = [], []
        for r in g["resp"]:
            names = cause_names(r["desc"])
            if names:
                causes.append((r["code"], names))
                self.causes += [(r["code"], n) for n in names]
        if causes:
            pairs = [f"({code}, [{', '.join(lq(n) for n in ns)}])" for code, ns in causes]
        success = {}
        flags = {"fields": [], "empty_req": [], "location": [], "cause": [], "mna": [], "names": [],
                 "rest": []}
        for i in ids:
            t = self.texts[i]
            if "query parameters specified" in t or "request data structures specified" in t:
                continue
            if "request body shall be empty" in t:
                flags["empty_req"].append(i)
            elif re.search(r'fields.{0,4}query parameter shall be included', t):
                flags["fields"].append(i)
            elif '"Location" HTTP header' in t:
                flags["location"].append(i)
            elif "MODIFICATION_NOT_ALLOWED" in t or "invalidParams" in t or \
                    "cause attribute may be used to convey" in t:
                flags["mna"].append(i)
            elif '"cause" attribute may be used' in t:
                flags["cause"].append(i)
            elif re.match(r"[A-Z0-9]+(_[A-Z0-9]+)+(,|$)", t):
                flags["names"].append(i)
            else:
                row = next((r for r in g["resp"] if norm(t) and norm(t) in norm(r["desc"])), None)
                if row is not None and re.search(r"(?i)success|response code of|be returned|PatchReport", t):
                    success.setdefault((row["code"], row["type"]), []).append(i)
                elif re.search(r"(?i)^upon success", t) or re.search(r"(?i)an empty response shall", t):
                    want = 204 if "empty" in t else None
                    row = next((r for r in g["resp"] if r["code"] == want or
                                (want is None and r["code"] in (200, 201))), None)
                    if row:
                        success.setdefault((row["code"], row["type"]), []).append(i)
                    else:
                        flags["rest"].append(i)
                else:
                    flags["rest"].append(i)
        for (code, ty), sids in success.items():
            for k in range(0, len(sids), 4):
                sfx = "" if k == 0 else str(k // 4 + 1)
                out.append(f"/-- {method} answers {code} with `{ty or 'no content'}` (clause {mc}). -/\n"
                           + self.attr(sids[k:k + 4]) +
                           f"theorem {name}_answers{code}{camel(ty)[:1].upper() + camel(ty)[1:]}{sfx} :\n"
                           f"    {name}.responseAllowed {code} {lq(ty)} = true := by decide\n")
        if flags["empty_req"]:
            out.append(f"/-- The {method} request has no body (clause {mc}). -/\n" +
                       self.attr(flags["empty_req"][:4]) +
                       f"theorem {name}_noBody : {name}.requestBody = [] := by rfl\n")
        if flags["fields"]:
            out.append(f"/-- A subset of the resource is asked with `fields` (clause {mc}). -/\n" +
                       self.attr(flags["fields"][:4]) +
                       f"theorem {name}_fields : ({name}.query.any fun p => p.name == \"fields\" && "
                       f"p.presence == .conditional) = true := by decide\n")
        if flags["location"]:
            out.append(f"/-- The created resource is located by a header (clause {mc}). -/\n" +
                       self.attr(flags["location"][:4]) +
                       f"theorem {name}_location : ({name}.responses.any fun r => r.status == 201) = true "
                       f":= by decide\n")
        if causes:
            cids = flags["cause"]
            out.append(f"/-- Application errors of {method} per status code (clause {mc}). -/\n" +
                       self.attr(cids[:4]) +
                       f"def {name}Causes : List (Nat × List String) :=\n  [{', '.join(pairs)}]\n")
            out.append(f"/-- Every application error of {method} goes with a status that the method "
                       f"lists (clause {mc}). -/\n"
                       f"theorem {name}_causes_listed : ∀ c ∈ {name}Causes,\n"
                       f"    ({name}.responses.any fun r => r.status == c.1) = true := by decide\n")
        elif flags["cause"]:
            flags["rest"] += flags["cause"]
        if flags["names"]:
            listed = {n for _, ns in causes for n in ns}
            named = [(i, re.match(r"[A-Z0-9_]+", self.texts[i])[0]) for i in flags["names"]]
            flags["rest"] += [i for i, n in named if n not in listed]
            named = [(i, n) for i, n in named if n in listed]
            for k in range(0, len(named), 4):
                sfx = "" if k == 0 else str(k // 4 + 1)
                chunk = named[k:k + 4]
                out.append(f"/-- Application errors that {method} lists by name (clause {mc}). -/\n" +
                           self.attr([i for i, _ in chunk]) +
                           f"theorem {name}_listsCauses{sfx} : ∀ n ∈ [{', '.join(lq(n) for _, n in chunk)}],\n"
                           f"    n ∈ {name}Causes.flatMap (·.2) := by decide\n")
        if flags["mna"]:
            code = next((c for c, ns in causes if "MODIFICATION_NOT_ALLOWED" in ns), None)
            if code is None:
                flags["rest"] += flags["mna"]
            else:
                for k in range(0, len(flags["mna"]), 4):
                    sfx = "" if k == 0 else str(k // 4 + 1)
                    out.append(f"/-- A refused modification of {method}: {code} with the refused "
                               f"attributes (clause {mc}). -/\n" +
                               self.attr(flags["mna"][k:k + 4]) +
                               f"theorem {name}_notModifiable{sfx} (allowed : String → Bool) "
                               f"(doc : Doc) (items : List PatchItem)\n"
                               f"    (h : ¬ ∀ i ∈ items, allowed i.path = true) :\n"
                               f"    patchDoc allowed doc items = (doc, .rejected (refused allowed items)) ∧\n"
                               f"      (patchStatus (patchDoc allowed doc items).2 = {code}) ∧\n"
                               f"      {name}Causes.lookup {code} = some [{', '.join(lq(n) for c, ns in causes if c == code for n in ns)}] :=\n"
                               f"  ⟨patchDoc_refused allowed doc items h,\n"
                               f"    by rw [patchDoc_refused allowed doc items h]; rfl, by rfl⟩\n")
        return out, flags["rest"]

    def overview(self, parts):
        """Overview.lean: the resource and method table of clause 5.2.1 and all causes."""
        soup = BeautifulSoup(self.read("5.2.1"), "html.parser")
        rows, uri = [], None
        for tr in soup.find_all("tr"):
            cells = [clean(c.get_text(" ")) for c in tr.find_all(["td", "th"])]
            uri = next((c.replace(" ", "") for c in cells if c.startswith("/subscription-data")), uri)
            method = next((c for c in cells if c in ("GET", "PUT", "PATCH", "POST", "DELETE")), None)
            if uri and method and (uri, method) not in rows:
                rows.append((uri, method))
        causes = sorted(set(self.causes))
        pairs = [f"({lq(u)}, .{m.lower()})" for u, m in rows]
        chunks = [pairs[i:i + 25] for i in range(0, len(pairs), 25)]
        out = ["""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
Generated by tools/gen_ts29505_resources.py. Do not edit by hand.
-/
""" + "".join(f"import FiveGLean.TS29505.{p}\n" for p in parts) + """
/-!
# TS 29.505 clause 5.2.1: the overview of the resources and methods, and the application errors
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29501 (Method)
open FiveGLean.TS29519 (Operation)
"""]
        for i, ch in enumerate(chunks):
            out.append(f"/-- Rows of table 5.2.1-1, part {i + 1}. -/\n"
                       f"def overview{i + 1} : List (String × Method) :=\n  {llist(ch, '  ')}\n")
        names = " ++ ".join(f"overview{i + 1}" for i in range(len(chunks)))
        out.append("/-- The resources and methods of table 5.2.1-1. -/\n"
                   f"def overview : List (String × Method) :=\n  {names}\n")
        ops = " ++ ".join(f"operations{p[3:]}" for p in parts)
        out.append("/-- All the operations of clause 5.2. -/\n"
                   f"def allOperations : List Operation :=\n  {ops}\n")
        out.append("/-- The application errors that the response tables list, with their status. -/\n"
                   "def allCauses : List (Nat × String) :=\n  " +
                   llist([f"({c}, {lq(n)})" for c, n in causes], "  ") + "\n")
        out.append("end FiveGLean.TS29505\n")
        (OUT / "Overview.lean").write_text("\n".join(out), encoding="utf-8")

    def run(self):
        report, all_res, all_ops = [], [], []
        parts = {p[0]: ([], [], []) for p in PARTS}
        resources = self.resources()
        # identifiers cannot start with a digit
        names = {rc: re.sub(r"^5[gG]?", lambda m: "fiveG" if len(m[0]) == 2 else "five", camel(title))
                 for rc, title in resources}
        for rc, title in resources:
            number = int(re.match(r"5\.2\.(\d+)", rc)[1])
            part = next(p[0] for p in PARTS if p[2] <= number <= p[3])
            out, res, ops = parts[part]
            rname = names[rc]
            out.append(self.resource_def(rc, title, rname))
            res.append(rname)
            for mc, method in self.methods(rc):
                groups = parse_method(self.read(mc))
                ids = self.by_clause.get(mc, [])
                if mc == "5.2.61.3":
                    ids = self.by_clause.get(mc, [])
                for k, g in enumerate(groups):
                    name = rname + method.capitalize() + ("Variant" if k else "")
                    target, gids, gclause = rname, ids, mc
                    sink, sink_ops = out, ops
                    if mc == SPLIT and len(groups) == 2:
                        gids = ids[:3] if k == 0 else ids[3:]
                        if k == 0:
                            target = names["5.2.19C"]
                            name = target + "Patch"
                            gclause = "5.2.19C.3.4"
                            sink, _, sink_ops = parts["OpsSubscriptions"]
                        else:
                            name = rname + method.capitalize()
                    base = [i for i in gids if "query parameters specified" in self.texts[i]
                            or "request data structures specified" in self.texts[i]]
                    if len(groups) > 1 and mc != SPLIT:
                        base = base[2 * k:2 * k + 2]
                        gids = [i for i in gids if i in base or k == 0]
                    if not g["resp"]:
                        report.append(f"no response rows in {mc} ({name})")
                    amb = " See AMB-2950506." if mc == SPLIT else ""
                    shown = "AmfGroupSubscriptionInfo" if sink is not out else title
                    sink.append(f"/-- {method} on {shown} (clause {gclause}).{amb} -/\n" +
                                self.attr(base[:4]) + operation_lean(name, target, method, g))
                    sink_ops.append(name)
                    extra, rest = self.theorems(name, gclause, method, g, gids, k == 0)
                    sink += extra
        for part, clauses, _, _ in PARTS:
            out, res, ops = parts[part]
            header = f"""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
Generated by tools/gen_ts29505_resources.py. Do not edit by hand.
-/
import FiveGLean.TS29505.Common

/-!
# TS 29.505 clauses {clauses}: resources and methods of the subscription data
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29501 (Method)
open FiveGLean.TS29519 (Resource Operation)
"""
            tail = [f"/-- The resources of clauses {clauses}, in the order of the specification. -/\n"
                    f"def resources{part[3:]} : List Resource :=\n  {llist(res, '  ')}\n",
                    f"/-- The operations of clauses {clauses}, in the order of the specification. -/\n"
                    f"def operations{part[3:]} : List Operation :=\n  {llist(ops, '  ')}\n",
                    "end FiveGLean.TS29505\n"]
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / f"{part}.lean").write_text(fix("29.505", header + "\n" + "\n".join(out + tail)),
                                             encoding="utf-8")
            all_res += res
            all_ops += ops
            print(part, len(res), "resources", len(ops), "operations")
        self.overview([part[0] for part in PARTS])
        print("\n".join(report), file=sys.stderr)
        todo = [i for c, ids in self.by_clause.items() for i in ids
                if i not in self.linked and c.startswith("5.2.")]
        print(len(all_res), "resources,", len(all_ops), "operations,", len(self.linked), "ids linked,",
              len(todo), "clause 5.2 ids left")
        (ROOT / "build/ts29505_todo.txt").write_text(
            "".join(f"{i[10:]} {self.texts[i]}\n" for i in todo), encoding="utf-8")


if __name__ == "__main__":
    Gen().run()
