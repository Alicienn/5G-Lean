#!/usr/bin/env python3
"""Generate FiveGLean/TS29519/{PolicyOps,ApplicationOps,ExposureOps}.lean from the resource clauses of
TS 29.519 (URI variables, methods, query parameters, request bodies, response bodies and headers).

Only identifiers of the specification tables are copied, never sentence text.
Run after fetch_specs.py, convert_specs.py and extract_reqs.py for 29.519.
Usage: python3 -I tools/gen_ts29519_resources.py
"""
import hashlib
import json
import re
import sys
from pathlib import Path

from bs4 import BeautifulSoup

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw/29/29519"
OUT = ROOT / "FiveGLean/TS29519"

# Some captions carry a stray full stop before the colon ("Table 5.2.25.3.3-1.:").
CAPTION = re.compile(r"^\**Table\s+([\w.]+?)\s*-\s*([\w]+)\.?\s*:\s*(.*)$")


def clean(s):
    s = s.replace("\\", "").replace("*", "").replace("\u00a0", " ")
    return re.sub(r"\s+", " ", s).strip()


def tables(text):
    """Yield (table id, caption, rows) for every captioned table; a row is a list of cells."""
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        m = CAPTION.match(lines[i].strip())
        if not m:
            i += 1
            continue
        tid, cap = f"{m[1]}-{m[2]}", clean(m[3])
        i += 1
        while i < len(lines) and not lines[i].strip():
            i += 1
        if i >= len(lines):
            break
        rows = []
        if lines[i].startswith("<table"):
            buf = []
            while i < len(lines):
                buf.append(lines[i])
                i += 1
                if buf[-1].startswith("</table>"):
                    break
            for tr in BeautifulSoup("\n".join(buf), "html.parser").find_all("tr"):
                cells = tr.find_all(["td", "th"])
                if len(cells) == 1 and cells[0].get("colspan"):
                    continue
                rows.append([clean(c.get_text(" ")) for c in cells])
        elif lines[i].startswith("|"):
            while i < len(lines) and lines[i].startswith("|"):
                cells = [clean(c) for c in re.split(r"(?<!\\)\|", lines[i])[1:-1]]
                if not all(re.fullmatch(r":?-+:?", c) for c in cells):
                    rows.append(cells)
                i += 1
        yield tid, cap, rows


def body(rows):
    """Drop header rows (also duplicated headers) and empty or n/a rows."""
    out = []
    for r in rows:
        if not r or r[0].lower() in ("name", "data type", "n/a", "") or r[0].startswith("NOTE"):
            continue
        out.append(r)
    return out


def query_name(name):
    """A parameter name without the note reference of its cell."""
    return re.sub(r"\s*\(NOTE[^)]*\)", "", name)


def presence(p):
    return {"M": ".mandatory", "C": ".conditional", "O": ".optional"}.get(p.strip()[:1], ".unspecified")


def lq(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def llist(xs, ind="    "):
    if not xs:
        return "[]"
    return "[\n" + ",\n".join(ind + "  " + x for x in xs) + "]"


def camel(s):
    parts = re.findall(r"[A-Za-z0-9]+", s)
    s = "".join(p[:1].upper() + p[1:] for p in parts)
    return s[:1].lower() + s[1:]


# Sentences that the method tables formalize; the others (filtering, conditions) are hand-written.
OPERATION = re.compile(r"This method shall support|[Ss]uccess|is confirmed|request body shall be empty|Location")


def sentence_texts():
    """Requirement id -> sentence, from the converted clauses (never written to the output)."""
    reqs = json.loads((ROOT / "build/requirements.json").read_text(encoding="utf-8"))
    wanted = {r["sha256"] for r in reqs if r["ts"] == "29.519"}
    found = {}
    for f in RAW.glob("*.md"):
        for u in e.units(f.read_text(encoding="utf-8")):
            for s in e.sentences(u):
                h = hashlib.sha256(s.encode("utf-8")).hexdigest()
                if h in wanted:
                    found[h] = s
    return {r["id"]: found.get(r["sha256"], "") for r in reqs if r["ts"] == "29.519"}


def main():
    sentences = sentence_texts()
    index = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    titles = {c["clause"]: c["title"] for c in index["clauses"]}
    files = {c["clause"]: c["file"] for c in index["clauses"]}
    reqs = json.loads((ROOT / "build/requirements.json").read_text(encoding="utf-8"))
    by_clause = {}
    for r in reqs:
        if r["ts"] == "29.519" and not r.get("recovered"):
            by_clause.setdefault(r["clause"], []).append(r["id"])

    def attr(ids):
        return "@[req " + " ".join(lq(i) for i in ids) + "]\n" if ids else ""

    report = []
    for chapter, fname, ns, what in (("5", "PolicyOps", "Policy", "Policy Data"),
                                     ("6", "ApplicationOps", "Application", "Application Data"),
                                     ("7", "ExposureOps", "Exposure", "Structured Data for Exposure")):
        out = [f"""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
Generated by tools/gen_ts29519_resources.py. Do not edit by hand.
-/
import FiveGLean.TS29519.Operation

/-!
# TS 29.519 clause {chapter}.2: resources and methods for {what}
-/

namespace FiveGLean.TS29519.{ns}

open FiveGLean.TS29501 (Method)
"""]
        resources, operations = [], []
        res_clauses = [c for c in titles if re.fullmatch(chapter + r"\.2\.\d+[A-Z]?", c)
                       and titles[c].startswith("Resource:")]
        for rc in res_clauses:
            rname = camel(titles[rc].split(":", 1)[1])
            dc = rc + ".2"
            text = (RAW / files[dc]).read_text(encoding="utf-8")
            uri = re.search(r"Resource URI:?\**:?\s*(.+)", text)
            uri = clean(uri[1]).replace(" ", "") if uri else ""
            uri = re.sub(r"^.*?<apiVersion>", "", uri.replace("&lt;", "<").replace("&gt;", ">"))
            uvars = []
            for tid, cap, rows in tables(text):
                if "variable" in cap.lower():
                    uvars += [r[0] for r in body(rows)]
            if not uri:
                report.append(f"no URI in {dc}")
            out.append(f"/-- Resource {titles[rc].split(':', 1)[1].strip()} (clause {rc}). -/")
            out.append(attr([i for i in by_clause.get(dc, []) if "URI variables" in sentences.get(i, "")]) + f"def {rname} : Resource where\n  uri := {lq(uri)}\n"
                       f"  uriVars := [{', '.join(lq(v) for v in uvars)}]\n")
            resources.append(rname)
            mcs = [c for c in titles if re.fullmatch(re.escape(rc) + r"\.3\.\d+[A-Z]?", c)]
            for mc in mcs:
                method = titles[mc].split()[0].strip()
                text = (RAW / files[mc]).read_text(encoding="utf-8")
                groups = {}
                for tid, cap, rows in tables(text):
                    low = cap.lower()
                    # A second query table starts a second request variant. Table numbers are not
                    # used to group: some captions carry the number of another method.
                    if "query" in low or not groups:
                        groups[len(groups)] = {"query": [], "req": [], "resp": [], "hdr": []}
                    g = groups[len(groups) - 1]
                    hdr = rows[0] if rows else []
                    if "query" in low:
                        g["query"] += body(rows)
                    elif "request body" in low:
                        g["req"] += body(rows)
                    elif "response body" in low or (len(hdr) >= 4 and "code" in hdr[3].lower()):
                        g["resp"] += [r for r in rows[1:] if len(r) >= 4 and re.match(r"\d{3}", r[3])]
                    elif "header" in low:
                        code = re.search(r"\b(\d{3})\b", cap)
                        g["hdr"] += [(r[0], int(code[1]) if code else 0, r) for r in body(rows)]
                    else:
                        report.append(f"unclassified table {tid} in {mc}: {cap}")
                ids = [i for i in by_clause.get(mc, []) if OPERATION.search(sentences.get(i, ""))]
                if not groups:
                    report.append(f"no table in {mc}")
                    groups = {0: {"query": [], "req": [], "resp": [], "hdr": []}}
                # A clause with two table sets (".2A") describes two request variants.
                for k, g in groups.items():
                    suffix = "" if k == 0 else "Variant"
                    name = rname + method.capitalize() + suffix
                    mine = ids if len(groups) == 1 else ids[2 * k:2 * k + 2]
                    for x in [n for n in ("resp",) if not g[n]]:
                        report.append(f"no response rows in {mc} ")
                    q = [f"⟨{lq(query_name(r[0]))}, {lq(r[1])}, {presence(r[2])}, {lq(r[3])}⟩" for r in g["query"]]
                    b = [f"⟨{lq(r[0])}, {presence(r[1])}, {lq(r[2])}⟩" for r in g["req"]]
                    rs = []
                    for r in g["resp"]:
                        code = int(r[3][:3])
                        ty = "" if r[0].lower() == "n/a" else r[0]
                        rs.append(f"⟨{code}, {lq(ty)}, {presence(r[1])}, {lq(r[2])}⟩")
                    h = [f"⟨{lq(n)}, {c}, {presence(r[2])}⟩" for n, c, r in g["hdr"] if len(r) > 2]
                    extra = mine[4:]
                    if extra:
                        report.append(f"more than 4 ids in {mc}: {len(mine)}")
                    out.append(f"/-- {method} on {titles[rc].split(':', 1)[1].strip()} (clause {mc}). -/")
                    out.append(attr(mine[:4]) + f"def {name} : Operation where\n"
                               f"  resource := {rname}\n  method := .{method.lower()}\n"
                               f"  query := {llist(q)}\n  requestBody := {llist(b)}\n"
                               f"  responses := {llist(rs)}\n  headers := {llist(h)}\n")
                    if extra:
                        ok = next(r for r in g["resp"] if r[3].startswith("200"))
                        out.append(f"/-- A further success sentence of {method} (clause {mc}). -/")
                        out.append(attr(extra) + f"theorem {name}_updated :\n"
                                   f"    {name}.responseAllowed 200 {lq(ok[0])} = true := by decide\n")
                    operations.append(name)
        out.append(f"/-- The resources of clause {chapter}.2, in the order of the specification. -/")
        out.append(f"def resources : List Resource :=\n  {llist(resources, '  ')}\n")
        out.append(f"/-- The operations of clause {chapter}.2, in the order of the specification. -/")
        out.append(f"def operations : List Operation :=\n  {llist(operations, '  ')}\n")
        out.append(f"end FiveGLean.TS29519.{ns}\n")
        (OUT / f"{fname}.lean").write_text("\n".join(out), encoding="utf-8")
        print(fname, len(resources), "resources", len(operations), "operations")
    print("\n".join(report), file=sys.stderr)


if __name__ == "__main__":
    main()
