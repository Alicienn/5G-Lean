#!/usr/bin/env python3
"""Generate the TS 29.244 clause 7.5 information element tables as Lean data.

Reads the converted specification in raw/29/29244 and build/requirements.json
and writes FiveGLean/TS29244/Session/Gen*.lean. Only table facts are emitted
(IE names, types, presence class, applicability, multiplicity) together with
the requirement ids of the sentences that state them. No specification prose
is copied.

Usage: python3 -I tools/gen_pfcp_session_tables.py
"""
import html
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import extract_reqs  # noqa: E402

RAW = ROOT / "raw" / "29" / "29244"
OUT = ROOT / "FiveGLean" / "TS29244" / "Session"
PRESENCE = {"M": "mandatory", "C": "conditional", "CO": "conditionalOptional", "O": "optional"}
# Table 8.1.2-1 distinguishes these names by message: (name, clause prefix) -> type.
BY_CLAUSE = {
    ("IP Multicast Addressing Info", "7.5."): 188,
    ("Redundant Transmission Detection Parameters", "7.5."): 255,
    ("Update BAR", "7.5.4."): 86,
    ("Update BAR", "7.5.9."): 12,
    ("Usage Report", "7.5.5."): 78,
    ("Usage Report", "7.5.7."): 79,
    ("Usage Report", "7.5.8."): 80,
    ("TSC Management Information", "7.5.4."): 199,
    ("TSC Management Information", "7.5.5."): 200,
    ("TSC Management Information", "7.5.8."): 201,
    ("DNN", "7.5."): 159,
}


def clean(cell):
    text = re.sub(r"\s+", " ", html.unescape(re.sub("<[^>]+>", " ", cell))).strip()
    return text.replace("\\-", "-")


def norm(text):
    return re.sub(r"[^a-z0-9]", "", text.lower())


def requirements(clause):
    """(number, sentence) pairs, numbered like tools/extract_reqs.py."""
    meta = json.loads((RAW / "index.json").read_text())
    for entry in meta["clauses"]:
        if entry["clause"] != clause:
            continue
        n, inherit = 0, None
        for unit in extract_reqs.units((RAW / entry["file"]).read_text()):
            item = bool(extract_reqs.LIST_MARK.match(extract_reqs.normalise(unit)))
            if not item:
                inherit = None
            for sentence in extract_reqs.sentences(unit):
                match = extract_reqs.KEYWORD.search(sentence)
                if match:
                    if sentence.endswith(":"):
                        inherit = match[1]
                elif not (inherit and item and not extract_reqs.CONDITION.match(sentence)
                          and not sentence.endswith(":")):
                    continue
                n += 1
                yield n, sentence


def tables(clause):
    """(caption, cell rows) for every table of a clause, HTML or pipe."""
    text = (RAW / f"{clause}.md").read_text()
    captions = [(m.start(), m[2].strip()) for m in
                re.finditer(r"^(?:T )?Table ([0-9.]+-\d+[A-Z]?)\s*:\s*(.*)$", text, re.M)]
    found = []
    for m in re.finditer(r"<table.*?</table>", text, re.S):
        rows = [[clean(c) for c in re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", tr, re.S)]
                for tr in re.findall(r"<tr.*?</tr>", m[0], re.S)]
        found.append((m.start(), rows))
    for m in re.finditer(r"(?:^\|.*\n)+", text, re.M):
        rows = [[clean(c) for c in line.strip().strip("|").split("|")]
                for line in m[0].splitlines()]
        found.append((m.start(), rows))
    out = []
    for start, rows in sorted(found):
        caption = next((c for pos, c in reversed(captions) if pos < start), None)
        if caption:
            out.append((caption, rows))
    return out


def element_rows(rows):
    for row in rows:
        row = list(row)
        if len(row) == 10:
            if row[3] == "":
                del row[3]
            elif row[-1] == "":
                del row[-1]
        if len(row) == 9 and row[1] in PRESENCE:
            yield row


def kind(sentence):
    s = sentence.strip()
    if "only be provided if it is changed" in s:
        return "changed"
    if re.search(r"not (be )?modified shall not be included|not modified shall not be included", s):
        return "unmodified"
    if re.search(r"full set|complete list|shall replace|shall overwrite|shall provide the full", s):
        return "replace"
    if re.search(r"may include this IE if it supports the (load|overload) control|"
                 r"overload condition, the UP function may include", s):
        return "load"
    if re.search(r"[Ss]everal IEs with the same IE type may be present", s):
        return "multi"
    if re.search(r"^(Several|More than one|Two|Up to two) (IEs?|instances)|^There may be several", s):
        return "multi"
    if re.search(r"^(This IE|It|The IE|These IEs|This grouped IE)\b.{0,30}?\b"
                 r"(shall|should|may)( only| also| not)? (only )?be (present|included|sent)", s):
        return "pres"
    if re.search(r"^(If|When) (present|included),? .{0,30}?(shall|may|should) ", s):
        return "content"
    if re.search(r"^(This IE|It) (shall|may|should) (also )?(contain|indicate|include|identify|"
                 r"uniquely|provide|encode|carry|describe|represent)", s):
        return "content"
    if re.search(r"(shall be encoded as shown|shall be encoded as shown) ", s):
        return "encoding"
    return "other"


def ident(name, used):
    words = re.findall(r"[A-Za-z0-9]+", name.replace("'", ""))
    if not words:
        words = ["element"]
    base = words[0].lower() + "".join(w[0].upper() + w[1:] for w in words[1:])
    if base[0].isdigit():
        base = "x" + base
    candidate, i = base, 2
    while candidate.lower() in used:
        candidate, i = f"{base}{i}", i + 1
    used.add(candidate.lower())
    return candidate


def ie_types():
    table = {}
    text = (RAW / "8.1.2.md").read_text()
    for _, rows in tables("8.1.2") or [(None, [])]:
        for row in rows:
            if len(row) >= 2 and row[0].isdigit():
                table.setdefault(norm(row[1]), int(row[0]))
    if not table:
        for tr in re.findall(r"<tr.*?</tr>", text, re.S):
            row = [clean(c) for c in re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", tr, re.S)]
            if len(row) >= 2 and row[0].isdigit():
                table.setdefault(norm(row[1]), int(row[0]))
    return table


def lookup(types, clause, *names):
    for name in names:
        for (alias, prefix), value in BY_CLAUSE.items():
            if name == alias and clause.startswith(prefix):
                return value
    for name in names:
        if norm(name) in types:
            return types[norm(name)]
    for name in names:
        key = norm(name)
        hits = sorted({v for k, v in types.items() if key and (k.startswith(key) or key.startswith(k))})
        if len(hits) == 1:
            return hits[0]
    return None


def attr(ids):
    return "@[req " + " ".join(f'"{i}"' for i in ids) + "]\n" if ids else ""


def chunks(items, n=4):
    return [items[i:i + n] for i in range(0, len(items), n)]


def generate(clause, known, types, used_tables, unresolved, leftovers):
    tabs = []
    for caption, rows in tables(clause):
        elems = list(element_rows(rows))
        head = " ".join(" ".join(r) for r in rows[:2])
        m = re.search(r"Type\s*=\s*(\d+)", head)
        if not elems:
            continue
        if tabs and tabs[-1]["caption"] == caption:
            tabs[-1]["rows"] += [{"cells": r, "reqs": []} for r in elems]
            continue
        tabs.append({"caption": caption, "type": int(m[1]) if m else 0,
                     "rows": [{"cells": r, "reqs": []} for r in elems], "encoding": []})
    flat = [(t, r) for t in tabs for r in t["rows"]]
    cursor = encodings = 0
    for n, sentence in requirements(clause):
        rid = f"REQ-29244-{clause}-{n:03d}"
        if rid not in known:
            continue
        key = norm(sentence)
        hit = next((k for k in list(range(cursor, len(flat))) + list(range(cursor))
                    if key in norm(flat[k][1]["cells"][2])), None)
        k = kind(sentence)
        if hit is None:
            if "encodedasshown" in key and tabs:
                slot = min(encodings, len(tabs) - 1)
                while len(tabs[slot]["encoding"]) >= 4 and slot > 0:
                    slot -= 1
                tabs[slot]["encoding"].append(rid)
                encodings += 1
            else:
                leftovers.append((rid, sentence))
            continue
        cursor = hit
        if k in ("pres", "multi", "content", "changed", "unmodified", "replace", "load"):
            flat[hit][1]["reqs"].append((k, rid))
        else:
            leftovers.append((rid, sentence))
    out = []
    for t in tabs:
        name = re.sub(r"\s*\(.*?\)", "", t["caption"])
        name = re.sub(r" (IE )?(within|in) (the )?(PFCP )?", " in ", name)
        name = name.replace("Information Elements in a ", "").replace("Information Elements in ", "")
        tname = ident(name, used_tables)
        used = set()
        row_names = []
        out.append(f"/-! ## {name} -/\n")
        out.append(f"namespace {tname}\n")
        for r in t["rows"]:
            cells = r["cells"]
            rname = ident(cells[0], used)
            row_names.append(rname)
            ie = lookup(types, clause, cells[8], cells[0])
            if ie is None:
                unresolved.append((clause, cells[0], cells[8]))
                ie = 0
            multi = any(k == "multi" for k, _ in r["reqs"]) or bool(
                re.search(r"Several (IEs|instances)|several instances|Two IEs|Up to two IEs", cells[2]))
            appl = ", ".join("true" if cells[i] == "X" else "false" for i in range(3, 8))
            by = {k: [i for kk, i in r["reqs"] if kk == k] for k in ("content", "pres", "multi")}
            content = chunks(by["content"])
            out.append(f"/-- {re.sub(r' IE$', '', cells[0])} IE. -/\n{attr(content[0] if content else [])}"
                       f"def {rname} : Row :=\n  {{ ieType := {ie}, presence := .{PRESENCE[cells[1]]}, "
                       f"appl := ⟨{appl}⟩{', multiple := true' if multi else ''} }}\n")
            for j, group in enumerate(content[1:]):
                out.append(f"{attr(group)}theorem {rname}_ieType{j} : {rname}.ieType = {ie} := rfl\n")
            for j, group in enumerate(chunks(by["pres"])):
                suffix = "" if j == 0 else str(j + 1)
                out.append(f"{attr(group)}theorem {rname}_presence{suffix} : "
                           f"{rname}.presence = .{PRESENCE[cells[1]]} := rfl\n")
            for k, suffix_, params, body in (
                    ("changed", "update", "{α : Type} [DecidableEq α] (old new : α) : Option α",
                     "onlyIfChanged old new"),
                    ("unmodified", "included", "{α : Type} [DecidableEq α] (old new : List α) : List α",
                     "modifiedOnly old new"),
                    ("replace", "provisioned", "{α : Type} (old : List α) (new : Option (List α)) : List α",
                     "replaceAll old new"),
                    ("load", "allowed", "(supported activated : Bool) : Bool", "supported && activated")):
                for j, group in enumerate(chunks([i for kk, i in r["reqs"] if kk == k])):
                    suffix = "" if j == 0 else str(j + 1)
                    out.append(f"{attr(group)}def {rname}_{suffix_}{suffix} {params} :=\n  {body}\n")
            for j, group in enumerate(chunks(by["multi"])):
                suffix = "" if j == 0 else str(j + 1)
                out.append(f"{attr(group)}theorem {rname}_multiple{suffix} : "
                           f"{rname}.multiple = true := rfl\n")
        body = ",\n      ".join(row_names)
        out.append(f"/-- {name}. -/\n{attr(t['encoding'][:4])}def table : Table :=\n"
                   f"  {{ type := {t['type']}, rows :=\n    [ {body} ] }}\n")
        out.append(f"end {tname}\n")
    return out


def main():
    known = {r["id"] for r in json.loads((ROOT / "build" / "requirements.json").read_text())}
    types = ie_types()
    used_tables, unresolved, leftovers = set(), [], []
    groups = [("Establishment", ["7.5.2"]), ("EstablishmentResponse", ["7.5.3"]),
              ("Modification", ["7.5.4"]), ("Responses", ["7.5.5", "7.5.6", "7.5.7"]),
              ("Report", ["7.5.8", "7.5.9"])]
    OUT.mkdir(parents=True, exist_ok=True)
    files = sorted((p.stem for p in RAW.glob("7.5*.md")),
                   key=lambda s: [int(x) for x in s.split(".")])
    for group, prefixes in groups:
        body = []
        for clause in files:
            if any(clause == p or clause.startswith(p + ".") for p in prefixes):
                body += generate(clause, known, types, used_tables, unresolved, leftovers)
        header = (
            "/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
            "import FiveGLean.TS29244.Session.Table\n\n"
            f"/-!\n# TS 29.244 clause 7.5 tables: {group}\n\n"
            "Generated by tools/gen_pfcp_session_tables.py. Do not edit by hand.\n"
            "Each row records the IE type, presence class, applicable interfaces\n"
            "(Sxa, Sxb, Sxc, N4, N4mb) and whether several instances are allowed.\n-/\n\n"
            "namespace FiveGLean.TS29244.Session\n\nopen FiveGLean.TS29244\n\n")
        (OUT / f"Gen{group}.lean").write_text(
            header + "\n".join(body) + "\nend FiveGLean.TS29244.Session\n", encoding="utf-8")
    print("unresolved IE types:", len(unresolved))
    for item in unresolved:
        print("  ", item)
    print("sentences left to hand-written code:", len(leftovers))
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(leftovers))


if __name__ == "__main__":
    main()
