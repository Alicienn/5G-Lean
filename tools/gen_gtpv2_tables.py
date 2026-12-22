#!/usr/bin/env python3
"""Generate the TS 29.274 clause 7 information element tables as Lean data.

Reads the converted specification in raw/29/29274 and build/requirements.json
and writes FiveGLean/TS29274/Msg/Gen*.lean. Only table facts are emitted (IE
names, type codes, instances, presence class, multiplicity) together with the
requirement ids of the sentences stating them. No specification prose is
copied.

Usage: python3 -I tools/gen_gtpv2_tables.py [leftovers.json]
"""
import html
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import extract_reqs  # noqa: E402

RAW = ROOT / "raw" / "29" / "29274"
OUT = ROOT / "FiveGLean" / "TS29274" / "Msg"
PRESENCE = {"M": "mandatory", "C": "conditional", "CO": "conditionalOptional", "O": "optional"}
# IE Type column abbreviations that Table 8.1-1 spells differently.
ALIASES = {"PTI": 100, "Local Distinguished Name (LDN)": 151, "Local Distinguished Name (LDN)Name": 151}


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


def html_grid(table):
    """Rows of an HTML table as lists of (text, is_continuation) with rowspans expanded."""
    pending = {}
    for tr in re.findall(r"<tr.*?</tr>", table, re.S):
        cells = re.findall(r"<t[hd]([^>]*)>(.*?)</t[hd]>", tr, re.S)
        row, col, i = [], 0, 0
        while i < len(cells) or col in pending:
            if col in pending:
                left, text = pending[col]
                row.append((text, True))
                if left > 1:
                    pending[col] = (left - 1, text)
                else:
                    del pending[col]
                col += 1
                continue
            attrs, body = cells[i]
            i += 1
            text = clean(body)
            span = re.search(r'rowspan="(\d+)"', attrs)
            width = re.search(r'colspan="(\d+)"', attrs)
            for _ in range(int(width[1]) if width else 1):
                if span and int(span[1]) > 1:
                    pending[col] = (int(span[1]) - 1, text)
                row.append((text, False))
                col += 1
        yield row


def tables(clause):
    """(caption, rows) for every captioned table of a clause."""
    text = (RAW / f"{clause}.md").read_text()
    captions = [(m.start(), m[2].strip()) for m in
                re.finditer(r"^(?:T )?Table ([0-9.]+-\d+[A-Z]?)\s*:\s*(.*)$", text, re.M)]
    found = []
    for m in re.finditer(r"<table.*?</table>", text, re.S):
        found.append((m.start(), list(html_grid(m[0]))))
    for m in re.finditer(r"(?:^\|.*\n)+", text, re.M):
        rows = [[(clean(c), False) for c in line.strip().strip("|").split("|")]
                for line in m[0].splitlines() if not re.match(r"^\|[-:| ]+\|$", line.strip())]
        found.append((m.start(), rows))
    out = []
    for start, rows in sorted(found):
        caption = next((c for pos, c in reversed(captions) if pos < start), None)
        if caption:
            out.append((caption, rows))
    return out


def elements(rows):
    """IE rows: (name, presence, condition, ie type, instance, continuation)."""
    previous = None
    for row in rows:
        cells = [t for t, _ in row]
        if len(cells) == 6 and cells[3] == "":
            del row[3], cells[3]
        if len(cells) < 5:
            continue
        name, p, cond, ietype, ins = cells[0], cells[1], cells[2], cells[3], cells[4]
        p = p.replace(" ", "")
        continuation = row[0][1]
        if not name and previous and (not ietype or ietype == previous[3]):
            name, ietype, ins, continuation = previous[0], previous[3], previous[4], True
        if p not in PRESENCE:
            if p == "" and previous and continuation and cond:
                yield previous[0], None, cond, previous[3], previous[4], True
            continue
        ins = re.sub(r"[^0-9].*", "", ins)
        if not ins:
            if previous and continuation:
                ins = previous[4]
            else:
                continue
        ietype = re.sub(r"\s*\((See )?NOTE[^)]*\)", "", ietype).strip()
        name = re.sub(r"\s*\((See )?NOTE[^)]*\)", "", name).strip()
        previous = (name, p, cond, ietype, ins)
        yield name, p, cond, ietype, ins, continuation


def ie_types():
    table = {}
    text = (RAW / "8.1.md").read_text()
    for tr in re.findall(r"<tr.*?</tr>", text, re.S):
        row = [clean(c) for c in re.findall(r"<t[hd][^>]*>(.*?)</t[hd]>", tr, re.S)]
        if len(row) == 4 and row[0].isdigit():
            code, name = int(row[0]), row[1]
            table.setdefault(norm(name), code)
            table.setdefault(norm(re.sub(r"\s*\(.*?\)", "", name)), code)
            for abbr in re.findall(r"\(([^)]*)\)", name):
                table.setdefault(norm(abbr), code)
    for alias, target in ALIASES.items():
        table[norm(alias)] = table[norm(target)] if isinstance(target, str) else target
    return table


def lookup(types, ietype, name):
    for candidate in (ietype, name):
        key = norm(candidate)
        if key in types:
            return types[key]
    key = norm(ietype)
    hits = sorted({v for k, v in types.items() if key and (k.startswith(key))})
    return hits[0] if len(hits) == 1 else None


def attr(ids):
    return "@[req " + " ".join(f'"{i}"' for i in ids) + "]\n" if ids else ""


def chunks(items, n=4):
    return [items[i:i + n] for i in range(0, len(items), n)]


def ident(name, used):
    words = re.findall(r"[A-Za-z0-9]+", name.replace("'", ""))
    words = words or ["element"]
    base = words[0].lower() + "".join(w[0].upper() + w[1:] for w in words[1:])
    if base[0].isdigit():
        base = "x" + base
    candidate, i = base, 2
    while candidate.lower() in used:
        candidate, i = f"{base}{i}", i + 1
    used.add(candidate.lower())
    return candidate


def generate(clause, known, types, used_tables, unresolved, leftovers):
    tabs = []
    for caption, rows in tables(clause):
        elems = list(elements(rows))
        if not elems:
            continue
        head = " ".join(t for r in rows[:2] for t, _ in r)
        m = re.search(r"Type\s*=\s*(\d+)", head)
        if tabs and tabs[-1]["caption"] == caption:
            tabs[-1]["elems"] += elems
            continue
        tabs.append({"caption": caption, "type": int(m[1]) if m else 0, "elems": elems})
    groups = []
    for t in tabs:
        ies = []
        for name, p, cond, ietype, ins, cont in t["elems"]:
            code = lookup(types, ietype, name)
            if code is None:
                unresolved.append((clause, name, ietype))
                continue
            key = (code, int(ins), name) if not cont else None
            last = ies[-1] if ies else None
            if last and (cont or (last["code"], last["ins"], norm(last["name"])) ==
                         (code, int(ins), norm(name))):
                last["conds"].append({"p": p, "text": cond, "reqs": []})
                continue
            if p is None:
                continue
            ies.append({"name": name, "code": code, "ins": int(ins),
                        "conds": [{"p": p, "text": cond, "reqs": []}]})
        t["ies"] = ies
    flat = [(t, ie, c) for t in tabs for ie in t["ies"] for c in ie["conds"]]
    cursor = 0
    for n, sentence in requirements(clause):
        rid = f"REQ-29274-{clause}-{n:03d}"
        if rid not in known:
            continue
        key = norm(sentence)
        hit = next((k for k in list(range(cursor, len(flat))) + list(range(cursor))
                    if key and key in norm(flat[k][2]["text"])), None)
        if hit is None:
            leftovers.append((rid, sentence))
            continue
        cursor = hit
        flat[hit][2]["reqs"].append(rid)
        if re.search(r"[Ss]everal (IEs|instances)|multiple (IEs|instances) (of|with)|"
                     r"[Oo]ne or (more|multiple) (IEs|instances)|[Mm]ultiple (occurrences|IEs)",
                     sentence):
            flat[hit][1]["multi"] = True
    out = []
    for t in tabs:
        name = re.sub(r"\s*\(.*?\)", "", t["caption"])
        name = re.sub(r"^Information Elements? (in|of) (a |an |the )?", "", name)
        tname = ident(name, used_tables)
        if not t["ies"]:
            continue
        used, row_names = set(), []
        out.append(f"/-! ## {name} -/\n")
        out.append(f"namespace {tname}\n")
        for ie in t["ies"]:
            if any(re.search(r"[Ss]everal (IEs|instances) with|[Mm]ultiple (IEs|instances)|"
                             r"one or more (IEs|instances)|[Ss]everal occurrences", c["text"])
                   for c in ie["conds"]):
                ie["multi"] = True
            rname = ident(ie["name"], used)
            row_names.append(rname)
            first = next((c["p"] for c in ie["conds"] if c["p"]), "O")
            multi = ", multiple := true" if ie.get("multi") else ""
            out.append(f"/-- {ie['name']}. -/\ndef {rname} : Row :=\n  {{ ieType := {ie['code']}, "
                       f"inst := {ie['ins']}, presence := .{PRESENCE[first]}{multi} }}\n")
            presence = first
            k = 0
            for c in ie["conds"]:
                presence = c["p"] or presence
                for group in chunks(c["reqs"]):
                    k += 1
                    cname = ident(f"{rname} condition {k}", used)
                    out.append(f"{attr(group)}def {cname} : Condition :=\n"
                               f"  {{ row := {rname}, presence := .{PRESENCE[presence]} }}\n")
        body = ",\n      ".join(row_names)
        out.append(f"/-- {name}. -/\ndef table : Table :=\n  [ {body} ]\n")
        out.append(f"end {tname}\n")
        groups.append((tname, t["type"]))
    return out


def clause_key(s):
    return [int(x) if x.isdigit() else 0 for x in s.split(".")]


def main():
    known = {r["id"] for r in json.loads((ROOT / "build" / "requirements.json").read_text())}
    types = ie_types()
    used_tables, unresolved, leftovers = set(), [], []
    OUT.mkdir(parents=True, exist_ok=True)
    files = sorted((p.stem for p in RAW.glob("7.*.md")), key=clause_key)
    groups = [("Session", ["7.2.1", "7.2.2", "7.2.3", "7.2.4"]),
              ("Bearer", [f"7.2.{i}" for i in range(5, 17)]),
              ("Other", [f"7.2.{i}" for i in range(17, 28)]),
              ("Mobility", ["7.3"]),
              ("Services", ["7.4", "7.5", "7.9", "7.10", "7.11", "7.12", "7.13"])]
    for group, prefixes in groups:
        body = []
        for clause in files:
            if any(clause == p or clause.startswith(p + ".") for p in prefixes):
                body += generate(clause, known, types, used_tables, unresolved, leftovers)
        header = (
            "/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
            "import FiveGLean.TS29274.Msg.Condition\n\n"
            f"/-!\n# TS 29.274 clause 7 tables: {group}\n\n"
            "Generated by tools/gen_gtpv2_tables.py. Do not edit by hand.\n"
            "Each row records the IE type, instance, presence class and multiplicity. A\n"
            "`Condition` records one condition cell of a row; the condition text itself\n"
            "is an input of the receiver check.\n-/\n\n"
            "namespace FiveGLean.TS29274.Msg\n\nopen FiveGLean.TS29274\n\n")
        (OUT / f"Gen{group}.lean").write_text(
            header + "\n".join(body) + "\nend FiveGLean.TS29274.Msg\n", encoding="utf-8")
    linked = sum(1 for f in OUT.glob("Gen*.lean") for _ in re.findall(r'"REQ-29274', f.read_text()))
    print("linked ids:", linked)
    print("unresolved IE types:", len(unresolved))
    for item in sorted({(n, t) for _, n, t in unresolved}):
        print("  ", item)
    print("sentences left to hand-written code:", len(leftovers))
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(leftovers))


if __name__ == "__main__":
    main()
