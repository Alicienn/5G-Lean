#!/usr/bin/env python3
"""Compare the generated TS 29.274 clause 7 tables with the official .docx.

tools/gen_gtpv2_tables.py reads the pandoc conversion of the specification.
This check reads the XML of the .docx itself, so an error of the conversion or
of the generator's table parsing shows as a difference. It compares, table by
table, the rows (IE type, instance, name), the presence class of the first
condition cell and the multiplicity.

Usage: python3 -I tools/check_gtpv2_tables.py .cache/specs/zip/29274-*.zip
Needs python-docx (installed with tools/requirements-convert.txt). Exits 1 on
a difference.
"""
import io
import re
import sys
import zipfile
from pathlib import Path

import docx
from docx.oxml.ns import qn

ROOT = Path(__file__).resolve().parent.parent
GENERATED = ROOT / "FiveGLean" / "TS29274" / "Msg"
PRESENCE = {"M": "mandatory", "C": "conditional", "CO": "conditionalOptional", "O": "optional"}
# A wording that lets a row occur more than once.
MULTI = re.compile(
    r"(several|multiple|more than one)\s+(IEs|IE|instances|occurrences)\b|to represent a list|"
    r"one or (more|multiple) (IEs|instances)|one IE [^.]{0,60}(shall|may) be included (per|for each)",
    re.I)
# Cells that match MULTI and were read as not repeating the IE: (table number, IE name).
# "More than one FQ-CSID may appear" (7.9.1) is read as the CSID list inside one FQ-CSID.
NOT_REPEATED = set()


def text_of(element):
    out = []
    for paragraph in element.iter(qn("w:p")):
        parts = []
        for node in paragraph.iter(qn("w:t"), qn("w:tab"), qn("w:br"), qn("w:noBreakHyphen")):
            if node.tag == qn("w:t"):
                parts.append(node.text or "")
            else:
                parts.append("-" if node.tag == qn("w:noBreakHyphen") else " ")
        out.append("".join(parts))
    if element.tag == qn("w:p") and not out:
        out = ["".join(node.text or "" for node in element.iter(qn("w:t")))]
    return re.sub(r"\s+", " ", " ".join(out)).strip()


def paragraph_text(paragraph):
    parts = []
    for node in paragraph.iter(qn("w:t"), qn("w:tab"), qn("w:br"), qn("w:noBreakHyphen")):
        if node.tag == qn("w:t"):
            parts.append(node.text or "")
        else:
            parts.append("-" if node.tag == qn("w:noBreakHyphen") else " ")
    return re.sub(r"\s+", " ", "".join(parts)).strip()


def grid(table):
    """Rows of cell texts, vertically merged cells repeating the cell above."""
    above = {}
    for row in table.findall(qn("w:tr")):
        cells, column = [], 0
        for cell in row.findall(qn("w:tc")):
            span, merge = 1, None
            properties = cell.find(qn("w:tcPr"))
            if properties is not None:
                width = properties.find(qn("w:gridSpan"))
                if width is not None:
                    span = int(width.get(qn("w:val")))
                vertical = properties.find(qn("w:vMerge"))
                if vertical is not None:
                    merge = vertical.get(qn("w:val"), "continue")
            text = text_of(cell)
            if merge == "continue":
                text = f"{above.get(column, '')} {text}".strip()
            above[column] = text
            cells.append(text)
            column += span
        yield cells


def tables(document):
    """(caption number, caption title, rows) in document order."""
    caption = None
    for element in document.element.body.iterchildren():
        if element.tag == qn("w:p"):
            found = re.match(r"^(?:T )?Table (\d[0-9a-z.]*(?:-\d+[A-Z]?)?)\s*:\s*(.*)$",
                             paragraph_text(element))
            if found:
                caption = (found[1], found[2])
        elif element.tag == qn("w:tbl") and caption:
            yield caption[0], caption[1], list(grid(element))


def norm(text):
    return re.sub(r"[^a-z0-9]", "", text.lower())


def title_key(title):
    title = re.sub(r"\s*\(.*?\)", "", title)
    return norm(re.sub(r"^Information Elements? (in|of) (a |an |the )?", "", title))


def ie_types(all_tables):
    types = {}
    for number, _, rows in all_tables:
        if not number.startswith("8.1-"):
            continue
        for row in rows:
            if len(row) >= 3 and row[0].isdigit():
                code, name = int(row[0]), row[1]
                short = re.sub(r"\s*\(.*?\)", "", name)
                for alias in [name, short] + re.findall(r"\(([^)]*)\)", name):
                    types.setdefault(norm(alias), code)
    for alias, code in (("PTI", 100), ("Local Distinguished Name (LDN)", 151),
                        ("Local Distinguished Name (LDN)Name", 151)):
        types.setdefault(norm(alias), code)
    return types


def lookup(types, ietype, name):
    for candidate in (ietype, name):
        if norm(candidate) in types:
            return types[norm(candidate)]
    hits = {v for k, v in types.items() if norm(ietype) and k.startswith(norm(ietype))}
    return hits.pop() if len(hits) == 1 else None


def strip_note(text):
    return re.sub(r"\s*\(\s*(?:see )?NOTE[^)]*\)", "", text, flags=re.I).strip()


def docx_tables(document, problems):
    """{(number, title key): {(type, instance, name key): row}} of clause 7."""
    all_tables = list(tables(document))
    types = ie_types(all_tables)
    found = {}
    for number, title, rows in all_tables:
        if not number.startswith("7."):
            continue
        previous = None
        for cells in rows:
            cells = list(cells)
            if len(cells) == 6 and cells[3] == "":
                del cells[3]
            # A header row has "P" in the presence column (one of them has a damaged first cell).
            if len(cells) < 5 or cells[1] == "P" or cells[0].startswith("Octet"):
                continue
            name, presence, condition, ietype, instance = cells[:5]
            name, ietype = strip_note(name), strip_note(ietype)
            presence = presence.replace(" ", "")
            instance = re.sub(r"[^0-9].*", "", instance)
            if name == "Private Extension":
                continue
            if previous and (not name or norm(name) == norm(previous["name"])) \
                    and (not ietype or norm(ietype) == norm(previous["ietype"])) \
                    and (not instance or instance == previous["instance"]):
                previous["conditions"].append(condition)
                continue
            code = lookup(types, ietype, name)
            if presence not in PRESENCE or not instance or code is None:
                problems.append(f"Table {number}: row not read: {cells[:2]} {cells[3:5]}")
                previous = None
                continue
            previous = {"name": name, "ietype": ietype, "instance": instance,
                        "presence": PRESENCE[presence], "conditions": [condition]}
            table = found.setdefault((number, title_key(title)), {})
            table[(code, int(instance), norm(name))] = previous
    return found


def lean_tables():
    row = re.compile(r"/-- (.*?)\. -/\n(?:@\[req[^\]]*\]\n)?def (\w+) : Row :=\n\s*\{ ieType := (\d+), "
                     r"inst := (\d+), presence := \.(\w+)(, multiple := true)? \}", re.S)
    for path in sorted(GENERATED.glob("Gen*.lean")):
        text = path.read_text(encoding="utf-8")
        for block in re.finditer(r"/-! ## (.*?) -/\n\nnamespace (\w+)\n(.*?)\nend \2\n", text, re.S):
            title, namespace, body = block.groups()
            rows = {m[2]: (m[1], int(m[3]), int(m[4]), m[5], bool(m[6])) for m in row.finditer(body)}
            order = re.search(r"def table : Table :=\n\s*\[(.*?)\]", body, re.S)[1]
            yield title, namespace, [rows[name.strip()] for name in order.split(",")]


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    with zipfile.ZipFile(argv[1]) as archive:
        names = [n for n in archive.namelist() if n.endswith(".docx")]
        document = docx.Document(io.BytesIO(archive.read(names[0])))
    problems = []
    official = docx_tables(document, problems)
    used, compared = set(), 0
    for title, namespace, rows in lean_tables():
        mine = {(code, inst, norm(name)): (presence, multiple)
                for name, code, inst, presence, multiple in rows}
        candidates = [k for k in official if k[1] == norm(title) and k not in used]
        if not candidates:
            problems.append(f"{namespace}: no table of the .docx has this title")
            continue
        key = min(candidates, key=lambda k: len(set(official[k]) ^ set(mine)))
        used.add(key)
        theirs = official[key]
        compared += len(theirs)
        for ie in sorted(set(theirs) - set(mine)):
            problems.append(f"{namespace}: row missing: {theirs[ie]['name']} {ie[:2]}")
        for ie in sorted(set(mine) - set(theirs)):
            problems.append(f"{namespace}: row not in Table {key[0]}: {ie}")
        for ie in sorted(set(mine) & set(theirs)):
            presence, multiple = mine[ie]
            entry = theirs[ie]
            if presence != entry["presence"]:
                problems.append(f"{namespace}: {entry['name']}: presence {presence}, "
                                f".docx {entry['presence']}")
            repeated = any(MULTI.search(c) for c in entry["conditions"]) \
                and (key[0], entry["name"]) not in NOT_REPEATED
            if repeated != multiple:
                problems.append(f"{namespace}: {entry['name']}: multiple {multiple}, "
                                f".docx {repeated}")
    for key in sorted(set(official) - used):
        problems.append(f"Table {key[0]} is not modelled ({len(official[key])} rows)")
    for problem in problems:
        print(problem)
    print(f"{len(used)} tables, {compared} rows compared, {len(problems)} difference(s)")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main(sys.argv)
