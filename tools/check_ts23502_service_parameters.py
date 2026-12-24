#!/usr/bin/env python3
"""Compare the TS 23.502 clause 5.2 parameter catalogue with the docx of the specification.

Independent of the generator: it reads the Word XML of the specification archive, not the
converted Markdown. It checks that the catalogue has the same service operations, that every
name it lists occurs in the text of the line it comes from, and that every input or output line
other than "None" yields at least one name.

Usage: python3 -I tools/check_ts23502_service_parameters.py .cache/specs/zip/23502-*.zip
"""
import io
import pathlib
import re
import sys
import xml.etree.ElementTree as ET
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "FiveGLean/TS23502/ServiceParameters.lean"
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
LABEL = re.compile(r"^\s*(Inputs?|Outputs?)\s*[,(]?\s*((?:conditional\s+)?(?:required|optional|"
                   r"conditional)(?:\s+required|\s+optional)?)\s*\)?\s*:", re.I)
FIELDS = {"requiredInputs": "Ir", "optionalInputs": "Io", "conditionalInputs": "Ic",
          "requiredOutputs": "Or", "optionalOutputs": "Oo", "conditionalOutputs": "Oc"}


def normal(text):
    text = text.replace("\xa0", " ").replace("\u2019", "'")
    text = text.replace("\u201c", '"').replace("\u201d", '"').replace("\u2011", "-")
    while True:
        out = re.sub(r"\([^()]*\)", "", text)
        out = re.sub(r"\[[^\[\]]*\]", "", out)
        if out == text:
            break
        text = out
    return re.sub(r"\s+", " ", text).replace(" ,", ",").strip().lower()


def paragraph_text(element):
    parts = []
    for node in element.iter():
        if node.tag == W + "t":
            parts.append(node.text or "")
        elif node.tag == W + "tab":
            parts.append(" ")
        elif node.tag == W + "noBreakHyphen":
            parts.append("-")
    return "".join(parts)


def docx_operations(archive):
    """[(clause, {category: text})] from the Word documents of the archive."""
    result, clause, current, category = [], None, None, None
    outer = zipfile.ZipFile(archive)
    for member in sorted(outer.namelist()):
        if not member.lower().endswith(".docx"):
            continue
        body = ET.fromstring(zipfile.ZipFile(io.BytesIO(outer.read(member)))
                             .read("word/document.xml")).find(W + "body")
        for element in body:
            if element.tag != W + "p":
                category = None
                continue
            text = paragraph_text(element).strip()
            if not text:
                continue
            style = element.find(f"{W}pPr/{W}pStyle")
            if style is not None and style.get(W + "val", "").startswith(("Heading", "H6")):
                clause, current, category = text.split()[0], None, None
                continue
            if clause is None or not clause.startswith("5.2"):
                continue
            if re.match(r"service operation name\s*:", text, re.I):
                current, category = (clause, {}), None
                result.append(current)
                continue
            label = LABEL.match(text)
            if label and current:
                kind = label.group(2).lower()
                category = label.group(1)[0].upper() + (
                    "c" if "cond" in kind else "o" if "opt" in kind else "r")
                rest = text[label.end():]
                current[1][category] = (current[1].get(category, "") + " " + rest).strip()
            elif category and not text.startswith("NOTE"):
                current[1][category] += " " + text
            else:
                category = None
    return result


def lean_operations():
    source = LEAN.read_text(encoding="utf-8")
    result = []
    for block in re.split(r"\{ clause := ", source)[1:]:
        clause = re.match(r'"([^"]*)"', block).group(1)
        fields = {}
        for field, category in FIELDS.items():
            found = re.search(field + r" := \[(.*?)\](?=,\n    |\s*\})", block, re.S)
            if found:
                fields[category] = [
                    n.replace('\\"', '"').replace("\\\\", "\\")
                    for n in re.findall(r'⟨"((?:[^"\\]|\\.)*)", (?:true|false)⟩', found.group(1))]
        result.append((clause, fields))
    return result


def main():
    docx = docx_operations(sys.argv[1])
    lean = lean_operations()
    errors = []
    if [c for c, _ in docx] != [c for c, _ in lean]:
        missing = sorted({c for c, _ in docx} - {c for c, _ in lean})
        extra = sorted({c for c, _ in lean} - {c for c, _ in docx})
        errors.append(f"operations differ: {len(docx)} in the docx, {len(lean)} in the "
                      f"catalogue; missing {missing}, extra {extra}")
    names = 0
    for (clause, lines), (_, fields) in zip(docx, lean):
        for category, listed in fields.items():
            raw = lines.get(category, "")
            text = normal(raw)
            for name in listed:
                names += 1
                # A name may sit inside brackets, which `normal` drops.
                if normal(name) not in text and name.lower() not in raw.lower():
                    errors.append(f"{clause} {category}: {name!r} not in the docx line")
        for category, raw in lines.items():
            text = normal(raw).strip(" .*")
            if text and not text.startswith("none") and not fields.get(category):
                errors.append(f"{clause} {category}: no name for {raw[:80]!r}")
    print("\n".join(errors))
    print(f"{len(docx)} operations and {names} names compared, {len(errors)} difference(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
