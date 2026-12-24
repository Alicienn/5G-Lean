#!/usr/bin/env python3
"""Generate FiveGLean/TS23502/ServiceParameters.lean: the input and output parameter names of
every service operation of TS 23.502 clause 5.2, required, optional or conditional.

Reads the converted specification (raw/23/23502/5.2*.md). Lines that are plain comma separated
lists are split automatically; the others take their names from
tools/ts23502_service_parameters.txt. Run from the repository root.
"""
import glob
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC = ROOT / "raw/23/23502"
OVERRIDES = ROOT / "tools/ts23502_service_parameters.txt"
OUTPUT = ROOT / "FiveGLean/TS23502/ServiceParameters.lean"

LABEL = re.compile(r"^\*\*(Inputs?|Outputs?)\s*[,(]?\s*([^*]*?)\)?\s*:?\*\*\s*:?\s*(.*)$", re.I)
NAME = re.compile(r"^\*\*Service operation name:?\*\*:?\s*(.*)$", re.I)
FIELDS = {"Ir": "requiredInputs", "Io": "optionalInputs", "Ic": "conditionalInputs",
          "Or": "requiredOutputs", "Oo": "optionalOutputs", "Oc": "conditionalOutputs"}


def natural(path):
    return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", path)]


def clean(text):
    text = text.replace("*.*", ".").replace("**.**", ".").replace("\xa0", " ")
    return text.replace("\\", "").strip()


def strip_parentheses(text):
    while True:
        out = re.sub(r"\([^()]*\)", "", text)
        out = re.sub(r"\[[^\[\]]*\]", "", out)
        if out == text:
            return text
        text = out


def top_split(text):
    """Split at commas, semicolons and full stops outside brackets."""
    out, depth, current = [], 0, ""
    for i, char in enumerate(text):
        if char in "([":
            depth += 1
        if char in ")]":
            depth = max(depth - 1, 0)
        stop = (char == "." and (i + 1 == len(text) or text[i + 1] == " ")
                and not text[: i + 1].endswith(("e.g.", "i.e."))
                and not text[:i].endswith(("e.g", "i.e")))
        if depth == 0 and (char in ",;" or stop):
            out.append(current)
            current = ""
        else:
            current += char
    out.append(current)
    return [x.strip() for x in out if x.strip()]


def tidy(segment):
    segment = strip_parentheses(segment)
    segment = re.sub(r",?\s*(as (defined|specified|described)|see clause|e\.g\.|i\.e\.).*$", "",
                     segment)
    segment = re.sub(r" (defined|specified|described) in (table|clause|ts)\b.*$", "", segment,
                     flags=re.I)
    segment = re.sub(r"^(and|or|either)\s+", "", segment.strip(' .*:"'))
    return re.sub(r" +", " ", segment).strip(" .*:")


TRAILING = re.compile(r"^if (available|corresponding information is available)$", re.I)
LEADING = re.compile(r"^(if|in the case|for newly|for updated)\b", re.I)
PREFIX = re.compile(r"^When the subscription is accepted:\s*", re.I)
INCLUDED = re.compile(r"^(First corresponding .*?) is included$", re.I)


def split_line(line):
    """Names of a comma separated line. A condition may precede a name ("if not one-time
    reporting, ...") or follow it ("..., if available")."""
    out, pending = [], False
    for segment in top_split(line):
        name = tidy(segment)
        if not name or name.lower() == "none":
            continue
        if TRAILING.match(name) and out:
            out[-1] = (out[-1][0], True)
            continue
        if LEADING.match(name):
            pending = True
            continue
        conditional = pending or bool(re.search(
            r"\(if |\[[Cc]onditional| if |\(conditional|\[[Rr]equired|if available", segment))
        for pattern in (PREFIX, INCLUDED):
            match = pattern.match(name)
            if match:
                name = match.group(1) if pattern is INCLUDED else name[match.end():]
                conditional = True
        out.append((name, conditional))
        pending = False
    return out


def irregular(paragraphs):
    return len(paragraphs) > 1 or any(
        len(strip_parentheses(s).split()) > 8 for s in top_split(paragraphs[0]))


def operations():
    """(clause, operation name, [(category, paragraphs)]) in document order."""
    result = []
    for path in sorted(glob.glob(str(SPEC / "5.2*.md")), key=natural):
        # A bold run may start after the first letter of a label ("I**nputs, Required:**").
        lines = [re.sub(r"^([IO])\*\*", r"**\1", x.strip())
                 for x in open(path, encoding="utf-8") if x.strip()]
        current = None
        for i, line in enumerate(lines):
            name = NAME.match(line)
            if name:
                current = (pathlib.Path(path).stem, clean(name.group(1)).strip(" .*"), [])
                result.append(current)
            label = LABEL.match(line)
            if label and current:
                kind = label.group(2).lower()
                category = label.group(1)[0].upper() + (
                    "c" if "cond" in kind else "o" if "opt" in kind else "r")
                paragraphs = [clean(label.group(3))]
                for following in lines[i + 1:]:
                    if following.startswith(("**", "#", "NOTE", "<", "|", "Table", "+")):
                        break
                    paragraphs.append(clean(following))
                current[2].append((category, paragraphs))
    return result


def overrides():
    table = {}
    for line in open(OVERRIDES, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        head, _, names = line.partition(":")
        key = tuple(head.split())
        table[key] = [(n.strip().rstrip("?"), n.strip().endswith("?"))
                      for n in names.split("|") if n.strip()]
    return table


def parameters():
    """(clause, operation name, {category: [(name, conditional)]}) and unused override keys."""
    table = overrides()
    used, result = set(), []
    for clause, name, lines in operations():
        fields = {}
        for category, paragraphs in lines:
            key = (clause, category)
            if key in table:
                used.add(key)
                names = table[key]
            elif len(paragraphs) == 1 and paragraphs[0].strip(". *").lower() in ("none", ""):
                names = []
            elif irregular(paragraphs):
                raise SystemExit(f"{clause} {category}: irregular line without an override")
            else:
                names = split_line(paragraphs[0])
            seen = fields.setdefault(category, [])
            seen += [n for n in names if n not in seen]
        result.append((clause, name, fields))
    return result, sorted(set(table) - used)


def lean_string(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_list(names):
    return "[" + ", ".join(f"⟨{lean_string(n)}, {str(c).lower()}⟩" for n, c in names) + "]"


HEADER = """/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 23.502: parameters of the service operations (clause 5.2)

Generated by `tools/gen_ts23502_service_parameters.py`; do not edit. The names of the input
and output parameters of every service operation, required, optional or conditional. This is a
catalogue: it states no behaviour and carries no requirement link.
-/

set_option maxRecDepth 4000

namespace FiveGLean.TS23502.ServiceParameters

/-- A parameter; `conditional` when the specification attaches a condition to it. -/
structure Parameter where
  name : String
  conditional : Bool
  deriving DecidableEq, Repr

/-- The parameters of one service operation. -/
structure Operation where
  clause : String
  name : String
  requiredInputs : List Parameter := []
  optionalInputs : List Parameter := []
  conditionalInputs : List Parameter := []
  requiredOutputs : List Parameter := []
  optionalOutputs : List Parameter := []
  conditionalOutputs : List Parameter := []
  deriving DecidableEq, Repr
"""


def main():
    result, unused = parameters()
    if unused:
        raise SystemExit(f"overrides that match no line: {unused}")
    blocks, names, size = [], [], 40
    for start in range(0, len(result), size):
        label = f"operations{start // size + 1}"
        names.append(label)
        entries = []
        for clause, name, fields in result[start:start + size]:
            parts = [f"clause := {lean_string(clause)}", f"name := {lean_string(name)}"]
            parts += [f"{FIELDS[c]} := {lean_list(fields[c])}" for c in FIELDS if fields.get(c)]
            entries.append("{ " + ",\n    ".join(parts) + " }")
        blocks.append(f"private def {label} : List Operation := [\n  "
                      + ",\n  ".join(entries) + "]\n")
    total = (f"\n/-- Every service operation of clause 5.2 ({len(result)}). -/\n"
             f"def operations : List Operation :=\n  " + " ++ ".join(names) + "\n\n"
             f"#guard operations.length == {len(result)}\n\n"
             "end FiveGLean.TS23502.ServiceParameters\n")
    OUTPUT.write_text(HEADER + "\n" + "\n".join(blocks) + total, encoding="utf-8")
    count = sum(len(v) for _, _, f in result for v in f.values())
    print(f"{len(result)} operations, {count} parameters")


if __name__ == "__main__":
    main()
