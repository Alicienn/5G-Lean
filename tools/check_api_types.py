#!/usr/bin/env python3
"""Compare the data types of the API models with the specifications.

``check_api_names.py`` asks whether a name exists. This tool asks whether it is
used in the right place:

* every Lean structure that models a data type of an OpenAPI file is compared
  attribute by attribute: ``attr`` (no such attribute in this type),
  ``presence`` (a mandatory attribute modelled as ``Option``, or an optional one
  modelled as mandatory) and ``kind`` (array, boolean or integer modelled as
  something else);
* every function from an enumeration to its wire value is compared with the
  values of the type: ``value`` (not a value of this type) and ``missing`` (a
  value the model cannot express);
* every error cause written next to an HTTP status is compared with the
  application error tables: ``cause-status``;
* mandatory and conditional attributes that neither a structure holds nor a rule
  names are reported (``omitted``); omitted optional ones are listed in
  docs/UNMODELLED_ATTRIBUTES.md;
* the statuses of each "response body" table must appear in the declarations of
  its clause (``response``).

A structure is matched to the data type of the same name, or to the one that
``tools/api_types_map.txt`` gives. Findings that are correct are listed, with the
reason, in ``tools/api_types_allow.txt``. The tool exits with 1 when a finding is
not listed. See docs/API_NAMES.md.

Usage: python3 -I tools/check_api_types.py [--report FILE] [--candidates] [--write-omitted]
(after fetch_specs.py and convert_specs.py; needs PyYAML, see
tools/requirements-api.txt)
"""
import argparse
import collections
import json
import re
import sys
import zipfile
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_api_names as names  # noqa: E402

ROOT = names.ROOT
TOOLS = Path(__file__).resolve().parent
MAP = TOOLS / "api_types_map.txt"
ALLOW = TOOLS / "api_types_allow.txt"

# Lean identifiers that cannot be written like the attribute.
ALIASES = {"instanceuri": "instance", "fromptr": "from", "link": "links", "endsd": "end"}

Finding = collections.namedtuple("Finding", "ts check key file detail")


# -------------------------------------------------------------- OpenAPI side

def load_schemas():
    """`{type name: [(ts, schema), ...]}` of every OpenAPI file."""
    lock = {e["ts"]: e for e in json.loads(names.LOCK.read_text(encoding="utf-8"))}
    loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
    schemas = collections.defaultdict(list)
    for ts in names.SPECS:
        with zipfile.ZipFile(names.ZIPS / lock[ts]["file"]) as z:
            for name in sorted(z.namelist()):
                if not name.endswith((".yaml", ".yml")):
                    continue
                text = z.read(name).decode("utf-8-sig").replace("\t", "  ")
                doc = yaml.load(text, Loader=loader)
                for key, value in ((doc.get("components") or {}).get("schemas") or {}).items():
                    schemas[key].append((ts, value))
    return schemas


class Types:
    def __init__(self, schemas):
        self.schemas = schemas

    def lookup(self, name, ts):
        """The definitions of `name`: those of `ts` when it has any."""
        found = self.schemas.get(name, [])
        own = [s for t, s in found if t == ts]
        return own or [s for _, s in found]

    def attributes(self, node, ts, seen=()):
        """`({attribute: schema}, mandatory)` of a type, `allOf` included."""
        attrs, required = {}, set()
        if not isinstance(node, dict):
            return attrs, required
        if "$ref" in node:
            name = node["$ref"].split("/")[-1]
            if name in seen:
                return attrs, required
            for sub in self.lookup(name, ts)[:1]:
                return self.attributes(sub, ts, seen + (name,))
        attrs.update(node.get("properties") or {})
        required.update(node.get("required") or [])
        for sub in node.get("allOf") or []:
            a, r = self.attributes(sub, ts, seen)
            attrs.update(a)
            required |= r
        return attrs, required

    def kind(self, node, ts, depth=0):
        """`(JSON type or None, nullable)`."""
        if not isinstance(node, dict) or depth > 8:
            return None, False
        nullable = bool(node.get("nullable"))
        if "$ref" in node:
            name = node["$ref"].split("/")[-1]
            if name == "NullValue":
                return None, True
            for sub in self.lookup(name, ts)[:1]:
                k, n = self.kind(sub, ts, depth + 1)
                return k, n or nullable
            return None, nullable
        if node.get("type"):
            return node["type"], nullable
        if "properties" in node or "allOf" in node:
            return "object", nullable
        kinds = set()
        for key in ("anyOf", "oneOf"):
            for sub in node.get(key) or []:
                k, n = self.kind(sub, ts, depth + 1)
                nullable |= n
                if k:
                    kinds.add(k)
        return (kinds.pop() if len(kinds) == 1 else None), nullable

    def values(self, node, depth=0):
        """Enumeration values of a type."""
        if not isinstance(node, dict) or depth > 5:
            return set()
        out = {str(v) for v in node.get("enum") or [] if v is not None}
        for key in ("anyOf", "oneOf", "allOf"):
            for sub in node.get(key) or []:
                out |= self.values(sub, depth + 1)
        return out


def norm(attribute):
    """The attribute name without the differences forced by Lean identifiers:
    `«instance»`, `protected_`, `fiveQi` for `5qi`, `_links`, `grant_type`."""
    name = attribute.strip("«»").replace("_", "").replace("-", "").lower()
    name = re.sub(r"^five(?=g|qi)", "5", re.sub(r"^three(?=g)", "3", name))
    return ALIASES.get(name, name)


# ---------------------------------------------------------------- Text side

CAPTION = re.compile(r"Definition of type[ \t]+([A-Za-z0-9_]+)")


def table_rows(block):
    """Cells of the rows of the first table of `block`, HTML or pipe form."""
    html = block.find("<table")
    pipe = re.search(r"^\|", block, re.M)
    if html >= 0 and (not pipe or html < pipe.start()):
        for row in re.findall(r"<tr.*?</tr>", block[html:block.find("</table>", html)], re.S):
            yield [re.sub(r"<[^>]+>|\s+", " ", c).strip()
                   for c in re.findall(r"<td.*?</td>", row, re.S)]
    elif pipe:
        for line in block[pipe.start():].split("\n"):
            if not line.startswith("|"):
                break
            yield [c.strip() for c in line.strip("|").split("|")]


def definition_tables():
    """`{(ts, type): {normalised attribute: (attribute, P)}}` of the "Definition of type"
    tables."""
    tables = collections.defaultdict(dict)
    for ts in names.SPECS:
        for f in sorted((names.RAW / ts[:2] / ts.replace(".", "")).glob("*.md")):
            text = f.read_text(encoding="utf-8").replace("\\_", "_")
            found = list(CAPTION.finditer(text))
            for i, m in enumerate(found):
                end = found[i + 1].start() if i + 1 < len(found) else len(text)
                for cells in table_rows(text[m.end():end]):
                    if len(cells) >= 3 and cells[2] in ("M", "C", "O"):
                        tables[ts, m.group(1)][norm(cells[0])] = (cells[0], cells[2])
    return tables


# ----------------------------------------------------------------- Lean side

STRUCTURE = re.compile(r"^structure\s+([\w'.]+)[^\n]*?\bwhere[ \t]*\n((?:[ \t]+[^\n]*\n|\n)*)",
                       re.M)
FIELD = re.compile(r"^  («[^»]+»|[A-Za-z_][\w'?]*)[ \t]*:(?!=)[ \t]*([^\n]*)", re.M)
FUNCTION = re.compile(r"^def\s+([\w']+)\.([\w']+)\s*:\s*\1\s*→\s*(String|Nat)\b[^\n]*\n"
                      r"((?:[ \t]+\|[^\n]*\n)+)", re.M)
CASE = re.compile(r"\|\s*((?:\.[\w'«»]+\s*\|?\s*)+)[^=\n|]*=>\s*(\"[^\"]*\"|\d+)")


def strip_comments(text):
    """The text without comments, line numbers kept."""
    def blank(m):
        return "\n" * m.group().count("\n")
    previous = None
    while previous != text:
        previous = text
        text = re.sub(r"/-(?:(?!/-).)*?-/", blank, text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def structures(text):
    """`(name, line, [(field, type, has default)])`."""
    for m in STRUCTURE.finditer(text):
        fields = []
        for field, rest in FIELD.findall(m.group(2)):
            ty, sep, _ = rest.partition(":=")
            fields.append((field, ty.strip(), bool(sep)))
        yield m.group(1).split(".")[-1], text.count("\n", 0, m.start()) + 1, fields


def shape(ty):
    """`(is Option, is List, JSON type of the base or None, base)`."""
    opt = ty.startswith("Option ")
    ty = ty[7:].strip() if opt else ty
    ty = ty[1:-1] if ty.startswith("(") and ty.endswith(")") else ty
    lst = ty.startswith("List ")
    ty = ty[5:].strip() if lst else ty
    base = {"Bool": "boolean", "Nat": "integer", "Int": "integer", "String": "string"}.get(ty)
    return opt, lst, base, ty


def kind_mismatch(kind, lst, base):
    """A difference of JSON type that the model cannot justify. A string that
    encodes a time, a bit rate or a list, and an object kept as an opaque string
    or number, are accepted abstractions."""
    if kind == "array":
        return not lst and base is not None
    if kind == "boolean":
        return lst or base not in (None, "boolean")
    if kind in ("integer", "number"):
        return lst or base not in (None, "integer")
    return False


def read_table(path, width, form):
    """Lines `a b ... # reason` with `width` fields before the reason."""
    rows = {}
    if path.exists():
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip() or line.startswith("#"):
                continue
            entry, _, reason = line.partition(" # ")
            fields = entry.split()
            if len(fields) != width or not reason.strip():
                sys.exit(f"{path.name}:{n}: expected `{form}`")
            rows[tuple(fields)] = reason.strip()
    return rows


def matched_type(types, mapping, ts, rel, struct, fields):
    """The OpenAPI type that `struct` models and its definition, or None."""
    name = mapping.get((ts, struct), struct)
    if name == "-":
        return None
    mine = {norm(f) for f, _, _ in fields}
    best = None
    for node in types.lookup(name, ts):
        attrs, required = types.attributes(node, ts)
        common = len(mine & {norm(a) for a in attrs})
        if attrs and (best is None or common > best[0]):
            best = (common, attrs, required)
    if best is None:
        return None
    # A structure that shares only the name is a state of the model.
    if (ts, struct) not in mapping and best[0] * 2 < len(mine):
        return None
    return name, best[1], best[2]


def check_structures(types, tables, mapping, ts, rel, text):
    """A difference is reported only when the OpenAPI file and the definition
    table of the clause both disagree with the model."""
    for struct, _, fields in structures(text):
        match = matched_type(types, mapping, ts, rel, struct, fields)
        if not match:
            continue
        name, attrs, required = match
        by_norm = {norm(a): a for a in attrs}
        table = tables.get((ts, name), {})
        for field, ty, default in fields:
            key = f"{struct}.{field}"
            attr = by_norm.get(norm(field))
            if attr is None:
                if norm(field) not in table:
                    yield Finding(ts, "attr", key, rel, f"no attribute of {name}")
                continue
            column = table.get(norm(field), (None, None))[1]
            kind, nullable = types.kind(attrs[attr], ts)
            opt, lst, base, core = shape(ty)
            node = attrs[attr]
            if kind == "array" and node.get("maxItems") == 1:
                kind = None  # exactly one element
            if attr in required and opt and not nullable and column not in ("C", "O"):
                yield Finding(ts, "presence", key, rel, f"mandatory in {name}, modelled Option")
            if attr not in required and column != "M" \
                    and not (opt or lst or default or core == "Bool" or "default" in node):
                yield Finding(ts, "presence", key, rel, f"optional in {name}, modelled mandatory")
            if kind_mismatch(kind, lst, base):
                yield Finding(ts, "kind", key, rel, f"{kind} in {name}, modelled {ty}")


def wire_functions(text):
    """`(type, function, result type, {constructor: value})`."""
    for m in FUNCTION.finditer(text):
        cases = {}
        for constructors, value in CASE.findall(m.group(4)):
            for c in re.findall(r"\.([\w'«»]+)", constructors):
                cases[c] = value.strip('"')
        yield m.group(1), m.group(2), m.group(3), cases


def check_enumerations(types, mapping, ts, rel, text):
    for enum, fun, result, cases in wire_functions(text):
        name = mapping.get((ts, enum), enum)
        if result != "String" or name == "-" or not cases:
            continue
        values = set(cases.values())
        known = max((types.values(n) for n in types.lookup(name, ts)),
                    key=lambda v: len(v & values), default=set())
        if not values & known:
            continue
        for v in sorted(values - known):
            yield Finding(ts, "value", f"{enum}.{v}", rel, f"not a value of {name}")
        for v in sorted(known - values):
            yield Finding(ts, "missing", f"{enum}.{v}", rel, f"value of {name} not modelled")


CAUSE = r"[A-Z][A-Z0-9]*(?:_[A-Z0-9]+)+"


def error_tables():
    """`{(ts, cause): statuses}` of the application error tables."""
    table = collections.defaultdict(set)
    for ts in names.SPECS:
        for f in sorted((names.RAW / ts[:2] / ts.replace(".", "")).glob("*.md")):
            text = f.read_text(encoding="utf-8").replace("\\_", "_")
            for m in re.finditer(r"^[ \t]*\|[ \t]*(%s)[ \t]*(?:\([^|\n]*\))?[ \t]*\|[ \t]*([345]\d\d)\b"
                                 % CAUSE, text, re.M):
                table[ts, m.group(1)].add(m.group(2))
            for m in re.finditer(r"<td[^>]*>\s*(?:<p>)?\s*(%s)\s*(?:</p>)?\s*</td>\s*<td[^>]*>"
                                 r"\s*(?:<p>)?\s*([345]\d\d)\b" % CAUSE, text):
                table[ts, m.group(1)].add(m.group(2))
    return table


def status_pairs(path, text):
    """`(status, cause, line)` written together in a module."""
    toks = names.lex(path.read_text(encoding="utf-8"))
    skip = {",", "some", ":=", "cause"}
    for i, t in enumerate(toks):
        if t.kind != "str" or t.decl in names.TEST_COMMANDS:
            continue
        value = names.unquote(t.text)
        if not re.fullmatch(CAUSE, value):
            continue
        j = i - 1
        while j > max(0, i - 5) and toks[j].text in skip:
            j -= 1
        if toks[j].kind == "num" and re.fullmatch(r"[345]\d\d", toks[j].text):
            yield toks[j].text, value, t.line
        elif i + 2 < len(toks) and toks[i + 1].text == "," \
                and re.fullmatch(r"[345]\d\d", toks[i + 2].text):
            yield toks[i + 2].text, value, t.line
    # `def E.status` and `def E.cause` of the same enumeration
    by_type = collections.defaultdict(dict)
    for enum, fun, result, cases in wire_functions(text):
        causes = all(re.fullmatch(CAUSE, v) for v in cases.values())
        if result == "Nat" and re.search(r"(?i)status|code", fun):
            by_type[enum]["status"] = cases
        elif result == "String" and causes:
            by_type[enum]["cause"] = cases
    for enum, pair in by_type.items():
        if len(pair) == 2:
            for c, cause in pair["cause"].items():
                if c in pair["status"]:
                    yield pair["status"][c], cause, 0


def check_causes(table, ts, rel, path, text):
    seen = set()
    for status, cause, _ in status_pairs(path, text):
        allowed = set().union(*(table.get((t, cause), set()) for t in (ts, *names.COMMON)))
        if allowed and status not in allowed and (status, cause) not in seen:
            seen.add((status, cause))
            yield Finding(ts, "cause-status", f"{cause}.{status}", rel,
                          f"the tables give {'/'.join(sorted(allowed))}")


# --------------------------------------------------------------- response tables

RESPONSE_CAPTION = re.compile(r"Table\s+[\w.\-]+?\s*:\s*[^\n]*?[Rr]esponse [Bb]od")
TABLE_CAPTION = re.compile(r"^[ \t]*(?:\*\*)?Table\s+[\w.\-]+\s*:[^\n]*", re.M)
# Design guidelines, not the API of a service.
NO_SERVICE = ("29.500", "29.501")
DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*\n?)?(?:private |protected |noncomputable )?"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w'.«»]+)"
    r"[^\n]*\n(?:[ \t|][^\n]*\n|\n(?=[ \t]))*", re.M)


def response_tables():
    """`{(ts, clause): statuses}` of the "response body" tables."""
    tables = collections.defaultdict(set)
    for ts in names.SPECS:
        if ts in NO_SERVICE:
            continue
        for f in sorted((names.RAW / ts[:2] / ts.replace(".", "")).glob("*.md")):
            text = f.read_text(encoding="utf-8").replace("\\_", "_")
            captions = list(TABLE_CAPTION.finditer(text))
            for i, m in enumerate(captions):
                if not RESPONSE_CAPTION.match(m.group().strip(" *")):
                    continue
                end = captions[i + 1].start() if i + 1 < len(captions) else len(text)
                for cells in table_rows(text[m.end():end]):
                    for cell in cells[1:]:
                        code = re.match(r"\s*([1-5]\d\d)\b", cell)
                        if code:
                            tables[ts, f.stem].add(code.group(1))
                            break
    return tables


def declarations():
    """The declarations that state something about each clause: those linked to one of its
    requirements, or named after it. Also every definition by name, to follow references."""
    by_clause = collections.defaultdict(list)
    by_name = collections.defaultdict(lambda: collections.defaultdict(str))
    for ts, path in names.module_files():
        text = strip_comments(path.read_text(encoding="utf-8"))
        for m in DECLARATION.finditer(text + "\n"):
            body, name = m.group(), m.group(1)
            by_name[ts][name.split(".")[-1]] += body
            attribute = re.match(r"@\[([^\]]*)\]", body)
            clauses = {(t[:2] + "." + t[2:], c) for t, c in re.findall(
                r'"REQ-(\d+)-([\w.]+)-\d+"', attribute.group(1) if attribute else "")}
            named = re.match(r"c(\d+(?:_[0-9A-Z]+)+?)(?:_(?:op|query|bodies|created|redirects))?$",
                             name)
            if named:
                clauses.add((ts, named.group(1).replace("_", ".")))
            for clause in clauses:
                by_clause[clause].append(body)
    return by_clause, by_name


def statuses_of(bodies, definitions):
    """The statuses written in the declarations and in the definitions they refer to."""
    seen, todo, text = set(), list(bodies), []
    while todo:
        body = todo.pop()
        text.append(body)
        code = re.sub(r'"[^"]*"|@\[[^\]]*\]', "", body)
        for word in re.findall(r"(?<![\w])[A-Za-z_][\w']*", code):
            if word in definitions and word not in seen:
                seen.add(word)
                todo.append(definitions[word])
    code = re.sub(r"@\[[^\]]*\]", "", "\n".join(text))
    found = set(re.findall(r"(?<![\w.\-])([1-5]\d\d)(?![\w.\-])", code))
    if "redirects := true" in code:
        found |= {"307", "308"}
    return found


def check_responses():
    tables = response_tables()
    by_clause, by_name = declarations()
    modelled = {ts for ts, _ in names.module_files()}
    for (ts, clause), wanted in sorted(tables.items()):
        if ts not in modelled:
            continue
        if (ts, clause) not in by_clause:
            yield Finding(ts, "response", clause, "-", "no declaration for this response table")
            continue
        missing = wanted - statuses_of(by_clause[ts, clause], by_name[ts])
        if missing:
            yield Finding(ts, "response", clause, "-",
                          f"statuses of the response table not modelled: {', '.join(sorted(missing))}")


def candidates(types, mapping):
    """Structures that match no type by name but share most attributes with one."""
    shapes = []
    for name, found in types.schemas.items():
        for ts, node in found:
            attrs, _ = types.attributes(node, ts)
            if attrs:
                shapes.append((ts, name, {norm(a) for a in attrs}))
    for ts, path in names.module_files():
        text = strip_comments(path.read_text(encoding="utf-8"))
        rel = path.relative_to(ROOT).as_posix()
        for struct, _, fields in structures(text):
            mine = {norm(f) for f, _, _ in fields}
            if (ts, struct) in mapping or len(mine) < 3 \
                    or matched_type(types, mapping, ts, rel, struct, fields):
                continue
            best = max(((len(mine & p) / len(mine), len(mine & p), n)
                        for t, n, p in shapes if t == ts), default=(0, 0, ""))
            if best[0] >= 0.6 and best[1] >= 3:
                print(f"{ts} {struct} {best[2]} # {best[1]}/{len(mine)} in {rel}")


# ------------------------------------------------------------ omitted attributes

OMITTED_DOC = ROOT / "docs" / "UNMODELLED_ATTRIBUTES.md"

# A line of a module that states something about presence.
RULE = re.compile(r"\b(Rule|required|forbidden|content|value|shall\w*|permitted|may|should|"
                  r"requiredWhen|absentWhen|present\w*|absent\w*|mandatory|requireIf|onlyWhen)\b")


def spec_models(types, mapping):
    """For each spec: its structures, and its module lines without comments."""
    structs, lines = collections.defaultdict(list), collections.defaultdict(list)
    for ts, path in names.module_files():
        text = strip_comments(path.read_text(encoding="utf-8"))
        rel = path.relative_to(ROOT).as_posix()
        lines[ts] += text.split("\n")
        for struct, _, fields in structures(text):
            match = matched_type(types, mapping, ts, rel, struct, fields)
            structs[ts].append((struct, match[0] if match else None, fields))
    return structs, lines


def modelled_fields(structs):
    """`{type: attributes held by the structures that model it}`. A structure that models no
    data type of its own is a group of attributes of the structures that hold it."""
    helpers = collections.defaultdict(list)
    for struct, name, fields in structs:
        if name is None:
            helpers[struct] += fields

    def expand(fields, seen):
        for field, ty, _ in fields:
            yield norm(field)
            for word in re.findall(r"[A-Za-z_][\w']*", ty):
                if word in helpers and word not in seen:
                    seen.add(word)
                    yield from expand(helpers[word], seen)

    held = collections.defaultdict(set)
    for _, name, fields in structs:
        if name is not None:
            held[name] |= set(expand(fields, set()))
    return held


def named_by_rule(lines, attr):
    """Whether a rule of the modules names the attribute."""
    lean = re.sub(r"^5", "five", re.sub(r"^3", "three", attr))
    pattern = re.compile(r'"(?:[\w.]*[.:+])?%s\b|(?<![\w])\.«?%s»?\b'
                         % (re.escape(attr), re.escape(lean)))
    return any(pattern.search(line) and RULE.search(line) for line in lines)


def omitted_attributes(types, tables, mapping):
    """`(findings for M and C attributes, {(ts, type): [optional attributes]})`: attributes of the
    definition table of a modelled type that no structure holds and no rule names."""
    structs, lines = spec_models(types, mapping)
    findings, optional = [], {}
    for ts in sorted(structs):
        for name, have in sorted(modelled_fields(structs[ts]).items()):
            for attr, column in tables.get((ts, name), {}).values():
                if norm(attr) in have or column not in ("M", "C", "O") \
                        or named_by_rule(lines[ts], attr):
                    continue
                if column == "O":
                    optional.setdefault((ts, name), []).append(attr)
                else:
                    findings.append(Finding(
                        ts, "omitted", f"{name}.{attr}", "-",
                        f"{'mandatory' if column == 'M' else 'conditional'} attribute, "
                        "neither a field nor named by a rule"))
    return findings, optional


def omitted_rows(optional):
    return [f"| {ts} | {name} | {', '.join(f'`{a}`' for a in sorted(attrs))} |"
            for (ts, name), attrs in sorted(optional.items())]


def write_omitted(optional):
    total = sum(len(a) for a in optional.values())
    OMITTED_DOC.write_text("""# Optional attributes that the API models omit

Generated by `python3 -I tools/check_api_types.py --write-omitted`; do not edit by hand.

Each row lists the optional (`O`) attributes of a "Definition of type" table that no Lean
structure of the type holds and no rule of the specification's modules names. They are not
modelled: no theorem says anything about them. Mandatory and conditional attributes may not be
omitted, CI reports them (docs/API_NAMES.md). Data types that no structure models at all are not
listed.

""" + f"{total} attributes of {len(optional)} data types.\n\n"
        + "| TS | Data type | Omitted optional attributes |\n|---|---|---|\n"
        + "\n".join(omitted_rows(optional)) + "\n", encoding="utf-8")


def unlisted_omissions(optional):
    """Omitted optional attributes that the document does not list, and listed ones that are no
    longer omitted."""
    listed = set()
    if OMITTED_DOC.exists():
        for line in OMITTED_DOC.read_text(encoding="utf-8").splitlines():
            m = re.match(r"\| (\d\d\.\d+) \| (\S+) \| (.*) \|$", line)
            if m:
                listed |= {(m[1], m[2], a) for a in re.findall(r"`([^`]+)`", m[3])}
    found = {(ts, name, a) for (ts, name), attrs in optional.items() for a in attrs}
    return sorted(found - listed), sorted(listed - found)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--report", type=Path, help="write every finding to this TSV file")
    ap.add_argument("--candidates", action="store_true",
                    help="list structures that could be added to api_types_map.txt")
    ap.add_argument("--write-omitted", action="store_true",
                    help="regenerate the list of omitted optional attributes")
    args = ap.parse_args()
    types = Types(load_schemas())
    mapping = {(ts, lean): name for (ts, lean, name) in
               read_table(MAP, 3, "ts LeanType SpecType # reason")}
    if args.candidates:
        candidates(types, mapping)
        return
    table = error_tables()
    tables = definition_tables()
    findings = []
    for ts, path in names.module_files():
        text = strip_comments(path.read_text(encoding="utf-8"))
        rel = path.relative_to(ROOT).as_posix()
        findings += check_structures(types, tables, mapping, ts, rel, text)
        findings += check_enumerations(types, mapping, ts, rel, text)
        findings += check_causes(table, ts, rel, path, text)
    omitted, optional = omitted_attributes(types, tables, mapping)
    findings += omitted
    findings += check_responses()
    if args.write_omitted:
        write_omitted(optional)
    if args.report:
        args.report.write_text("".join(
            "\t".join(f) + "\n" for f in findings), encoding="utf-8")
    allow = read_table(ALLOW, 3, "ts check key # reason")
    failures = [f for f in findings if (f.ts, f.check, f.key) not in allow]
    for f in failures:
        print(f"{f.file}: {f.check} {f.key}: {f.detail} (TS {f.ts})")
    stale = set(allow) - {(f.ts, f.check, f.key) for f in findings}
    for key in sorted(stale):
        print(f"warning: unused exception: {' '.join(key)}")
    unlisted, listed = unlisted_omissions(optional)
    for ts, name, attr in unlisted:
        print(f"{OMITTED_DOC.name}: omitted optional attribute not listed: {name}.{attr} (TS {ts}); "
              "run with --write-omitted")
    for ts, name, attr in listed:
        print(f"warning: listed as omitted but modelled: {name}.{attr} (TS {ts})")
    print(f"check_api_types: {len(failures) + len(unlisted)} unexplained findings, "
          f"{len(allow) - len(stale)} exceptions used, {len(stale)} unused")
    sys.exit(1 if failures or unlisted else 0)


if __name__ == "__main__":
    main()
