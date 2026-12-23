#!/usr/bin/env python3
"""Compare the table links of TS 38.212 with the tables of the document.

    python3 -I tools/check_ts38212_cells.py --out FILE

Reads the .docx of `.cache/specs/zip/` (with `ts38212_docx`, its own reader of tables and
equations), the converted text of `raw/` (only to find the table cell that each requirement
sentence comes from), `build/links.json` and `build/requirements.json`. It shares nothing with
the `gen_ts38212_*` generators.

For each linked declaration it checks every value that its statement holds against the cell of
the document that holds it. A link is confirmed only when all of that is right and the cells of
the requirement sentence are among the cells compared. A link that the script cannot judge gets
no line (see docs/VALIDATION.md). Differences are printed on standard error.

A statement is read from the Lean source of the declaration. The few definitions that a
statement names (`r19Extra`, `ePart1Raw`, `uciCrcLen`) are read from the model as well, so a
change there is compared too. In the mapping order tables of clause 6.3.1.1.2 for reports
without PMI, "as in Table X" is a cross-reference to the width of the field: the position, the
field and its indices are compared, the widths are compared where Table X itself is linked.
"""
import argparse
import collections
import hashlib
import itertools
import json
import math
import random
import re
import sys
import zipfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402
import extract_reqs as ex  # noqa: E402
import ts38212_docx as dx  # noqa: E402

TSN = "38212"


class Unsupported(Exception):
    """The script cannot judge this declaration."""


class Mismatch(Exception):
    """The declaration and the document differ."""


def need(ok, why):
    if not ok:
        raise Mismatch(why)


# ---------------------------------------------------------------- where a requirement is

CAPTION = re.compile(r"Table\s*([0-9][0-9A-Za-z.]*-[0-9A-Za-z-]+)(?:\s*:| [A-Z])")
TAG = re.compile(r"<(/?)(table|tr|td|th)\b([^>]*)>")


class MdTable:
    def __init__(self, cap, pipe):
        self.cap, self.pipe, self.row, self.busy = cap, pipe, -1, set()

    def open_cell(self, attrs):
        col = 0
        while (self.row, col) in self.busy:
            col += 1
        rs = int((re.search(r'rowspan="(\d+)"', attrs) or [0, 1])[1])
        cs = int((re.search(r'colspan="(\d+)"', attrs) or [0, 1])[1])
        self.busy.update((self.row + r, col + k) for r in range(rs) for k in range(cs))
        return (self.row, col)


def walk(text):
    """(table or None, (row, col) of an HTML cell or None) of every unit of a clause, in the
    order in which `extract_reqs.scan` counts them."""
    table, cell, cap = None, None, None
    for line in text.split("\n"):
        t = line.strip()
        if t.startswith("|"):
            if table is None or not table.pipe:
                table = MdTable(cap, True)
            cell = None
        else:
            # A pipe table goes on to the next empty line: a formula fence breaks its rows.
            if table is not None and table.pipe and not t:
                table = None
            for m in TAG.finditer(t):
                close, name, attrs = m.groups()
                if name == "table":
                    table = None if close else MdTable(cap, False)
                    cell = None
                elif name == "tr" and not close:
                    table.row += 1
                elif name in ("td", "th") and not close:
                    cell = table.open_cell(attrs)
            if table is None:
                m = CAPTION.match(ex.normalise(t)) if t else None
                if m:
                    cap = m[1]
        for _ in ex.units(line, rows=True, boundaries=True):
            yield table, cell


def positions():
    """{requirement id: (sentence, sha256, caption of the table or None, HTML cell or None)}."""
    tsdir = c.RAW / "38" / TSN
    meta = json.loads((tsdir / "index.json").read_text(encoding="utf-8"))
    texts = {}
    _, reqs = ex.process_ts(tsdir, texts=texts)
    wanted = collections.defaultdict(list)
    for r in reqs:
        wanted[r["clause"]].append(r)
    out = {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        if cid not in wanted:
            continue
        text = (tsdir / cl["file"]).read_text(encoding="utf-8")
        units = list(walk(text))
        found = list(ex.scan(text, True, recover=False))
        base = {x[0] for x in found}
        found += [x for x in ex.scan(text, True, recover=True) if x[0] not in base]
        for n, (pos, _, sentence, content) in enumerate(found, 1):
            if content:
                rid = f"REQ-{TSN}-{cid}-{n:03d}"
                if texts[rid] != sentence:
                    sys.exit(f"{rid}: the positions do not follow the numbering of extract_reqs")
                table, cell = units[pos[0]]
                cap = table.cap if table else None
                out[rid] = (sentence, hashlib.sha256(sentence.encode("utf-8")).hexdigest(), cap,
                            cell if table and not table.pipe else None, table is not None)
    return out


# ---------------------------------------------------------------- the tables of the document

class Table:
    def __init__(self, cap, title, cells):
        self.cap, self.title = cap, title
        self.cells = {(r, col): " ; ".join(ps) for r, col, _, _, ps in cells}
        self.paras = {(r, col): ps for r, col, _, _, ps in cells}
        self.span = {(r, col): (rs, cs) for r, col, rs, cs, _ in cells}
        self.nrows = max(r + rs for r, _, rs, _, _ in cells)

    def row(self, r):
        """The cells that start in row r, from left to right."""
        return [(k, self.cells[k]) for k in sorted(self.cells) if k[0] == r]

    def at(self, r, col):
        """The cell that covers grid column col of row r."""
        for (r0, c0), (rs, cs) in self.span.items():
            if r0 <= r < r0 + rs and c0 <= col < c0 + cs:
                return (r0, c0)
        raise Mismatch(f"Table {self.cap}: no cell at row {r}, column {col}")


class Document:
    def __init__(self):
        lock = json.loads((ROOT / "specs" / "specs.lock").read_text(encoding="utf-8"))
        entry = next(e for e in lock if e["ts"] == "38.212")
        path = c.CACHE_ZIP / entry["file"]
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            sys.exit(f"{path} is not the archive of specs.lock")
        with zipfile.ZipFile(path) as z:
            names = sorted(n for n in z.namelist() if n.endswith(".docx"))
            doc = dx.Docx(z.read(names[0]))
        self.tables = {}
        for cap, found in doc.tables().items():
            title, cells = found[0]
            self.tables[cap] = Table(cap, title, cells)

    def __getitem__(self, cap):
        if cap not in self.tables:
            raise Mismatch(f"no Table {cap} in the document")
        return self.tables[cap]


def key(s):
    """A cell text without what the two readings of the document may write differently."""
    s = re.sub(r"[\s_{}^\\$`*×]", "", s.replace("…", "..."))
    return s.replace("<br/>", "").replace("<br>", "")


def cells_of(doc, pos):
    """The alternatives for the cells of the document that a requirement sentence is: a list
    of sets of (caption, row, column). The sentence must be confirmed in every one of them."""
    sentence, _, cap, cell, in_table = pos
    if cap is None or cap not in doc.tables:
        return []
    table = doc.tables[cap]
    if cell is not None:
        return [{(cap, *cell)}] if cell in table.cells else []
    if not in_table:
        return []
    if sentence.startswith("ROW "):
        want = key(sentence[4:])
        out = []
        for r in range(table.nrows):
            row = table.row(r)
            if ";".join(key(t) for _, t in row) == want:
                out.append({(cap, *k) for k, t in row if t not in ("", "...", "…")})
        return out
    want = key(sentence.lstrip("` |"))
    return [{(cap, *k)} for k, t in table.cells.items() if key(t) == want]


# ---------------------------------------------------------------- formulas

def comb(n, k):
    n, k = int(round(n)), int(round(k))
    return math.comb(n, k) if 0 <= k <= n else 0


def ceil_log2(x):
    return 0 if x <= 1 else (x - 1).bit_length()


TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*)|(\(|\)|\[|\]|,|\+|-|\*|/|<=|≤|<|>|≥|=|∧|=>))")


def lean_tokens(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            raise Unsupported(f"Lean expression: {s[i:i + 20]!r}")
        out.append(("num", int(m[1])) if m[1] else ("id", m[2]) if m[2] else ("op", m[3]))
        i = m.end()
    return out


class Lean:
    """An expression of the statements, as a function of the variables."""

    def __init__(self, text):
        self.t, self.i = lean_tokens(text), 0
        self.fn = self.expr()
        if self.i != len(self.t):
            raise Unsupported(f"Lean expression not read to its end: {text}")

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def eat(self, value):
        if self.peek()[1] != value:
            raise Unsupported(f"expected {value}")
        self.i += 1

    def expr(self):
        if self.peek() == ("id", "if"):
            self.i += 1
            cond = self.cond()
            self.eat("then")
            a = self.expr()
            self.eat("else")
            b = self.expr()
            return lambda e: a(e) if cond(e) else b(e)
        if self.peek() == ("id", "fun"):
            self.i += 1
            var = self.t[self.i][1]
            self.i += 1
            self.eat("=>")
            body = self.expr()
            return lambda e: (lambda x: body({**e, var: x}))
        left = self.term()
        while self.peek()[1] in ("+", "-"):
            op = self.t[self.i][1]
            self.i += 1
            right = self.term()
            left = (lambda a, b: lambda e: a(e) + b(e))(left, right) if op == "+" else (
                lambda a, b: lambda e: max(a(e) - b(e), 0))(left, right)
        return left

    def cond(self):
        parts = [self.rel()]
        while self.peek()[1] == "∧":
            self.i += 1
            parts.append(self.rel())
        return lambda e: all(p(e) for p in parts)

    def rel(self):
        a = self.expr()
        op = self.peek()[1]
        ops = {"<": lambda x, y: x < y, "≤": lambda x, y: x <= y, ">": lambda x, y: x > y,
               "≥": lambda x, y: x >= y, "=": lambda x, y: x == y}
        if op not in ops:
            return lambda e: bool(a(e))
        self.i += 1
        b = self.expr()
        return lambda e: ops[op](a(e), b(e))

    def term(self):
        left = self.app()
        while self.peek()[1] in ("*", "/"):
            op = self.t[self.i][1]
            self.i += 1
            right = self.app()
            left = (lambda a, b: lambda e: a(e) * b(e))(left, right) if op == "*" else (
                lambda a, b: lambda e: a(e) // b(e) if b(e) else 0)(left, right)
        return left

    def starts_atom(self):
        kind, v = self.peek()
        return kind == "num" or (kind == "id" and v not in ("then", "else")) or v in ("(", "[")

    def app(self):
        kind, v = self.peek()
        functions = {"ceilLog2": (1, ceil_log2), "comb": (2, comb), "min": (2, min), "max": (2, max),
                     "ceilDiv": (2, lambda a, b: (a + b - 1) // b),
                     "typeIIAmplitudeCountBits": (1, lambda n: ceil_log2(max(2 * n - 1, 0)))}
        if kind == "id" and v in functions:
            self.i += 1
            arity, f = functions[v]
            args = [self.atom() for _ in range(arity)]
            return lambda e: f(*[a(e) for a in args])
        return self.atom()

    def atom(self):
        kind, v = self.peek()
        if kind == "num":
            self.i += 1
            return lambda e: v
        if v == "[":
            self.i += 1
            items = []
            while self.peek()[1] != "]":
                items.append(self.expr())
                if self.peek()[1] == ",":
                    self.i += 1
            self.i += 1
            return lambda e: [x(e) for x in items]
        if v == "(":
            self.i += 1
            inner = self.expr()
            self.eat(")")
            return self.method(inner)
        if kind == "id":
            self.i += 1
            if v.endswith(".sum"):
                base = v[:-4]
                return lambda e: sum(e[base])
            if v.endswith(".length"):
                base = v[:-7]
                return lambda e: len(e[base])
            if v.endswith(".map"):
                base = v[:-4]
                f = self.atom()
                return self.method(lambda e: [f(e)(x) for x in e[base]])
            return lambda e: e[v]
        raise Unsupported(f"Lean expression at {v!r}")

    def method(self, inner):
        if self.peek() == ("id", "sum"):
            raise Unsupported("method")
        if self.peek()[0] == "id" and self.peek()[1] == ".sum":
            self.i += 1
            return lambda e: sum(inner(e))
        return inner


def lean(text):
    text = text.strip()
    m = re.fullmatch(r"\((\w+)\.map fun (\w+) => (.*)\)\.sum", text)
    if m:
        lst, var, body = m.groups()
        f = Lean(body).fn
        return lambda e: sum(f({**e, var: x}) for x in e[lst])
    return Lean(text).fn


def group(s, i):
    """The content of the brace group that opens at s[i], and the index after it."""
    if s[i] != "{":
        raise Unsupported(f"formula: no group in {s}")
    depth = 0
    for j in range(i, len(s)):
        depth += {"{": 1, "}": -1}.get(s[j], 0)
        if not depth:
            return s[i + 1:j], j + 1
    raise Unsupported(f"formula: unbalanced braces in {s}")


class Doc:
    """A formula of the document (linear text of `ts38212_docx`), as a function of the values of
    its symbols. A symbol is a letter with its subscript and superscript, e.g. `K^{NZ}`."""

    def __init__(self, s):
        self.s, self.i = s, 0

    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in " ":
            self.i += 1

    def looking(self, *words):
        self.ws()
        return next((w for w in words if self.s.startswith(w, self.i)), None)

    def take(self, *words):
        w = self.looking(*words)
        if w:
            self.i += len(w)
        return w

    def eat(self, word):
        if not self.take(word):
            raise Unsupported(f"formula: {word!r} expected at {self.s[self.i:]!r} of {self.s!r}")

    def done(self):
        self.ws()
        return self.i >= len(self.s)

    def cell(self):
        """A whole cell: a value, possibly under a condition with `N/A` otherwise."""
        na = lambda e: 0
        if self.take("N/A if", "NA if"):
            cond = self.cond()
            self.take(";", ",")
            self.take(";")
            value = self.expr()
            self.eat("otherwise")
            result = lambda e: 0 if cond(e) else value(e)
        elif self.take("N/A", "NA"):
            result = na
        else:
            value = self.expr()
            if self.take("if"):
                cond = self.cond()
                self.take(",", ";")
                if not self.take("N/A", "NA"):
                    raise Unsupported(f"formula: {self.s!r}")
                self.eat("otherwise")
                result = lambda e: value(e) if cond(e) else 0
            else:
                result = value
        self.take(".")
        if not self.done():
            raise Unsupported(f"formula not read to its end: {self.s!r}")
        return result

    def cond(self):
        parts = [self.chain()]
        while self.take("and"):
            parts.append(self.chain())
        return lambda e: all(p(e) for p in parts)

    def chain(self):
        if self.take("Mode1 is configured"):
            return lambda e: e["mode1"]
        ops = {"<": lambda x, y: x < y, "≤": lambda x, y: x <= y, ">": lambda x, y: x > y,
               "≥": lambda x, y: x >= y, "=": lambda x, y: x == y}
        values, found = [self.expr()], []
        while self.looking(*ops):
            found.append(ops[self.take(*ops)])
            values.append(self.expr())
        if not found:
            raise Unsupported(f"formula: no relation in {self.s!r}")
        return lambda e: all(op(values[i](e), values[i + 1](e)) for i, op in enumerate(found))

    def expr(self):
        sign = self.take("+", "-")
        left = self.term()
        if sign == "-":
            left = (lambda a: lambda e: -a(e))(left)
        while True:
            self.ws()
            # A paragraph break inside one formula.
            if self.s.startswith(";", self.i) and self.s[self.i + 1:].lstrip()[:1] in ("+", "-"):
                self.i += 1
            op = self.take("+", "-")
            if not op:
                return left
            right = self.term()
            left = (lambda a, b: lambda e: a(e) + b(e))(left, right) if op == "+" else (
                lambda a, b: lambda e: a(e) - b(e))(left, right)

    def starts_factor(self):
        self.ws()
        if self.looking("if", "otherwise", "and", "NA", "N/A"):
            return False
        return self.i < len(self.s) and (self.s[self.i].isalnum() or self.s[self.i] in "(⌈⌊{")

    def term(self):
        left = self.factor()
        while True:
            explicit = self.take("*", "/")
            if not explicit and not self.starts_factor():
                return left
            right = self.factor()
            left = (lambda a, b: lambda e: a(e) * b(e))(left, right) if explicit != "/" else (
                lambda a, b: lambda e: a(e) / b(e) if b(e) else 0)(left, right)

    def factor(self):
        self.ws()
        m = re.compile(r"\d+").match(self.s, self.i)
        if m:
            self.i = m.end()
            v = int(m[0])
            return lambda e: v
        if self.take("⌈"):
            a = self.expr()
            self.eat("⌉")
            return lambda e: math.ceil(a(e) - 1e-9)
        if self.take("⌊"):
            a = self.expr()
            self.eat("⌋")
            return lambda e: math.floor(a(e) + 1e-9)
        if self.take("(", "{"):
            close = ")" if self.s[self.i - 1] == "(" else "}"
            a = self.expr()
            self.eat(close)
            return a
        if self.take("log_{2}", "log2"):
            if self.looking("("):
                a = self.factor()
            else:
                a = self.term()
            return lambda e: math.log2(a(e)) if a(e) > 0 else 0
        for name, f in (("min", min), ("max", max)):
            if self.take(name):
                self.eat("(")
                args = [self.expr()]
                while self.take(","):
                    args.append(self.expr())
                self.eat(")")
                return lambda e: f(a(e) for a in args)
        if self.take("frac"):
            num, self.i = group(self.s, self.i)
            den, self.i = group(self.s, self.i)
            a, b = Doc(num).whole(), Doc(den).whole()
            return lambda e: a(e) / b(e)
        if self.take("mat"):
            body, self.i = group(self.s, self.i)
            parts = body.split("&")
            if len(parts) != 2:
                raise Unsupported(f"formula: matrix {body!r}")
            a, b = Doc(parts[0]).whole(), Doc(parts[1]).whole()
            return lambda e: comb(a(e), b(e))
        if self.take("sum"):
            low, self.i = group(self.s, self.i)
            high, self.i = group(self.s, self.i)
            body, self.i = group(self.s, self.i)
            m = re.fullmatch(r"\s*(\w)\s*=\s*1\s*", low)
            if not m:
                raise Unsupported(f"formula: sum from {low!r}")
            top, term = Doc(high).whole(), Doc(body).whole()
            return lambda e: sum(term({**e, "#": k}) for k in range(1, int(top(e)) + 1))
        ch = self.s[self.i] if self.i < len(self.s) else ""
        if not ch.isalpha():
            raise Unsupported(f"formula: {self.s[self.i:]!r} in {self.s!r}")
        self.i += 1
        name, sub, sup = ch, "", ""
        while self.i < len(self.s) and self.s[self.i] in "_^":
            mark = self.s[self.i]
            body, self.i = group(self.s, self.i + 1)
            body = body.replace(" ", "")
            if mark == "_":
                sub += body
            else:
                sup += body
        symbol = name + (f"_{{{sub}}}" if sub else "") + (f"^{{{sup}}}" if sup else "")
        if "σ(n)" in sub:
            return lambda e: e[symbol][e["#"] - 1]
        return lambda e: e[symbol]

    def whole(self):
        a = self.expr()
        if not self.done():
            raise Unsupported(f"formula not read to its end: {self.s!r}")
        return a


# ---------------------------------------------------------------- Lean declarations

def split_top(s, seps):
    """Split at the separators that are outside every bracket."""
    out, depth, last, i = [], 0, 0, 0
    while i < len(s):
        ch = s[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif not depth and ch in seps:
            out.append(s[last:i])
            last = i + 1
        i += 1
    out.append(s[last:])
    return [x.strip() for x in out]


def unparen(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, ch in enumerate(s):
            depth += {"(": 1, ")": -1}.get(ch, 0)
            if not depth and i < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


class Decl:
    """A linked declaration: its name, and its statement or body without docstring and
    attributes, on one line."""

    def __init__(self, name, file, line, end, sources):
        self.name, self.file = name.split(".")[-1], Path(file).name
        lines = sources.setdefault(file, (ROOT / file).read_text(encoding="utf-8").split("\n"))
        text = "\n".join(lines[line - 1:end])
        text = re.sub(r"(?s)/-.*?-/", " ", text)
        text = re.sub(r'(?s)@\[\s*req(?:\s+"[^"]*")+\s*\]', " ", text)
        self.text = " ".join(x.split("--")[0] for x in text.split("\n"))
        self.text = re.sub(r"\s+", " ", self.text).strip()
        m = re.match(r"(?:private )?(theorem|def|abbrev|lemma) ([\w.']+) ?(.*)", self.text)
        if not m:
            raise Unsupported("not a definition or a theorem")
        self.kind, rest = m[1], m[3]
        depth, colon, assign = 0, None, None
        for i, ch in enumerate(rest):
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩":
                depth -= 1
            elif not depth and rest.startswith(":=", i):
                assign = i
                break
            elif not depth and ch == ":" and colon is None:
                colon = i
        if assign is None:
            raise Unsupported("no body")
        self.binders = rest[:colon if colon is not None else assign].strip()
        self.type = rest[colon + 1:assign].strip() if colon is not None else ""
        self.body = rest[assign + 2:].strip()

    def conjuncts(self):
        """The statement as a flat list of conjuncts."""
        def flat(s):
            s = unparen(s)
            parts = split_top(s, "∧")
            if len(parts) == 1:
                return [s]
            return [x for p in parts for x in flat(p)]
        return flat(self.type)


# ---------------------------------------------------------------- CsiCells: width formulas

# Lean function prefix -> suffix of the table name in clause 6.3.2.1.2.
# `r15X2` and `r16X2` are the models of `X2` of the tables with and without port selection, and `psr17X1`/`psr17X2` of Tables -2B
# and -2D (see CsiWidthColumns).
WIDTH_TABLES = {"r15": ("1", "2"), "r16": ("1A", "2A"), "cjt": ("1B",), "dop": ("1C",), "r15Ps": ("2",),
                "r16Ps": ("2A",), "psr17": ("2B", "2D"), "cjtPs": ("2C",)}
# Lean function -> names of its arguments.
WIDTH_ARGS = {
    "r15X1": "p L v", "r15X2": "amp nPsk K2 M1 M2 v", "r16X1": "p L v Knz", "r16X2": "L N3 M v Knz",
    "cjtX1": "p Ls v Knz", "cjtX2": "Ls N3 M v Knz O3 mode1", "dopX1": "p L v Knz Q",
    "dopX2": "L N3 M v Knz N4 Q", "r15PsX1": "ports d L v", "r15PsX2": "amp nPsk K2 M1 M2 v",
    "r16PsX1": "ports d L v Knz", "r16PsX2": "L N3 M v Knz", "psr17X1": "ports K1 N M v",
    "psr17X2": "K1 M v Knz", "cjtPsX1": "ports K1s N M v", "cjtPsX2": "K1s N3 M v Knz O3 mode1",
}


def width_columns(table, section):
    """(header row of the block, grid column, field name) of the field columns of section
    `X_{1}` or `X_{2}`, in the order of the document. A section can be printed in two blocks."""
    out = []
    for r in range(table.nrows):
        for (r0, c0), title in table.row(r):
            if not title.startswith("Information field") or section not in title:
                continue
            rs, cs = table.span[(r0, c0)]
            out += [(r0, k[1], t) for k, t in table.row(r0 + rs) if c0 <= k[1] < c0 + cs]
    return out


def width_rows(table, header):
    """(row, rank, conditions of the label) of the rows of the block whose header is in `header`."""
    out, inside = [], False
    for r in range(table.nrows):
        row = table.row(r)
        if not row:
            continue
        if any(t.startswith("Information field") for _, t in row):
            inside = r == header
            continue
        label_key, label = row[0]
        m = re.match(r"Rank ?= ?(\d)(.*)", label)
        if inside and m and label_key[1] == 0:
            out.append((r, int(m[1]), m[2].strip(" ;")))
    return out


def sample(rng, conditions):
    """Random values of the symbols of the width tables. Small ranges, so that both sides of the
    printed conditions (`N>M=2`, `N_{4}>2`, `K^{NZ}=K_{1}M`) are drawn."""
    e = {s: rng.randint(2, 8) for s in ("O_{1}", "O_{2}", "N_{1}", "N_{2}", "O_{3}", "d")}
    e["K_{1}"] = 2 * rng.randint(1, 8)
    e["L"] = rng.randint(2, 6)
    e["N_{3}"] = rng.randint(1, 19) if conditions.get("N3") == "low" else rng.randint(20, 40)
    e["N_{PSK}"] = rng.choice((4, 8, 16))
    e["K^{(2)}"] = rng.choice((4, 6))
    for i in range(1, 5):
        e[f"M_{{{i}}}"] = rng.randint(1, 9)
    e["M"] = rng.choice((1, 2, 2, 3, 4))
    e["N"] = rng.choice((2, 2, 3, 4, 6))
    e["N_{4}"] = rng.choice((1, 2, 4, 8))
    e["Q"] = rng.choice((1, 2))
    e["P_{CSI-RS}"] = rng.choice((4, 8, 12, 16, 24, 32))
    n0 = rng.randint(1, 4)
    e["N_{0}"] = n0
    e["L_{σ(n)}"] = [rng.randint(1, 6) for _ in range(n0)]
    e["K_{1,σ(n)}"] = [rng.choice((4, 8, 12, 16)) for _ in range(n0)]
    e["mode1"] = rng.random() < 0.7
    return e


def lean_env(f, e, rank):
    """The variables of the Lean statements for one draw of the symbols of a row of rank `rank`."""
    out = {
        "p.n1": e["N_{1}"], "p.n2": e["N_{2}"], "p.o1": e["O_{1}"], "p.o2": e["O_{2}"], "L": e["L"],
        "Knz": e["K^{NZ}"], "N3": e["N_{3}"], "nPsk": e["N_{PSK}"], "K2": e["K^{(2)}"],
        "M1": e["M_{1}"], "M2": e["M_{2}"], "Q": e["Q"], "N4": e["N_{4}"], "ports": e["P_{CSI-RS}"],
        "K1": e["K_{1}"], "d": e["d"], "O3": e["O_{3}"], "Ls": e["L_{σ(n)}"], "K1s": e["K_{1,σ(n)}"],
        "mode1": e["mode1"], "N": e["N"],
        # `M` is the `M_v` of the rank of the row in the tables of clause 5.2.2.2.5 of TS 38.214,
        # and the `M` of `N > M = 2` in the Rel-17 tables.
        "M": e["M"] if f.startswith(("psr", "cjtPs")) else e[f"M_{{{rank}}}"],
    }
    return out


def csi_width(decl, doc, caps):
    """Theorems `(f args)[i]? = some (formula)` of CsiCells."""
    verified = set()
    hyp = re.search(r"\((_?h) : (N3 ≤ 19|19 < N3)\)", decl.binders)
    n3 = None if not hyp else ("low" if hyp[2] == "N3 ≤ 19" else "high")
    for part in decl.conjuncts():
        m = re.fullmatch(r"\((\w+) ([^()]*)\)\[(\d+)\]\? = some \((.*)\)", part)
        if not m or m[1] not in WIDTH_ARGS:
            raise Unsupported(part)
        f, args, index, value = m[1], m[2].split(), int(m[3]), m[4]
        names = WIDTH_ARGS[f].split()
        need(len(args) == len(names), f"arguments of {f}")
        given = dict(zip(names, args))
        for name, arg in given.items():
            need(arg == name or name in ("v", "amp"), f"{f}: argument {name} is {arg}")
        rank = int(given["v"])
        wanted = [t for t in WIDTH_TABLES[f[:-2]] if f"6.3.2.1.2-{t}" in caps]
        need(len(wanted) == 1, f"{f}: the requirements are in {sorted(caps)}")
        table = doc[f"6.3.2.1.2-{wanted[0]}"]
        section = "X_{%s}" % f[-1]
        columns = width_columns(table, section)
        need(index < len(columns), f"Table {table.cap}: no field {index} in {section}")
        header, column, field = columns[index]
        rows = []
        for r, v, label in width_rows(table, header):
            if v != rank:
                continue
            flat = label.replace(" ", "").strip(";/")
            amp = re.search(r"SBAmp(on|off)", flat)
            if amp:
                if "amp" in given and given["amp"] != ("true" if amp[1] == "on" else "false"):
                    continue
                flat = (flat[:amp.start()] + flat[amp.end():]).strip(";/")
            if flat:
                if flat not in ("N_{3}≤19", "N_{3}>19"):
                    raise Unsupported(f"row label {label!r}")
                if n3 != ("low" if "≤" in flat else "high"):
                    continue
            rows.append(r)
        # A statement about a column that does not depend on `subbandAmplitude` holds for the
        # two rows of its rank.
        need(rows and (len(rows) == 1 or "amp" not in given),
             f"Table {table.cap}: rows of rank {rank} under the hypothesis: {rows}")
        stated = lean(value)
        for row in rows:
            cell = table.at(row, column)
            document = Doc(table.cells[cell]).cell()
            rng = random.Random(38212)
            for _ in range(600):
                e = sample(rng, {"N3": n3 or rng.choice(("low", "high"))})
                # Every layer has a non-zero coefficient.
                e["K^{NZ}"] = rank * rng.randint(1, 12)
                env = lean_env(f, e, rank)
                if rng.random() < 0.3:
                    e["K^{NZ}"] = env["Knz"] = rank * e["K_{1}"] * env["M"]
                elif rng.random() < 0.3:
                    e["K^{NZ}"] = env["Knz"] = rank * sum(e["K_{1,σ(n)}"]) * env["M"]
                e["M_{υ}"] = e["M_{v}"] = env["M"]
                if f.startswith(("psr", "cjtPs")):
                    e["M"] = env["M"]
                e["υ"] = rank
                want, have = document(e), stated(env)
                need(abs(have - want) < 1e-6,
                     f"Table {table.cap} row {row} {field}: the document says {table.cells[cell]!r}"
                     f" = {want}, the statement {value!r} = {have}")
            verified.add((table.cap, *cell))
            verified.add((table.cap, *table.at(row, 0)))
    return verified


# ---------------------------------------------------------------- antenna port tables

def one_cap(caps):
    need(len(caps) == 1, f"the requirements are in several tables: {sorted(caps)}")
    return next(iter(caps))


def numbers(text):
    """`0-3,12` as [0, 1, 2, 3, 12]."""
    out = []
    for part in text.replace(" ", "").split(","):
        m = re.fullmatch(r"(\d+)(?:-(\d+))?", part)
        if not m:
            raise Unsupported(f"not a list of numbers: {text!r}")
        out += range(int(m[1]), int(m[2] or m[1]) + 1)
    return out


def headers(table):
    return {col: table.cells[(0, col)] for r, col in table.cells if r == 0}


def lean_list(text):
    """A Lean list literal `[a, b]` of items, as strings."""
    m = re.fullmatch(r"\[(.*)\]", text.strip())
    if not m:
        raise Unsupported(f"not a list: {text[:40]}")
    return [x for x in split_top(m[1], ",") if x]


AP_HEADERS = {
    "Value": "value", "Number of DMRS CDM group(s) without data": "cdm", "DMRS port(s)": "ports",
    "Number of front-load symbols": "front", "Orthogonal sequence index for OCC length =2": "occ2",
    "Orthogonal sequence index for OCC length =4": "occ4",
}


def ap_rows(decl, doc, caps):
    """Definitions of antenna port rows: `⟨value, cdmGroups, ports, front, nscid, occ⟩`."""
    cap = one_cap(caps)
    m = re.fullmatch(r"ulAp(\d+[A-Z]?)_\d+", decl.name)
    if not m or cap != f"7.3.1.1.2-{m[1]}":
        raise Unsupported(f"{decl.name} and Table {cap}")
    table = doc[cap]
    columns = {}
    for col, head in headers(table).items():
        if head.strip() not in AP_HEADERS:
            raise Unsupported(f"column {head!r}")
        columns[AP_HEADERS[head.strip()]] = col
    by_value = {table.cells[(r, 0)]: r for r in range(1, table.nrows) if (r, 0) in table.cells}
    verified = set()
    for item in lean_list(decl.body):
        fields = split_top(re.fullmatch(r"⟨(.*)⟩", item)[1], ",")
        need(len(fields) == 6, f"row {item}")
        value, cdm, ports, front, nscid, occ = fields
        need(value in by_value, f"Table {cap}: no row of value {value}")
        r = by_value[value]

        def text(name):
            return table.cells[table.at(r, columns[name])]
        port_text, *seed = text("ports").split(", n_{SCID}=")
        need(int(cdm) == int(text("cdm")), f"Table {cap} value {value}: CDM groups {text('cdm')}, not {cdm}")
        need([int(x) for x in lean_list(ports)] == numbers(port_text),
             f"Table {cap} value {value}: ports {port_text}, not {ports}")
        want_front = int(text("front")) if "front" in columns else 1
        need(int(front) == want_front, f"Table {cap} value {value}: front-load {want_front}, not {front}")
        want_seed = f"some {int(seed[0])}" if seed else "none"
        need(nscid == want_seed, f"Table {cap} value {value}: n_SCID {want_seed}, not {nscid}")
        want_occ = "none"
        if "occ2" in columns:
            want_occ = f"some ({int(text('occ2'))}, {int(text('occ4'))})"
        need(occ == want_occ, f"Table {cap} value {value}: OCC {want_occ}, not {occ}")
        verified.update((cap, *table.at(r, col)) for col in columns.values())
    return verified


# ---------------------------------------------------------------- precoding tables

def doc_index(text):
    if text == "":
        return "blank"
    if text == "...":
        return "dots"
    m = re.fullmatch(r"(\d+)(?:-(\d+))?", text)
    if not m:
        raise Unsupported(f"index cell {text!r}")
    return f"val {int(m[1])} {int(m[2] or m[1])}"


def doc_precoder(text):
    if text == "":
        return "blank"
    if text == "...":
        return "dots"
    if re.fullmatch(r"(?:\d+ layers?: )?[Rr]eserved", text):
        return "reserved"
    m = re.fullmatch(r"(\d+) layers?: TPMI ?= ?(\d+)", text)
    if not m:
        raise Unsupported(f"precoder cell {text!r}")
    return f"pmi {int(m[1])} {int(m[2])}"


def precoding_rows(decl, doc, caps):
    """Definitions `List (List (PIdx × PCell))`: consecutive printed rows of one table."""
    cap = one_cap(caps)
    m = re.fullmatch(r"pmi(\d+[A-Z]?)_\d+", decl.name)
    if not m or cap != f"7.3.1.1.2-{m[1]}":
        raise Unsupported(f"{decl.name} and Table {cap}")
    table = doc[cap]
    model = []
    for row in lean_list(decl.body):
        pairs = []
        for item in lean_list(row):
            index, cell = split_top(re.fullmatch(r"\((.*)\)", item)[1], ",")
            pairs.append((index.lstrip("."), cell.lstrip(".")))
        model.append(pairs)
    printed = []
    for r in range(1, table.nrows):
        row = [t for _, t in table.row(r)]
        need(len(row) % 2 == 0 and len(row) == len(headers(table)), f"Table {cap} row {r}: {len(row)} cells")
        printed.append([(doc_index(row[i]), doc_precoder(row[i + 1])) for i in range(0, len(row), 2)])
    starts = [i for i in range(len(printed)) if printed[i:i + len(model)] == model]
    need(starts, f"Table {cap}: the rows of {decl.name} are not rows of the table, in order")
    return {(cap, *k) for i in starts for r in range(i + 1, i + 1 + len(model)) for k, _ in table.row(r)}


# ---------------------------------------------------------------- SRI tables

def combos(n, k):
    return [list(x) for x in itertools.combinations(range(n), k)]


def clog(n):
    return ceil_log2(n)


def sri_table(n, lmax):
    return [x for k in range(min(lmax, n)) for x in combos(n, k + 1)]


class SriDoc:
    """One SRI table of the document."""

    def __init__(self, table):
        self.t, title = table, table.title
        head = headers(table)
        m = re.match(r"SRI(?:\(s\)| combinations) for (\d+) layers, N_\{SRS\} ?> ?\d", title)
        self.layers = int(m[1]) if m else None
        self.columns = {}
        for col, text in head.items():
            m = re.search(r"SRI\(s\).*N_\{SRS\} ?= ?(\d+)", text)
            if m:
                self.columns[int(m[1])] = col
        lmax = re.search(r"L_\{max\} ?= ?(\d+)", title)
        self.lmax = int(lmax[1]) if lmax else None
        # A table of the second field alone restarts its values with each number of layers.
        self.second = title.startswith("Second SRI indication")

    def rows(self, n):
        """(row, first value, last value, cell) of the column of `n` SRS resources, and the number
        of layers of the block for a table of the second field."""
        col = self.columns[n]
        out, previous, layers = [], None, 1
        for r in range(1, self.t.nrows):
            if (r, col) not in self.t.cells or (r, col - 1) not in self.t.cells:
                continue
            value, cell = self.t.cells[(r, col - 1)], self.t.cells[(r, col)]
            m = re.fullmatch(r"(\d+)(?:-(\d+))?", value)
            if not m:
                continue
            first, last = int(m[1]), int(m[2] or m[1])
            if previous is not None and first <= previous:
                layers += 1
            previous = last
            out.append((r, first, last, cell, layers))
        return out


def combo_cell(cell):
    """(index, number of resources) of a cell `s_0^i,s_1^i,...`."""
    parts = re.findall(r"s_\{(\d+)\}\^\{(\d+)\}", cell)
    if not parts or ",".join(f"s_{{{a}}}^{{{b}}}" for a, b in parts) != cell.replace(" ", ""):
        return None
    if [int(a) for a, _ in parts] != list(range(len(parts))) or len({b for _, b in parts}) != 1:
        raise Unsupported(f"cell {cell!r}")
    return int(parts[0][1]), len(parts)


def sri(decl, doc, caps):
    """Theorems of SriTableRows: lists of equations about `sriTable` and `combos`."""
    d = SriDoc(doc[one_cap(caps)])
    table, cap = d.t, d.t.cap
    m = re.fullmatch(r"\(\[(.*)\] : List Bool\)\.all id = true", decl.type)
    if not m:
        raise Unsupported(decl.type[:60])
    verified = set()
    for item in split_top(m[1], ","):
        first = re.fullmatch(r"\(sriTable (\d+) (\d+)\)\[(\d+)\]\? == some \[([\d, ]*)\]", item)
        ref = re.fullmatch(r"\(sriTable (\d+) (\d+)\)\[(\d+)\]\? == \(combos (\d+) (\d+)\)\[(\d+)\]\? && (\d+) < \(combos (\d+) (\d+)\)\.length", item)
        comb_ = re.fullmatch(r"\(combos (\d+) (\d+)\)\[(\d+)\]\? == (none|some \[[\d, ]*\])", item)
        length = re.fullmatch(r"\(sriTable (\d+) (\d+)\)\.length == (\d+) && decide \(2 \^ sriBits (\d+) (\d+) == (\d+)\)", item)
        length2 = re.fullmatch(r"\(combos (\d+) (\d+)\)\.length == (\d+) && (\d+) == 2 \^ sri2Bits (\d+) (\d+)", item)
        if first or ref:
            need(d.layers is None and not d.second, f"Table {cap}: not a table of the whole field")
            g = first or ref
            n, lmax, value = int(g[1]), int(g[2]), int(g[3])
            need(lmax == d.lmax, f"Table {cap}: Lmax is {d.lmax}, not {lmax}")
            rows = [x for x in d.rows(n) if x[1] == value == x[2]]
            need(len(rows) == 1, f"Table {cap} N={n}: rows of value {value}: {len(rows)}")
            r, _, _, cell, _ = rows[0]
            if first:
                need([int(x) for x in first[4].split(",")] == numbers(cell),
                     f"Table {cap} N={n} value {value}: {cell!r}, not {first[4]}")
            else:
                cn, k, i = int(ref[4]), int(ref[5]), int(ref[6])
                need((cn, int(ref[8]), int(ref[9]), int(ref[7])) == (n, n, k, i), f"references of {item}")
                need(combo_cell(cell) == (i, k), f"Table {cap} N={n} value {value}: {cell!r}, not index {i} of {k}")
                need(i < len(combos(n, k)), item)
            need(value < len(sri_table(n, lmax)), item)
            col = d.columns[n]
            verified.update({(cap, r, col), (cap, r, col - 1)})
        elif comb_:
            n, k, i, want = int(comb_[1]), int(comb_[2]), int(comb_[3]), comb_[4]
            have = combos(n, k)[i] if i < len(combos(n, k)) else None
            need((want == "none") == (have is None) and (have is None or want == "some [%s]" % ", ".join(map(str, have))),
                 f"combos {n} {k} [{i}] is {have}, not {want}")
            if d.layers is not None:
                need(k == d.layers, f"Table {cap} is for {d.layers} layers, not {k}")
                col = d.columns[n]
                rows = [r for r in range(1, table.nrows) if combo_cell(table.cells.get((r, 0), "")) == (i, k)]
                need(len(rows) == 1, f"Table {cap}: rows of index {i}: {len(rows)}")
                cell = table.cells.get((rows[0], col), "")
                need(cell == "" if have is None else cell != "" and numbers(cell) == have,
                     f"Table {cap} N={n} index {i}: {cell!r}, not {have}")
                verified.update({(cap, rows[0], col), (cap, rows[0], 0)})
            else:
                need(d.second and have is not None, f"Table {cap}: {item}")
                rows = [x for x in d.rows(n) if x[1] == i == x[2] and x[4] == k]
                need(len(rows) == 1, f"Table {cap} N={n} block {k}: rows of value {i}: {len(rows)}")
                r, _, _, cell, _ = rows[0]
                need(numbers(cell) == have, f"Table {cap} N={n} value {i} of {k} layers: {cell!r}, not {have}")
                col = d.columns[n]
                verified.update({(cap, r, col), (cap, r, col - 1)})
        elif length:
            n, lmax, size = int(length[1]), int(length[2]), int(length[3])
            need((int(length[4]), int(length[5])) == (n, lmax) and lmax == d.lmax and not d.second, f"Table {cap}: {item}")
            field = int(length[6])
            need(len(sri_table(n, lmax)) == size and 2 ** clog(size) == field, item)
            rows = [x for x in d.rows(n) if x[1] == size and x[2] == field - 1 and x[3].lower() == "reserved"]
            need(len(rows) == 1, f"Table {cap} N={n}: no reserved row {size}..{field - 1}")
            col = d.columns[n]
            verified.update({(cap, rows[0][0], col), (cap, rows[0][0], col - 1)})
        elif length2:
            n, k, size, field = (int(length2[x]) for x in (1, 2, 3, 4))
            lmax = int(length2[6])
            need(int(length2[5]) == n and lmax == d.lmax and d.second, f"Table {cap}: {item}")
            need(len(combos(n, k)) == size, item)
            need(field == 2 ** clog(max(len(combos(n, x + 1)) for x in range(min(lmax, n)))), item)
            rows = [x for x in d.rows(n) if x[4] == k and x[1] == size and x[2] == field - 1
                    and re.fullmatch(rf"{k} layers?: reserved", x[3])]
            need(len(rows) == 1, f"Table {cap} N={n}: no reserved row {size}..{field - 1} for {k} layers")
            col = d.columns[n]
            verified.update({(cap, rows[0][0], col), (cap, rows[0][0], col - 1)})
        else:
            raise Unsupported(item)
    return verified


# ---------------------------------------------------------------- numeric tables of 5.x to 7.x

PAIR_TABLES = {"polarIntlMax": ("5.3.1.1-1", ("m", "Π_{IL}^{max}(m)")),
               "polarSeq1024": ("5.3.1.2-1", ("W(Q_{i}^{N_{max}})", "Q_{i}^{N_{max}}")),
               "subBlockPattern": ("5.4.1.1-1", ("i", "P(i)")),
               "pbchInterleaver": ("7.1.1-1", ("j", "G(j)"))}


def table_rows(decl, doc, caps):
    """Theorems of TableRows: literal entries that the data of the encoders contains."""
    cap = one_cap(caps)
    table = doc[cap]
    verified = set()

    def rows():
        return range(1, table.nrows)
    m = re.fullmatch(r"(\[.*\])\.all \(fun e => (\w+)\.getD e\.1 (\S+) == e\.2\) = true", decl.type)
    contains = re.fullmatch(r"(\[.*\])\.all \(fun e => pucchUciSets\.contains e\) = true", decl.type)
    if m:
        entries = [split_top(re.fullmatch(r"\((.*)\)", x)[1], ",") for x in lean_list(m[1])]
        name = m[2]
        if name in PAIR_TABLES:
            want_cap, heads = PAIR_TABLES[name]
            need(cap == want_cap and m[3] == "0", f"{name} and Table {cap}")
            found = [t for _, t in table.row(0)]
            need(len(found) % 2 == 0 and all(key(found[i]) == key(heads[0]) and key(found[i + 1]) == key(heads[1])
                                             for i in range(0, len(found), 2)), f"Table {cap}: headers {found[:2]}")
            index = {}
            for r in rows():
                for col in range(0, len(found), 2):
                    if table.cells.get((r, col), "") != "":
                        need(int(table.cells[(r, col)]) not in index, f"Table {cap}: index printed twice")
                        index[int(table.cells[(r, col)])] = (r, col)
            for i, v in entries:
                r, col = index[int(i)]
                need(int(table.cells[(r, col + 1)]) == int(v), f"Table {cap} index {i}: {table.cells[(r, col + 1)]}, not {v}")
                verified.update({(cap, r, col), (cap, r, col + 1)})
        elif name == "basisSeq":
            need(cap == "5.3.3.3-1", f"{name} and Table {cap}")
            index = {table.cells[(r, 0)]: r for r in rows()}
            for i, v in entries:
                r = index[i]
                row = [t for _, t in table.row(r)]
                need(lean_list(v.lstrip("#")) == row[1:], f"Table {cap} row {i}: {row[1:]}, not {v}")
                verified.update((cap, *k) for k, _ in table.row(r))
        elif name == "liftingSets":
            need(cap == "5.3.2-1", f"{name} and Table {cap}")
            index = {table.cells[(r, 0)]: r for r in rows()}
            for i, v in entries:
                r = index[i]
                need(numbers(table.cells[(r, 1)].strip("{}")) == [int(x) for x in lean_list(v)],
                     f"Table {cap} row {i}: {table.cells[(r, 1)]}, not {v}")
                verified.update({(cap, r, 0), (cap, r, 1)})
        else:
            raise Unsupported(name)
    elif contains:
        need(cap == "6.3.1.6-1", f"pucchUciSets and Table {cap}")
        for item in lean_list(contains[1]):
            duration, dmrs, sets = split_top(re.fullmatch(r"\((.*)\)", item)[1], ",")
            dmrs = [int(x) for x in lean_list(dmrs)]
            sets = [[int(x) for x in lean_list(s)] for s in lean_list(sets)]
            hits = []
            current = None
            for r in rows():
                current = table.cells.get((r, 0), current)
                if (r, 1) in table.cells and current == duration and numbers(table.cells[(r, 1)].strip("{}")) == dmrs:
                    hits.append(r)
            need(len(hits) == 1, f"Table {cap}: rows of duration {duration}, DMRS {dmrs}: {len(hits)}")
            r = hits[0]
            need(int(table.cells[(r, 2)]) == len(sets), f"Table {cap} row {r}: {table.cells[(r, 2)]} sets, not {len(sets)}")
            for j in range(3, 6):
                text = table.cells.get((r, j), "")
                have = sets[j - 3] if j - 3 < len(sets) else None
                need((text in ("", "-") and have is None) or (have is not None and numbers(text.strip("{}")) == have),
                     f"Table {cap} row {r} set {j - 2}: {text!r}, not {have}")
            verified.update((cap, *table.at(r, j)) for j in range(6))
    else:
        raise Unsupported(decl.type[:80])
    return verified


# ---------------------------------------------------------------- the run

# ---------------------------------------------------------------- CsiTypeICells

# Table of clause 6.3.1.1.2 -> (Lean function of the statements, grid column of its index 0).
TYPE1_LISTS = {"r19ModeA": ("1A", 1), "r19ModeB": ("1B", 1), "mpColumns": ("2", 2), "mpR19Bits": ("2A", 1)}


def prop(text):
    """A hypothesis over the panel, as a function of the variables."""
    text = unparen(text)
    for sep, fold in (("∨", any), ("∧", all)):
        parts = split_top(text, sep)
        if len(parts) > 1:
            subs = [prop(p) for p in parts]
            return lambda e, subs=subs, fold=fold: fold(f(e) for f in subs)
    return Lean("if " + text + " then 1 else 0").fn


def r19_extra():
    """`r19Extra`, read from its definition: the only model function that the statements name."""
    source = (ROOT / "FiveGLean" / "TS38212" / "CsiTypeIColumns.lean").read_text(encoding="utf-8")
    m = re.search(r"(?s)def r19Extra \(p : Panel\) \(i13 : Nat\) : List Nat :=\s*(if .*?)\n\n", source)
    need(m is not None, "definition of r19Extra not found")
    return lean(" ".join(m[1].split()))


def panel_env(n1, n2, i13):
    """A panel, with the oversampling factors of Table 5.2.2.2.1-2 of TS 38.214 (4 and 4, or
    4 and 1 when `N2 = 1`), for the Lean names and for the symbols of the document."""
    o2 = 1 if n2 == 1 else 4
    return {"p.n1": n1, "p.n2": n2, "p.o1": 4, "p.o2": o2, "p.ports": 2 * n1 * n2, "i13": i13,
            "N_{1}": n1, "N_{2}": n2, "O_{1}": 4, "O_{2}": o2, "i_{1,3}": i13}


PANELS = [(n1, n2) for n1 in range(1, 33) for n2 in range(1, 17)]


def width_cell(text):
    """A cell of the tables as a function of the variables: the list of the widths of the field,
    empty when it is not reported."""
    text = text.strip().rstrip(".")
    if text == "N/A":
        return lambda e: []
    m = re.fullmatch(r"If i_\{1,3\}=0, (\(.*?\)) ?;[ ;]*If i_\{1,3\}=1, (\(.*?\))", text)
    if m:
        a, b = width_cell(m[1]), width_cell(m[2])
        return lambda e: a(e) if e["i13"] == 0 else b(e)
    if text.startswith("(") and len(split_top(unparen(text), ",")) > 1:
        parts = [Doc(x).whole() for x in split_top(unparen(text), ",")]
    else:
        parts = [Doc(text).whole()]
    return lambda e: [f(e) for f in parts]


def type1_label(label):
    """The cases of a row label: ranks, number of panels, codebook mode, whether `N1 N2 = 2`, and
    the condition on the panel as a function."""
    m = re.match(r"Rank ?= ?(\d(?:(?: ?, ?| or )\d)*) ?,? ?(.*)$", label.strip())
    if not m:
        raise Unsupported(f"row label {label!r}")
    ranks, rest = {int(x) for x in re.findall(r"\d", m[1])}, m[2]
    found = {}
    for name, pattern in (("ng", r"N_\{g\} ?= ?(\d)"), ("mode", r"codebookMode ?= ?(\d)"),
                          ("two", r"N_\{1\}N_\{2\} ?(=|>) ?2")):
        hit = re.search(pattern, rest)
        found[name] = hit[1] if hit else None
        rest = re.sub(pattern, "", rest)
    ports = None
    for pattern, test in ((r">=16 CSI-RS ports", lambda x: x >= 16), (r">4 CSI-RS ports", lambda x: x > 4),
                          (r">2 CSI-RS ports", lambda x: x > 2), (r"8 or 12 CSI-RS ports", lambda x: x in (8, 12)),
                          (r"(?<![\d>=])4 CSI-RS ports", lambda x: x == 4)):
        if re.search(pattern, rest):
            ports, rest = test, re.sub(pattern, "", rest)
            break
    rest = re.sub(r"\bwith\b|;", "", rest).strip(" ,")
    choices = []
    for branch in re.split(r" ?or ", rest) if rest else []:
        tests = []
        for atom in branch.split(","):
            hit = re.fullmatch(r"N_\{([12])\} ?(=|>) ?(\d+)", atom.strip())
            if not hit:
                raise Unsupported(f"row label {label!r}: {atom!r}")
            index, op, bound = int(hit[1]) - 1, hit[2], int(hit[3])
            tests.append((index, op, bound))
        choices.append(tests)

    def condition(n1, n2):
        if ports and not ports(2 * n1 * n2):
            return False
        return not choices or any(all((n1, n2)[i] == k if op == "=" else (n1, n2)[i] > k for i, op, k in t)
                                  for t in choices)
    return ranks, found["ng"], found["mode"], found["two"], condition


def type1(decl, doc, caps):
    """Theorems of CsiTypeICells: every cell of one row of a PMI table, for every case that the
    label of the row covers."""
    cap = one_cap(caps)
    table = doc[cap]
    verified = set()
    hyps = []
    for h in re.findall(r"\((_\w+|h\w*) : ([^()]*(?:\([^()]*\)[^()]*)*)\)", decl.binders):
        hyps.append(prop(h[1]))
    extra = r19_extra()
    facts = []  # (rank, ng, mode, two, column or field, value function)
    for part in decl.conjuncts():
        m = re.fullmatch(r"\((\w+) ([^()]*)\)\[(\d+)\]\? = some \((.*)\)", part)
        if m and m[1] in TYPE1_LISTS:
            fn, args, index, value = m[1], m[2].split(), int(m[3]), m[4]
            suffix, first = TYPE1_LISTS[fn]
            need(cap == f"6.3.1.1.2-{suffix}", f"{fn} and Table {cap}")
            value = extra if value == "r19Extra p i13" else lean(value)
            ng = two = mode = None
            if fn == "mpColumns":
                ng, two, mode, rank = args[0], args[1] == "true", args[2][-1], int(args[3])
            elif fn == "mpR19Bits":
                ng, rank = args[1], int(args[2])
            else:
                rank = int(args[1])
            facts.append((rank, ng, mode, two, first + index, value))
            continue
        m = re.fullmatch(r"\(spPmiBits p (m|\.mode[12]) (\d)\)\.(i11|i12|i13|i2) = (.*)", part)
        if m and cap == "6.3.1.1.2-1":
            for mode in ("1", "2") if m[1] == "m" else (m[1][-1],):
                facts.append((int(m[2]), None, mode, None, m[3], lean(m[4])))
            continue
        raise Unsupported(part)
    need(bool(facts), "no statement")
    rows = []
    for r in range(table.nrows):
        row = table.row(r)
        if row and row[0][0][1] == 0 and row[0][1].startswith("Rank"):
            label = type1_label(row[0][1])
            ranks, ng, mode, two, condition = label
            covered = [(n1, n2) for n1, n2 in PANELS if condition(n1, n2)]
            need(bool(covered), f"no panel satisfies the label {row[0][1]!r}")
            if all(f[0] in ranks and f[1] in (ng, None) and (mode is None or f[2] in (mode, None))
                   and (two is None or f[3] is None or f[3] == (two == "=")) for f in facts) \
                    and all(h(panel_env(n1, n2, 0)) for h in hyps for n1, n2 in covered):
                rows.append((r, row, label, covered))
    if len(rows) != 1:
        raise Mismatch(f"Table {cap}: {len(rows)} rows fit the ranks and the hypotheses of the statement")
    r, row, (ranks, ng, mode, two, condition), covered = rows[0]
    samples = [panel_env(n1, n2, i13) for n1, n2 in covered for i13 in (0, 1)]
    complete = all(any(f[0] == v for f in facts) for v in ranks)
    for (_, col), text in row[1:]:
        span = table.span[(r, col)][1]
        value = width_cell(text)
        ok, stated = True, False
        for rank in ranks:
            if cap == "6.3.1.1.2-1":
                # columns: the pair for mode 1 and mode 2, `i13`, `i2` for mode 1 and mode 2
                wanted = [{1: ("1", ("i11", "i12")), 2: ("2", ("i11", "i12")), 3: (None, ("i13",)),
                           4: ("1", ("i2",)), 5: ("2", ("i2",))}[c] for c in range(col, col + span)]
                for cell_mode, fields in wanted:
                    for m_ in (cell_mode,) if cell_mode else ("1", "2"):
                        found = [[f[5] for f in facts if f[0] == rank and f[2] == m_ and f[4] == name]
                                 for name in fields]
                        if not all(found):
                            ok = False
                            continue
                        stated = True
                        for e in samples:
                            want = value(e) or [0] * len(fields)
                            got = [fs[0](e) for fs in found]
                            if len(want) != len(got) or any(g(e) != want[i] for i, fs in enumerate(found) for g in fs):
                                raise Mismatch(f"Table {cap} row {r} column {col}: {text!r} is {want}, "
                                               f"the statement gives {got} for N1={e['N_{1}']} N2={e['N_{2}']}")
            else:
                twos = [None] if cap != "6.3.1.1.2-2" else [True, False] if two is None else [two == "="]
                for t in twos:
                    found = [f[5] for f in facts if f[0] == rank and f[3] == t and f[4] == col]
                    if not found:
                        ok = False
                        continue
                    stated = True
                    for e in samples:
                        want = value(e)
                        for g in found:
                            if g(e) != want:
                                raise Mismatch(f"Table {cap} row {r} column {col}: {text!r} is {want}, the "
                                               f"statement gives {g(e)} for N1={e['N_{1}']} N2={e['N_{2}']}")
        if ok and stated:
            verified.add((cap, r, col))
    cells = {c_ for (_, col), _ in row[1:] for c_ in range(col, col + table.span[(r, col)][1])}
    for fact in facts:
        if cap != "6.3.1.1.2-1":
            need(fact[4] in cells, f"Table {cap} row {r} has no column {fact[4]} for a statement")
    if complete and verified:
        verified.add((cap, r, 0))
    return verified


# ---------------------------------------------------------------- UciWidthCells

# Lean table function -> captions of the tables that it models.
UCI_TABLES = {
    "t3": ["6.3.1.1.2-3"], "t3A": ["6.3.1.1.2-3A"], "t3B": ["6.3.1.1.2-3B"], "t3C": ["6.3.1.1.2-3C"],
    "t4": ["6.3.1.1.2-4"], "t5": ["6.3.1.1.2-5"], "t6D": ["6.3.1.1.2-6D"], "t2E": ["6.3.2.1.2-2E"],
    "t8": ["6.3.2.1.2-8", "6.3.2.1.2-8D", "6.3.2.1.2-9"], "t8A": ["6.3.2.1.2-8A", "6.3.2.1.2-9A"],
    "t8C": ["6.3.2.1.2-8C"], "t8D": ["6.3.2.1.2-8D"], "t14": ["6.3.2.1.2-14"], "t15": ["6.3.2.1.2-15"],
}
# Row label of the document -> constructors of `Field` that the row is.
UCI_FIELDS = {
    "Rank Indicator when codebookType=typeI-SinglePanel": ["ri"],
    "Rank Indicator when reportQuantity set to 'cri-RI-CQI'": ["riCriRiCqi"],
    "Rank Indicator": ["ri"], "Rank Combination Indicator": ["rankCombination"], "Layer Indicator": ["li"],
    "The first Layer Indicator": ["li1"], "The second Layer Indicator": ["li2"],
    "Wide-band CQI for the first TB": ["cqiTb1"], "Wideband CQI for the second TB": ["cqiTb2"],
    "Wide-band CQI": ["cqi"], "Subband differential CQI": ["sbCqi"],
    "Subband differential CQI for the first TB": ["sbCqiTb1"],
    "Subband differential CQI for the second TB": ["sbCqiTb2"], "CRI": ["cri"],
    "CRI if codebookType=typeI-MultiPanel": ["criMultiPanel"],
    "CRI if codebookType=typeI-MultiPanel-r19": ["criMultiPanelR19"],
    "CRI if csi-ReportMode= Mode 1": ["criMode1"], "CRI if csi-ReportMode= Mode 2": ["criMode2"],
    "CRI if csi-ReportMode= Mode 1 and numberOfSingleTRP-CSI-Mode1 = 1": ["criOneTrp"],
    "CRI if csi-ReportMode= Mode 1 and numberOfSingleTRP-CSI-Mode1 = 2": ["criFirst", "criSecond"],
    "Indicator of the number of non-zero wideband amplitude coefficients M_{l} for layer l": ["nonZeroCount"],
    "Indicator of the total number of non-zero coefficients summed across all layers K^{NZ}": ["totalNonZero"],
    "Indicator of the total number of non-zero coefficients summed across all layers, and all CSI-RS "
    "resources if configured, K^{NZ}": ["totalNonZero"],
    "RS-PAI": ["rsPai"], "MRI": ["mri"], "SRS-RSRP": ["srsRsrp"], "Differential RSRP": ["diffRsrp"],
    "CRI, SSBRI": ["cri", "ssbri"], "SSBRI": ["ssbri"], "RSRP": ["rsrp"],
    "CSI report configuration indicator": ["configIndicator"], "Condition met indicator": ["conditionMet"],
    "SGCS_{l}^{1}": ["sgcs1"], "SGCS_{l}^{2}": ["sgcs2"],
}
UCI_COLUMNS = {
    "1 antenna port": "p1", "2 antenna ports": "p2", "4 antenna ports": "p4",
    ">4 antenna ports Rank1~4": "low", ">4 antenna ports Rank5~8": "high", "Rank1~4": "low",
    "Rank5~8": "high", "1 antenna port per Resource": "p1", "> 1 antenna ports per Resource": "all",
    "": None,
}


def uci_columns(table):
    """{grid column: constructor of `Col`, None for a table with one column}, and the first row of
    the fields."""
    header_rows = [0]
    for r in range(1, table.nrows):
        row = table.row(r)
        if row and row[0][0][1] == 0:
            break
        header_rows.append(r)
    out = {}
    ncols = max(k[1] + table.span[k][1] for k in table.cells)
    for col in range(1, ncols):
        titles = []
        for r in header_rows:
            text = table.cells[table.at(r, col)].strip()
            if text != "Bitwidth" and text not in titles:
                titles.append(text)
        name = " ".join(titles)
        if name not in UCI_COLUMNS:
            raise Unsupported(f"Table {table.cap}: column header {name!r}")
        out[col] = UCI_COLUMNS[name]
    return out, len(header_rows)


def uci_sample(rng):
    """Random parameters, under the Lean names and under the symbols of the document."""
    p = {name: rng.randint(1, 9) for name in ("nRI", "v", "v1", "v2", "m1", "m2", "n", "mon")}
    p.update(beams=rng.randint(1, 6), k=rng.randint(1, 70), k0=rng.randint(1, 70), nzMax=rng.randint(1, 70))
    p["mR"] = rng.randint(0, p["k"])
    e = {f"x.{name}": value for name, value in p.items()}
    symbols = {"nRI": ("n_{RI}", "n_{RI,NCJT}", "n_{RI,sTRP}"), "v": ("υ", "v"), "v1": ("v_{1}",),
               "v2": ("v_{2}",), "m1": ("M_{1}",), "m2": ("M_{2}",), "n": ("N",),
               "k": ("K_{s}^{CSI-RS}", "K_{S}^{CSI-RS}", "K_{s}^{SSB}", "K_{s}^{SRS-RSRP}",
                     "K_{s}^{CSI_config}"),
               "mR": ("M_{R}",), "mon": ("N^{Mon}",), "beams": ("L",), "k0": ("K_{0}",), "nzMax": ("Z",)}
    for name, names in symbols.items():
        for symbol in names:
            e[symbol] = p[name]
    return e


def uci_cell(text):
    """A cell as a function of (variables, field, maximum rank is 1)."""
    text = text.strip().rstrip(".")
    # The rounded products that the model takes as one parameter.
    text = text.replace("⌈2βM_{1}L_{max}⌉", "Z").replace("⌈βMK_{1,max}⌉", "Z")
    m = re.fullmatch(r"(.*) for the first CRI;[ ;]*(.*) for the second CRI", text)
    if m:
        first, second = Doc(m[1]).whole(), Doc(m[2]).whole()
        return lambda e, field, one: (first if field == "criFirst" else second)(e)
    m = re.fullmatch(r"(.*) if max allowed rank is 1;[ ;]*(.*?) ?otherwise", text)
    if m:
        a, b = Doc(m[1]).whole(), Doc(m[2]).whole()
        return lambda e, field, one: (a if one else b)(e)
    value = Doc(text).whole()
    return lambda e, field, one: value(e)


def uci_width(decl, doc, caps):
    """Theorems of UciWidthCells: cells of the RI, LI, CQI and CRI bitwidth tables."""
    cap = one_cap(caps)
    table = doc[cap]
    columns, first_row = uci_columns(table)
    facts = {}  # (field, column) -> [(maximum rank is 1 or None, value function)]
    for part in decl.conjuncts():
        m = re.fullmatch(r"(t\w+) \.(\w+)(?: \.(\w+))?(?: x| \{ x with maxRankOne := (true|false) \})? "
                         r"= some (?:\((.*)\)|(\d+))", part)
        if not m or cap not in UCI_TABLES.get(m[1], ()):
            raise Unsupported(part)
        one = None if m[4] is None else m[4] == "true"
        facts.setdefault((m[2], m[3]), []).append((one, lean(m[5] or m[6])))
    verified, rng = set(), random.Random(38212)
    samples = [uci_sample(rng) for _ in range(400)]
    used = set()
    for r in range(first_row, table.nrows):
        row = table.row(r)
        if not row or row[0][0][1] != 0 or row[0][1].startswith("NOTE"):
            continue
        fields = UCI_FIELDS.get(row[0][1].strip())
        if fields is None:
            raise Unsupported(f"Table {cap}: row label {row[0][1]!r}")
        stated = False
        for (_, col), text in row[1:]:
            names = [columns[c] for c in range(col, col + table.span[(r, col)][1])]
            # A product written out in the cell (`⌈2βM1Lmax⌉`, `⌈βMK1,max⌉`) is read as one
            # symbol below, so a statement about such a cell is not judged here.
            if "β" in text:
                if any((field, name) in facts for field in fields for name in names):
                    raise Unsupported(f"Table {cap} row {r}: the product of the cell is not compared")
                continue
            value = uci_cell(text)
            ok, any_fact = True, False
            for field in fields:
                for name in names:
                    found = facts.get((field, name), [])
                    if not found:
                        ok = False
                        continue
                    any_fact = stated = True
                    used.add((field, name))
                    for one in (True, False):
                        hits = [f for o, f in found if o in (None, one)]
                        if not hits:
                            ok = False
                        for e in samples:
                            want = value(e, field, one)
                            for f in hits:
                                if f(e) != want:
                                    raise Mismatch(f"Table {cap} row {r} column {col}: {text!r} is {want}, "
                                                   f"the statement gives {f(e)} for .{field} "
                                                   f".{name}")
            if ok and any_fact:
                verified.add((cap, r, col))
        if stated:
            verified.add((cap, r, 0))
    need(used == set(facts), f"statements with no cell in Table {cap}: {sorted(set(facts) - used, key=str)}")
    return verified


# ---------------------------------------------------------------- CsiTwoPartRows

# `Widths` constructor -> the tables that it names (`1:` clause 6.3.1.1.2, `2:` clause 6.3.2.1.2).
WIDTH_REFS = {
    "none": "", "t3": "1:3", "t34": "1:3 4", "t346": "1:3 4 6", "t3to5": "1:3 3C 4 5", "t33C4": "1:3 3C 4",
    "t33C": "1:3 3C", "t3A": "1:3A", "t3B": "1:3B", "t5": "1:5", "pmi1": "1:1", "pmi12": "1:1 2",
    "pmi1to2A": "1:1 1A 1B 2 2A", "pmiAll": "1:1 1A 1B 2 2A;2:1 2", "pusch3": "1:3 3C 4 5;2:8 8A 8B 9 9A",
    "t8to9A": "2:8 8A 8B 9 9A", "t8C": "2:8C", "t8D": "2:8D", "t8C8D": "2:8C 8D",
}
COND_ORDER = ["pairInPart1", "singleInPart1", "widebandPmi", "subbandPmi", "subbandCqi", "mode1", "mode2",
              "twoLayersAllowed", "severalTrps", "severalCombinations", "present", "reported", "needed"]


def ref_set(text):
    out = set()
    for part in text.split(";"):
        if part:
            clause, suffixes = part.split(":")
            out |= {f"{clause}:{x}" for x in suffixes.split()}
    return out


def row_entries(sentence, mode_two):
    """The entries `(field, widths, conditions, owner, cri, half)` that a sentence of a mapping order
    table states, and whether it asks for the subband order and for zeros at rank one. Every word of
    the sentence is read: a sentence with anything else raises `Unsupported`. In the tables of report
    mode 2 (`mode_two`) "if associated with one CSI-RS resource (pair)" is a condition of the report."""
    s = re.sub(r"\s+", " ", re.sub(r"[_{}^]", "", sentence)).strip().rstrip(";.")
    found = collections.defaultdict(set)

    def take(pattern, key=None, value=None):
        nonlocal s
        hits = list(re.finditer(pattern, s))
        for hit in hits:
            if key:
                found[key].add(value(hit) if callable(value) else value)
        s = re.sub(pattern, " ", s)
        return hits

    subjects = [
        (r"^(First |Second )?CRI\b", "cri"), (r"^(First|The \(M-MR\)-th) reported CRI", "reportedCri"),
        (r"^Rank Combination Indicator", "rankCombination"),
        (r"^Rank Indicator", "rank"), (r"^Two Layer Indicators", "layer"), (r"^Layer Indicator", "layer"),
        (r"^Zero padding bits OP(?=,| |$)", "zeroPadding"),
        (r"^PMI wideband information fields X1", "x1"), (r"^PMI wideband information fields X2", "x2"),
        (r"^PMI subband information fields X2", "x2Subband"),
        (r"^Indicator of the number of non-zero wideband amplitude coefficients M0 for layer 0", "nonZero0"),
        (r"^Indicator of the number of non-zero wideband amplitude coefficients M1 for layer 1", "nonZero1"),
        (r"^Indicator of the N0 selected CSI-RS resources by a bitmap with NTRP bits", "resourceBitmap"),
        (r"^Indicator of selected Ln value combination or αn value combination with bitwidth of "
         r"⌈log2\(NL\)⌉", "combination"),
        (r"^Indicator of the total number of non-zero coefficients summed across all layers"
         r"(?:, and all CSI-RS resources if configured,)? KNZ", "totalNonZero"),
    ]
    cqi = re.match(r"(Wideband|Subband differential) CQI\b", s)
    if cqi:
        tb = re.search(r"\bfor the (first|second) TB\b", s)
        if not tb:
            raise Unsupported(f"no transport block: {sentence}")
        field = ("cqi1" if tb[1] == "first" else "cqi2") + ("Subband" if cqi[1] != "Wideband" else "")
        s = s[cqi.end():]
        take(r"\bfor the (first|second) TB\b")
    else:
        for pattern, field in subjects:
            m = re.match(pattern, s)
            if m:
                if field == "cri" and m[1]:
                    found["cri"].add(m[1].strip().lower())
                if field == "reportedCri":
                    found["owner"].add(f".reported .{'first' if m[1] == 'First' else 'last'}")
                s = s[m.end():]
                break
        else:
            raise Unsupported(f"subject: {sentence}")
    own = None
    if field == "resourceBitmap":
        own = "bitmapTrp"
    if field == "combination":
        own = "logNL"

    two = take(r",? where the first Layer Indicator and the second Layer Indicator are associated with the "
               r"first resource and the second resource within the resource pair respectively")
    take(r"\(if the rank according to the reported RI is equal to one, this field is set to all zeros\)",
         "zero", True)
    take(r"if 2-layer PMI reporting is allowed according to the rank restriction in Clauses 5\.2\.2\.2\.3 and "
         r"5\.2\.2\.2\.4 \[6, TS 38\.214\]", "cond", "twoLayersAllowed")
    # No `Cond` carries `restrictedCMR-Selection`: this script does not confirm such a sentence.
    if "restrictedCMR-Selection" in sentence:
        raise Unsupported(f"condition without a `Cond`: {sentence}")
    take(r"this field is present only if NL>1", "cond", "severalCombinations")
    refs = []
    for hit in take(r"\bas in Tables? (6\.3\.[12]\.1\.2-[0-9]+[A-Z]?(?:(?://|/| )?[0-9]+[A-Z]?)*"
                    r"(?: or 6\.3\.[12]\.1\.2-[0-9]+[A-Z]?(?:/[0-9]+[A-Z]?)*)?)"):
        one = set()
        for part in hit[1].split(" or "):
            clause, rest = part.split("-", 1)
            one |= {f"{clause.split('.')[2]}:{x}" for x in re.findall(r"[0-9]+[A-Z]?", rest)}
        refs.append(one)
    take(r"from left to right")
    take(r"with increasing order of subband number", "order", True)
    take(r"\bof all (even|odd) subbands\b", "half", lambda h: h[1])
    take(r"\bor codebook index (?:of )?for 2 antenna ports\b")
    take(r"\baccording to Clause 5\.2\.2\.2\.1 in \[6, TS38\.214\]")
    take(r"(?:of )?\bCSI sub-report #(1|2|Nnsub)", "owner",
         lambda h: f".subReport .{ {'1': 'first', '2': 'second', 'Nnsub': 'last'}[h[1]]}")
    take(r"(?:, ?(?:1|M-MR|M))?,? ?for the (first|M-th|\(M-MR\)-th) reported CRI", "owner",
         lambda h: f".reported .{'first' if h[1] == 'first' else 'last'}")
    take(r"\bfor the (first|MR-th) CRI among the non-reported MR CRIs", "owner",
         lambda h: f".nonReported .{'first' if h[1] == 'first' else 'last'}")
    take(r"(?:associated with the )(first|second) (?:CSI-RS )?resource within the (?:CSI-RS )?resource pair",
         "owner", lambda h: f".pair{h[1].title()}")
    take(r"\bassociated with (CRI|the first CRI|the second CRI)\b(?: in CSI part 1)?", "cri",
         lambda h: {"CRI": "sole", "the first CRI": "first", "the second CRI": "second"}[h[1]])
    for hit in take(r"\breported part 1 is associated with one CSI-RS resource( pair)?\b"):
        found["cond"].add("pairInPart1" if hit[1] else "singleInPart1")
    for hit in take(r"(?:\bif )?\bassociated with one CSI-RS resource( pair)?\b"):
        found["group"].add(".pair" if hit[1] else ".single")
        if mode_two:
            found["cond"].add("pairInPart1" if hit[1] else "singleInPart1")
    take(r"numberOfSingleTRP-CSI-Mode1 = ([12])", "cond", lambda h: f"mode{h[1]}")
    take(r"pmi-FormatIndicator= ?(wideband|subband)PMI", "cond", lambda h: f"{h[1]}Pmi")
    take(r"cqi-FormatIndicator=subbandCQI", "cond", "subbandCqi")
    for hit in take(r"\bif (present and reported|reported|needed)\b"):
        found["cond"] |= set(hit[1].split(" and "))
    take(r"\band reported\b", "cond", "reported")
    left = [w for w in re.split(r"[\s,;]+", s) if w not in ("", "if", "and")]
    if left:
        raise Unsupported(f"words not read {left} in: {sentence}")

    if len(refs) > 1 and any(x != refs[0] for x in refs):
        raise Unsupported(f"two table references: {sentence}")
    for key in ("owner", "cri", "half", "group"):
        if len(found[key]) > 1:
            raise Unsupported(f"two values of {key} {sorted(found[key])}: {sentence}")
    cited = refs[0] if refs else set()
    widths = own or next((n for n, text in WIDTH_REFS.items() if ref_set(text) == cited), None)
    if widths is None:
        raise Unsupported(f"no `Widths` for {sorted(cited)}: {sentence}")
    conds = [c_ for c_ in COND_ORDER if c_ in found["cond"]]
    owner = next(iter(found["owner"] or found["group"]), ".any")
    cri = next(iter(found["cri"]), "none")
    half = next(iter(found["half"]), "all")
    owners = [owner]
    if two:
        owners = [".pairFirst", ".pairSecond"]
    entries = [(f".{field}", f".{widths}", tuple(f".{x}" for x in conds), o, f".{cri}", f".{half}")
               for o in owners]
    return entries, bool(found["order"]), bool(found["zero"])


def table_entries(table, mode_two):
    """The entries of a mapping order table in the order of print, as `(cell, entry, order, zero)`."""
    out = []
    for r in range(table.nrows):
        row = table.row(r)
        # the header, and the notes, which start in the first column and have no field
        if not row or row[0][1] == "CSI report number" or row[-1][0][1] == 0:
            continue
        key_, _ = row[-1]
        for paragraph in table.paras[key_]:
            if paragraph.strip() in ("", "...", "…", "⋮"):
                continue
            try:
                entries, order, zero = row_entries(paragraph, mode_two)
            except Unsupported as err:
                entries, order, zero = [err], False, False
            out += [((key_[0], key_[1]), e, order, zero, paragraph) for e in entries]
    return out


def mode_two_table(table):
    return "Mode 2" in table.title or "Mode2" in table.title


def parse_entry(text):
    """`⟨.cri, .t34, [.reported], .any, .none, .all⟩` as a tuple."""
    m = re.fullmatch(r"⟨(.*)⟩", text.strip())
    if not m:
        raise Unsupported(f"not an entry: {text[:40]}")
    field, widths, conds, owner, cri, half = split_top(m[1], ",")
    return field, widths, tuple(lean_list(conds)), unparen(owner), cri, half


def two_part(decl, doc, caps):
    """Theorems of CsiTwoPartRows: entry `k` of a list is the `k`-th entry that the table prints."""
    cap = one_cap(caps)
    table = doc[cap]
    derived = table_entries(table, mode_two_table(table))
    stated, ordered, zeros, lists = {}, set(), set(), set()
    for part in decl.conjuncts():
        m = re.fullmatch(r"(\w+|\(\w+ \.\w+\))\[(\d+)\]\? = some (⟨.*⟩)", part)
        if m:
            lists.add(m[1])
            k = int(m[2])
            entry = parse_entry(m[3])
            need(k < len(derived), f"Table {cap} has {len(derived)} entries, no entry {k}")
            want = derived[k][1]
            if isinstance(want, Unsupported):
                raise want
            if entry != want:
                raise Mismatch(f"Table {cap} entry {k}: the document gives {want}, the statement {entry}")
            stated[k] = entry
            continue
        m = re.fullmatch(r"(BySubbandNumber|ZeroForRankOne) (\w+|\(\w+ \.\w+\)) (\d+)", part)
        if m:
            lists.add(m[2])
            (ordered if m[1] == "BySubbandNumber" else zeros).add(int(m[3]))
            continue
        m = re.fullmatch(r"(\w+|\(\w+ \.\w+\))\.length = (\d+)", part)
        if m:
            need(int(m[2]) == len(derived), f"Table {cap} has {len(derived)} entries, not {m[2]}")
            continue
        raise Unsupported(part)
    need(len(lists) == 1, f"several lists in one statement: {sorted(lists)}")
    verified = set()
    for cell, paragraph in {(d[0], d[4]) for d in derived}:
        mine = [k for k, d in enumerate(derived) if (d[0], d[4]) == (cell, paragraph)]
        if all(k in stated and (not derived[k][2] or k in ordered) and (not derived[k][3] or k in zeros)
               for k in mine):
            verified.add((cap, *cell, key(paragraph)))
    return verified


# ---------------------------------------------------------------- CsiReportRows

# Row label of the bitwidth tables 6.3.1.1.2-6 to -6D -> (`Quantity`, differential).
MEAS_FIELDS = {
    "CRI": ("cri", False), "SSBRI": ("ssbri", False), "RSRP": ("rsrp", False), "Differential RSRP": ("rsrp", True),
    "SINR": ("sinr", False), "Differential SINR": ("sinr", True), "CapabilityIndex": ("capabilityIndex", False),
    "MRI": ("mri", False), "CLI-RSSI": ("cliRssi", False), "Differential CLI-RSSI": ("cliRssi", True),
    "Predicted CRI": ("predictedCri", False), "Predicted SSBRI": ("predictedSsbri", False),
    "Predicted RSRP": ("predictedRsrp", False), "Differential predicted RSRP": ("predictedRsrp", True),
    "Time instance indicator": ("timeInstance", False), "RS-PAI": ("rsPai", False),
}
# Head of a row of a mapping order table, as printed -> `Quantity` and whether the value is
# differential. A head is compared literally: a label that is not listed is not confirmed, and no
# label is taken for a similar one. "CRI or SSBRI" and "Predicted CRI or SSBRI" are fields of
# their own quantities: a `cri` or a `predictedCri` field does not carry the SSBRI alternative.
ORDER_HEADS = {
    "CRI or SSBRI": ("criOrSsbri", False), "Predicted CRI or SSBRI": ("predictedCriOrSsbri", False),
    "Differential predicted RSRP": ("predictedRsrp", True), "Predicted RSRP": ("predictedRsrp", False),
    "Differential RSRP": ("rsrp", True), "Differential RSRP of CRI or SSBRI": ("rsrp", True),
    "RSRP": ("rsrp", False), "RSRP of CRI or SSBRI": ("rsrp", False),
    "Differential SINR": ("sinr", True), "Differential SINR of CRI or SSBRI": ("sinr", True),
    "SINR": ("sinr", False), "SINR of CRI or SSBRI": ("sinr", False),
    "Differential CLI-RSSI": ("cliRssi", True), "CLI-RSSI": ("cliRssi", False),
    "CapabilityIndex": ("capabilityIndex", False), "Resource set indicator": ("resourceSet", False),
    "Time instance indicator": ("timeInstance", False), "MRI": ("mri", False), "RS-PAI": ("rsPai", False),
    "Rank Combination Indicator": ("rankCombination", False), "Rank Indicator": ("ri", False),
    "Two Layer Indicators": ("li", False), "Layer Indicator": ("li", False),
    "Zero padding bits OP": ("zeroPadding", False), "Zero padding bits OP,1": ("zeroPadding", False),
    "Zero padding bits OP,M": ("zeroPadding", False),
    "PMI wideband information fields X1": ("pmiX1", False),
    # `CsiField`: `pmiX2` also stands for the codebook index for 2 antenna ports.
    "PMI wideband information fields X2": ("pmiX2", False),
    "Wideband CQI for the first TB": ("cqiTb1", False), "Wideband CQI for the second TB": ("cqiTb2", False),
    "The first reported CRI": ("cri", False), "The M-th reported CRI": ("cri", False), "CRI": ("cri", False),
}


def order_row(sentence):
    """The fields `(quantity, index, group, differential)` that a row of a mapping order table
    lists; `index` and `group` are numbers or the symbols `L*M`, `K`, `M`, `N`. None for a row of
    dots. Every word of the row is read."""
    s = re.sub(r"\s+", " ", re.sub(r"[_{}^]", "", sentence)).strip().rstrip(";.")
    s = re.sub(r"# ?(?:L ?[*×] ?M\b)", "#L*M", s).replace("# ", "#")
    if sentence.strip() in ("...", "…"):
        return None
    # the longest listed label that is printed here as whole words
    head = max((x for x in ORDER_HEADS if re.match(re.escape(x) + r"(?![A-Za-z0-9-])", s)),
               key=len, default=None)
    if head is None:
        raise Unsupported(f"subject: {sentence}")
    (quantity, differential), s = ORDER_HEADS[head], s[len(head):]
    found = collections.defaultdict(set)

    def take(pattern, name=None, value=None):
        nonlocal s
        for hit in re.finditer(pattern, s):
            if name:
                found[name].add(value(hit))
        s = re.sub(pattern, " ", s)

    hit = re.match(r"The (first|M-th) reported CRI", head)
    if hit:
        found["index"].add(1 if hit[1] == "first" else "M")
    two = head == "Two Layer Indicators"
    if two:
        take(r",? where the first Layer Indicator and the second Layer Indicator are associated with the first "
             r"resource and the second resource within the resource pair respectively")
    number = lambda x: int(x) if x.isdigit() else x
    take(r"\bof time instance #(\d+|N)\b", "group", lambda h: number(h[1]))
    take(r"\bof (1)st resource group\b|\bof (2)nd resource group\b|\bof (3)rd resource group\b"
         r"|\bof (4)th resource group\b", "group", lambda h: int(next(x for x in h.groups() if x)))
    take(r"#(L\*M|K|M|\d+)\b", "index", lambda h: number(h[1]))
    take(r"\bor codebook index for 2 antenna ports\b")
    take(r"\bfor the (first|M-th) reported CRI\b", "index", lambda h: 1 if h[1] == "first" else "M")
    take(r"\bassociated with the (first|second) (?:CSI-RS )?resource within the (?:CSI-RS )?resource pair\b",
         "index", lambda h: 1 if h[1] == "first" else 2)
    take(r"\baccording to Clause 5\.2\.2\.2\.1 in \[6, TS38\.214\]")
    # A cross-reference to the width table of the field; `InRow` states the position, not the width.
    take(r"\bas in Tables? 6\.3\.1\.1\.2-[0-9]+[A-Z]?(?:/[0-9]+[A-Z]?)*")
    take(r"\bfrom left to right\b")
    take(r"\b(?:and )?if (?:reported|needed)\b|\band reported\b")
    left = [w for w in re.split(r"[\s,;]+", s) if w]
    if left:
        raise Unsupported(f"words not read {left} in: {sentence}")
    for name in ("index", "group"):
        if len(found[name]) > 1:
            raise Unsupported(f"two values of {name} {found[name]}: {sentence}")
    index, group = next(iter(found["index"]), 0), next(iter(found["group"]), 0)
    if two:
        return [(quantity, 1, group, differential), (quantity, 2, group, differential)]
    return [(quantity, index, group, differential)]


def order_table(table):
    """The rows `(cell, paragraph, fields)` of a mapping order table, fields None for dots."""
    out = []
    for r in range(table.nrows):
        row = table.row(r)
        if not row or row[0][1] == "CSI report number" or row[-1][0][1] == 0:
            continue
        key_, _ = row[-1]
        for paragraph in table.paras[key_]:
            try:
                out.append(((key_[0], key_[1]), paragraph, order_row(paragraph)))
            except Unsupported as err:
                out.append(((key_[0], key_[1]), paragraph, err))
    return out


def expand(rows, sizes):
    """The fields of a table with its rows of dots filled in, for the given values of the symbols,
    as `[(field, the printed row or None)]`."""
    items = []
    for n, (cell, paragraph, fields) in enumerate(rows):
        if isinstance(fields, Unsupported):
            raise fields
        items += [None] if fields is None else [(f, (cell, paragraph)) for f in fields]
    value = lambda x: sizes[x] if isinstance(x, str) else x
    out, k = [], 0
    while k < len(items):
        item = items[k]
        if item is not None:
            (q, index, group, differential), source = item
            out.append(((q, value(index), value(group), differential), source))
            k += 1
            continue
        before, after = items[k - 1][0], items[k + 1][0]
        if before[0] == after[0] and before[2] == after[2]:
            # dots inside one run of the same quantity: the missing indices
            out += [((before[0], i, value(before[2]), before[3]), None)
                    for i in range(value(before[1]) + 1, value(after[1]))]
        else:
            # dots between blocks: the missing blocks, in the shape of the block that follows
            dim = 2 if before[2] != after[2] else 1
            block, j = [], k + 1
            while j < len(items) and items[j] is not None and items[j][0][dim] == after[dim] \
                    or j < len(items) and items[j] is None and items[j + 1][0][dim] == after[dim]:
                block.append(items[j])
                j += 1
            for i in range(value(before[dim]) + 1, value(after[dim])):
                inner = expand([(None, None, None) if b is None else (b[1][0], b[1][1], [b[0][:dim] + (i,) + b[0][dim + 1:]])
                                for b in block], sizes)
                out += [(f, None) for f, _ in inner]
        k += 1
    return out


def report_rows(decl, doc, caps):
    """Theorems of CsiReportRows: the widths of the measurement fields, and the rows of the
    mapping order tables."""
    cap = one_cap(caps)
    table = doc[cap]
    verified, rng = set(), random.Random(38212)
    parts = decl.conjuncts()
    widths = [re.fullmatch(r"measWidth ⟨\.(\w+), 0, 0, (true|false)⟩ K N = (.*)", p) for p in parts]
    if all(widths):
        rows = {}
        for r in range(1, table.nrows):
            row = table.row(r)
            if len(row) == 2 and not row[0][1].startswith("NOTE"):
                if row[0][1].strip() not in MEAS_FIELDS:
                    raise Unsupported(f"row label {row[0][1]!r}")
                rows[MEAS_FIELDS[row[0][1].strip()]] = r, row[1]
        for m in widths:
            field = (m[1], m[2] == "true")
            need(field in rows, f"Table {cap} has no row for {field}")
            r, ((_, col), text) = rows[field]
            want, got = Doc(text.strip()).whole(), lean(m[3])
            for _ in range(400):
                K, N = rng.randint(1, 70), rng.randint(1, 20)
                e = {"K": K, "N": N, "N^{Mon}": N}
                for name in ("CSI-RS", "SSB", "CLI-RSSI"):
                    e[f"K_{{s}}^{{{name}}}"] = K
                if want(e) != got(e):
                    raise Mismatch(f"Table {cap} row {r}: {text!r} is {want(e)}, the statement {got(e)} "
                                   f"for K={K} N={N}")
            verified |= {(cap, r, 0), (cap, r, col)}
        return verified
    rows = order_table(table)
    sources = None
    for part in parts:
        m = re.fullmatch(r"InRow \((\w+)((?: (?:\.\w+|\d+|\w+|\([^()]*\)))*)\) (\([^⟨]*\)|\d+|\w+) "
                         r"⟨\.(\w+), (.*?), (.*?), (true|false)⟩", part) or re.fullmatch(
            r"InRow (\w+)() (\([^⟨]*\)|\d+|\w+) ⟨\.(\w+), (.*?), (.*?), (true|false)⟩", part)
        if not m:
            raise Unsupported(part)
        layout, args = m[1], split_args(m[2])
        position = lean(m[3])
        quantity, index, group, differential = m[4], lean(m[5]), lean(m[6]), m[7] == "true"
        symbols = sorted({w for w in re.findall(r"\b[a-zA-Z]\b", f"{m[2]} {m[3]} {m[5]} {m[6]}")})
        here = None
        for values in itertools.product(range(2, 6), repeat=len(symbols)):
            env = dict(zip(symbols, values))
            sizes = {}
            if layout == "pairedReport":
                sizes["L*M"] = sizes["K"] = sizes["M"] = lean(args[2])(env)
            elif layout == "multiCriReport":
                sizes["M"] = lean(args[0])(env)
            elif layout == "predictionReport":
                sizes["N"], sizes["K"] = lean(args[0])(env), lean(args[1])(env)
            fields = expand(rows, sizes)
            k = position(env)
            want = (quantity, index(env), group(env), differential)
            need(0 <= k < len(fields), f"Table {cap} has no position {k}")
            if fields[k][0] != want:
                raise Mismatch(f"Table {cap} position {k} for {env}: the document gives {fields[k][0]}, "
                               f"the statement {want}")
            found = {s for f, s in fields if f == want and s}
            here = found if here is None else here & found
        sources = (sources or set()) | here
    for cell, paragraph, fields in rows:
        if fields is not None and (cell, paragraph) in (sources or set()):
            if len(fields) == 1 or sum(1 for p in parts if re.search(r"⟨\.li, [12],", p)) == 2:
                verified.add((cap, *cell, key(paragraph)))
                if len(table.paras[cell]) == 1:
                    # a row sentence also has the number of the report in the first column
                    verified |= {(cap, *cell), (cap, cell[0], 0)}
    return verified


def split_args(text):
    """The arguments of an application, parentheses kept together."""
    out, depth, word = [], 0, ""
    for ch in text:
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if ch == " " and not depth:
            out.append(word)
            word = ""
        else:
            word += ch
    return [w for w in out + [word] if w]


# ---------------------------------------------------------------- UlFieldRows and SmallTableRows

def bool_list(decl):
    """The items of a statement `([a, b] : List Bool).all id = true`."""
    m = re.fullmatch(r"\((\[.*\]) : List Bool\)\.all id = true", unparen(decl.type))
    if not m:
        raise Unsupported(f"statement: {decl.type[:60]}")
    return lean_list(m[1])


def value_rows(table):
    """[(row, value of the first column, [cells])] of a table whose first column numbers its rows."""
    out = []
    for r in range(1, table.nrows):
        row = table.row(r)
        if row and re.fullmatch(r"\d+", row[0][1].strip()):
            out.append((r, int(row[0][1]), row[1:]))
    return out


def ul_rows(decl, doc, caps):
    """Redundancy versions (Table 7.3.1.1.2-34) and channel access entries (-35 and -35A)."""
    cap = one_cap(caps)
    table = doc[cap]
    rows = {v: (r, cells) for r, v, cells in value_rows(table)}
    verified = set()
    for item in bool_list(decl):
        m = re.fullmatch(r"(\w+)\[(\d+)\]\? == some (.*)", item)
        if not m or int(m[2]) not in rows:
            raise Unsupported(item)
        name, k, value = m[1], int(m[2]), m[3]
        r, cells = rows[k]
        texts = [t.strip() for _, t in cells]
        if name == "rvValues" and cap == "7.3.1.1.2-34" and len(texts) == 1:
            want = texts[0]
        elif name == "accessTypes22" and cap == "7.3.1.1.2-35A" and len(texts) == 1:
            hit = re.fullmatch(r"Type ([123]) channel access defined in clause 4\.4\.\1 of TS 37\.213 \[14\]", texts[0])
            need(hit is not None, f"Table {cap} row {r}: {texts[0]!r}")
            want = hit[1]
        elif name == "accessEntries" and cap == "7.3.1.1.2-35" and len(texts) == 3:
            hit = re.fullmatch(r"Type(1|2A|2B|2C)-ULChannelAccess defined in clause 4\.2\.1\.[0-9.]+ in "
                               r"TS 37\.213 \[14\]", texts[0])
            need(hit is not None, f"Table {cap} row {r}: {texts[0]!r}")
            want = f"(.type{hit[1]}, {int(texts[1])}, {int(texts[2])})"
        else:
            raise Unsupported(item)
        if value != want:
            raise Mismatch(f"Table {cap} row {r}: the document gives {want}, the statement {value}")
        verified |= {(cap, r, 0)} | {(cap, *k_) for k_, _ in cells}
    return verified


def lbrm_rows(decl, doc, caps):
    """Table 5.4.2.1-1: `n_PRB,LBRM` for a range of numbers of PRBs."""
    cap = one_cap(caps)
    table = doc[cap]
    m = re.fullmatch(r"∀ n : Nat, (.*) → nPrbLbrm n = (\d+)", decl.type)
    if cap != "5.4.2.1-1" or not m:
        raise Unsupported(f"{decl.name} and Table {cap}")
    stated = [prop(x.strip()) for x in m[1].split("→")]
    for r in range(1, table.nrows):
        row = table.row(r)
        label, value = row[0][1].strip(), row[1][1].strip()
        if hit := re.fullmatch(r"Less than (\d+)", label):
            inside = lambda n, a=int(hit[1]): n < a
        elif hit := re.fullmatch(r"(\d+) to (\d+)", label):
            inside = lambda n, a=int(hit[1]), b=int(hit[2]): a <= n <= b
        elif hit := re.fullmatch(r"Larger than (\d+)", label):
            inside = lambda n, a=int(hit[1]): n > a
        else:
            raise Unsupported(f"Table {cap} row label {label!r}")
        if all(bool(all(f({"n": n}) for f in stated)) == inside(n) for n in range(1000)):
            if int(m[2]) != int(value):
                raise Mismatch(f"Table {cap} row {r}: {value}, the statement {m[2]}")
            return {(cap, r, 0), (cap, r, row[1][0][1])}
    raise Mismatch(f"Table {cap}: no row has the range of the statement")


# ---------------------------------------------------------------- IndicatorRows

# RRC list of the document -> (`ListField`, the `uplink` flag of the DCI formats 0_3 / 1_3).
INDICATOR_LISTS = {
    "scheduledCellComboList": "scheduledCells", "tdra-FieldIndexList": "tdra", "srs-RequestList": "srsRequest",
    "srs-OffsetList": "srsOffset", "tci-List": "tci", "rateMatchList": "rateMatch", "zp-CSI-RSList": "zpCsiRs",
}
ORDINAL = r"(\d+)\^?\{?(?:st|nd|rd|th)\}?"
TCI_SELECTIONS = {
    "The first indicated joint/DL TCI state is applied to the scheduled PDSCH": "some (true, false)",
    "The second indicated joint/DL TCI state is applied to the scheduled PDSCH": "some (false, true)",
    "Both indicated joint/DL TCI states are applied to the scheduled PDSCH": "some (true, true)",
    "Reserved": "none",
}


def indicator_rows(decl, doc, caps):
    """Tables that map a field value to an entry of a configured list, the TCI selection and the
    channel access entries of the downlink formats."""
    cap = one_cap(caps)
    table = doc[cap]
    rows = {v: (r, cells) for r, v, cells in value_rows(table)}
    verified, names, facts = set(), {}, []
    for item in bool_list(decl):
        if m := re.fullmatch(r"listName (true|false) \.(\w+) == \"([^\"]+)\"", item):
            names[m[3]] = (m[1] == "true", m[2])
        elif m := re.fullmatch(r"(indicated \(List\.range' 1 (\d+)\)|tciSelection|UlField\.accessKinds\[|"
                               r"UlField\.accessTypes22\[) ?(\d+)(?:\]\?)? == (.*)", item):
            facts.append((m[1], int(m[3]), m[4], m[2]))
        else:
            raise Unsupported(item)
    used = set()
    for name, k, value, size in facts:
        if k not in rows:
            raise Mismatch(f"Table {cap} has no row {k}")
        r, cells = rows[k]
        texts = [t.strip() for _, t in cells]
        if name.startswith("indicated"):
            m = re.fullmatch(rf"(?:The cells configured by the|The) {ORDINAL} entry in ([A-Za-z-]+?)DCI-(0|1)-3"
                             r"(?:,? if any)?", re.sub(r"_\{|\}", "", texts[0]).replace("^{", ""))
            if not m or len(texts) != 1 or m[2] not in INDICATOR_LISTS:
                raise Unsupported(f"Table {cap} row {r}: {texts}")
            entry, rrc = int(m[1]), f"{m[2]}DCI-{m[3]}-3"
            need(value == f"some {entry}" and entry <= int(size), f"Table {cap} row {r}: entry {entry}, "
                                                                 f"the statement {value}")
            need(names.get(rrc) == (m[3] == "0", INDICATOR_LISTS[m[2]]),
                 f"Table {cap} row {r}: the list {rrc} is not stated as such")
            used.add(rrc)
        elif name == "tciSelection":
            if len(texts) != 1 or texts[0].rstrip(".") not in TCI_SELECTIONS:
                raise Unsupported(f"Table {cap} row {r}: {texts}")
            need(value == TCI_SELECTIONS[texts[0].rstrip(".")], f"Table {cap} row {r}: {texts[0]!r}, {value}")
        elif name == "UlField.accessKinds[":
            m = re.fullmatch(r"Type(2A|2B|2C|1)-ULChannelAccess defined in clause 4\.2\.1\.[0-9.]+ in "
                             r"TS 37\.213 \[14\]", texts[0])
            need(m is not None and len(texts) == 2, f"Table {cap} row {r}: {texts}")
            need(value == f"some (.type{m[1]}, {int(texts[1])})", f"Table {cap} row {r}: {texts}, {value}")
        else:
            m = re.fullmatch(r"Type ([123]) channel access defined in clause 4\.4\.\1 of TS 37\.213 \[14\]", texts[0])
            need(m is not None and len(texts) == 1, f"Table {cap} row {r}: {texts}")
            need(value == f"some {m[1]}", f"Table {cap} row {r}: {texts}, {value}")
        verified |= {(cap, r, 0)} | {(cap, *k_) for k_, _ in cells}
    need(used == set(names), f"Table {cap}: list names with no row {set(names) - used}")
    return verified


# ---------------------------------------------------------------- UciEncodingLengthRows

def lean_definition(file, name):
    """The body of `def name` in a file of the model, on one line."""
    source = (ROOT / "FiveGLean" / "TS38212" / file).read_text(encoding="utf-8")
    m = re.search(rf"(?s)\bdef {name} [^\n]*?:=\s*(.*?)\n\n", source)
    need(m is not None, f"definition of {name} not found")
    return " ".join(m[1].split())


# Columns 1 and 2 of Tables 6.3.1.4.1-1 and -3-1 -> (combination, sequence, its position).
UCI_ROWS = {
    ("HARQ-ACK", "HARQ-ACK"): (".ack", ".ack", 0),
    ("HARQ-ACK, SR", "HARQ-ACK, SR"): (".ackSr", ".ackSr", 0),
    ("CSI (CSI not of two parts)", "CSI"): (".csi", ".csi", 0),
    ("HARQ-ACK, CSI (CSI not of two parts)", "HARQ-ACK, CSI"): (".ackCsi", ".ackCsi", 0),
    ("HARQ-ACK, SR, CSI (CSI not of two parts)", "HARQ-ACK, SR, CSI"): (".ackSrCsi", ".ackSrCsi", 0),
    ("CSI (CSI of two parts)", "CSI part 1"): (".csiTwo", ".csiPart1", 0),
    ("CSI (CSI of two parts)", "CSI part 2"): (".csiTwo", ".csiPart2", 1),
    ("HARQ-ACK, CSI (CSI of two parts)", "HARQ-ACK, CSI part 1"): (".ackCsiTwo", ".ackCsiPart1", 0),
    ("HARQ-ACK, CSI (CSI of two parts)", "CSI part 2"): (".ackCsiTwo", ".csiPart2", 1),
    ("HARQ-ACK, SR, CSI (CSI of two parts)", "HARQ-ACK, SR, CSI part 1"): (".ackSrCsiTwo", ".ackSrCsiPart1", 0),
    ("HARQ-ACK, SR, CSI (CSI of two parts)", "CSI part 2"): (".ackSrCsiTwo", ".csiPart2", 1),
    ("HARQ-ACK of priority index 1, HARQ-ACK of priority index 0", "HARQ-ACK of priority index 1"):
        (".ackAck", ".ackHp", 0),
    ("HARQ-ACK of priority index 1, HARQ-ACK of priority index 0", "HARQ-ACK of priority index 0"):
        (".ackAck", ".ackLp", 1),
    ("HARQ-ACK of priority index 1, SR of priority index 1, HARQ-ACK of priority index 0",
     "HARQ-ACK of priority index 1, SR of priority index 1"): (".ackSrAck", ".ackSrHp", 0),
    ("HARQ-ACK of priority index 1, SR of priority index 1, HARQ-ACK of priority index 0",
     "HARQ-ACK of priority index 0"): (".ackSrAck", ".ackLp", 1),
}


def uci_lengths(decl, doc, caps):
    """Tables 6.3.1.4.1-1 and 6.3.1.4.3-1: `E_UCI` of each UCI sequence. `L` is the CRC length of
    clause 6.3.1.2.1, read from the model; the part-1 length is evaluated from its definition."""
    cap = one_cap(caps)
    table = doc[cap]
    m = re.fullmatch(r"∀ \(r : Rate\) \(o : (?:Prio)?Sizes\), \((?:prioE|e)ncodings (\.\w+)\)\[(\d)\]\? = "
                     r"some (\.\w+) ∧ eUci(?:Prio)? r o (\.\w+) (\.\w+) = (.*)", decl.type)
    if not m or (m[1], m[3]) != (m[4], m[5]):
        raise Unsupported(f"statement: {decl.type[:60]}")
    combo, position, sequence, value = m[1], int(m[2]), m[3], m[6]
    label, rows = None, []
    for r in range(1, table.nrows):
        texts = {col: table.cells[table.at(r, col)] for col in (0, 1, 2)}
        label = re.sub(r"[ ;]+", " ", texts[0]).strip()
        pair = (label, texts[1].strip())
        if pair not in UCI_ROWS:
            raise Unsupported(f"Table {cap} row {r}: {pair}")
        if UCI_ROWS[pair] == (combo, sequence, position):
            rows.append((r, texts[2]))
    need(len(rows) == 1, f"Table {cap}: {len(rows)} rows for {combo} {sequence} at {position}")
    r, text = rows[0]
    part1 = lean(lean_definition("UciMux.lean", "ePart1Raw"))
    crc_small = lean(lean_definition("UciMux.lean", "uciCrcLen"))
    crc = lambda a: 11 if a >= 360 else crc_small({"A": a})
    need(lean_definition("UciEncodingLengths.lean", "crcL") == "if A ≥ 360 then 11 else uciCrcLen A",
         "definition of crcL changed")
    need(lean_definition("UciEncodingLengths.lean", "firstLength") == "ePart1Raw r.eTot r.qm r.rNum r.rDen A L",
         "definition of firstLength changed")
    hit = re.fullmatch(r"E_\{UCI\}=(E_\{tot\}-)?(.*)", text.strip())
    if not hit:
        raise Unsupported(f"Table {cap} row {r}: {text!r}")
    subtract, body = hit[1], hit[2]
    bounded = re.fullmatch(r"min\(E_\{tot\},⌈\((.*)\+L\)/R_\{UCI\}\^\{max(?:-HP)?\}/Q_\{m\}⌉\*Q_\{m\}\)", body)
    if not bounded and (body != "E_{tot}" or subtract):
        raise Unsupported(f"Table {cap} row {r}: {text!r}")
    payload = None
    if bounded:
        names = {"O^{ACK}": "o.oAck", "O^{SR}": "o.oSr", "O^{CSI-part1}": "o.oCsi1",
                 "O^{ACK-HP}": "o.oAckHp", "O^{SR-HP}": "o.oSrHp"}
        terms = bounded[1].split("+")
        need(all(t in names for t in terms), f"Table {cap} row {r}: payload {bounded[1]!r}")
        payload = [names[t] for t in terms]
    stated_length = re.fullmatch(r"(r\.eTot - )?firstLength r \((.*?)\) \(crcL \((.*?)\)\)", value)
    if value == "r.eTot":
        need(not bounded, f"Table {cap} row {r}: {text!r}, the statement {value}")
    else:
        need(stated_length is not None and bounded is not None, f"Table {cap} row {r}: {text!r}, {value}")
        need(bool(stated_length[1]) == bool(subtract) and stated_length[2] == stated_length[3]
             and stated_length[2].split(" + ") == payload, f"Table {cap} row {r}: {text!r}, {value}")
        rng = random.Random(38212)
        for _ in range(2000):
            a, l = rng.randint(1, 1700), 0
            l = crc(a)
            e, qm = rng.randint(1, 4000), rng.choice((1, 2, 4, 6))
            num, den = rng.choice(((8, 100), (15, 100), (25, 100), (35, 100), (45, 100), (60, 100), (80, 100)))
            want = min(e, math.ceil(Fraction((a + l) * den, num * qm)) * qm)
            have = part1({"Etot": e, "Qm": qm, "rNum": num, "rDen": den, "O": a, "L": l})
            need(want == have, f"Table {cap} row {r}: {want} != ePart1Raw {have}")
    return {(cap, *table.at(r, col)) for col in (0, 1, 2)}


CHECKERS = {"IndicatorRows.lean": indicator_rows, "UciEncodingLengthRows.lean": uci_lengths,
            "UlFieldRows.lean": ul_rows, "SmallTableRows.lean": lbrm_rows, "CsiReportRows.lean": report_rows, "CsiTwoPartRows.lean": two_part, "UciWidthCells.lean": uci_width, "CsiTypeICells.lean": type1, "CsiCells.lean": csi_width, "UlAntennaPorts.lean": ap_rows,
            "PrecodingTables.lean": precoding_rows, "SriTableRows.lean": sri, "TableRows.lean": table_rows}


def checkers(decl):
    return CHECKERS.get(decl.file)


def judge(links, reqs, pos, doc, log):
    """[(requirement, declaration, what was compared)] of the links the document confirms."""
    sources, out = {}, []
    for entry in links:
        name = re.sub(r"^_private\..*?\.0\.", "", entry["decl"])
        mine = [r for r in entry["reqs"] if r.startswith(f"REQ-{TSN}-")]
        if not mine:
            continue
        try:
            decl = Decl(name, entry["file"], entry["line"], entry["end"], sources)
            check = checkers(decl)
            if check is None:
                continue
            caps = {pos[r][2] for r in mine if r in pos and pos[r][2]}
            verified = check(decl, doc, caps)
        except Mismatch as err:
            log["differs"].append((name, str(err)))
            continue
        except (Unsupported, KeyError, IndexError, ValueError) as err:
            log["unsupported"].append((name, f"{type(err).__name__}: {err}"))
            continue
        for rid in mine:
            if rid not in pos or rid not in reqs:
                continue
            if pos[rid][1] != reqs[rid]["sha256"]:
                sys.exit(f"{rid}: the sentence of raw/ is not the sentence of requirements.json")
            alternatives = cells_of(doc, pos[rid])
            if not alternatives:
                log["unplaced"].append((rid, name, pos[rid][0][:80], pos[rid][2]))
            elif all(
                    alt <= verified or {(*cell, key(pos[rid][0])) for cell in alt} <= verified
                    for alt in alternatives):
                cap, r, col = sorted(alternatives[0])[0]
                out.append((rid, name, f"Table {cap} row {r} column {col}: {len(verified)} cell(s) "
                                       "of the declaration equal to the document"))
            else:
                log["outside"].append((rid, name, pos[rid][0][:80], pos[rid][2], sorted(alternatives[0])[:3]))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--out", required=True)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    links_path, reqs_path = c.BUILD / "links.json", c.BUILD / "requirements.json"
    for path in (links_path, reqs_path, c.RAW / "38" / TSN / "index.json"):
        if not path.exists():
            sys.exit(f"missing {path}")
    links = json.loads(links_path.read_text(encoding="utf-8"))["links"]
    reqs = {r["id"]: r for r in json.loads(reqs_path.read_text(encoding="utf-8"))}
    log = collections.defaultdict(list)
    out = judge(links, reqs, positions(), Document(), log)
    Path(args.out).write_text("".join(f"ok\t{r}\t{d}\t{n}\n" for r, d, n in out), encoding="utf-8")
    print(f"{len(out)} link(s) confirmed; " + ", ".join(f"{len(v)} {k}" for k, v in sorted(log.items())))
    for kind, found in sorted(log.items()):
        for row in found if args.verbose else found[:10]:
            print(kind, *row, file=sys.stderr)


if __name__ == "__main__":
    main()
