#!/usr/bin/env python3
"""Grid reader for the tables of the converted TS 38.101-1.

The converted clause files hold two kinds of tables: HTML tables (with
rowspan and colspan) and Markdown pipe tables. Both are returned as a list of
rows of equal length, each cell being a `Cell` with its plain text and the
superscript note marks that were attached to it. Spanned cells are repeated.

Only used by `tools/gen_ts38101.py`. The converted text is copyrighted and
stays in `raw/`; the generators emit numbers and identifiers only.
"""

import html
import pathlib
import re
import sys
from dataclasses import dataclass
from html.parser import HTMLParser

ROOT = pathlib.Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "38" / "38101-1"


@dataclass(frozen=True)
class Cell:
    text: str
    marks: tuple = ()


def _clean(s):
    s = html.unescape(s).replace("\\", "")
    return re.sub(r"\s+", " ", s).strip()


class _Table(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows = []
        self.cur = None
        self.cell = None
        self.sup = False

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "tr":
            self.cur = []
        elif tag in ("td", "th"):
            self.cell = {"text": [], "marks": [], "rs": int(a.get("rowspan", 1)),
                         "cs": int(a.get("colspan", 1))}
        elif tag == "sup":
            self.sup = True
        elif tag in ("p", "br") and self.cell is not None:
            self.cell["text"].append(" ")

    def handle_endtag(self, tag):
        if tag == "tr" and self.cur is not None:
            self.rows.append(self.cur)
            self.cur = None
        elif tag in ("td", "th") and self.cell is not None:
            self.cur.append(self.cell)
            self.cell = None
        elif tag == "sup":
            self.sup = False

    def handle_data(self, data):
        if self.cell is None:
            return
        (self.cell["marks"] if self.sup else self.cell["text"]).append(data)


def _expand(rows):
    grid = []
    pending = {}  # column -> (remaining rows, Cell)
    for row in rows:
        out = []
        col = 0
        it = iter(row)
        cell = next(it, None)
        while cell is not None or col in pending:
            if col in pending:
                left, value = pending[col]
                out.append(value)
                if left == 1:
                    del pending[col]
                else:
                    pending[col] = (left - 1, value)
                col += 1
                continue
            marks = tuple(m.strip() for m in ",".join(cell["marks"]).split(",") if m.strip())
            value = Cell(_clean("".join(cell["text"])), marks)
            for _ in range(cell["cs"]):
                out.append(value)
                if cell["rs"] > 1:
                    pending[col] = (cell["rs"] - 1, value)
                col += 1
            cell = next(it, None)
        grid.append(out)
    width = max((len(r) for r in grid), default=0)
    return [r + [Cell("")] * (width - len(r)) for r in grid]


def _pipe_cell(s):
    s = s.replace("\\<", "&lt;").replace("\\>", "&gt;")
    marks = tuple(m.strip() for x in re.findall(r"<sup>(.*?)</sup>", s) for m in x.split(","))
    s = re.sub(r"<sup>.*?</sup>", "", s)
    s = re.sub(r"<[^>]+>", "", s)
    s = re.sub(r"\*", "", s)
    return Cell(_clean(s), marks)


def tables(clause):
    """All tables of a clause file, as (caption, grid) pairs. The caption is
    the last non-empty line before the table that starts with `Table`."""
    text = (RAW / f"{clause}.md").read_text(encoding="utf-8")
    out = []
    caption = ""
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("Table "):
            caption = _clean(re.sub(r"<[^>]+>|\*", "", line))
        if line.lstrip().startswith("<table"):
            j = i
            depth = 0
            while j < len(lines):
                depth += lines[j].count("<table") - lines[j].count("</table>")
                if depth <= 0:
                    break
                j += 1
            p = _Table()
            p.feed("\n".join(lines[i:j + 1]))
            out.append((caption, _expand(p.rows)))
            i = j + 1
            continue
        if line.startswith("|"):
            block = []
            while i < len(lines) and lines[i].startswith("|"):
                block.append(lines[i])
                i += 1
            rows = [[_pipe_cell(c) for c in re.split(r"(?<!\\)\|", b.strip().strip("|"))]
                    for b in block if not re.fullmatch(r"\|[\s:|-]+\|?", b.strip())]
            width = max(len(r) for r in rows)
            out.append((caption, [r + [Cell("")] * (width - len(r)) for r in rows]))
            continue
        i += 1
    return out


def table(clause, number):
    """The grid of `Table <number>` in a clause file (first match)."""
    for caption, grid in tables(clause):
        m = re.match(r"Table\s+([0-9A-Za-z.\-]+?)(?:[:\s]|$)", caption)
        if m and m[1] == number:
            return grid
    raise KeyError(f"Table {number} not found in {clause}.md: "
                   f"{[c for c, _ in tables(clause)]}")


if __name__ == "__main__":
    for caption, grid in tables(sys.argv[1]):
        print("##", caption)
        for row in grid:
            print("  ", " | ".join(c.text + ("^" + ",".join(c.marks) if c.marks else "") for c in row))
