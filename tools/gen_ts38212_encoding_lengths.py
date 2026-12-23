#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/UciEncodingLengthRows.lean: the rows of Tables 6.3.1.4.1-1 and
6.3.1.4.3-1 of TS 38.212 as checks of `UciEncodingLengths.lean`.

    python3 -I tools/gen_ts38212_encoding_lengths.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
Every row must be of a form known here, otherwise the generation stops. Column headings are
not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

OUT = Path("FiveGLean/TS38212/UciEncodingLengthRows.lean")


def flat(text):
    return re.sub(r"\s+|[{}\\$]|text|<[^>]+>|left|right", "", g.plain_tex(text))


def rows(clause, tid):
    """The rows of the table, each cell with its requirement ids."""
    lines, st = g.stream(clause)
    ids = g.ids_by_line(clause, st)
    start = next(i for i, t in enumerate(lines) if t.strip().startswith(f"Table {tid}:"))
    i = next(i for i in range(start, len(lines)) if lines[i].strip().startswith("<table"))
    j = next(j for j in range(i, len(lines)) if lines[j].strip().endswith("</table>"))
    parser = g.Rows()
    parser.feed("\n".join(lines[i:j + 1]))
    starts = sorted({i + no for row in parser.rows for no, _ in row} | {j + 1})
    for row in parser.rows:
        cells = []
        for no, text in row:
            end = next(s for s in starts if s > i + no)
            rid = []
            for n, sentence, _ in st:
                if i + no <= n < end:
                    entry = ids.get(n, [])
                    k = next((k for k, (t, _) in enumerate(entry) if t == sentence), None)
                    if k is not None:
                        rid.append(entry.pop(k)[1])
            cells.append((flat(text), rid))
        yield cells


COMBOS = {
    "HARQ-ACK": "ack", "HARQ-ACK,SR": "ackSr", "CSI(CSInotoftwoparts)": "csi",
    "HARQ-ACK,CSI(CSInotoftwoparts)": "ackCsi", "HARQ-ACK,SR,CSI(CSInotoftwoparts)": "ackSrCsi",
    "CSI(CSIoftwoparts)": "csiTwo", "HARQ-ACK,CSI(CSIoftwoparts)": "ackCsiTwo",
    "HARQ-ACK,SR,CSI(CSIoftwoparts)": "ackSrCsiTwo",
}
ENCODED = {
    "HARQ-ACK": "ack", "HARQ-ACK,SR": "ackSr", "CSI": "csi", "HARQ-ACK,CSI": "ackCsi",
    "HARQ-ACK,SR,CSI": "ackSrCsi", "CSIpart1": "csiPart1", "HARQ-ACK,CSIpart1": "ackCsiPart1",
    "HARQ-ACK,SR,CSIpart1": "ackSrCsiPart1", "CSIpart2": "csiPart2",
}
BITS = {"O^CSI-part1": "o.oCsi1", "O^ACK+O^CSI-part1": "o.oAck + o.oCsi1",
        "O^ACK+O^SR+O^CSI-part1": "o.oAck + o.oSr + o.oCsi1"}
FORMULA = (r"E_UCI=(E_tot-)?min\(E_tot,lceilfracfrac\((.*)\+L\)R_UCI\^maxQ_mrceilcdotQ_m\)")

PRIO_COMBOS = {
    "HARQ-ACKofpriorityindex1,HARQ-ACKofpriorityindex0": "ackAck",
    "HARQ-ACKofpriorityindex1,SRofpriorityindex1,HARQ-ACKofpriorityindex0": "ackSrAck",
}
PRIO_ENCODED = {
    "HARQ-ACKofpriorityindex1": "ackHp",
    "HARQ-ACKofpriorityindex1,SRofpriorityindex1": "ackSrHp",
    "HARQ-ACKofpriorityindex0": "ackLp",
}
PRIO_BITS = {"OACK-HP": "o.oAckHp", "OACK-HP+OSR-HP": "o.oAckHp + o.oSrHp"}
PRIO_FORMULA = r"EUCI=(Etot-)?min\(Etot,⌈\((.*)\+L\)/RUCImax-HP/Qm⌉•Qm\)"


def table(clause, tid, combos, encoded, bits, formula, plain, encodings, value):
    combo, number = None, 0
    for cells in rows(clause, tid):
        if cells[0][0].startswith("UCI"):
            continue
        ids = []
        if len(cells) == 3:
            combo, number = combos[cells[0][0]], 0
            ids += cells[0][1]
            cells = cells[1:]
        (label, label_ids), (cell, cell_ids) = cells
        seq = encoded[label]
        if cell in plain:
            expected = "r.eTot"
        else:
            m = re.fullmatch(formula, cell)
            assert m, cell
            length = f"firstLength r ({bits[m[2]]}) (crcL ({bits[m[2]]}))"
            expected = f"r.eTot - {length}" if m[1] else length
        yield (f"∀ (r : Rate) (o : {value[1]}),\n      ({encodings} .{combo})[{number}]? = "
               f"some .{seq} ∧\n        {value[0]} r o .{combo} .{seq} = {expected}",
               "fun _ _ => ⟨rfl, rfl⟩", ids + label_ids + cell_ids, f"{combo}, {seq}")
        number += 1


def main():
    out, linked = [], set()
    tables = [
        ("6.3.1.4.1", "6.3.1.4.1-1", "uci", COMBOS, ENCODED, BITS, FORMULA, ["E_UCI=E_tot",
         "EUCI=Etot"], "encodings", ("eUci", "Sizes")),
        ("6.3.1.4.3", "6.3.1.4.3-1", "prio", PRIO_COMBOS, PRIO_ENCODED, PRIO_BITS, PRIO_FORMULA,
         [], "prioEncodings", ("eUciPrio", "PrioSizes")),
    ]
    for clause, tid, prefix, *rest in tables:
        number = 0
        for statement, proof, rid, doc in table(clause, tid, *rest):
            for k in range(0, len(rid), 4):
                out.append(f"\n/-- Table {tid}, {doc}. -/\n{g.req_attr(rid[k:k + 4])}"
                           f"theorem {prefix}_{number} :\n    {statement} :=\n  {proof}\n")
                number += 1
            linked.update(rid)
        print(tid, number)
    header = ("import FiveGLean.TS38212.UciEncodingLengths\n\n"
              "/-!\n# TS 38.212: the rows of the UCI rate matching length tables\n\n"
              "Generated by `tools/gen_ts38212_encoding_lengths.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.UciE\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.UciE\n", encoding="utf-8")
    print(f"{len(linked)} requirements")


if __name__ == "__main__":
    main()
