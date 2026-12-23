#!/usr/bin/env python3
"""Writes FiveGLean/TS38212/MuxVectors.lean: test vectors for the multiplexing of TS 38.212
clauses 6.2.7 (data and control on PUSCH) and 6.3.1.6 (coded UCI bits on PUCCH).

This is a second implementation, transcribed step by step from the text of the clauses in the
Word document of TS 38.212 V19.4.0 (the formulas are images in the converted text). It does not
read or import the Lean code. It works in coded bits, `q = N_L * Q_m`, as the clause does.

Usage, from the repository root: python3 tools/gen_ts38212_mux_vectors.py
"""
import random
import textwrap
from pathlib import Path

# Table 6.3.1.6-1: PUCCH duration, DM-RS symbol indices, UCI symbol index sets.
PUCCH_TABLE = [
    (4, [1], [[0, 2], [3]]),
    (4, [0, 2], [[1, 3]]),
    (5, [0, 3], [[1, 2, 4]]),
    (6, [1, 4], [[0, 2, 3, 5]]),
    (7, [1, 4], [[0, 2, 3, 5], [6]]),
    (8, [1, 5], [[0, 2, 4, 6], [3, 7]]),
    (9, [1, 6], [[0, 2, 5, 7], [3, 4, 8]]),
    (10, [2, 7], [[1, 3, 6, 8], [0, 4, 5, 9]]),
    (10, [1, 3, 6, 8], [[0, 2, 4, 5, 7, 9]]),
    (11, [2, 7], [[1, 3, 6, 8], [0, 4, 5, 9], [10]]),
    (11, [1, 3, 6, 9], [[0, 2, 4, 5, 7, 8, 10]]),
    (12, [2, 8], [[1, 3, 7, 9], [0, 4, 6, 10], [5, 11]]),
    (12, [1, 4, 7, 10], [[0, 2, 3, 5, 6, 8, 9, 11]]),
    (13, [2, 9], [[1, 3, 8, 10], [0, 4, 7, 11], [5, 6, 12]]),
    (13, [1, 4, 7, 11], [[0, 2, 3, 5, 6, 8, 10, 12], [9]]),
    (14, [3, 10], [[2, 4, 9, 11], [1, 5, 8, 12], [0, 6, 7, 13]]),
    (14, [1, 5, 8, 12], [[0, 2, 4, 6, 7, 9, 11, 13], [3, 10]]),
]


class Overflow(Exception):
    """A count does not fit in the PUSCH."""

def walk(G, start, nsym, avail, take, q):
    """Generic 'while m < G' loop: avail(l) is the ascending list of candidate subcarriers."""
    out = []
    m = 0
    l = start
    while m < G:
        if l >= nsym:
            raise Overflow
        cand = avail(l)
        M = len(cand)
        if M > 0:
            if G - m >= M * q:
                d, n = 1, M
            else:
                d, n = (M * q) // (G - m), -(-(G - m) // q)
            chosen = [cand[j * d] for j in range(n)]
            for k in chosen:
                m += q
                out.append((l, k))
            take(l, chosen)
        l += 1
    return out

def mux(sym, hops, oack, cg, q):
    """sym: list of (dmrs, data subcarriers); hops: dicts with l, lcsi and element counts."""
    n = len(sym)
    ulsch = [list(s[1]) for s in sym]
    uci = [[] if s[0] else list(s[1]) for s in sym]
    rvd = [[] for _ in sym]
    punct = oack <= 2 and not cg
    def remove(l, chosen):
        uci[l] = [k for k in uci[l] if k not in chosen]
        ulsch[l] = [k for k in ulsch[l] if k not in chosen]
    if punct:  # Step 1
        for h in hops:
            walk(h['ackRvd'] * q, h['l'], n, lambda l: uci[l],
                 lambda l, c: rvd[l].extend(c), q)
    res = {s: [] for s in ('ack', 'cg', 'csi1', 'csi2', 'ulsch', 'ack5')}
    if not punct:  # Step 2
        for h in hops:
            res['ack'] += walk(h['ack'] * q, h['l'], n, lambda l: uci[l], remove, q)
    for h in hops:  # Step 2A
        res['cg'] += walk(h['cg'] * q, h['l'], n, lambda l: uci[l], remove, q)
    for h in hops:  # Step 3, part 1
        res['csi1'] += walk(h['csi1'] * q, h['lcsi'], n,
                            lambda l: [k for k in uci[l] if k not in rvd[l]], remove, q)
    for h in hops:  # Step 3, part 2
        res['csi2'] += walk(h['csi2'] * q, h['lcsi'], n, lambda l: uci[l], remove, q)
    res['ulsch'] = [(l, k) for l in range(n) for k in ulsch[l]]  # Step 4
    if punct:  # Step 5
        for h in hops:
            res['ack5'] += walk(h['ack'] * q, h['l'], n, lambda l: rvd[l], lambda l, c: None, q)
    g = {}
    for name in ('ack', 'cg', 'csi1', 'csi2', 'ulsch', 'ack5'):
        for p in res[name]:
            g[p] = 'ack' if name == 'ack5' else name
    out = [g.get((l, k), '-') for l in range(n) for k in sym[l][1]]  # Step 6
    return res, out

def first_csi(d):
    return next((i for i, x in enumerate(d) if not x), len(d))

def first_ack(d):
    i = next((i for i, x in enumerate(d) if x), len(d))
    while i < len(d) and d[i]:
        i += 1
    return i

def gen(rng):
    hopping = rng.random() < 0.5
    nsc = rng.choice([12, 24, 36])
    def hopsyms(n):
        d = [False] * n
        a = rng.randrange(0, min(3, n))
        d[a] = True
        if a + 1 < n and rng.random() < 0.3:
            d[a + 1] = True
        for i in range(a + 2, n):
            if rng.random() < 0.15:
                d[i] = True
        return d
    if hopping:
        d1, d2 = hopsyms(rng.randrange(3, 8)), hopsyms(rng.randrange(3, 8))
    else:
        d1, d2 = hopsyms(rng.randrange(3, 15)), []
    sym = []
    step = rng.choice([1, 2])
    for x in d1 + d2:
        sym.append((x, list(range(1, nsc, 2)) if (x and step == 2) else ([] if x else list(range(nsc)))))
    total = sum(len(s[1]) for s in sym if not s[0])
    cg = rng.random() < 0.3
    oack = rng.choice([0, 1, 2, 2, 5, 12])
    t = {'ack': 0, 'cg': 0, 'csi1': 0, 'csi2': 0}
    def some(frac):
        return rng.randrange(0, max(1, int(total * frac)) + 1)
    if oack > 0:
        t['ack'] = some(0.35)
    if cg and oack == 0:
        t['cg'] = some(0.25)
    if rng.random() < 0.8:
        t['csi1'] = some(0.3)
        if rng.random() < 0.7:
            t['csi2'] = some(0.3)
    r = 0
    if oack <= 2 and not cg:
        r = max(t['ack'], some(0.25)) if rng.random() < 0.9 else 0
        if oack == 0:
            t['ack'] = 0
        t['ack'] = min(t['ack'], r)
    return hopping, d1, d2, sym, oack, cg, r, t

def ref_hops(hopping, d1, d2, r, t):
    def mk(off, d, ackRvd, tt):
        return dict(l=off + first_ack(d), lcsi=off + first_csi(d), ackRvd=ackRvd, **tt)
    if not hopping:
        return [mk(0, d1, r, t)]
    lo = {k: v // 2 for k, v in t.items()}
    hi = {k: (v + 1) // 2 for k, v in t.items()}
    return [mk(0, d1, r // 2, lo), mk(len(d1), d2, (r + 1) // 2, hi)]


def pucch_mux(sets, Nuci, q, g1, g2):
    N = [len(s) for s in sets]
    G1 = len(g1)
    j = 1
    while sum(N[:j]) * Nuci * q < G1:
        j += 1
    rest = G1 - sum(N[:j - 1]) * Nuci * q
    Nbar = rest // (N[j - 1] * q)
    M = (rest // q) % N[j - 1]
    syms = sorted(x for s in sets for x in s)
    n1 = n2 = 0
    out = []
    first = {x for s in sets[:j - 1] for x in s}
    for l in range(sum(N)):
        s = syms[l]
        if s in first:
            take = Nuci
        elif s in sets[j - 1]:
            gam = 1 if M > 0 else 0
            M -= 1
            take = Nbar + gam
        else:
            take = 0
        for k in range(Nuci):
            for v in range(q):
                if k < take:
                    out.append(g1[n1]); n1 += 1
                else:
                    out.append(g2[n2]); n2 += 1
    assert n1 == len(g1) and n2 == len(g2), (n1, len(g1), n2, len(g2))
    return out


def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def lean_bools(xs):
    return '[' + ', '.join('true' if x else 'false' for x in xs) + ']'


def checksum(values):
    h = 5381
    for v in values:
        h = (h * 1000003 + v + 1) % 2305843009213693951
    return h


def placements(pairs):
    return checksum(x for p in pairs for x in p)


def pusch_vectors(rng, count):
    lines = []
    seen = []
    while len(lines) < count:
        hopping, d1, d2, sym, oack, cg, r, t = gen(rng)
        if max(len(s[1]) for s in sym) > 12:
            continue
        i = len(lines)
        kind = (hopping, oack <= 2 and not cg, cg)
        if seen.count(kind) > count // 8:
            continue
        try:
            res, out = mux(sym, ref_hops(hopping, d1, d2, r, t), oack, cg, rng.choice([1, 2, 4, 6, 8]))
        except Overflow:
            continue
        seen.append(kind)
        symbols = textwrap.fill(
            ', '.join(f'({"true" if a else "false"}, {lean_list(b)})' for a, b in sym),
            width=96, subsequent_indent=' ' * 17, break_long_words=False)
        text = ''.join({'ulsch': 'h', 'ack': 'k', 'cg': 'g', 'csi1': '1', 'csi2': '2', '-': '-'}[o]
                       for o in out)
        sums = [placements(res[x]) for x in ('ack', 'cg', 'csi1', 'csi2', 'ulsch', 'ack5')]
        lines.append(
            f'/-- Case {i + 1}: hopping {"on" if hopping else "off"}, {oack} HARQ-ACK bits'
            f'{", with CG-UCI" if cg else ""}. -/\n'
            f'def pusch{i + 1} : MuxIn :=\n'
            f'  {{ symbols := [{symbols}],\n'
            f'    hops := Hops.hops {"true" if hopping else "false"} {lean_bools(d1)}\n'
            f'      {lean_bools(d2)} {r}\n'
            f'      {{ ack := {t["ack"]}, csi1 := {t["csi1"]}, csi2 := {t["csi2"]}, '
            f'cgUci := {t["cg"]} }},\n'
            f'    oAck := {oack}, hasCgUci := {"true" if cg else "false"} }}\n\n'
            f'#guard srcString pusch{i + 1} ==\n  "{text}"\n'
            f'#guard placed pusch{i + 1} ==\n  {lean_list(sums)}\n')
    return lines


def pucch_vectors(rng):
    lines = []
    for i, (dur, dmrs, sets) in enumerate(PUCCH_TABLE):
        nuci = 12 * rng.choice([1, 2]) // rng.choice([1, 2])
        q = rng.choice([1, 2])
        total = sum(map(len, sets)) * nuci * q
        g1 = q * rng.randrange(1, total // q)
        a = [rng.randrange(2) for _ in range(g1)]
        b = [rng.randrange(2) for _ in range(total - g1)]
        out = pucch_mux(sets, nuci, q, a, b)
        bits = lambda xs: '"' + ''.join(map(str, xs)) + '"'
        lines.append(
            f'-- Duration {dur}, DM-RS symbols {dmrs}.\n'
            f'#guard pucchString {lean_list(lean_list(s) for s in sets)} {nuci} {q}\n'
            f'  {bits(a)}\n  {bits(b)} ==\n  {bits(out)}\n')
    rows = ', '.join(f'({d}, {lean_list(m)}, {lean_list(lean_list(s) for s in sets)})'
                     for d, m, sets in PUCCH_TABLE)
    lines.append(f'-- Table 6.3.1.6-1 as read from the document.\n#guard pucchUciSets ==\n  [{rows}]\n')
    return lines


HEADER = """/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UlschHops
import FiveGLean.TS38212.UciMux

/-!
# TS 38.212 clauses 6.2.7 and 6.3.1.6: multiplexing test vectors

Generated by `tools/gen_ts38212_mux_vectors.py`, a second transcription of the two clauses that
does not use the Lean model. Each PUSCH case checks the source of every resource element (step 6)
and a checksum of the placement order of each step.
-/

namespace FiveGLean.TS38212.MuxVectors

open UlschMux

/-- One letter per resource element: the kind of bits it carries. -/
def srcString (m : MuxIn) : String :=
  String.ofList (m.output.map fun s => match s with
    | some .ulsch => 'h'
    | some .ack => 'k'
    | some .cgUci => 'g'
    | some .csi1 => '1'
    | some .csi2 => '2'
    | none => '-')

def checksum (xs : List Nat) : Nat :=
  xs.foldl (fun h v => (h * 1000003 + v + 1) % 2305843009213693951) 5381

/-- Checksums of the placements of steps 2, 2A, 3 (part 1, part 2), 4 and 5, in order. -/
def placed (m : MuxIn) : List Nat :=
  [m.step2.2, m.step2A.2, m.step3a.2, m.step3b.2, m.step4, m.step5].map fun ps =>
    checksum (ps.flatMap fun p => [p.1, p.2])

def pucchString (sets : List (List Nat)) (nuci qm : Nat) (g1 g2 : String) : String :=
  let bits (s : String) := s.toList.map (· == '1')
  String.ofList ((pucchMuxF34 sets nuci qm (bits g1) (bits g2)).map fun b =>
    if b then '1' else '0')
"""


def main():
    rng = random.Random(627)
    body = pusch_vectors(rng, 24) + pucch_vectors(rng)
    out = HEADER + '\n' + '\n'.join(body) + '\nend FiveGLean.TS38212.MuxVectors\n'
    Path('FiveGLean/TS38212/MuxVectors.lean').write_text(out)


if __name__ == '__main__':
    main()
