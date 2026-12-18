/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Uci

/-!
# TS 38.212 clause 6.3.1: UCI on PUCCH, bit sequences, rate matching lengths, multiplexing

* 6.3.1.1: UCI bit sequence generation (concatenation of HARQ-ACK, SR and CSI bits).
* 6.3.1.4: total length `E_tot` (Table 6.3.1.4-1) and `E_UCI` (Tables 6.3.1.4.1-1 and 6.3.1.4.3-1).
* 6.3.1.6: multiplexing of two coded UCI sequences on PUCCH formats 2, 3 and 4.

The bits of the individual reports (HARQ-ACK from TS 38.213, CSI fields from
TS 38.214) are inputs.
-/

namespace FiveGLean.TS38212

/-! ## 6.3.1.1 UCI bit sequence generation -/

/-- 6.3.1.1.1 and 6.3.1.1.3 without two-part CSI: `a = ACK ++ SR ++ CSI`. -/
def uciBitSeq (ack sr csi : Bits) : Bits := ack ++ sr ++ csi

/-- 6.3.1.1.3 with two-part CSI: `(a⁽¹⁾, a⁽²⁾)`; `a⁽²⁾` is padded with zeros up to 3 bits. -/
def uciBitSeqTwoPart (ack sr csi1 csi2 : Bits) : Bits × Bits :=
  (ack ++ sr ++ csi1, csi2 ++ List.replicate (3 - csi2.length) false)

/-- 6.3.1.1.4: different priority indexes, `(a⁽¹⁾, a⁽²⁾)`. -/
def uciBitSeqPrio (ackHP srHP ackLP : Bits) : Bits × Bits := (ackHP ++ srHP, ackLP)

/-! ## 6.3.1.4 Rate matching output lengths -/

inductive PucchFormat where
  | f2 | f3 | f4
  deriving DecidableEq, Repr

/-- Table 6.3.1.4-1: `E_tot`. `qpsk = false` means π/2-BPSK (not available for format 2). -/
def eTot (fmt : PucchFormat) (qpsk : Bool) (nsymb nprb nsf : Nat) : Nat :=
  match fmt with
  | .f2 => 16 * nsymb * nprb / nsf
  | _ => (if qpsk then 24 else 12) * nsymb * nprb / nsf

/-- `L`: number of CRC bits for a payload of `A` bits (clause 6.3.1.2). -/
def uciCrcLen (A : Nat) : Nat := if A ≤ 11 then 0 else if A ≤ 19 then 6 else 11

/-- `⌈(O + L) / Rmax / Qm⌉ · Qm` with `Rmax = rNum / rDen`, the part-1 length of
Tables 6.3.1.4.1-1 and 6.3.1.4.3-1 (`O` is the payload size used for `L`). -/
def ePart1Raw (Etot Qm rNum rDen O L : Nat) : Nat :=
  min Etot (((O + L) * rDen + rNum * Qm - 1) / (rNum * Qm) * Qm)

/-- `E_UCI` for a single payload (`E_UCI = E_tot`). -/
def eUciSingle (Etot : Nat) : Nat := Etot

/-- `E_UCI` of "UCI part 1" (CSI two parts, with HARQ-ACK and SR counted in `O`). Here `A`
is the number of bits used for the CRC length, `L = 11` if `A ≥ 360` and otherwise
`uciCrcLen A` (clause 6.3.1.4.1). -/
def eUciPart1 (Etot Qm rNum rDen O A : Nat) : Nat :=
  ePart1Raw Etot Qm rNum rDen O (if A ≥ 360 then 11 else uciCrcLen A)

/-- `E_UCI` of CSI part 2: `E_tot - E_UCI(part 1)`. -/
def eUciPart2 (Etot Qm rNum rDen O A : Nat) : Nat :=
  Etot - eUciPart1 Etot Qm rNum rDen O A

/-- Clause 6.3.1.4.3: part 1 is the HARQ-ACK (and SR) of priority index 1, `L = 11` if
`A ≥ 360`, `Rmax` is `R_UCI^{max-HP}`; part 2 is the HARQ-ACK of priority index 0. -/
def eUciPrio1 := eUciPart1
def eUciPrio2 := eUciPart2

/-! ## 6.3.1.6 Multiplexing of coded UCI bits to PUCCH -/

/-- Table 6.3.1.6-1: `(PUCCH duration, DMRS symbol indices, UCI symbol index sets)`. -/
def pucchUciSets : List (Nat × List Nat × List (List Nat)) :=
  [ (4, [1], [[0, 2], [3]]), (4, [0, 2], [[1, 3]]), (5, [0, 3], [[1, 2, 4]]),
    (6, [1, 4], [[0, 2, 3, 5]]), (7, [1, 4], [[0, 2, 3, 5], [6]]),
    (8, [1, 5], [[0, 2, 4, 6], [3, 7]]), (9, [1, 6], [[0, 2, 5, 7], [3, 4, 8]]),
    (10, [2, 7], [[1, 3, 6, 8], [0, 4, 5, 9]]), (10, [1, 3, 6, 8], [[0, 2, 4, 5, 7, 9]]),
    (11, [2, 7], [[1, 3, 6, 8], [0, 4, 5, 9], [10]]),
    (11, [1, 3, 6, 9], [[0, 2, 4, 5, 7, 8, 10]]),
    (12, [2, 8], [[1, 3, 7, 9], [0, 4, 6, 10], [5, 11]]),
    (12, [1, 4, 7, 10], [[0, 2, 3, 5, 6, 8, 9, 11]]),
    (13, [2, 9], [[1, 3, 8, 10], [0, 4, 7, 11], [5, 6, 12]]),
    (13, [1, 4, 7, 11], [[0, 2, 3, 5, 6, 8, 10, 12], [9]]),
    (14, [3, 10], [[2, 4, 9, 11], [1, 5, 8, 12], [0, 6, 7, 13]]),
    (14, [1, 5, 8, 12], [[0, 2, 4, 6, 7, 9, 11, 13], [3, 10]]) ]

/-- Format 2 with different priorities: `g = g⁽¹⁾ ++ g⁽²⁾`. -/
def pucchMuxF2 (g1 g2 : Bits) : Bits := g1 ++ g2

/-- Format 3/4: `Nuci` is `N_UCI^symbol = 12 · N_PRB / N_SF`, `Qm` the modulation order,
`sets` the UCI symbol index sets of Table 6.3.1.6-1. -/
def pucchMuxF34 (sets : List (List Nat)) (Nuci Qm : Nat) (g1 g2 : Bits) : Bits :=
  let G1 := g1.length
  let sizes := sets.map List.length
  let cum := fun (j : Nat) => ((sizes.take j).foldl (· + ·) 0) * Nuci * Qm
  -- smallest `j > 0` with cum j ≥ G1
  let j := ((List.range (sets.length + 1)).find? fun j => j > 0 ∧ cum j ≥ G1).getD sets.length
  let Nj := sizes.getD (j - 1) 1
  let rest := G1 - cum (j - 1)
  let Nbar := rest / (Nj * Qm)
  let M0 := (rest / Qm) % Nj
  let syms := (sets.flatten).mergeSort (· ≤ ·)
  let inFirst := (sets.take (j - 1)).flatten
  let setJ := sets.getD (j - 1) []
  let step := fun (st : Bits × Bits × Nat × List Bool) (s : Nat) =>
    -- state: (remaining g1, remaining g2, M, output reversed as list of Bool)
    let (r1, r2, M, out) := st
    let take1 := fun (r : Bits) (n : Nat) => (r.take n, r.drop n)
    if inFirst.contains s then
      let (a, r1') := take1 r1 (Nuci * Qm)
      (r1', r2, M, out ++ a)
    else if setJ.contains s then
      let γ := if M > 0 then 1 else 0
      let (a, r1') := take1 r1 ((Nbar + γ) * Qm)
      let (b, r2') := take1 r2 ((Nuci - (Nbar + γ)) * Qm)
      (r1', r2', M - 1, out ++ a ++ b)
    else
      let (b, r2') := take1 r2 (Nuci * Qm)
      (r1, r2', M, out ++ b)
  let (_, _, _, out) := syms.foldl step (g1, g2, M0, [])
  out

end FiveGLean.TS38212
