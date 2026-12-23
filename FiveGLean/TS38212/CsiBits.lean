/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.LayerMap
import FiveGLean.TS38214.CsiTypeI

/-!
# TS 38.212 clause 6.3.1.1.2: bitwidths of the CSI fields

The bitwidth tables of the CSI report on PUCCH for the Type I codebooks and the measurement
reports, transcribed from the rendered tables of TS 38.212 V19.4.0 (the converted text loses
the formulas), with the zero padding rule of the wideband report.

Theorems: the single-panel and multi-panel PMI bitwidths (tables 6.3.1.1.2-1 and -2) are
exactly `⌈log₂⌉` of the index ranges of TS 38.214, the rank and layer indicator fields are wide
enough, second transport block CQI fields exist exactly when TS 38.211 maps two codewords,
and the padded wideband report has a size which does not depend on the reported rank.
-/

namespace FiveGLean.TS38212.Csi

open FiveGLean.TS38214.Csi

/-! ## PMI, single panel (table 6.3.1.1.2-1) -/

/-- Bitwidths of `i₁,₁`, `i₁,₂`, `i₁,₃` and `i₂` (`0` when the table says N/A). -/
structure PmiBits where
  i11 : Nat
  i12 : Nat
  i13 : Nat
  i2 : Nat
  deriving DecidableEq, Repr

/-- Bits of all PMI fields. -/
def PmiBits.total (b : PmiBits) : Nat := b.i11 + b.i12 + b.i13 + b.i2

/-- Table 6.3.1.1.2-1, ranks 1 and 2 (`ports > 2`). `a = N₁O₁`, `b = N₂O₂`. -/
@[req "REQ-38212-6.3.1.1.2-015" "REQ-38212-6.3.1.1.2-017" "REQ-38212-6.3.1.1.2-020"
  "REQ-38212-6.3.1.1.2-022"]
def spBitsRank12 (p : Panel) (mode : CodebookMode) (v : Nat) : PmiBits :=
  let a := p.n1 * p.o1
  let b := p.n2 * p.o2
  let i11 := match mode with
    | .mode1 => ceilLog2 a
    | .mode2 => ceilLog2 (a / 2)
  let i12 := match mode with
    | .mode1 => ceilLog2 b
    | .mode2 => if p.n2 = 1 then 0 else ceilLog2 (b / 2)
  let i13 := if v = 1 then 0 else if p.ports = 4 then 1 else 2
  let i2 := match mode with
    | .mode1 => if v = 1 then 2 else 1
    | .mode2 => if v = 1 then 4 else 3
  ⟨i11, i12, i13, i2⟩

/-- Table 6.3.1.1.2-1, ranks 3 and 4. -/
@[req "REQ-38212-6.3.1.1.2-025" "REQ-38212-6.3.1.1.2-026" "REQ-38212-6.3.1.1.2-027"]
def spBitsRank34 (p : Panel) : PmiBits :=
  let a := p.n1 * p.o1
  let b := p.n2 * p.o2
  if p.ports = 4 then ⟨ceilLog2 a, ceilLog2 b, 0, 1⟩
  else if p.ports < 16 then ⟨ceilLog2 a, ceilLog2 b, 2, 1⟩
  else ⟨ceilLog2 (a / 2), ceilLog2 b, 2, 1⟩

/-- Table 6.3.1.1.2-1, ranks 5 to 8. -/
@[req "REQ-38212-6.3.1.1.2-028" "REQ-38212-6.3.1.1.2-030" "REQ-38212-6.3.1.1.2-032"
  "REQ-38212-6.3.1.1.2-034"]
def spBitsRank58 (p : Panel) (v : Nat) : PmiBits :=
  let a := p.n1 * p.o1
  let b := p.n2 * p.o2
  if v ≤ 6 then ⟨ceilLog2 a, ceilLog2 b, 0, 1⟩
  else if p.n1 = 4 ∧ p.n2 = 1 then ⟨ceilLog2 (a / 2), ceilLog2 b, 0, 1⟩
  else if 2 < p.n1 ∧ p.n2 = 2 then ⟨ceilLog2 a, ceilLog2 (b / 2), 0, 1⟩
  else ⟨ceilLog2 a, ceilLog2 b, 0, 1⟩

/-- Table 6.3.1.1.2-1: PMI bitwidths of a rank `v` report of the single-panel codebook with
more than two ports. -/
@[req "REQ-38212-6.3.1.1.2-005" "REQ-38212-6.3.1.1.2-006" "REQ-38212-6.3.1.1.2-010"]
def spPmiBits (p : Panel) (mode : CodebookMode) (v : Nat) : PmiBits :=
  if v ≤ 2 then spBitsRank12 p mode v
  else if v ≤ 4 then spBitsRank34 p
  else spBitsRank58 p v

/-- The bitwidths needed by an index range of TS 38.214. -/
def bitsOfRange (r : SpRange) : PmiBits :=
  ⟨ceilLog2 r.c11, ceilLog2 r.c12, ceilLog2 r.c13, ceilLog2 r.c2⟩

/-- Every field of table 6.3.1.1.2-1 is exactly as wide as the index range of the TS 38.214
codebook, for every supported panel, codebook mode and rank. -/
theorem spPmiBits_eq_range : typeIConfigs.all (fun p => [CodebookMode.mode1, .mode2].all fun m =>
    (List.range 8).all fun v => (spRange p m (v + 1)).all fun r =>
      spPmiBits p m (v + 1) == bitsOfRange r) = true := by
  decide +kernel

/-- The two-port bitwidths: 2 bits for rank 1 and 1 bit for rank 2, which is what the two-port
codebook needs. -/
@[req "REQ-38212-6.3.1.1.2-004"]
def twoPortPmiBits (v : Nat) : Option Nat :=
  match v with
  | 1 => some 2
  | 2 => some 1
  | _ => none

theorem twoPortPmiBits_eq (v : Nat) : twoPortPmiBits v = twoPortBits v := by
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

/-! ## PMI, multi-panel (table 6.3.1.1.2-2) -/

/-- Bitwidths of the fields of the multi-panel PMI in the order of the table:
`(i₁,₁, i₁,₂)`, `i₁,₃`, `i₁,₄,q`, then `i₂` (mode 1) or `i₂,₀ i₂,₁ i₂,₂` (mode 2). Absent
fields are omitted from `x1` when they are `i₁,₄,q`, and `i₁,₃` is absent for rank 1. -/
structure MpPmiBits where
  x1 : List Nat
  x2 : List Nat
  deriving DecidableEq, Repr

/-- Table 6.3.1.1.2-2. -/
@[req "REQ-38212-6.3.1.1.2-158" "REQ-38212-6.3.1.1.2-164" "REQ-38212-6.3.1.1.2-167"
  "REQ-38212-6.3.1.1.2-170"]
def mpPmiBits (m : MpPanel) (mode : CodebookMode) (v : Nat) : MpPmiBits :=
  let i13 : List Nat :=
    if v = 1 then []
    else if m.n1 * m.n2 = 2 then [if v = 2 then 1 else 0]
    else [2]
  let i14 := match mode with
    | .mode1 => List.replicate (m.ng - 1) 2
    | .mode2 => [2, 2]
  let x2 := match mode with
    | .mode1 => [if v = 1 then 2 else 1]
    | .mode2 => [if v = 1 then 2 else 1, 1, 1]
  ⟨[ceilLog2 (m.n1 * m.o1), ceilLog2 (m.n2 * m.o2)] ++ i13 ++ i14, x2⟩

/-- The multi-panel bitwidths are those of the TS 38.214 index ranges. -/
theorem mpPmiBits_eq_range : typeIMpConfigs.all (fun m => [CodebookMode.mode1, .mode2].all fun mo =>
    (List.range 4).all fun v => (mpRange m mo (v + 1)).all fun r =>
      mpPmiBits m mo (v + 1) == ⟨r.i1.map ceilLog2, r.i2.map ceilLog2⟩) = true := by
  decide +kernel

/-! ## RI, LI and CQI (tables 6.3.1.1.2-3 to -5) -/

/-- Table 6.3.1.1.2-3, rank indicator for `codebookType = typeI-SinglePanel`, with `nRI`
allowed rank values. -/
@[req "REQ-38212-6.3.1.1.2-322" "REQ-38212-6.3.1.1.2-332" "REQ-38212-6.3.1.1.2-349"
  "REQ-38212-6.3.1.1.2-351"]
def riBits (ports nRI : Nat) : Nat :=
  if ports ≤ 1 then 0
  else if ports = 2 then min 1 (ceilLog2 nRI)
  else if ports = 4 then min 2 (ceilLog2 nRI)
  else ceilLog2 nRI

/-- Table 6.3.1.1.2-3, rank indicator for `reportQuantity = 'cri-RI-CQI'`. -/
@[req "REQ-38212-6.3.1.1.2-337" "REQ-38212-6.3.1.1.2-352"]
def riBitsCriRiCqi (ports : Nat) : Nat :=
  if ports ≤ 1 then 0 else if ports = 2 then 1 else if ports = 4 then 2 else 3

/-- Table 6.3.1.1.2-3, layer indicator, for rank `v`. -/
@[req "REQ-38212-6.3.1.1.2-338"]
def liBits (ports v : Nat) : Nat :=
  if ports ≤ 1 then 0 else if ports = 2 then ceilLog2 v else min 2 (ceilLog2 v)

/-- Table 6.3.1.1.2-3, CQI: wideband CQI of the first and second transport block, and subband
differential CQI of the first and second. The second transport block has fields for ranks
5 to 8 only. -/
@[req "REQ-38212-6.3.1.1.2-339" "REQ-38212-6.3.1.1.2-340" "REQ-38212-6.3.1.1.2-341"
  "REQ-38212-6.3.1.1.2-342"]
def cqiBits (v : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if 4 < v then ((4, 4), (2, 2)) else ((4, 0), (2, 0))

/-- Table 6.3.1.1.2-3, CRI, for `K` CSI-RS resources in the resource set. -/
@[req "REQ-38212-6.3.1.1.2-343" "REQ-38212-6.3.1.1.2-350"]
def criBits (K : Nat) : Nat := ceilLog2 K

/-- The rank field can address every allowed rank: at most one value per antenna port and at
most eight. -/
theorem le_two_pow_riBits (ports nRI : Nat) (h1 : 1 ≤ nRI) (h2 : nRI ≤ ports) :
    nRI ≤ 2 ^ riBits ports nRI := by
  have h := le_two_pow_ceilLog2 nRI
  unfold riBits
  split
  · simp
    omega
  split
  · have : ceilLog2 nRI ≤ 1 := by
      have h3 : nRI = 1 ∨ nRI = 2 := by omega
      rcases h3 with rfl | rfl <;> decide
    rwa [Nat.min_eq_right this]
  split
  · have : ceilLog2 nRI ≤ 2 := by
      have h3 : nRI = 1 ∨ nRI = 2 ∨ nRI = 3 ∨ nRI = 4 := by omega
      rcases h3 with rfl | rfl | rfl | rfl <;> decide
    rwa [Nat.min_eq_right this]
  exact h

/-- With `'cri-RI-CQI'` the rank field addresses every rank up to the number of ports (at most
eight). -/
theorem le_two_pow_riBitsCriRiCqi (ports v : Nat) (h1 : 1 ≤ v) (h2 : v ≤ ports) (h8 : v ≤ 8) :
    v ≤ 2 ^ riBitsCriRiCqi ports := by
  unfold riBitsCriRiCqi
  split
  · simp
    omega
  split
  · simp
    omega
  split
  · simp
    omega
  · simpa using h8

/-- The second transport block has CQI fields exactly when TS 38.211 table 7.3.1.3-1 maps two
codewords. -/
theorem cqiBits_two_codewords : (List.range 8).all (fun v =>
    ((cqiBits (v + 1)).1.2 != 0) == ((FiveGLean.TS38211.LayerMap.row (v + 1)).cws == 2)) =
      true := by
  decide

/-- The layer indicator addresses every layer of the codeword it refers to (at most four). -/
theorem layers_le_two_pow_liBits : (List.range 8).all (fun v =>
    (FiveGLean.TS38211.LayerMap.row (v + 1)).parts.all fun part =>
      decide (part.stride ≤ 2 ^ liBits 8 (v + 1))) = true := by
  decide

/-- Table 6.3.1.1.2-4 (multi-panel): rank indicator. -/
@[req "REQ-38212-6.3.1.1.2-451" "REQ-38212-6.3.1.1.2-454" "REQ-38212-6.3.1.1.2-456"]
def mpRiBits (nRI : Nat) : Nat := min 2 (ceilLog2 nRI)

/-- Tables 6.3.1.1.2-5 (Type II): rank indicator (ranks 1 and 2 only, or 1 to 4 for the
enhanced codebooks which use other tables). -/
@[req "REQ-38212-6.3.1.1.2-463" "REQ-38212-6.3.1.1.2-466"]
def typeIIRiBits (nRI : Nat) : Nat := min 1 (ceilLog2 nRI)

/-- Table 6.3.1.1.2-5: indicator of the number of non-zero wideband amplitude coefficients of a
layer, for `L` beams. -/
@[req "REQ-38212-6.3.1.1.2-471" "REQ-38212-6.3.1.1.2-472"]
def typeIIAmplitudeCountBits (L : Nat) : Nat := ceilLog2 (2 * L - 1)

/-- The amplitude count field addresses the counts `1 .. 2L - 1`. -/
theorem typeIIAmplitudeCount_fits (L : Nat) : 2 * L - 1 ≤ 2 ^ typeIIAmplitudeCountBits L :=
  le_two_pow_ceilLog2 _

/-! ## Measurement reports (tables 6.3.1.1.2-6 and -6A) -/

/-- Fields of a CRI/SSBRI with RSRP or SINR report. -/
inductive MeasField where
  | criOrSsbri (resources : Nat)
  | value
  | differential
  | capabilityIndex
  deriving DecidableEq, Repr

/-- Tables 6.3.1.1.2-6 (RSRP) and -6A (SINR) have the same bitwidths. -/
@[req "REQ-38212-6.3.1.1.2-475" "REQ-38212-6.3.1.1.2-482" "REQ-38212-6.3.1.1.2-483"
  "REQ-38212-6.3.1.1.2-484"]
def MeasField.bits : MeasField → Nat
  | .criOrSsbri k => ceilLog2 k
  | .value => 7
  | .differential => 4
  | .capabilityIndex => 2

/-! ## Zero padding of the wideband report (table 6.3.1.1.2-7) -/

/-- `N_max`: the largest `B(r)` over the allowed rank values. -/
def nMax (B : Nat → Nat) (ranks : List Nat) : Nat := ranks.foldr (fun r m => max (B r) m) 0

theorem le_nMax (B : Nat → Nat) {ranks : List Nat} {r : Nat} (h : r ∈ ranks) :
    B r ≤ nMax B ranks := by
  induction ranks with
  | nil => simp at h
  | cons x xs ih =>
    simp only [nMax, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- `O_P = N_max - N_reported`, and `0` for a single CSI-RS port. -/
@[req "REQ-38212-6.3.1.1.2-537" "REQ-38212-6.3.1.1.2-540" "REQ-38212-6.3.1.1.2-541"]
def paddingBits (ports : Nat) (B : Nat → Nat) (ranks : List Nat) (R : Nat) : Nat :=
  if ports ≤ 1 then 0 else nMax B ranks - B R

/-- The fields of one wideband CSI report, in the order of table 6.3.1.1.2-7. -/
structure Report where
  cri : List Bool := []
  ri : List Bool := []
  li : List Bool := []
  pmi1 : List Bool := []
  pmi2 : List Bool := []
  cqi1 : List Bool := []
  cqi2 : List Bool := []

/-- Table 6.3.1.1.2-7: the bits of a report, with `pad` zero padding bits. -/
@[req "REQ-38212-6.3.1.1.2-523" "REQ-38212-6.3.1.1.2-529" "REQ-38212-6.3.1.1.2-530"
  "REQ-38212-6.3.1.1.2-531"]
def Report.bits (x : Report) (pad : Nat) : List Bool :=
  x.cri ++ x.ri ++ x.li ++ List.replicate pad false ++ x.pmi1 ++ x.pmi2 ++ x.cqi1 ++ x.cqi2

/-- Number of bits which depend on the reported rank. -/
def Report.rankDependent (x : Report) : Nat :=
  x.li.length + x.pmi1.length + x.pmi2.length + x.cqi1.length + x.cqi2.length

/-- With the padding of clause 6.3.1.1.2, the size of a report on more than one port does not
depend on the reported rank: it is the CRI and RI widths plus `N_max`. -/
theorem length_report (ports : Nat) (hp : 1 < ports) (B : Nat → Nat) (ranks : List Nat) (R : Nat)
    (hR : R ∈ ranks) (x : Report) (hx : x.rankDependent = B R) :
    (x.bits (paddingBits ports B ranks R)).length =
      x.cri.length + x.ri.length + nMax B ranks := by
  have h := le_nMax B hR
  have hp' : ¬ ports ≤ 1 := by omega
  simp only [Report.bits, Report.rankDependent, paddingBits, hp', ite_false, List.length_append,
    List.length_replicate] at hx ⊢
  omega

end FiveGLean.TS38212.Csi
