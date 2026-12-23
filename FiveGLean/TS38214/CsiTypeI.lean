/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiCommon

/-!
# TS 38.214 clauses 5.2.2.2.1 and 5.2.2.2.2: Type I codebooks

Index structure of the Type I single-panel and multi-panel codebooks as
computable functions: the supported `(N₁, N₂)` and `(O₁, O₂)` configurations,
the number of values of every PMI field (`i₁,₁`, `i₁,₂`, `i₁,₃`, `i₁,₄`, `i₂`)
per rank and codebook mode, the number of bits of each field, validity of an
index tuple, the `i₁,₃ ↦ (k₁, k₂)` tables, and the codebook subset restriction
bitmaps. The precoding matrices themselves (complex entries) are not modelled.

The converted TS 38.214 text lacks the equations and the table bodies (see
AMB-3801); the ranges below were taken from the published specification
(Tables 5.2.2.2.1-3 to 5.2.2.2.1-12 and 5.2.2.2.2-2 to 5.2.2.2.2-6) and
checked by the tests at the end of this file.
-/

namespace FiveGLean.TS38214.Csi

/-- A single antenna panel: `N₁ × N₂` dual-polarised ports with oversampling
factors `O₁`, `O₂`. -/
structure Panel where
  n1 : Nat
  n2 : Nat
  o1 : Nat
  o2 : Nat
  deriving DecidableEq, Repr

/-- `P_CSI-RS = 2 N₁ N₂`. -/
@[req "REQ-38214-5.2.2.2.1-027"]
def Panel.ports (p : Panel) : Nat := 2 * p.n1 * p.n2

/-- Table 5.2.2.2.1-2: supported `(N₁, N₂)` with `(O₁, O₂)`. -/
@[req "REQ-38214-5.2.2.2.1-026"]
def typeIConfigs : List Panel :=
  [⟨2, 1, 4, 1⟩, ⟨2, 2, 4, 4⟩, ⟨4, 1, 4, 1⟩, ⟨3, 2, 4, 4⟩, ⟨6, 1, 4, 1⟩,
   ⟨4, 2, 4, 4⟩, ⟨8, 1, 4, 1⟩, ⟨4, 3, 4, 4⟩, ⟨6, 2, 4, 4⟩, ⟨12, 1, 4, 1⟩,
   ⟨4, 4, 4, 4⟩, ⟨8, 2, 4, 4⟩, ⟨16, 1, 4, 1⟩]

/-- The configuration for a number of ports and `(N₁, N₂)`, if supported. -/
def typeIPanel? (ports n1 n2 : Nat) : Option Panel :=
  typeIConfigs.find? fun p => p.ports == ports && p.n1 == n1 && p.n2 == n2

/-- Codebook mode (`codebookMode`). -/
inductive CodebookMode where
  | mode1
  | mode2
  deriving DecidableEq, Repr

theorem typeIConfigs_ports : typeIConfigs.all
    (fun p => p.ports ∈ [4, 8, 12, 16, 24, 32]) = true := by decide

theorem typeIConfigs_o2 : typeIConfigs.all
    (fun p => p.o1 == 4 && (p.o2 == 1) == (p.n2 == 1)) = true := by decide

theorem typeIConfigs_length : typeIConfigs.length = 13 := by decide

/-! ### The `i₁,₃ ↦ (k₁, k₂)` tables -/

/-- Number of defined rows among `i₁,₃ ∈ {0,…,3}`. -/
def countRows (f : Nat → Option (Nat × Nat)) : Nat :=
  ((List.range 4).filter fun i => (f i).isSome).length

/-- Table 5.2.2.2.1-3 (2 layers): `(k₁, k₂)` for `i₁,₃` (all rows). -/
def k12Rank2Core (p : Panel) (i : Nat) : Option (Nat × Nat) :=
  if p.n2 = 1 then
    if p.n1 = 2 then
      (match i with | 0 => some (0, 0) | 1 => some (p.o1, 0) | _ => none)
    else if i < 4 then some (i * p.o1, 0) else none
  else if p.n1 = p.n2 then
    (match i with
     | 0 => some (0, 0) | 1 => some (p.o1, 0) | 2 => some (0, p.o2)
     | 3 => some (p.o1, p.o2) | _ => none)
  else if p.n2 < p.n1 then
    (match i with
     | 0 => some (0, 0) | 1 => some (p.o1, 0) | 2 => some (0, p.o2)
     | 3 => some (2 * p.o1, 0) | _ => none)
  else none

/-- Table 5.2.2.2.1-3, row 0. -/
def k12Rank2Row0 (p : Panel) : Option (Nat × Nat) := k12Rank2Core p 0

/-- Table 5.2.2.2.1-3, row 1. -/
def k12Rank2Row1 (p : Panel) : Option (Nat × Nat) := k12Rank2Core p 1

/-- Table 5.2.2.2.1-3, row 2. -/
def k12Rank2Row2 (p : Panel) : Option (Nat × Nat) := k12Rank2Core p 2

/-- Table 5.2.2.2.1-3, row 3. -/
def k12Rank2Row3 (p : Panel) : Option (Nat × Nat) := k12Rank2Core p 3

/-- Mapping from `i₁,₃` to `(k₁, k₂)` for 2-layer reporting (Table 5.2.2.2.1-3). -/
@[req "REQ-38214-5.2.2.2.1-022"]
def k12Rank2 (p : Panel) (i : Nat) : Option (Nat × Nat) :=
  match i with
  | 0 => k12Rank2Row0 p
  | 1 => k12Rank2Row1 p
  | 2 => k12Rank2Row2 p
  | 3 => k12Rank2Row3 p
  | _ => none

/-- Tables 5.2.2.2.1-4 and 5.2.2.2.2-2 (3 and 4 layers, `P < 16` for single
panel): `(k₁, k₂)` for `i₁,₃` (all rows). Row 0 of the table of `N₂ = 1` panels is
`(O₁, 0)`, row `i` is `((i+1) O₁, 0)`. -/
def k12Rank34Core (p : Panel) (i : Nat) : Option (Nat × Nat) :=
  if p.n2 = 1 then
    let rows := if p.n1 = 2 then 1 else if p.n1 = 4 then 3 else 4
    if i < rows then some ((i + 1) * p.o1, 0) else none
  else if p.n2 = 2 then
    if p.n1 = 2 then
      (match i with
       | 0 => some (p.o1, 0) | 1 => some (0, p.o2) | 2 => some (p.o1, p.o2) | _ => none)
    else
      (match i with
       | 0 => some (p.o1, 0) | 1 => some (0, p.o2) | 2 => some (p.o1, p.o2)
       | 3 => some (2 * p.o1, 0) | _ => none)
  else none

/-- Tables 5.2.2.2.1-4 and 5.2.2.2.2-2, row 0. -/
def k12Rank34Row0 (p : Panel) : Option (Nat × Nat) := k12Rank34Core p 0

/-- Tables 5.2.2.2.1-4 and 5.2.2.2.2-2, row 1. -/
def k12Rank34Row1 (p : Panel) : Option (Nat × Nat) := k12Rank34Core p 1

/-- Tables 5.2.2.2.1-4 and 5.2.2.2.2-2, row 2. -/
def k12Rank34Row2 (p : Panel) : Option (Nat × Nat) := k12Rank34Core p 2

/-- Tables 5.2.2.2.1-4 and 5.2.2.2.2-2, row 3. -/
def k12Rank34Row3 (p : Panel) : Option (Nat × Nat) := k12Rank34Core p 3

/-- Mapping from `i₁,₃` to `(k₁, k₂)` for 3 and 4 layers (Tables 5.2.2.2.1-4 and
5.2.2.2.2-2). -/
@[req "REQ-38214-5.2.2.2.2-021"]
def k12Rank34 (p : Panel) (i : Nat) : Option (Nat × Nat) :=
  match i with
  | 0 => k12Rank34Row0 p
  | 1 => k12Rank34Row1 p
  | 2 => k12Rank34Row2 p
  | 3 => k12Rank34Row3 p
  | _ => none

/-- The mapping of Table 5.2.2.2.1-4, used by single-panel reporting of 3 and 4 layers with fewer
than 16 CSI-RS ports. -/
@[req "REQ-38214-5.2.2.2.1-023"]
def spK12Rank34 (p : Panel) (i : Nat) : Option (Nat × Nat) :=
  if p.ports < 16 then k12Rank34 p i else none

/-! ### Type I single panel -/

/-- Number of values of each PMI field of the single-panel codebook for four or
more ports: `i₁,₁ ∈ {0,…,c11-1}`, `i₁,₂`, `i₁,₃` (`c13 = 1` when absent) and
`i₂`. -/
structure SpRange where
  c11 : Nat
  c12 : Nat
  c13 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

/-- Number of PMI values of the range. -/
def SpRange.size (r : SpRange) : Nat := r.c11 * r.c12 * r.c13 * r.c2

/-- Payload bits of the PMI (`⌈log₂⌉` per field). -/
def SpRange.bits (r : SpRange) : Nat :=
  ceilLog2 r.c11 + ceilLog2 r.c12 + ceilLog2 r.c13 + ceilLog2 r.c2

/-- Index ranges of Tables 5.2.2.2.1-5 to 5.2.2.2.1-12 for `υ` layers.
`none` if the rank is not defined for the panel. -/
def spRange (p : Panel) (mode : CodebookMode) (v : Nat) : Option SpRange :=
  let a := p.n1 * p.o1
  let b := p.n2 * p.o2
  let h1 := a / 2
  let h2 := if p.n2 = 1 then 1 else b / 2
  match v with
  | 1 => some (match mode with
      | .mode1 => ⟨a, b, 1, 4⟩
      | .mode2 => ⟨h1, h2, 1, 16⟩)
  | 2 =>
    let c := countRows (k12Rank2 p)
    if c = 0 then none else
    some (match mode with
      | .mode1 => ⟨a, b, c, 2⟩
      | .mode2 => ⟨h1, h2, c, 8⟩)
  | 3 | 4 =>
    if p.ports < 16 then
      let c := countRows (k12Rank34 p)
      if c = 0 then none else some ⟨a, b, c, 2⟩
    else some ⟨h1, b, 4, 2⟩
  | 5 | 6 =>
    if 1 < p.n2 then some ⟨a, b, 1, 2⟩
    else if 2 < p.n1 then some ⟨a, 1, 1, 2⟩
    else none
  | 7 | 8 =>
    if p.n2 = 1 then
      (if p.n1 = 4 then some ⟨h1, 1, 1, 2⟩ else if 4 < p.n1 then some ⟨a, 1, 1, 2⟩ else none)
    else if p.n2 = 2 then
      (if p.n1 = 2 then some ⟨a, b, 1, 2⟩ else some ⟨a, b / 2, 1, 2⟩)
    else if 2 < p.n1 then some ⟨a, b, 1, 2⟩ else none
  | _ => none

/-- Validity of `(i₁,₁, i₁,₂, i₁,₃, i₂)` (absent fields are `0`). -/
def spValid (p : Panel) (mode : CodebookMode) (v i11 i12 i13 i2 : Nat) : Bool :=
  match spRange p mode v with
  | none => false
  | some r => decide (i11 < r.c11) && decide (i12 < r.c12) &&
              decide (i13 < r.c13) && decide (i2 < r.c2)

/-- Two ports (Table 5.2.2.2.1-1): 4 codebook indices for one layer, 2 for two
layers; `none` for more layers. -/
def twoPortCount (v : Nat) : Option Nat :=
  if v = 1 then some 4 else if v = 2 then some 2 else none

/-- Table 5.2.2.2.1-1: the two-port precoder with codebook index `i` for `υ` layers. Each inner
list is a port and each entry the power of `j` for one layer; the matrix is scaled by
`1 / √(2 υ)`. -/
@[req "REQ-38214-5.2.2.2.1-001"]
def twoPortPrecoder (v i : Nat) : Option (List (List Nat)) :=
  match v, i with
  | 1, 0 => some [[0], [0]]
  | 1, 1 => some [[0], [1]]
  | 1, 2 => some [[0], [2]]
  | 1, 3 => some [[0], [3]]
  | 2, 0 => some [[0, 0], [0, 2]]
  | 2, 1 => some [[0, 0], [1, 3]]
  | _, _ => none

/-- Bits of the two-port PMI. -/
def twoPortBits (v : Nat) : Option Nat := (twoPortCount v).map ceilLog2

/-- Length in bits of `twoTX-CodebookSubsetRestriction`. -/
def twoTxCbsrBits : Nat := 6

/-- Bit of `twoTX-CodebookSubsetRestriction` for codebook index `i` and `υ`
layers: bits 0 to 3 for one layer, bits 4 and 5 for two layers. -/
@[req "REQ-38214-5.2.2.2.1-004"]
def twoTxCbsrBit (v i : Nat) : Option Nat :=
  if v = 1 && i < 4 then some i else if v = 2 && i < 2 then some (4 + i) else none

/-- A zero bit of `twoTX-CodebookSubsetRestriction` forbids reporting the associated two-port
precoder. -/
@[req "REQ-38214-5.2.2.2.1-003"]
def twoTxAllowed (bm v i : Nat) : Bool := (twoTxCbsrBit v i).any fun b => bm.testBit b

/-- Length `A_c = N₁ O₁ N₂ O₂` of the bitmap `n1-n2` (and `ng-n1-n2`). -/
@[req "REQ-38214-5.2.2.2.1-030" "REQ-38214-5.2.2.2.2-008"]
def cbsrLength (p : Panel) : Nat := p.n1 * p.o1 * (p.n2 * p.o2)

/-- Bit of the `n1-n2` bitmap associated with the vectors `v_{l,m}`:
`N₂ O₂ l + m`. -/
@[req "REQ-38214-5.2.2.2.2-009"]
def cbsrBit (p : Panel) (l m : Nat) : Nat := p.n2 * p.o2 * l + m

/-- Bit `b` of a bitmap parameter. -/
def bitSet (bm : Nat) (b : Nat) : Bool := bm.testBit b

/-- A precoder based on `v_{l,m}` may be reported. -/
def vAllowed (bm : Nat) (p : Panel) (l m : Nat) : Bool := bitSet bm (cbsrBit p l m)

/-- For 3 and 4 layers with 16, 24 or 32 ports, a precoder based on `ṽ_{l,m}`
is allowed only if the three associated bits (spec indices
`(N₂O₂(2l-1)+m) mod A_c`, `N₂O₂·2l+m`, `N₂O₂(2l+1)+m`) are all set. -/
@[req "REQ-38214-5.2.2.2.1-033" "REQ-38214-5.2.2.2.1-034"]
def vTildeAllowed (bm : Nat) (p : Panel) (l m : Nat) : Bool :=
  let b := p.n2 * p.o2
  let ac := cbsrLength p
  let i0 := (((b * (2 * l) + m + ac) - b) % ac)
  bitSet bm i0 && bitSet bm (b * (2 * l) + m) && bitSet bm (b * (2 * l + 1) + m)

/-- Whether a precoder based on `v_{l,m}` may be reported for `υ` layers under the `n1-n2` bitmap;
for 3 and 4 layers with 16, 24 or 32 ports, `l` indexes `ṽ_{l,m}` and three bits are read. -/
@[req "REQ-38214-5.2.2.2.1-029" "REQ-38214-5.2.2.2.1-031" "REQ-38214-5.2.2.2.1-032"]
def precoderAllowed (bm : Nat) (p : Panel) (v l m : Nat) : Bool :=
  if (v = 3 ∨ v = 4) ∧ (p.ports = 16 ∨ p.ports = 24 ∨ p.ports = 32) then vTildeAllowed bm p l m
  else bitSet bm (cbsrBit p l m)

/-- Length of `typeI-SinglePanel-ri-Restriction`; bit `υ - 1` controls rank `υ`. -/
@[req "REQ-38214-5.2.2.2.1-035"]
def spRiRestrictionBits : Nat := 8

/-- Length of `typeI-SinglePanel-codebookSubsetRestriction-i2`; bit `i` controls
`i₂ = i`. -/
@[req "REQ-38214-5.2.2.2.1-037"]
def spI2RestrictionBits : Nat := 16

/-- Rank `υ` is allowed by a rank restriction bitmap (bit `υ - 1` set). -/
@[req "REQ-38214-5.2.2.2.1-036" "REQ-38214-5.2.2.2.1-491" "REQ-38214-5.2.2.2.2-011"]
def rankAllowed (bm v : Nat) : Bool := decide (1 ≤ v) && bitSet bm (v - 1)

/-- With `reportQuantity = 'cri-RI-i1-CQI'`, the codebook indices `i₂` whose precoder may be
randomly selected for the CQI calculation: bit `b_i` of
`typeI-SinglePanel-codebookSubsetRestriction-i2` controls `i₂ = i`, and a zero bit excludes it. -/
@[req "REQ-38214-5.2.2.2.1-038" "REQ-38214-5.2.2.2.1-039"]
def i2CandidatesCriRiI1Cqi (bm : Nat) : List Nat :=
  (List.range spI2RestrictionBits).filter fun i => bm.testBit i

theorem cbsrBit_lt (p : Panel) {l m : Nat} (hl : l < p.n1 * p.o1) (hm : m < p.n2 * p.o2) :
    cbsrBit p l m < cbsrLength p := by
  unfold cbsrBit cbsrLength
  calc p.n2 * p.o2 * l + m < p.n2 * p.o2 * l + p.n2 * p.o2 := by omega
    _ = p.n2 * p.o2 * (l + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ p.n2 * p.o2 * (p.n1 * p.o1) := Nat.mul_le_mul_left _ hl
    _ = p.n1 * p.o1 * (p.n2 * p.o2) := Nat.mul_comm _ _

/-- Distinct vectors have distinct bitmap positions. -/
theorem cbsrBit_inj (p : Panel) {l m l' m' : Nat} (hm : m < p.n2 * p.o2)
    (hm' : m' < p.n2 * p.o2) (h : cbsrBit p l m = cbsrBit p l' m') : l = l' ∧ m = m' := by
  unfold cbsrBit at h
  have hb : 0 < p.n2 * p.o2 := by omega
  have h1 := congrArg (· / (p.n2 * p.o2)) h
  have h2 := congrArg (· % (p.n2 * p.o2)) h
  simp only [Nat.mul_add_div hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm',
    Nat.div_eq_of_lt hm, Nat.div_eq_of_lt hm'] at h1 h2
  omega

/-- Each defined range has non-empty fields, for every supported panel, mode and
rank. -/
theorem spRange_pos : typeIConfigs.all (fun p => [CodebookMode.mode1, .mode2].all fun m =>
    (List.range 10).all fun v => match spRange p m v with
      | none => true
      | some r => 0 < r.c11 && 0 < r.c12 && 0 < r.c13 && 0 < r.c2) = true := by decide

/-- Ranks 1 and 2 are defined for every supported panel and both modes. -/
theorem spRange_rank12 : typeIConfigs.all (fun p => [CodebookMode.mode1, .mode2].all fun m =>
    (spRange p m 1).isSome && (spRange p m 2).isSome) = true := by decide

/-! ### Type I multi-panel -/

/-- A multi-panel configuration `(N_g, N₁, N₂)` with `(O₁, O₂)`. -/
structure MpPanel where
  ng : Nat
  n1 : Nat
  n2 : Nat
  o1 : Nat
  o2 : Nat
  deriving DecidableEq, Repr

/-- `P_CSI-RS = 2 N_g N₁ N₂`. -/
@[req "REQ-38214-5.2.2.2.2-004"]
def MpPanel.ports (m : MpPanel) : Nat := 2 * m.ng * m.n1 * m.n2

/-- The single panel inside one panel group. -/
def MpPanel.panel (m : MpPanel) : Panel := ⟨m.n1, m.n2, m.o1, m.o2⟩

/-- Table 5.2.2.2.2-1. -/
@[req "REQ-38214-5.2.2.2.2-003"]
def typeIMpConfigs : List MpPanel :=
  [⟨2, 2, 1, 4, 1⟩, ⟨2, 4, 1, 4, 1⟩, ⟨4, 2, 1, 4, 1⟩, ⟨2, 2, 2, 4, 4⟩,
   ⟨2, 8, 1, 4, 1⟩, ⟨4, 4, 1, 4, 1⟩, ⟨2, 4, 2, 4, 4⟩, ⟨4, 2, 2, 4, 4⟩]

/-- `codebookMode` is 1 or 2 for `N_g = 2` and 1 for `N_g = 4`. -/
@[req "REQ-38214-5.2.2.2.2-005" "REQ-38214-5.2.2.2.2-006"]
def mpModeAllowed (m : MpPanel) (mode : CodebookMode) : Bool :=
  m.ng == 2 || mode == .mode1

/-- Numbers of values of the fields of `i₁` and `i₂`, in order:
`i₁ = [i₁,₁, i₁,₂, (i₁,₃), i₁,₄,₁ …]`, `i₂ = [i₂ or i₂,₀, i₂,₁, i₂,₂]`. -/
structure MpRange where
  i1 : List Nat
  i2 : List Nat
  deriving DecidableEq, Repr

/-- Payload bits of the PMI. -/
def MpRange.bits (r : MpRange) : Nat :=
  (r.i1.map ceilLog2).sum + (r.i2.map ceilLog2).sum

/-- Number of PMI values. -/
def MpRange.size (r : MpRange) : Nat := r.i1.prod * r.i2.prod

/-- Index ranges of Tables 5.2.2.2.2-3 to 5.2.2.2.2-6 (ranks 1 to 4):
`i₁,₄,q ∈ {0,…,3}` (`N_g - 1` fields in mode 1, two in mode 2) and `i₂` as in
the tables. -/
@[req "REQ-38214-5.2.2.2.2-016" "REQ-38214-5.2.2.2.2-018" "REQ-38214-5.2.2.2.2-019"]
def mpRange (m : MpPanel) (mode : CodebookMode) (v : Nat) : Option MpRange :=
  if v < 1 || 4 < v || !mpModeAllowed m mode then none else
  let a := m.n1 * m.o1
  let b := m.n2 * m.o2
  let c13 : Nat := match v with
    | 1 => 1
    | 2 => countRows (k12Rank2 m.panel)
    | _ => countRows (k12Rank34 m.panel)
  if c13 = 0 then none else
  let i14 := match mode with
    | .mode1 => List.replicate (m.ng - 1) 4
    | .mode2 => [4, 4]
  let i2 := match mode with
    | .mode1 => [if v = 1 then 4 else 2]
    | .mode2 => [if v = 1 then 4 else 2, 2, 2]
  some ⟨[a, b] ++ (if v = 1 then [] else [c13]) ++ i14, i2⟩

/-- Every field of an index tuple is below its number of values. -/
def fieldsValid (counts vals : List Nat) : Bool :=
  counts.length == vals.length && (List.zip counts vals).all fun (c, x) => decide (x < c)

/-- Validity of a multi-panel index tuple `(i₁ fields, i₂ fields)`. -/
def mpValid (m : MpPanel) (mode : CodebookMode) (v : Nat) (i1 i2 : List Nat) : Bool :=
  match mpRange m mode v with
  | none => false
  | some r => fieldsValid r.i1 i1 && fieldsValid r.i2 i2

/-- Length of the multi-panel `ri-Restriction` bitmap. -/
@[req "REQ-38214-5.2.2.2.2-010"]
def mpRiRestrictionBits : Nat := 4

@[req "REQ-38214-5.2.2.2.2-001"]
theorem typeIMpConfigs_ports : typeIMpConfigs.all
    (fun m => m.ports ∈ [8, 16, 32] && (m.ng == 2 || m.ng == 4)) = true := by decide

theorem mpRange_defined : typeIMpConfigs.all (fun m => [CodebookMode.mode1, .mode2].all fun mo =>
    (List.range 6).all fun v =>
      (mpRange m mo v).isSome == (decide (1 ≤ v) && decide (v ≤ 4) && mpModeAllowed m mo)) = true := by
  decide

/-! ### Tests -/

-- Table 5.2.2.2.1-2
#guard typeIConfigs.length == 13
#guard typeIPanel? 32 8 2 == some ⟨8, 2, 4, 4⟩
#guard typeIPanel? 16 4 3 == none
-- rank 1, mode 1: 8 ports (2,2): 32 * ... fields 8, 8, 4 -> 3 + 3 + 2 bits
#guard (spRange ⟨2, 2, 4, 4⟩ .mode1 1) == some ⟨8, 8, 1, 4⟩
#guard ((spRange ⟨2, 2, 4, 4⟩ .mode1 1).map (·.bits)) == some 8
-- rank 1, mode 2, N2 = 1 (4 ports): i11 0..3, i12 = 0, i2 0..15
#guard (spRange ⟨2, 1, 4, 1⟩ .mode2 1) == some ⟨4, 1, 1, 16⟩
-- rank 2: i13 has 2 values for (2,1), 4 otherwise
#guard (spRange ⟨2, 1, 4, 1⟩ .mode1 2) == some ⟨8, 1, 2, 2⟩
#guard (spRange ⟨4, 4, 4, 4⟩ .mode1 2) == some ⟨16, 16, 4, 2⟩
#guard (spRange ⟨4, 2, 4, 4⟩ .mode2 2) == some ⟨8, 4, 4, 8⟩
-- rank 3/4, P < 16: (2,1) has one row, (4,1) three, (6,1) four, (2,2) three, (3,2) four
#guard [⟨2, 1, 4, 1⟩, ⟨4, 1, 4, 1⟩, ⟨6, 1, 4, 1⟩, ⟨2, 2, 4, 4⟩, ⟨3, 2, 4, 4⟩].map
    (fun p : Panel => (spRange p .mode1 3).map (·.c13)) ==
  [some 1, some 3, some 4, some 3, some 4]
-- rank 3/4, P >= 16: i11 halves, i13 in 0..3
#guard (spRange ⟨4, 4, 4, 4⟩ .mode1 3) == some ⟨8, 16, 4, 2⟩
#guard ((spRange ⟨4, 4, 4, 4⟩ .mode1 3).map (·.bits)) == some 10
-- ranks 5-8
#guard (spRange ⟨2, 1, 4, 1⟩ .mode1 5) == none
#guard (spRange ⟨4, 1, 4, 1⟩ .mode1 5) == some ⟨16, 1, 1, 2⟩
#guard (spRange ⟨4, 1, 4, 1⟩ .mode1 7) == some ⟨8, 1, 1, 2⟩
#guard (spRange ⟨8, 1, 4, 1⟩ .mode1 8) == some ⟨32, 1, 1, 2⟩
#guard (spRange ⟨2, 2, 4, 4⟩ .mode1 8) == some ⟨8, 8, 1, 2⟩
#guard (spRange ⟨3, 2, 4, 4⟩ .mode1 8) == some ⟨12, 4, 1, 2⟩
#guard (spRange ⟨4, 4, 4, 4⟩ .mode1 8) == some ⟨16, 16, 1, 2⟩
#guard (spRange ⟨4, 4, 4, 4⟩ .mode1 9) == none
-- (k1, k2) tables
#guard (List.range 5).map (k12Rank2 ⟨4, 2, 4, 4⟩) ==
  [some (0, 0), some (4, 0), some (0, 4), some (8, 0), none]
#guard (List.range 4).map (k12Rank2 ⟨2, 2, 4, 4⟩) ==
  [some (0, 0), some (4, 0), some (0, 4), some (4, 4)]
#guard (List.range 4).map (k12Rank2 ⟨2, 1, 4, 1⟩) == [some (0, 0), some (4, 0), none, none]
#guard (List.range 4).map (k12Rank2 ⟨8, 1, 4, 1⟩) ==
  [some (0, 0), some (4, 0), some (8, 0), some (12, 0)]
#guard (List.range 4).map (k12Rank34 ⟨6, 1, 4, 1⟩) ==
  [some (4, 0), some (8, 0), some (12, 0), some (16, 0)]
#guard (List.range 4).map (k12Rank34 ⟨3, 2, 4, 4⟩) ==
  [some (4, 0), some (0, 4), some (4, 4), some (8, 0)]
-- validity
#guard spValid ⟨2, 2, 4, 4⟩ .mode1 1 7 7 0 3
#guard !spValid ⟨2, 2, 4, 4⟩ .mode1 1 8 0 0 0
#guard !spValid ⟨2, 2, 4, 4⟩ .mode1 1 0 0 0 4
#guard spValid ⟨2, 2, 4, 4⟩ .mode2 1 3 3 0 15
#guard !spValid ⟨2, 2, 4, 4⟩ .mode2 1 4 0 0 0
-- two ports
#guard twoPortBits 1 == some 2
#guard twoPortBits 2 == some 1
#guard twoPortBits 3 == none
#guard twoTxCbsrBit 2 1 == some 5
#guard twoTxCbsrBit 2 2 == none
-- bitmaps
#guard cbsrLength ⟨2, 2, 4, 4⟩ == 64
#guard cbsrBit ⟨2, 2, 4, 4⟩ 1 2 == 10
#guard vAllowed 0b100 ⟨2, 1, 4, 1⟩ 2 0
#guard !vAllowed 0b100 ⟨2, 1, 4, 1⟩ 1 0
#guard rankAllowed 0b10 2 && !rankAllowed 0b10 1 && !rankAllowed 0b10 0
-- ṽ bits for l = 0 wrap around to the last position
#guard vTildeAllowed (2 ^ 256 - 1) ⟨4, 4, 4, 4⟩ 0 0
#guard !vTildeAllowed (2 ^ 256 - 1 - 2 ^ 240) ⟨4, 4, 4, 4⟩ 0 0
#guard vTildeAllowed (2 ^ 256 - 1 - 2 ^ 240) ⟨4, 4, 4, 4⟩ 1 0
-- multi-panel
#guard typeIMpConfigs.length == 8
#guard (mpRange ⟨2, 2, 1, 4, 1⟩ .mode1 1) == some ⟨[8, 1, 4], [4]⟩
#guard ((mpRange ⟨2, 2, 1, 4, 1⟩ .mode1 1).map (·.bits)) == some 7
#guard (mpRange ⟨4, 4, 1, 4, 1⟩ .mode1 1) == some ⟨[16, 1, 4, 4, 4], [4]⟩
#guard (mpRange ⟨4, 4, 1, 4, 1⟩ .mode2 1) == none
#guard ((mpRange ⟨2, 2, 1, 4, 1⟩ .mode1 1).map (·.size)) == some 128
#guard (mpRange ⟨2, 2, 2, 4, 4⟩ .mode2 1) == some ⟨[8, 8, 4, 4], [4, 2, 2]⟩
#guard (mpRange ⟨2, 2, 2, 4, 4⟩ .mode1 2) == some ⟨[8, 8, 4, 4], [2]⟩
#guard (mpRange ⟨2, 2, 1, 4, 1⟩ .mode1 3) == some ⟨[8, 1, 1, 4], [2]⟩
#guard (mpRange ⟨2, 8, 1, 4, 1⟩ .mode1 4) == some ⟨[32, 1, 4, 4], [2]⟩
#guard (mpRange ⟨2, 4, 2, 4, 4⟩ .mode1 5) == none
#guard mpValid ⟨2, 2, 1, 4, 1⟩ .mode1 1 [7, 0, 3] [3]
#guard !mpValid ⟨2, 2, 1, 4, 1⟩ .mode1 1 [7, 0, 4] [3]
#guard !mpValid ⟨2, 2, 1, 4, 1⟩ .mode1 1 [7, 0] [3]

end FiveGLean.TS38214.Csi
