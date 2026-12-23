/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.CsiBits
import FiveGLean.TS38212.CsiWidthColumns

/-!
# TS 38.212 Type I PMI width tables, column by column

A row of Tables 6.3.1.1.2-1A, -1B, -2 and -2A is a list of cells, one per printed column: `[]`
for N/A, `[b]` for a field of `b` bits and `[a, b]` for a pair of fields. `CsiTypeICells.lean`
(generated) compares every readable printed cell with these functions, and the lemmas here
state the widths of Table -1 per field. The formulas of the `(i₁,₁, i₁,₂)` cells of Tables -1
and -2 are lost by the conversion and are not checked.
-/

namespace FiveGLean.TS38212.Csi

open FiveGLean.TS38214.Csi

/-! ## Table 6.3.1.1.2-1 -/

theorem sp_i13_rank1 (p : Panel) (m : CodebookMode) : (spPmiBits p m 1).i13 = 0 := rfl

theorem sp_i13_rank2_four (p : Panel) (m : CodebookMode) (h : p.ports = 4) :
    (spPmiBits p m 2).i13 = 1 := by
  simp [spPmiBits, spBitsRank12, h]

theorem sp_i13_rank2 (p : Panel) (m : CodebookMode) (h : 4 < p.ports) :
    (spPmiBits p m 2).i13 = 2 := by
  simp [spPmiBits, spBitsRank12, Nat.ne_of_gt h]

theorem sp_rank34_four (p : Panel) (m : CodebookMode) (v : Nat) (hv : v = 3 ∨ v = 4)
    (h : p.ports = 4) : (spPmiBits p m v).i13 = 0 ∧ (spPmiBits p m v).i2 = 1 := by
  rcases hv with rfl | rfl <;> simp [spPmiBits, spBitsRank34, h]

theorem sp_rank34 (p : Panel) (m : CodebookMode) (v : Nat) (hv : v = 3 ∨ v = 4)
    (h : 4 < p.ports) : (spPmiBits p m v).i13 = 2 ∧ (spPmiBits p m v).i2 = 1 := by
  have h4 : p.ports ≠ 4 := Nat.ne_of_gt h
  rcases hv with rfl | rfl <;> simp only [spPmiBits, spBitsRank34, ite_eq_right h4] <;>
    by_cases h16 : p.ports < 16 <;> simp [h16]

theorem sp_rank58 (p : Panel) (m : CodebookMode) (v : Nat) (hv : 4 < v) :
    (spPmiBits p m v).i13 = 0 ∧ (spPmiBits p m v).i2 = 1 := by
  have h2 : ¬v ≤ 2 := by omega
  have h4 : ¬v ≤ 4 := by omega
  simp only [spPmiBits, ite_eq_right h2, ite_eq_right h4, spBitsRank58]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-! ## Table 6.3.1.1.2-1A, `typeI-SinglePanel-r19`, mode A -/

def r19ModeANames : List String :=
  ["(i1,1,i1,2)", "i1,3", "(i1,1,2,i1,2,2)", "(i1,1,3,i1,2,3)", "(i1,1,4,i1,2,4)", "i2"]

/-- The pair of an additional beam, whose ranges depend on `i₁,₃`. -/
def r19Extra (p : Panel) (i13 : Nat) : List Nat :=
  if i13 = 0 then [ceilLog2 p.n1, ceilLog2 (p.n2 * p.o2)]
  else [ceilLog2 (p.n1 * p.o1), ceilLog2 p.n2]

/-- Table 6.3.1.1.2-1A for rank `v` and the reported `i₁,₃`. -/
def r19ModeA (p : Panel) (v i13 : Nat) : List (List Nat) :=
  [[ceilLog2 (p.n1 * p.o1), ceilLog2 (p.n2 * p.o2)],
    if v = 1 then [] else [if v ≤ 4 then 2 else 1],
    if 5 ≤ v then r19Extra p i13 else [],
    if 5 ≤ v then r19Extra p i13 else [],
    if 7 ≤ v then r19Extra p i13 else [],
    [if v = 1 then 2 else 1]]

/-! ## Table 6.3.1.1.2-1B, `typeI-SinglePanel-r19`, mode B -/

def r19ModeBNames : List String :=
  ["i1,1", "i1,2,1", "i1,2,2", "i1,2,3", "i1,2,4", "i1,2", "i2,1", "i2,2", "i2,3", "i2,4"]

/-- The co-phasing fields `i₂,₁ .. i₂,₄` of a rank. -/
def r19ModeBPhase : Nat → List (List Nat)
  | 1 => [[2], [], [], []]
  | 2 => [[2], [2], [], []]
  | 3 => [[2], [2], [2], []]
  | 4 => [[2], [2], [2], [2]]
  | 5 => [[1], [1], [2], []]
  | 6 => [[1], [1], [1], []]
  | 7 => [[1], [2], [1], [1]]
  | _ => [[1], [1], [1], [1]]

/-- Table 6.3.1.1.2-1B for rank `v`: up to rank 4 each layer selects its beam, above rank 4
one combination of three or four beams is reported. -/
def r19ModeB (p : Panel) (v : Nat) : List (List Nat) :=
  let beam := [ceilLog2 (p.n1 * p.n2)]
  [[ceilLog2 (p.o1 * p.o2)],
    if v ≤ 4 then beam else [],
    if v ≤ 4 ∧ 2 ≤ v then beam else [],
    if v ≤ 4 ∧ 3 ≤ v then beam else [],
    if v = 4 then beam else [],
    if v ≤ 4 then [] else [ceilLog2 (comb (p.n1 * p.n2) (if v ≤ 6 then 3 else 4))]]
    ++ r19ModeBPhase v

/-! ## Table 6.3.1.1.2-2, multi-panel -/

def mpColumnNames : List String :=
  ["i1,3", "i1,4,1", "i1,4,2", "i1,4,3", "i2", "i2,0", "i2,1", "i2,2"]

/-- The columns of Table 6.3.1.1.2-2 after `(i₁,₁, i₁,₂)`. `two` says that `N₁N₂ = 2`. -/
def mpColumns (ng : Nat) (two : Bool) (mode : CodebookMode) (v : Nat) : List (List Nat) :=
  let i13 := if v = 1 then [] else if two then [if v = 2 then 1 else 0] else [2]
  match mode with
  | .mode1 =>
    [i13, [2], if ng = 4 then [2] else [], if ng = 4 then [2] else [],
      [if v = 1 then 2 else 1], [], [], []]
  | .mode2 => [i13, [2], [2], [], [], [if v = 1 then 2 else 1], [1], [1]]

/-- The columns carry the bits of the `mpPmiBits` model, `(i₁,₁, i₁,₂)` aside. -/
theorem mpColumns_sum : typeIMpConfigs.all (fun m => [CodebookMode.mode1, .mode2].all fun mo =>
    (List.range 4).all fun v => (mpRange m mo (v + 1)).all fun _ =>
      (mpColumns m.ng (m.n1 * m.n2 == 2) mo (v + 1)).flatten.sum +
          (ceilLog2 (m.n1 * m.o1) + ceilLog2 (m.n2 * m.o2)) ==
        (mpPmiBits m mo (v + 1)).x1.sum + (mpPmiBits m mo (v + 1)).x2.sum) = true := by
  decide +kernel

/-! ## Table 6.3.1.1.2-2A, `typeI-MultiPanel-r19` -/

def mpR19Names : List String :=
  ["(i1,1,1,i1,2,1)", "i1,3,1", "(i1,1,2,i1,2,2)", "i1,3,2", "(i1,1,3,i1,2,3)", "i1,3,3",
    "(i1,1,4,i1,2,4)", "i1,3,4", "i1,4,1", "i1,4,2", "i1,4,3", "i2,1", "i2,2", "i2,3", "i2,4"]

/-- Table 6.3.1.1.2-2A for `ng` panels and rank `v`: a beam and a layer offset per panel, an
inter-panel phase per further panel and a co-phasing field per panel. -/
def mpR19Bits (p : Panel) (ng v : Nat) : List (List Nat) :=
  let pair := [ceilLog2 (p.n1 * p.o1), ceilLog2 (p.n2 * p.o2)]
  [pair, [2], pair, [2],
    if ng = 4 then pair else [], if ng = 4 then [2] else [],
    if ng = 4 then pair else [], if ng = 4 then [2] else [],
    [2], if ng = 4 then [2] else [], if ng = 4 then [2] else [],
    [if v = 1 then 2 else 1], [if v = 1 then 2 else 1],
    if ng = 4 then [if v = 1 then 2 else 1] else [],
    if ng = 4 then [if v = 1 then 2 else 1] else []]

end FiveGLean.TS38212.Csi
