/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.Ptrs

/-!
# TS 38.211 PUSCH PT-RS with transform precoding (clauses 6.4.1.2.1.2 and 6.4.1.2.2.2)

Transcribed from the converted text: the sequence initialisation, the orthogonal sequence
table `w(i)` (Table 6.4.1.2.1.2-1), the PT-RS sample positions before transform precoding
(Table 6.4.1.2.2.2-1) and the time index procedure (shared with `Ptrs.times`, here with
`L_PT-RS ∈ {1, 2}`).
-/

namespace FiveGLean.TS38211.PtrsPusch

/-- `c_init = (2^17 (N_symb^slot n_s + l + 1)(2 N_ID + 1) + 2 N_ID) mod 2^31`. -/
@[req "REQ-38211-6.4.1.2.1.2-004"]
def cinit (nSymbSlot ns l nId : Nat) : Nat :=
  (2 ^ 17 * (nSymbSlot * ns + l + 1) * (2 * nId + 1) + 2 * nId) % 2 ^ 31

theorem cinit_lt (a b c d : Nat) : cinit a b c d < 2 ^ 31 := Nat.mod_lt _ (by decide)

/-- Table 6.4.1.2.1.2-1: `w(i)` for `N_samp^group = 2` and `4`; `none` stands for `-`. -/
def w2 : List (List Int) := [[1, 1], [1, -1]]
def w4 : List (List Int) := [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]

/-- Rows of `w` are pairwise orthogonal. -/
theorem w4_orthogonal : (w4.all fun a => w4.all fun b =>
    a == b || (a.zip b).foldl (fun s p => s + p.1 * p.2) 0 == 0) = true := by decide

theorem w2_orthogonal : (w2.all fun a => w2.all fun b =>
    a == b || (a.zip b).foldl (fun s p => s + p.1 * p.2) 0 == 0) = true := by decide

/-- Table 6.4.1.2.2.2-1: positions `m` of the PT-RS samples before transform precoding, for
`N_group` groups of `N_samp` samples, `M = M_sc^PUSCH`. -/
def positions (ng ns M : Nat) : List Int :=
  let m : Int := M
  let fl (a b : Nat) : Int := (a / b : Nat)
  match ng, ns with
  | 2, 2 => [1, 3].flatMap fun s => [0, 1].map fun k => (s : Int) * fl M 4 + k - 1
  | 2, 4 => [0, 1, 2, 3].map (fun k => (k : Int)) ++ [-4, -3, -2, -1].map (fun k => m + k)
  | 4, 2 => [1, 3, 5, 7].flatMap fun s => [0, 1].map fun k => fl (s * M) 8 + k - 1
  | 4, 4 =>
    [0, 1, 2, 3].map (fun k => (k : Int)) ++
    [1, 2].flatMap (fun s => [-2, -1, 0, 1].map fun k => (s : Int) * fl M 4 + fl M 8 + k) ++
    [-4, -3, -2, -1].map (fun k => (4 : Int) * fl M 4 + k)
  | 8, 4 =>
    [0, 1, 2, 3].map (fun k => (k : Int)) ++
    [1, 2, 3, 4, 5, 6].flatMap (fun s => [-2, -1, 0, 1].map fun k => fl (s * M) 8 + fl M 16 + k) ++
    [-4, -3, -2, -1].map (fun k => fl (8 * M) 8 + k)
  | _, _ => []

/-- For the usual allocation sizes (multiples of 12 subcarriers), the positions are
`N_group · N_samp` distinct indices inside `0 .. M - 1` (checked from three resource blocks up;
the sample counts of `N_group = 8` need `M_sc ≥ 36`, while `M_sc = 24` overlaps for `(8, 4)`). -/
def valid (ng ns M : Nat) : Bool :=
  let p := positions ng ns M
  p.length == ng * ns && p.all (fun x => 0 ≤ x && x < (M : Int)) && p.eraseDups.length == p.length

theorem positions_valid : ∀ M ∈ [36, 48, 72, 96, 144, 192, 288],
    ∀ c ∈ [(2, 2), (2, 4), (4, 2), (4, 4), (8, 4)], valid c.1 c.2 M = true := by decide


/-- With `M_sc = 24` the four smaller configurations are still valid. -/
theorem positions_valid_24 : ∀ c ∈ [(2, 2), (2, 4), (4, 2), (4, 4)], valid c.1 c.2 24 = true := by
  decide



end FiveGLean.TS38211.PtrsPusch
