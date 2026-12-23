/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci01Fields

/-!
# TS 38.212 clause 7.3.1.1.2: SRI indication for non-codebook based PUSCH

The SRI field indexes the sets of at most `Lmax` SRS resources out of `N_SRS`: by increasing
size, then lexicographically. The second SRI field indexes the sets of the same size as the
first one, from zero. The tables of the specification are checked against these two functions
row by row in `SriTableRows.lean`.
-/

namespace FiveGLean.TS38212.Sri

open FiveGLean.TS38212.Fallback (clog)

/-- The `k` element subsets of `l`, lexicographically. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (choose k l).map (a :: ·) ++ choose (k + 1) l

/-- The sets of `k` out of `n` SRS resources, in the order of the tables. -/
def combos (n k : Nat) : List (List Nat) := choose k (List.range n)

/-- The values of the SRI field: entry `i` is the set indicated by index `i`. -/
def sriTable (n lmax : Nat) : List (List Nat) :=
  (List.range (min lmax n)).flatMap fun k => combos n (k + 1)

/-- Width of the SRI field. -/
def sriBits (n lmax : Nat) : Nat := clog (sriTable n lmax).length

/-- Width of the second SRI field: the largest number of sets of one size must fit. -/
def sri2Bits (n lmax : Nat) : Nat :=
  clog (((List.range (min lmax n)).map fun k => (combos n (k + 1)).length).foldl max 0)

/-- For up to 8 SRS resources no set appears twice, so an SRI value identifies its index. -/
theorem sriTable_nodup : ∀ n < 9, ∀ l < 9, (sriTable n l).Nodup := by decide +kernel

/-- Every indicated set has between 1 and `Lmax` resources, all below `N_SRS`. -/
theorem sriTable_sizes : ∀ n < 9, ∀ l < 9,
    (sriTable n l).all (fun s => 1 ≤ s.length && s.length ≤ l && s.all (· < n)) = true := by
  decide +kernel

/-- Every index of the table fits in the field. -/
theorem sriTable_index_fits (n lmax i : Nat) (h : i < (sriTable n lmax).length) :
    i < 2 ^ sriBits n lmax := by
  have := FiveGLean.TS38214.Csi.le_two_pow_ceilLog2 (sriTable n lmax).length
  unfold sriBits
  unfold clog
  omega

/-- The second SRI field is never wider than the first. -/
theorem sri2Bits_le : ∀ n < 9, ∀ l < 9, sri2Bits n l ≤ sriBits n l := by decide +kernel

/-- Table 7.3.1.1.2-30B marks the indices 63-127 as reserved for `N_SRS = 7` and `Lmax = 3`,
but the field has 6 bits: finding F38212-7. -/
theorem table30B_reserved_exceeds_field :
    (sriTable 7 3).length = 63 ∧ sriBits 7 3 = 6 ∧ 2 ^ sriBits 7 3 ≤ 127 := by decide +kernel

end FiveGLean.TS38212.Sri
