/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.2.2.2.8 to 5.2.2.2.10: reporting of the Release 18 codebooks

The machinery shared by the coherent joint transmission and predicted PMI codebooks: rank
restriction, selection of CSI-RS resources, remapping of the frequency basis to the strongest
coefficient, its indicator `i1,8` and which coefficients are reported.
-/

namespace FiveGLean.TS38214.CsiCodebookReport

/-! ### Rank restriction -/

/-- A rank `v` may be reported when it is at most 4 and bit `v - 1` of the restriction
bitmap `r3 r2 r1 r0` is set. -/
@[req "REQ-38214-5.2.2.2.8-062" "REQ-38214-5.2.2.2.8-063" "REQ-38214-5.2.2.2.8-064"
  "REQ-38214-5.2.2.2.8-065"]
def rankAllowed (bitmap v : Nat) : Bool := decide (1 ≤ v ∧ v ≤ 4) && bitmap.testBit (v - 1)

@[req "REQ-38214-5.2.2.2.9-067" "REQ-38214-5.2.2.2.9-069" "REQ-38214-5.2.2.2.9-070"]
def portSelectionRankAllowed : Nat → Nat → Bool := rankAllowed

@[req "REQ-38214-5.2.2.2.10-016" "REQ-38214-5.2.2.2.10-018" "REQ-38214-5.2.2.2.10-019"]
def dopplerRankAllowed : Nat → Nat → Bool := rankAllowed

theorem rankAllowed_le_four (b v : Nat) (h : rankAllowed b v = true) : v ≤ 4 := by
  simp only [rankAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-! ### Selection of CSI-RS resources -/

/-- The selected resources of `N_TRP`: all of them with `restrictedCMR-Selection`, otherwise
those of the reported `N_TRP`-bit bitmap, at least one. -/
@[req "REQ-38214-5.2.2.2.8-066" "REQ-38214-5.2.2.2.8-067" "REQ-38214-5.2.2.2.8-068"
  "REQ-38214-5.2.2.2.9-073"]
def selectedResources (restricted : Bool) (nTrp bitmap : Nat) : Option (List Nat) :=
  let all := List.range nTrp
  if restricted then some all
  else
    let s := all.filter bitmap.testBit
    if s.isEmpty then none else some s

theorem selectedResources_count (r : Bool) (n b : Nat) (l : List Nat)
    (h : selectedResources r n b = some l) : l.length ≤ n := by
  unfold selectedResources at h
  cases r with
  | true =>
    simp only [ite_true, Option.some.injEq] at h
    subst h
    simp
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · cases h
      exact Nat.le_trans (List.length_filter_le ..) (by simp)

/-- Without restriction at least one resource is selected. -/
theorem selectedResources_nonempty (n b : Nat) (l : List Nat)
    (h : selectedResources false n b = some l) : l ≠ [] := by
  unfold selectedResources at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · rename_i e
    cases h
    intro x
    exact e (by rw [x]; rfl)

/-! ### Remapping to the strongest coefficient -/

/-- `(a - b) mod m` for `b < m`. -/
def subMod (a b m : Nat) : Nat := (a + m - b % m) % m

theorem subMod_self (a m : Nat) (h : a < m) : subMod a a m = 0 := by
  unfold subMod
  rw [Nat.mod_eq_of_lt h, show a + m - a = m by omega, Nat.mod_self]

theorem subMod_lt (a b m : Nat) (h : 0 < m) : subMod a b m < m := Nat.mod_lt _ h

theorem subMod_injective (a a' b m : Nat) (h : a < m) (h' : a' < m)
    (e : subMod a b m = subMod a' b m) : a = a' := by
  have hm : 0 < m := by omega
  have hb := Nat.mod_lt b hm
  have key : ∀ x, x < m → subMod x b m = if b % m ≤ x then x - b % m else x + m - b % m := by
    intro x hx
    unfold subMod
    split
    · rw [show x + m - b % m = (x - b % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key a h, key a' h'] at e
  split at e <;> split at e <;> omega

/-- The frequency basis indices `n3` of a layer are taken relative to the one of the strongest
coefficient, modulo `N3`. -/
@[req "REQ-38214-5.2.2.2.8-251" "REQ-38214-5.2.2.2.10-170"]
def remapBasis (n3 strongest : Nat) (indices : List Nat) : List Nat :=
  indices.map fun x => subMod x strongest n3

/-- The positions `f` are rotated so that the strongest coefficient is at `f = 0`. -/
@[req "REQ-38214-5.2.2.2.8-250" "REQ-38214-5.2.2.2.8-252" "REQ-38214-5.2.2.2.8-253"
  "REQ-38214-5.2.2.2.10-171"]
def remapPosition (m strongestF f : Nat) : Nat := subMod f strongestF m

theorem remapPosition_strongest (m f : Nat) (h : f < m) : remapPosition m f f = 0 :=
  subMod_self f m h

theorem remapPosition_injective (m s f g : Nat) (hf : f < m) (hg : g < m)
    (e : remapPosition m s f = remapPosition m s g) : f = g := subMod_injective f g s m hf hg e

theorem remapBasis_strongest (n3 s : Nat) (h : s < n3) (l : List Nat) (hs : s ∈ l) :
    0 ∈ remapBasis n3 s l := List.mem_map.mpr ⟨s, hs, subMod_self s n3 h⟩

/-! ### The strongest coefficient indicator -/

/-- `i1,8` of a layer: for rank 1 the number of nonzero coefficients of `f = 0` before the
strongest one (the bitmap `κ^(3)` has a one at `i*`), for higher ranks `i*` itself. -/
@[req "REQ-38214-5.2.2.2.8-254" "REQ-38214-5.2.2.2.8-255" "REQ-38214-5.2.2.2.8-256"
  "REQ-38214-5.2.2.2.10-173"]
def strongestIndicator (rank : Nat) (bitmapF0 : List Bool) (iStar : Nat) : Nat :=
  if rank = 1 then (bitmapF0.take (iStar + 1)).count true - 1 else iStar

/-- For rank 1 the indicator is at most `i*`, so it needs no more values than the index
itself. -/
theorem strongestIndicator_le (rank i : Nat) (b : List Bool) : strongestIndicator rank b i ≤ i := by
  unfold strongestIndicator
  split
  · have h : (b.take (i + 1)).count true ≤ i + 1 :=
      Nat.le_trans List.count_le_length (List.length_take_le _ _)
    omega
  · exact Nat.le_refl _

/-! ### Reported coefficients -/

/-- The fixed values of the strongest coefficient, which are not reported: reference amplitude
index 15, amplitude index 7, bitmap bit 1 and phase 0. -/
structure Coefficient where
  referenceAmplitude : Nat
  amplitude : Nat
  nonzero : Bool
  phase : Nat
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.2.8-261" "REQ-38214-5.2.2.2.8-262"]
def strongestValues : Coefficient := ⟨15, 7, true, 0⟩

/-- With `K^NZ` nonzero coefficients among `total = 2 ΣL · M · v`: `K^NZ - v` amplitudes and as
many phases are reported, the other `total - K^NZ` are not. -/
structure Counts where
  reported : Nat
  notReported : Nat
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.2.8-264" "REQ-38214-5.2.2.2.8-265" "REQ-38214-5.2.2.2.8-266"
  "REQ-38214-5.2.2.2.8-267"]
def counts (total kNz rank : Nat) : Counts := ⟨kNz - rank, total - kNz⟩

/-- Every coefficient is either reported, not reported, or one of the `v` strongest ones. -/
theorem counts_total (t k v : Nat) (h1 : v ≤ k) (h2 : k ≤ t) :
    (counts t k v).reported + (counts t k v).notReported + v = t := by
  simp only [counts]
  omega

/-- The other polarisation's reference amplitude, `(⌊i*/L⌋ + 1) mod 2`, is reported. -/
@[req "REQ-38214-5.2.2.2.8-263"]
def reportedPolarisation (iStar l : Nat) : Nat := (iStar / l + 1) % 2

theorem reportedPolarisation_other (i l : Nat) (_h : i / l < 2) :
    reportedPolarisation i l ≠ i / l := by
  unfold reportedPolarisation
  omega

/-! ### Predicted PMI and joint transmission parameters -/

/-- `N4 ∈ {1, 2, 4, 8}` slot intervals; with `N4 = 1` the Release 16 codebook indices are
used. -/
@[req "REQ-38214-5.2.2.2.10-020" "REQ-38214-5.2.2.2.10-021"]
def usesDopplerBasis (n4 : Nat) : Option Bool :=
  if n4 = 1 then some false else if n4 = 2 ∨ n4 = 4 ∨ n4 = 8 then some true else none

/-- A nonzero offset value `d ≥ 1` has index `d - 1`. -/
@[req "REQ-38214-5.2.2.2.9-160" "REQ-38214-5.2.2.2.10-105"]
def offsetIndex (d : Nat) : Option Nat := if d = 0 then none else some (d - 1)

/-- The joint transmission codebooks: `N_L ∈ {1, 2, 4}` port or beam combinations. -/
@[req "REQ-38214-5.2.2.2.8-005" "REQ-38214-5.2.2.2.9-003"]
def combinationCountValid (n : Nat) : Bool := n == 1 || n == 2 || n == 4

/-- Every CSI-RS resource of the set has `2 N1 N2` ports. -/
@[req "REQ-38214-5.2.2.2.8-004"]
def portsPerResource (n1 n2 : Nat) : Nat := 2 * n1 * n2

/-! ### Tests -/

example : rankAllowed 0b0101 3 = true := by decide
example : rankAllowed 0b0101 2 = false := by decide
example : selectedResources false 4 0b1010 = some [1, 3] := by decide
example : remapBasis 8 5 [5, 7, 2] = [0, 2, 5] := by decide
example : strongestIndicator 1 [true, false, true, true] 2 = 1 := by decide
example : reportedPolarisation 5 4 = 0 := by decide

end FiveGLean.TS38214.CsiCodebookReport
