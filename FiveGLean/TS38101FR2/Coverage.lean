/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Types

/-!
# Percentiles of a radiated-power distribution

Spherical coverage and beam correspondence are stated in TS 38.101-2 on a
percentile of the distribution of a measured quantity over grid points of the
sphere around the UE. This module defines that percentile on a list of samples
of equal weight and proves that a percentile bound is exactly a bound on the
number of samples on one side of the limit. The second form needs no sorting.
-/

namespace FiveGLean.TS38101FR2

/-- Index, in the ascending sample list, of the `p`-th percentile of `n`
samples: the smallest index whose cumulative share reaches `p` per cent. -/
def percentileIndex (p n : Nat) : Nat := (p * n + 99) / 100 - 1

/-- Samples sorted in ascending order. -/
def ascending (s : List Int) : List Int := s.mergeSort fun a b => decide (a ≤ b)

theorem ascending_perm (s : List Int) : (ascending s).Perm s := List.mergeSort_perm _ _

theorem ascending_length (s : List Int) : (ascending s).length = s.length :=
  (ascending_perm s).length_eq

theorem ascending_pairwise (s : List Int) : (ascending s).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega) s
  exact h.imp fun h => by simpa only [decide_eq_true_eq] using h

/-- The `p`-th percentile (CDF) of the samples, `none` without samples. -/
def percentile (p : Nat) (s : List Int) : Option Int :=
  (ascending s)[percentileIndex p s.length]?

/-- Number of samples strictly below `limit`. -/
def countBelow (limit : Int) (s : List Int) : Nat := s.countP fun x => decide (x < limit)

/-- Number of samples not above `limit`. -/
def countAtMost (limit : Int) (s : List Int) : Nat := s.countP fun x => decide (x ≤ limit)

private theorem sorted_get_ge (limit : Int) :
    ∀ (l : List Int) (_ : l.Pairwise (· ≤ ·)) (i : Nat) (hi : i < l.length),
      limit ≤ l[i] ↔ l.countP (fun x => decide (x < limit)) ≤ i
  | [], _, _, hi => by simp at hi
  | a :: t, hs, i, hi => by
    have ha := (List.pairwise_cons.1 hs).1
    have ht := (List.pairwise_cons.1 hs).2
    have zero : limit ≤ a → (a :: t).countP (fun x => decide (x < limit)) = 0 := fun h => by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := ha x hx
        omega
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      constructor
      · intro h
        rw [zero h]
        omega
      · intro h
        by_cases hax : a < limit
        · rw [List.countP_cons_of_pos (by simpa using hax)] at h
          omega
        · omega
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      simp only [List.getElem_cons_succ]
      by_cases hax : a < limit
      · rw [sorted_get_ge limit t ht i hi',
          List.countP_cons_of_pos (by simpa using hax)]
        omega
      · have hge : limit ≤ a := by omega
        have hm := ha t[i] (List.getElem_mem hi')
        rw [zero hge]
        omega

private theorem sorted_get_le (limit : Int) :
    ∀ (l : List Int) (_ : l.Pairwise (· ≤ ·)) (i : Nat) (hi : i < l.length),
      l[i] ≤ limit ↔ i < l.countP (fun x => decide (x ≤ limit))
  | [], _, _, hi => by simp at hi
  | a :: t, hs, i, hi => by
    have ha := (List.pairwise_cons.1 hs).1
    have ht := (List.pairwise_cons.1 hs).2
    have zero : limit < a → (a :: t).countP (fun x => decide (x ≤ limit)) = 0 := fun h => by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := ha x hx
        omega
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      constructor
      · intro h
        rw [List.countP_cons_of_pos (by simpa using h)]
        omega
      · intro h
        by_cases hax : limit < a
        · rw [zero hax] at h
          omega
        · omega
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      simp only [List.getElem_cons_succ]
      by_cases hax : a ≤ limit
      · rw [sorted_get_le limit t ht i hi',
          List.countP_cons_of_pos (by simpa using hax)]
        omega
      · have hgt : limit < a := by omega
        have hm := ha t[i] (List.getElem_mem hi')
        rw [zero hgt]
        omega

/-- The percentile is at least `limit`: fewer than `p` per cent of the samples
lie below `limit`. -/
def percentileAtLeast (p : Nat) (limit : Int) (s : List Int) : Bool :=
  decide (s ≠ [] ∧ 100 * countBelow limit s < p * s.length)

/-- The percentile is at most `limit`: at least `p` per cent of the samples do
not exceed `limit`. -/
def percentileAtMost (p : Nat) (limit : Int) (s : List Int) : Bool :=
  decide (s ≠ [] ∧ p * s.length ≤ 100 * countAtMost limit s)

private theorem index_lt {p n : Nat} (hp : p ≤ 100) (hn : 0 < n) :
    percentileIndex p n < n := by
  have : p * n ≤ 100 * n := Nat.mul_le_mul_right n hp
  unfold percentileIndex
  omega

/-- `percentileAtLeast` decides whether the percentile reaches `limit`. -/
theorem percentileAtLeast_iff (p : Nat) (limit : Int) (s : List Int) (hp : 0 < p)
    (hp' : p ≤ 100) :
    percentileAtLeast p limit s = true ↔ ∃ v, percentile p s = some v ∧ limit ≤ v := by
  unfold percentileAtLeast percentile
  rw [decide_eq_true_eq]
  cases s with
  | nil => simp [ascending]
  | cons a t =>
    have hn : 0 < (a :: t).length := by simp
    have hi : percentileIndex p (a :: t).length < (ascending (a :: t)).length := by
      rw [ascending_length]
      exact index_lt hp' hn
    have hcount : (ascending (a :: t)).countP (fun x => decide (x < limit)) =
        countBelow limit (a :: t) := (ascending_perm _).countP_eq _
    have hpn : 0 < p * (a :: t).length := Nat.mul_pos hp hn
    rw [List.getElem?_eq_getElem hi]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq,
      exists_eq_left']
    rw [sorted_get_ge limit _ (ascending_pairwise _) _ hi, hcount]
    unfold percentileIndex
    omega

/-- `percentileAtMost` decides whether the percentile stays within `limit`. -/
theorem percentileAtMost_iff (p : Nat) (limit : Int) (s : List Int) (hp : 0 < p)
    (hp' : p ≤ 100) :
    percentileAtMost p limit s = true ↔ ∃ v, percentile p s = some v ∧ v ≤ limit := by
  unfold percentileAtMost percentile
  rw [decide_eq_true_eq]
  cases s with
  | nil => simp [ascending]
  | cons a t =>
    have hn : 0 < (a :: t).length := by simp
    have hi : percentileIndex p (a :: t).length < (ascending (a :: t)).length := by
      rw [ascending_length]
      exact index_lt hp' hn
    have hcount : (ascending (a :: t)).countP (fun x => decide (x ≤ limit)) =
        countAtMost limit (a :: t) := (ascending_perm _).countP_eq _
    have hpn : 0 < p * (a :: t).length := Nat.mul_pos hp hn
    rw [List.getElem?_eq_getElem hi]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, Option.some.injEq,
      exists_eq_left']
    rw [sorted_get_le limit _ (ascending_pairwise _) _ hi, hcount]
    unfold percentileIndex
    omega

theorem countBelow_anti (limit : Int) {s t : List Int} (h : s.length = t.length)
    (hle : ∀ i (hs : i < s.length), s[i] ≤ t[i]'(h ▸ hs)) :
    countBelow limit t ≤ countBelow limit s := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact Nat.le_refl _
    | cons b u => simp at h
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b u =>
      have hlen : s.length = u.length := by simpa using h
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have rest := ih hlen fun i hi => hle (i + 1) (Nat.succ_lt_succ hi)
      unfold countBelow at rest ⊢
      simp only [List.countP_cons, decide_eq_true_eq]
      split <;> split <;> omega

/-- Raising any samples keeps a lower percentile bound: a UE that radiates more
in every direction still meets the same coverage requirement. -/
theorem percentileAtLeast_mono (p : Nat) (limit : Int) {s t : List Int}
    (h : s.length = t.length) (hle : ∀ i (hs : i < s.length), s[i] ≤ t[i]'(h ▸ hs))
    (hs : percentileAtLeast p limit s = true) : percentileAtLeast p limit t = true := by
  unfold percentileAtLeast at hs ⊢
  rw [decide_eq_true_eq] at hs ⊢
  have hanti := countBelow_anti limit h hle
  refine ⟨?_, ?_⟩
  · intro hnil
    apply hs.1
    subst hnil
    exact List.eq_nil_of_length_eq_zero h
  · rw [← h]
    omega

/-- A met percentile bound (at most the 100th) is reached by some direction: the
peak is at least the coverage limit. -/
theorem exists_ge_of_percentileAtLeast (p : Nat) (limit : Int) (s : List Int)
    (hp : p ≤ 100) (h : percentileAtLeast p limit s = true) : ∃ x ∈ s, limit ≤ x := by
  unfold percentileAtLeast at h
  rw [decide_eq_true_eq] at h
  apply Classical.byContradiction
  intro hne
  have all : countBelow limit s = s.length := by
    unfold countBelow
    rw [List.countP_eq_length]
    intro x hx
    rw [decide_eq_true_eq]
    apply Classical.byContradiction
    intro hlt
    exact hne ⟨x, hx, by omega⟩
  have : p * s.length ≤ 100 * s.length := Nat.mul_le_mul_right _ hp
  omega

end FiveGLean.TS38101FR2
