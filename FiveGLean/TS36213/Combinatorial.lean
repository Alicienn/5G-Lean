/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Nat.Choose.Basic
import FiveGLean.TS36213.Common

/-!
# The combinatorial index of TS 36.213

Positions of selected subbands (clause 7.2.1) and HARQ process sets (clause 7.1.7.2) are
reported as `r = Σ ⟨N - s_i, M - i⟩`, where `s_0 < … < s_{M-1}` are the selected indices from 1
to `N` and `⟨x, y⟩` is the binomial coefficient, 0 when `x < y`.
-/

namespace FiveGLean.TS36213

/-- The index of the sorted selection `s` out of `n`. -/
def combIndex (n : Nat) : List Nat → Nat
  | [] => 0
  | s :: rest => Nat.choose (n - s) (rest.length + 1) + combIndex n rest

/-- A sorted selection above `lo` and at most `n`. -/
def ValidSelection (lo n : Nat) (s : List Nat) : Prop :=
  s.Pairwise (· < ·) ∧ ∀ x ∈ s, lo < x ∧ x ≤ n

/-- The tail of a valid selection is valid above its head. -/
theorem ValidSelection.tail {lo n a : Nat} {s : List Nat} (h : ValidSelection lo n (a :: s)) :
    ValidSelection a n s ∧ lo < a ∧ a ≤ n := by
  obtain ⟨hp, hb⟩ := h
  rw [List.pairwise_cons] at hp
  refine ⟨⟨hp.2, fun x hx => ⟨hp.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩⟩,
    hb a List.mem_cons_self⟩

/-- The index of a selection above `lo` is below the number of such selections. -/
theorem combIndex_lt (n : Nat) : ∀ (s : List Nat) (lo : Nat), lo ≤ n → ValidSelection lo n s →
    combIndex n s < Nat.choose (n - lo) s.length := by
  intro s
  induction s with
  | nil => intro lo _ _; simp [combIndex]
  | cons a rest ih =>
    intro lo _ h
    obtain ⟨ht, h1, h2⟩ := h.tail
    have hr := ih a h2 ht
    simp only [combIndex, List.length_cons]
    have hstep : Nat.choose (n - a) (rest.length + 1) + Nat.choose (n - a) rest.length
        = Nat.choose (n - a + 1) (rest.length + 1) := by
      rw [Nat.choose_succ_succ', Nat.add_comm]
    have hmono : Nat.choose (n - a + 1) (rest.length + 1)
        ≤ Nat.choose (n - lo) (rest.length + 1) :=
      Nat.choose_le_choose _ (by omega)
    omega

/-- Two valid selections of the same size with the same index are equal. -/
theorem combIndex_injective (n : Nat) : ∀ (s t : List Nat) (lo : Nat), lo ≤ n →
    ValidSelection lo n s → ValidSelection lo n t → s.length = t.length →
    combIndex n s = combIndex n t → s = t := by
  intro s
  induction s with
  | nil =>
    intro t lo _ _ _ hl _
    exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a s ih =>
    intro t lo hlo hs ht hl he
    cases t with
    | nil => simp at hl
    | cons b t =>
      obtain ⟨hs', ha1, ha2⟩ := hs.tail
      obtain ⟨ht', hb1, hb2⟩ := ht.tail
      have hlen : s.length = t.length := by simpa using hl
      have key : ∀ (x y : Nat) (u v : List Nat), x < y → y ≤ n → u.length = v.length →
          ValidSelection y n v → combIndex n (x :: u) ≠ combIndex n (y :: v) := by
        intro x y u v hxy hy huv hv h
        have hlt := combIndex_lt n v y hy hv
        simp only [combIndex, huv] at h
        have hstep : Nat.choose (n - y) (v.length + 1) + Nat.choose (n - y) v.length
            = Nat.choose (n - y + 1) (v.length + 1) := by
          rw [Nat.choose_succ_succ', Nat.add_comm]
        have hmono : Nat.choose (n - y + 1) (v.length + 1)
            ≤ Nat.choose (n - x) (v.length + 1) :=
          Nat.choose_le_choose _ (by omega)
        omega
      have hab : a = b := by
        rcases Nat.lt_trichotomy a b with h | h | h
        · exact absurd he (key a b s t h hb2 hlen ht')
        · exact h
        · exact absurd he.symm (key b a t s h ha2 hlen.symm hs')
      subst hab
      simp only [combIndex, hlen, Nat.add_left_cancel_iff] at he
      rw [ih t a ha2 hs' ht' hlen he]

end FiveGLean.TS36213
