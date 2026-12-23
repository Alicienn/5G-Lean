/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck

/-!
# TS 38.213 clause 9.1.2.1: the occasions of a slot are exactly enough

The pseudo-code groups the rows of the time domain allocation table by taking, again and again,
the smallest last symbol among the remaining rows (`HarqAck.groupOccasions`). The theorems show
why this is the right rule: the number of occasions it returns is the largest number of rows
that pairwise do not overlap. So the semi-static codebook has a position for every combination of
PDSCH receptions a UE can get in one slot, and no position can be saved.

This is the interval scheduling problem, and the pseudo-code is its earliest-end greedy
algorithm.
-/

namespace FiveGLean.TS38213.OccasionOptimality

open FiveGLean.TS38213.HarqAck

/-- Two allocations share no OFDM symbol. -/
def Disjoint (a b : Sliv) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start

private theorem foldl_min_le (l : List Sliv) (a : Nat) :
    l.foldl (fun a x => min a x.stop) a ≤ a ∧
      ∀ x ∈ l, l.foldl (fun a x => min a x.stop) a ≤ x.stop := by
  induction l generalizing a with
  | nil => simp
  | cons y t ih =>
    refine ⟨Nat.le_trans (ih _).1 (Nat.min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (ih _).1 (Nat.min_le_right _ _)
    · exact (ih _).2 x hx

private theorem foldl_min_attained (l : List Sliv) (a : Nat) :
    l.foldl (fun a x => min a x.stop) a = a ∨
      ∃ x ∈ l, x.stop = l.foldl (fun a x => min a x.stop) a := by
  induction l generalizing a with
  | nil => simp
  | cons y t ih =>
    simp only [List.foldl_cons]
    rcases ih (min a y.stop) with h | ⟨x, hx, h⟩
    · by_cases hay : a ≤ y.stop
      · exact Or.inl (by rw [h, Nat.min_eq_left hay])
      · exact Or.inr ⟨y, List.mem_cons_self .., by rw [h]; omega⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- At most one of a set of disjoint rows can start before the smallest last symbol. -/
private theorem length_le_filter_succ (lmin : Nat) (T : List Sliv)
    (hT : T.Pairwise Disjoint) (hlen : ∀ x ∈ T, 1 ≤ x.len) (hmin : ∀ x ∈ T, lmin ≤ x.stop) :
    T.length ≤ (T.filter fun x => lmin ≤ x.start).length + 1 := by
  induction T with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hT
    have ih' := ih hT.2 (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
      (fun x hx => hmin x (List.mem_cons_of_mem _ hx))
    by_cases ha : lmin ≤ a.start
    · simp only [List.filter_cons, decide_eq_true ha, ite_true, List.length_cons]
      omega
    · have hall : t.filter (fun x => decide (lmin ≤ x.start)) = t := by
        rw [List.filter_eq_self]
        intro x hx
        have hd := hT.1 x hx
        have h1 := hmin a (List.mem_cons_self ..)
        have h2 := hmin x (List.mem_cons_of_mem _ hx)
        have h3 := hlen x (List.mem_cons_of_mem _ hx)
        unfold Disjoint Sliv.stop at hd
        unfold Sliv.stop at h1 h2
        simp only [decide_eq_true_eq]
        omega
      simp [ha, hall]

/-- **No set of pairwise disjoint rows is larger than the number of occasions.** -/
theorem length_le_groupOccasions (fuel : Nat) (rs T : List Sliv) (hfuel : rs.length ≤ fuel)
    (hrs : ∀ x ∈ rs, 1 ≤ x.len) (hsub : ∀ x ∈ T, x ∈ rs) (hT : T.Pairwise Disjoint) :
    T.length ≤ groupOccasions fuel rs := by
  induction fuel generalizing rs T with
  | zero =>
    have : rs = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    cases T with
    | nil => simp
    | cons a t => exact absurd (hsub a (List.mem_cons_self ..)) (List.not_mem_nil)
  | succ n ih =>
    cases rs with
    | nil =>
      cases T with
      | nil => simp
      | cons a t => exact absurd (hsub a (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons r rs =>
      simp only [groupOccasions]
      generalize hl : (r :: rs).foldl (fun a x => min a x.stop) r.stop = lmin
      have hmin : ∀ x ∈ r :: rs, lmin ≤ x.stop := hl ▸ (foldl_min_le (r :: rs) r.stop).2
      have hlt : ((r :: rs).filter fun x => lmin ≤ x.start).length < (r :: rs).length := by
        obtain ⟨e, he, hes⟩ : ∃ e ∈ r :: rs, e.stop = lmin := by
          rcases foldl_min_attained (r :: rs) r.stop with h | h
          · exact ⟨r, List.mem_cons_self .., by rw [← h, hl]⟩
          · exact hl ▸ h
        refine List.length_filter_lt_length_iff_exists.2 ⟨e, he, ?_⟩
        have := hrs e he
        unfold Sliv.stop at hes
        simp only [decide_eq_true_eq]
        omega
      have h1 := length_le_filter_succ lmin T hT (fun x hx => hrs x (hsub x hx))
        (fun x hx => hmin x (hsub x hx))
      have h2 := ih ((r :: rs).filter fun x => lmin ≤ x.start)
        (T.filter fun x => lmin ≤ x.start) (by omega)
        (fun x hx => hrs x (List.mem_filter.1 hx).1)
        (fun x hx => by
          rw [List.mem_filter] at hx ⊢
          exact ⟨hsub x hx.1, hx.2⟩)
        (hT.sublist List.filter_sublist)
      omega

/-- **The number of occasions is reached** by some set of pairwise disjoint rows. -/
theorem exists_disjoint_of_groupOccasions (fuel : Nat) (rs : List Sliv) (hfuel : rs.length ≤ fuel)
    (hrs : ∀ x ∈ rs, 1 ≤ x.len) :
    ∃ T : List Sliv, (∀ x ∈ T, x ∈ rs) ∧ T.Pairwise Disjoint ∧
      T.length = groupOccasions fuel rs := by
  induction fuel generalizing rs with
  | zero => exact ⟨[], by simp, List.Pairwise.nil, by simp [groupOccasions]⟩
  | succ n ih =>
    cases rs with
    | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp [groupOccasions]⟩
    | cons r rs =>
      simp only [groupOccasions]
      generalize hl : (r :: rs).foldl (fun a x => min a x.stop) r.stop = lmin
      obtain ⟨e, he, hes⟩ : ∃ e ∈ r :: rs, e.stop = lmin := by
        rcases foldl_min_attained (r :: rs) r.stop with h | h
        · exact ⟨r, List.mem_cons_self .., by rw [← h, hl]⟩
        · exact hl ▸ h
      have hlt : ((r :: rs).filter fun x => lmin ≤ x.start).length < (r :: rs).length := by
        refine List.length_filter_lt_length_iff_exists.2 ⟨e, he, ?_⟩
        have := hrs e he
        unfold Sliv.stop at hes
        simp only [decide_eq_true_eq]
        omega
      obtain ⟨T, hsub, hT, hlen⟩ := ih ((r :: rs).filter fun x => lmin ≤ x.start) (by omega)
        (fun x hx => hrs x (List.mem_filter.1 hx).1)
      refine ⟨e :: T, ?_, ?_, by simp [hlen, Nat.add_comm]⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact he
        · exact (List.mem_filter.1 (hsub x hx)).1
      · refine List.pairwise_cons.2 ⟨fun x hx => Or.inl ?_, hT⟩
        have := (List.mem_filter.1 (hsub x hx)).2
        rw [hes]
        simpa using this

/-- **The pseudo-code computes the maximum** number of pairwise disjoint rows: the count the
codebook uses for a slot is achievable and cannot be exceeded. -/
theorem slotOccasions_max (ulOverlap : Sliv → Bool) (rows : List Sliv)
    (hrows : ∀ x ∈ rows, 1 ≤ x.len) :
    (∃ T : List Sliv, (∀ x ∈ T, x ∈ usableRows ulOverlap rows) ∧ T.Pairwise Disjoint ∧
        T.length = slotOccasions true ulOverlap rows) ∧
      ∀ T : List Sliv, (∀ x ∈ T, x ∈ usableRows ulOverlap rows) → T.Pairwise Disjoint →
        T.length ≤ slotOccasions true ulOverlap rows := by
  have h : ∀ x ∈ usableRows ulOverlap rows, 1 ≤ x.len :=
    fun x hx => hrows x (List.mem_filter.1 hx).1
  simp only [slotOccasions, ite_true]
  exact ⟨exists_disjoint_of_groupOccasions _ _ (Nat.le_refl _) h,
    fun T hsub hT => length_le_groupOccasions _ _ T (Nat.le_refl _) h hsub hT⟩

end FiveGLean.TS38213.OccasionOptimality
