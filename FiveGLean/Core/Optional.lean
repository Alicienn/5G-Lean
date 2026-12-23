/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Optional parameters of a request

An optional parameter that is absent must not be confused with a present one that is empty, holds
the default value or, in a JSON merge patch, is `null`. This module states the two obligations once
for all the API models:

* a query filter (`IsFilter`): without the parameter the answer is the unfiltered one, with it the
  answer is a sublist of that;
* a JSON merge patch (IETF RFC 7396) of a flat object (`mergeDoc`): an attribute that the patch
  does not name is kept, `null` removes it and a value replaces it.
-/

namespace FiveGLean.Optional

/-! ## Query filters -/

/-- A stronger condition keeps a part of what a weaker one keeps. -/
theorem filter_mono {α : Type} (l : List α) {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    (l.filter p).Sublist (l.filter q) := by
  have e : l.filter p = (l.filter q).filter p := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    cases hp : p x
    · rfl
    · rw [h x hp]; rfl
  rw [e]
  exact List.filter_sublist

/-- `flatMap` keeps sublists. -/
theorem sublist_flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (List.Sublist.refl _).append ih

/-- `select` uses its parameter as a filter over `base`. -/
structure IsFilter {π α : Type} (base : List α) (select : Option π → List α) : Prop where
  /-- Omitting the parameter removes no result. -/
  omitted : select none = base
  /-- Giving it only restricts. -/
  narrows : ∀ p, (select (some p)).Sublist base

/-- Whatever the parameter, no result appears that the unfiltered answer does not hold. -/
theorem IsFilter.subset {π α : Type} {base : List α} {select : Option π → List α}
    (h : IsFilter base select) (p : Option π) : (select p).Sublist base := by
  cases p with
  | none => rw [h.omitted]; exact List.Sublist.refl _
  | some v => exact h.narrows v

/-- A criterion tested only when its parameter is present, on top of the other conditions. -/
theorem IsFilter.of_test {π α : Type} (test : π → α → Bool) (rest : α → Bool) (l : List α) :
    IsFilter (l.filter rest) (fun p => l.filter fun x => rest x && p.all (test · x)) := by
  constructor
  · simp
  · intro p
    have h : (l.filter fun x => rest x && (some p).all (test · x)) =
        (l.filter rest).filter (test p) := by
      simp [List.filter_filter, Bool.and_comm]
    rw [h]
    exact List.filter_sublist

/-- `of_test` with the optional criterion tested first. -/
theorem IsFilter.of_test_left {π α : Type} (test : π → α → Bool) (rest : α → Bool) (l : List α) :
    IsFilter (l.filter rest) (fun p => l.filter fun x => p.all (test · x) && rest x) := by
  have h := IsFilter.of_test test rest l
  simp only [Bool.and_comm] at h ⊢
  exact h

/-- The same when the parameter is the only condition. -/
theorem IsFilter.of_all {π α : Type} (test : π → α → Bool) (l : List α) :
    IsFilter l (fun p => l.filter fun x => p.all (test · x)) := by
  constructor
  · simp
  · exact fun _ => List.filter_sublist

/-! ## JSON merge patch of a flat object -/

section Merge

variable {κ ν : Type} [BEq κ] [LawfulBEq κ]

/-- A merge patch: each named attribute is `null` (`none`) or gets a value. -/
abbrev MergePatch (κ ν : Type) := List (κ × Option ν)

/-- The object after the patch. The first entry of a name wins, as in `List.lookup`. -/
def mergeDoc (old : List (κ × ν)) : MergePatch κ ν → List (κ × ν)
  | [] => old
  | (k, v) :: rest =>
    (v.map (k, ·)).toList ++ (mergeDoc old rest).filter fun e => !(e.1 == k)

omit [LawfulBEq κ] in
theorem mergeDoc_nil (old : List (κ × ν)) : mergeDoc old [] = old := rfl

theorem lookup_without (l : List (κ × ν)) (j k : κ) :
    (l.filter fun e => !(e.1 == j)).lookup k = if k == j then none else l.lookup k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨a, b⟩ := a
    cases haj : a == j with
    | true =>
      have e : a = j := eq_of_beq haj
      simp only [List.filter_cons, haj, Bool.not_true, Bool.false_eq_true, ite_false, ih,
        List.lookup_cons]
      cases hkj : k == j with
      | true => rfl
      | false => simp [e, hkj]
    | false =>
      simp only [List.filter_cons, haj, Bool.not_false, ite_true, List.lookup_cons, ih]
      cases hka : k == a with
      | true =>
        have e : k = a := eq_of_beq hka
        subst e
        simp [haj]
      | false => rfl

/-- What the patched object holds under a name: what the patch says, and else what it held. -/
theorem lookup_mergeDoc (old : List (κ × ν)) (p : MergePatch κ ν) (k : κ) :
    (mergeDoc old p).lookup k = (p.lookup k).getD (old.lookup k) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨j, v⟩ := a
    cases hkj : k == j with
    | true =>
      cases v with
      | none => simp [mergeDoc, lookup_without, List.lookup_cons, hkj]
      | some v => simp [mergeDoc, List.lookup_cons, hkj]
    | false =>
      cases v with
      | none => simp [mergeDoc, lookup_without, List.lookup_cons, hkj, ih]
      | some v => simp [mergeDoc, lookup_without, List.lookup_cons, hkj, ih]

/-- An attribute that the patch does not name is kept. -/
theorem mergeDoc_absent (old : List (κ × ν)) (p : MergePatch κ ν) (k : κ)
    (h : p.lookup k = none) : (mergeDoc old p).lookup k = old.lookup k := by
  simp [lookup_mergeDoc, h]

/-- `null` removes the attribute. -/
theorem mergeDoc_null (old : List (κ × ν)) (p : MergePatch κ ν) (k : κ)
    (h : p.lookup k = some none) : (mergeDoc old p).lookup k = none := by
  simp [lookup_mergeDoc, h]

/-- A value replaces the attribute, or creates it. -/
theorem mergeDoc_set (old : List (κ × ν)) (p : MergePatch κ ν) (k : κ) (v : ν)
    (h : p.lookup k = some (some v)) : (mergeDoc old p).lookup k = some v := by
  simp [lookup_mergeDoc, h]

end Merge

end FiveGLean.Optional
