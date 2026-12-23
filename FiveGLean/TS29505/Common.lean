/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29504.DataRepository
import FiveGLean.TS29519.Operation

/-!
# TS 29.505: what the resources of the subscription data share

A resource and its methods are the tables of `TS29519.Operation`, filled from clause 5.2
(`Ops*.lean`). This module adds the rule that the PATCH clauses repeat: a modification of an
attribute that policy or configuration protects is refused as a whole, naming the attributes.

The store itself (GET, PUT, PATCH, DELETE, subscriptions) is `TS29504`.
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29504 (Record applyPatch)

/-- A representation: attribute paths (JSON pointers) with their values. -/
abbrev Doc := Record

/-- One modification instruction: the JSON pointer and the new value (`none` removes it). -/
structure PatchItem where
  path : String
  value : Option String
  deriving DecidableEq, Repr

/-- The pointers of the instructions that are not allowed (the `invalidParams` of the refusal). -/
def refused (allowed : String → Bool) (items : List PatchItem) : List String :=
  (items.filter fun i => !allowed i.path).map (·.path)

/-- The outcome of a modification. -/
inductive PatchOutcome where
  | applied
  | rejected (invalidParams : List String)
  deriving DecidableEq, Repr

/-- Apply the instructions, or refuse all of them when one touches a protected attribute. -/
def patchDoc (allowed : String → Bool) (doc : Doc) (items : List PatchItem) : Doc × PatchOutcome :=
  if items.all (fun i => allowed i.path) then
    (applyPatch (items.map fun i => (i.path, i.value)) doc, .applied)
  else (doc, .rejected (refused allowed items))

/-- The status code of the outcome: `204 No Content` or `403 Forbidden`. -/
def patchStatus : PatchOutcome → Nat
  | .applied => 204
  | .rejected _ => 403

/-- A refused modification leaves the data as it was and names exactly the protected attributes. -/
theorem patchDoc_refused (allowed : String → Bool) (doc : Doc) (items : List PatchItem)
    (h : ¬ ∀ i ∈ items, allowed i.path = true) :
    patchDoc allowed doc items = (doc, .rejected (refused allowed items)) := by
  unfold patchDoc
  rw [ite_eq_right]
  simpa [List.all_eq_true] using h

/-- A pointer is reported exactly when some instruction for it is not allowed. -/
theorem mem_refused (allowed : String → Bool) (items : List PatchItem) (p : String) :
    p ∈ refused allowed items ↔ (∃ i ∈ items, i.path = p) ∧ allowed p = false := by
  simp only [refused, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨i, ⟨hi, ha⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, ha⟩
  · rintro ⟨⟨i, hi, rfl⟩, ha⟩
    exact ⟨i, ⟨hi, ha⟩, rfl⟩

/-- A refusal always names at least one attribute. -/
theorem refused_ne_nil (allowed : String → Bool) (doc : Doc) (items : List PatchItem)
    (names : List String) (h : (patchDoc allowed doc items).2 = .rejected names) : names ≠ [] := by
  unfold patchDoc at h
  split at h
  · simp at h
  · rename_i hn
    obtain rfl : refused allowed items = names := by simpa using h
    intro e
    apply hn
    rw [List.all_eq_true]
    intro i hi
    cases ha : allowed i.path with
    | true => rfl
    | false =>
      have : i.path ∈ refused allowed items := (mem_refused _ _ _).2 ⟨⟨i, hi, rfl⟩, ha⟩
      simp [e] at this

end FiveGLean.TS29505
