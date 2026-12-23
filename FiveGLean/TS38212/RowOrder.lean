/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.212: rows of the tables that order the fields of a UCI bit sequence

A mapping order table lists fields "if reported": the bit sequence keeps the reported ones in
the order of the rows. `InRow` states one row of such a table.
-/

namespace FiveGLean.TS38212

/-- Row `k` of the table with the fields `layout` lists the field `f`: whatever fields are
reported, `f` is in the report when it is reported, right after the reported fields of the
earlier rows, and is not in it otherwise. -/
def InRow {α : Type} (layout : List α) (k : Nat) (f : α) : Prop :=
  ∀ reported : α → Bool,
    (reported f = true →
      (layout.filter reported)[((layout.take k).filter reported).length]? = some f) ∧
    (reported f = false → f ∉ layout.filter reported)

theorem inRow {α : Type} {layout : List α} {k : Nat} {f : α} (h : layout[k]? = some f) :
    InRow layout k f := by
  intro reported
  constructor
  · intro hf
    obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp h
    have hs : layout = layout.take k ++ f :: layout.drop (k + 1) := by
      rw [← hget, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    generalize layout.take k = a at hs ⊢
    generalize layout.drop (k + 1) = b at hs
    subst hs
    rw [List.filter_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.filter_cons_of_pos hf]
    rfl
  · intro hf hm
    rw [List.mem_filter, hf] at hm
    exact Bool.noConfusion hm.2

end FiveGLean.TS38212
