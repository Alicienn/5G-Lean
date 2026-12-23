/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.1: how the measurement configuration fits together

How measurement objects, reporting configurations and measurement identities
relate. The rest of the clause describes what the network may configure; it
states no UE behaviour and is not linked.
-/

namespace FiveGLean.TS38331.MeasScope

open FiveGLean.Spec

/-! ## Objects, reporting configurations, identities -/

inductive Rat where
  | nr
  | eutra
  | utraFdd
  | l2Relay
  deriving Repr, DecidableEq

structure Object where
  id : Nat
  rat : Rat
  quantityConfig : Nat := 1
  cells : List Nat := []
  excluded : List Nat := []
  allowed : List Nat := []
  deriving Repr, DecidableEq

structure Report where
  id : Nat
  rat : Rat
  /-- A conditional reconfiguration trigger rather than a report. -/
  conditional : Bool := false
  deriving Repr, DecidableEq

structure MeasId where
  id : Nat
  object : Nat
  report : Nat
  deriving Repr, DecidableEq

structure Config where
  objects : List Object := []
  reports : List Report := []
  ids : List MeasId := []
  /-- Measurement identities linked to each conditional execution
  condition. -/
  conditions : List (List Nat) := []
  deriving Repr, DecidableEq

/-- An identity links an object and a reporting configuration of the same
RAT; a condition uses one or two identities. Objects and configurations need
not be linked. -/
@[req "REQ-38331-5.5.1-028"]
def Config.Valid (c : Config) : Prop :=
  (∀ l ∈ c.ids, ∃ o ∈ c.objects, ∃ r ∈ c.reports,
      o.id = l.object ∧ r.id = l.report ∧ o.rat = r.rat) ∧
    (∀ o ∈ c.objects, o.rat = .nr → o.quantityConfig = 1 ∨ o.quantityConfig = 2) ∧
    (∀ cond ∈ c.conditions, 1 ≤ cond.length ∧ cond.length ≤ 2)

instance : DecidablePred Config.Valid := fun _ => by unfold Config.Valid; infer_instance

@[req "REQ-38331-5.5.1-031" "REQ-38331-5.5.1-032"]
theorem unlinked_is_valid (os : List Object) (rs : List Report)
    (h : ∀ o ∈ os, o.rat = .nr → o.quantityConfig = 1 ∨ o.quantityConfig = 2) :
    ({ objects := os, reports := rs } : Config).Valid := by
  refine ⟨by simp, h, by simp⟩

/-- Cells that may trigger or be reported: excluded ones never, and only the
allowed ones when there is such a list. -/
def applicable (o : Object) (cell : Nat) : Bool :=
  !o.excluded.contains cell && (o.allowed.isEmpty || o.allowed.contains cell)

theorem excluded_never_applicable (o : Object) (c : Nat) (h : c ∈ o.excluded) :
    applicable o c = false := by
  simp [applicable, h]

/-! ## Examples -/

private def nrLink (r : Rat) : Config :=
  { objects := [{ id := 1, rat := .nr }], reports := [⟨1, r, false⟩], ids := [⟨1, 1, 1⟩] }

#guard decide (nrLink .nr).Valid
#guard !decide (nrLink .eutra).Valid

end FiveGLean.TS38331.MeasScope
