/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23503.Binding

/-!
# TS 23.503: multi-modal services and QoS flows

Which PCC rules with a Multi-modal Service ID may share a QoS flow (clause
6.1.3.2.4).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23503.Binding

open FiveGLean.Spec
open FiveGLean.TS29513.FlowBinding (Rule)

/-- A PCC rule with its Multi-modal Service ID, if it has one. -/
structure MultiModalRule where
  rule : Rule
  multiModalId : Option String := none

/-- Two rules may be bound to the same QoS flow when their Multi-modal Service ID
is the same and the other binding conditions allow it. -/
@[req "REQ-23503-6.1.3.2.4-018"]
def MultiModalRule.mayShare (a b : MultiModalRule) : Bool :=
  a.multiModalId == b.multiModalId && a.rule.compatible b.rule

theorem MultiModalRule.mayShare_same_id (a b : MultiModalRule) (h : a.mayShare b = true) :
    a.multiModalId = b.multiModalId := by
  simp only [MultiModalRule.mayShare, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem MultiModalRule.different_ids_not_shared (a b : MultiModalRule)
    (h : a.multiModalId ≠ b.multiModalId) : a.mayShare b = false := by
  simp [MultiModalRule.mayShare, h]

end FiveGLean.TS23503.Binding
