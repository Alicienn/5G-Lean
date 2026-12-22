/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Service calls of the TS 29.513 signalling flows

The flows of clauses 4 and 5 are modelled by functions that say which service operations a
network function invokes under which conditions.
-/

namespace FiveGLean.TS29513.Flows

/-- The network functions of the flows. -/
inductive Nf where
  | af | nef | amf | smf | upf | pcf | vpcf | hpcf | pcfForUe | udr | chf | bsf | nwdaf | pfdf
  | tsctsf | udm | mbSmf
  deriving DecidableEq, Repr

inductive Method where
  | get | post | put | patch | delete
  deriving DecidableEq, Repr

/-- One invocation of a service operation. -/
structure Call where
  src : Nf
  dst : Nf
  operation : String
  method : Method
  resource : String
  deriving DecidableEq, Repr

/-- The call when the condition holds. -/
def onlyIf (c : Bool) (call : Call) : List Call := if c then [call] else []

theorem mem_onlyIf {c : Bool} {a b : Call} (h : a ∈ onlyIf c b) : c = true ∧ a = b := by
  unfold onlyIf at h
  split at h
  · exact ⟨by assumption, by simpa using h⟩
  · simp at h

/-- A boolean feature set. -/
def supports (features : List String) (f : String) : Bool := features.contains f

end FiveGLean.TS29513.Flows
