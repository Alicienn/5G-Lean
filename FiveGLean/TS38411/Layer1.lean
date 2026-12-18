/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.411: NG layer 1

The layer 1 technique is a parameter of the interface (`L1Tech`); no check examines it,
which is how "shall not prevent any suitable layer 1 technique" is formalized
(`checkLayer1_tech_irrel`). The interface towards the management plane is out of scope;
the O&M functions that should be foreseen are `OamFunction`, and `checkOam` reports the
ones a configuration does not foresee (a `should`, so advisory).
-/

namespace FiveGLean.TS38411

open FiveGLean.Spec

/-- A layer 1 technique: point-to-point, point-to-multipoint or any other. -/
inductive L1Tech where
  | pointToPoint
  | pointToMultipoint
  | other (name : String)
  deriving DecidableEq, Repr

/-- The O&M functions that should be foreseen. -/
inductive OamFunction where
  /-- Performance monitoring functions. -/
  | performanceMonitoring
  /-- Alarm status reporting functions. -/
  | alarmReporting
  /-- Synchronisation source management. -/
  | syncSourceManagement
  deriving DecidableEq, Repr

/-- The list of functions of the text. -/
@[req "REQ-38411-6-001" "REQ-38411-6-002" "REQ-38411-6-003" "REQ-38411-6-004"]
def OamFunction.all : List OamFunction :=
  [.performanceMonitoring, .alarmReporting, .syncSourceManagement]

/-- A layer 1 configuration of an NG interface. -/
structure L1Config where
  tech : L1Tech := .pointToPoint
  oam : List OamFunction := OamFunction.all
  deriving DecidableEq, Repr

inductive Violation where
  /-- An O&M function that is not foreseen (`should`). -/
  | oamMissing (f : OamFunction)
  deriving DecidableEq, Repr

/-- The requirement of each violation. -/
def Violation.reqs : Violation → List String
  | .oamMissing .performanceMonitoring => ["REQ-38411-6-001", "REQ-38411-6-002"]
  | .oamMissing .alarmReporting => ["REQ-38411-6-001", "REQ-38411-6-003"]
  | .oamMissing .syncSourceManagement => ["REQ-38411-6-001", "REQ-38411-6-004"]

/-- O&M functions not foreseen by the configuration. -/
@[req "REQ-38411-6-001" "REQ-38411-6-002" "REQ-38411-6-003" "REQ-38411-6-004"]
def checkOam (c : L1Config) : List Violation :=
  (OamFunction.all.filter (fun f => !c.oam.contains f)).map .oamMissing

/-- Layer 1 check: the technique is never a reason to reject. -/
@[req "REQ-38411-5-001" "REQ-38411-6-001"]
def checkLayer1 (c : L1Config) : List Violation := checkOam c

@[req "REQ-38411-5-001"]
theorem checkLayer1_tech_irrel (c : L1Config) (t : L1Tech) :
    checkLayer1 { c with tech := t } = checkLayer1 c := rfl

/-- A configuration that foresees the three functions passes. -/
@[req "REQ-38411-6-001" "REQ-38411-6-002" "REQ-38411-6-003" "REQ-38411-6-004"]
theorem checkOam_all (t : L1Tech) : checkOam { tech := t } = [] := by
  rfl

/-- No violation iff each of the three functions is foreseen. -/
@[req "REQ-38411-6-001" "REQ-38411-6-002" "REQ-38411-6-003" "REQ-38411-6-004"]
theorem checkOam_nil_iff (c : L1Config) :
    checkOam c = [] ↔ ∀ f ∈ OamFunction.all, f ∈ c.oam := by
  simp [checkOam, List.filter_eq_nil_iff]

#guard checkLayer1 {} == []
#guard checkLayer1 { tech := .pointToMultipoint, oam := [.alarmReporting] } ==
  [.oamMissing .performanceMonitoring, .oamMissing .syncSourceManagement]
#guard checkLayer1 { tech := .other "radio link" } == []

end FiveGLean.TS38411
