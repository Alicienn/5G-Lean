/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Types

/-!
# Conditions of presence of conditional IEs (TS 36.423 clauses 9.1 and 9.2)

One executable condition per "This IE shall be present if ..." row. `presenceOk` checks a
message or IE against its condition.
-/

namespace FiveGLean.TS36423.Ies

open FiveGLean.TS36423.EnDc (ResourceConfig)

/-- A conditional IE is present when its condition holds. -/
def presenceOk (required present : Bool) : Bool := !required || present

theorem presenceOk_iff (r p : Bool) : presenceOk r p = true ↔ (r = true → p = true) := by
  cases r <;> cases p <;> simp [presenceOk]

/-! ## EN-DC Resource Configuration conditions -/

/-- `ifMCGpresent`. -/
@[req "REQ-36423-9.1.4.1-003" "REQ-36423-9.1.4.2-002" "REQ-36423-9.1.4.5-005"
  "REQ-36423-9.1.4.6-004"]
def ifMcgPresent (c : ResourceConfig) : Bool := c.mcgResources

/-- `ifMCGandSCGpresent`. -/
@[req "REQ-36423-9.1.4.1-002" "REQ-36423-9.1.4.2-003" "REQ-36423-9.1.4.5-004"
  "REQ-36423-9.1.4.6-003"]
def ifMcgAndScgPresent (c : ResourceConfig) : Bool := c.mcgResources && c.scgResources

/-- `C-ifMCGandSCGpresent_GBR`: both resources and *GBR QoS Information*. -/
@[req "REQ-36423-9.1.4.1-004" "REQ-36423-9.1.4.2-004" "REQ-36423-9.1.4.5-006"
  "REQ-36423-9.1.4.6-005"]
def ifMcgAndScgPresentGbr (c : ResourceConfig) (gbrPresent : Bool) : Bool :=
  ifMcgAndScgPresent c && gbrPresent

theorem gbr_condition_implies_both (c : ResourceConfig) (g : Bool)
    (h : ifMcgAndScgPresentGbr c g = true) : ifMcgPresent c = true ∧ g = true := by
  simp only [ifMcgAndScgPresentGbr, ifMcgAndScgPresent, ifMcgPresent, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

/-! ## Message type and registration conditions -/

/-- The values of `CHO Trigger`. -/
inductive ChoTrigger where
  | choInitiation
  | choReplace
  deriving DecidableEq, Repr

/-- `ifCHOmod`, and the `Cell Deployment Status Indicator` condition. -/
@[req "REQ-36423-9.1.1.1-001"]
def ifChoMod (trigger : Option ChoTrigger) : Bool := trigger == some .choReplace

@[req "REQ-36423-9.1.2.8-002"]
def ifCellDeploymentStatus (indicator : Option Unit) : Bool := indicator.isSome

/-- The values of `Registration Request` and `Registration Request EN-DC`. -/
inductive Registration where
  | start
  | stop
  | partialStop
  | add
  deriving DecidableEq, Repr

/-- eNB resource status: the measurement ID of the other node is needed to stop, partially stop
or add. -/
@[req "REQ-36423-9.1.2.11-003"]
def ifRegistrationStopPartialStopAdd (r : Registration) : Bool := r != .start

/-- EN-DC resource status: stop or add, and start. -/
@[req "REQ-36423-9.1.2.45-004"]
def ifRegistrationStopAdd (r : Registration) : Bool := r == .stop || r == .add

@[req "REQ-36423-9.1.2.45-005"]
def ifRegistrationStart (r : Registration) : Bool := r == .start

theorem enDc_registration_cases (r : Registration) (h : r ≠ .partialStop) :
    ifRegistrationStopAdd r = !ifRegistrationStart r := by
  cases r <;> first | rfl | exact absurd rfl h

/-- The values of `Handover Report Type` with conditional IEs. -/
inductive HandoverReportType where
  | hoTooEarly
  | hoToWrongCell
  | interRatPingPong
  | interSystemPingPong
  deriving DecidableEq, Repr

@[req "REQ-36423-9.1.2.19-001"]
def ifHoToWrongCell (t : HandoverReportType) : Bool := t == .hoToWrongCell

@[req "REQ-36423-9.1.2.19-002"]
def ifInterRatPingPong (t : HandoverReportType) : Bool := t == .interRatPingPong

@[req "REQ-36423-9.1.2.19-003"]
def ifInterSystemPingPong (t : HandoverReportType) : Bool := t == .interSystemPingPong

/-- `ifSCGBearerOption`. -/
@[req "REQ-36423-9.1.3.1-001"]
def ifScgBearerOption (splitBearer : Bool) : Bool := !splitBearer

/-! ## IE conditions of clause 9.2 -/

/-- The duplexing mode of a cell. -/
inductive Duplex where
  | fdd
  | tdd
  deriving DecidableEq, Repr

/-- Mandatory for TDD and not present for FDD. -/
@[req "REQ-36423-9.2.50-001"]
def prachFieldOk (d : Duplex) (present : Bool) : Bool := present == (d == .tdd)

/-- The values of `M6 Links to log`. -/
inductive Links where
  | uplink
  | downlink
  | both
  deriving DecidableEq, Repr

/-- `ifUL`. -/
@[req "REQ-36423-9.2.87-001"]
def ifUl (l : Links) : Bool := l == .uplink || l == .both

end FiveGLean.TS36423.Ies
