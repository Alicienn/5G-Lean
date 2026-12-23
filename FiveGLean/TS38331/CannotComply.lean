/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.8.2: a reconfiguration the UE cannot comply with

The previous configuration stays in use and the recovery action depends on the
signalling radio bearer and on the security state.
-/

namespace FiveGLean.TS38331.CannotComply

open FiveGLean.Spec

inductive Received where
  | srb1
  | srb3
  | otherRat
  deriving Repr, DecidableEq

structure Situation where
  received : Received
  /-- As part of conditional reconfiguration or of an LTM configuration. -/
  deferred : Bool := false
  mcgSuspended : Bool := false
  securityActivated : Bool := true
  /-- SRB2 and a DRB or MRB (for IAB and NCR, SRB2) are set up. -/
  bearersSetUp : Bool := true
  deriving Repr, DecidableEq

inductive Keep where
  /-- The configuration used when the inability was detected. -/
  | atDetection
  /-- The configuration used before the reception of the message. -/
  | beforeReception
  deriving Repr, DecidableEq

inductive Action where
  | scgFailureInformation
  | reestablish
  | idle (cause : String)
  | otherRatProcedure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.8.2-009" "REQ-38331-5.3.5.8.2-010" "REQ-38331-5.3.5.8.2-013"
  "REQ-38331-5.3.5.8.2-014"]
def keep (s : Situation) : Keep := if s.deferred then .atDetection else .beforeReception

@[req "REQ-38331-5.3.5.8.2-011" "REQ-38331-5.3.5.8.2-012"]
def onSrb3 (s : Situation) : Action :=
  if s.mcgSuspended then .reestablish else .scgFailureInformation

@[req "REQ-38331-5.3.5.8.2-015" "REQ-38331-5.3.5.8.2-016" "REQ-38331-5.3.5.8.2-017"]
def onSrb1 (s : Situation) : Action :=
  if !s.securityActivated then .idle "other"
  else if !s.bearersSetUp then .idle "RRC connection failure"
  else .reestablish

@[req "REQ-38331-5.3.5.8.2-018"]
def action (s : Situation) : Action :=
  match s.received with
  | .srb1 => onSrb1 s
  | .srb3 => onSrb3 s
  | .otherRat => .otherRatProcedure

/-- Without AS security the UE never tries to re-establish. -/
theorem no_reestablishment_without_security (s : Situation) (h : s.securityActivated = false) :
    onSrb1 s ≠ .reestablish := by
  simp [onSrb1, h]

/-! ## Examples -/

#guard action { received := .srb3 } = .scgFailureInformation
#guard action { received := .srb1, bearersSetUp := false } = .idle "RRC connection failure"

end FiveGLean.TS38331.CannotComply
