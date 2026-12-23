/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.TS36413.Basic

/-!
# The source eNB of an S1 handover (clauses 8.3.3.3, 8.4.1, 8.4.5)

A machine over the events the source eNB sees: it starts the preparation (timer TS1RELOCprep),
receives the HANDOVER COMMAND (timer TS1RELOCOverall), cancels, ignores what arrives after a
cancel, and handles E-RAB management procedures that the MME starts meanwhile.
-/

namespace FiveGLean.TS36413

/-- The state of the handover at the source eNB. -/
inductive SrcState where
  /-- The UE is served; `blockedCsg` are CSG Ids towards which handover is prevented. -/
  | serving (blockedCsg : List Nat)
  /-- HANDOVER REQUIRED sent, TS1RELOCprep running. -/
  | preparing (csg : Option Nat) (integrityRequired : Bool) (blockedCsg : List Nat)
  /-- HANDOVER CANCEL sent, waiting for the acknowledgement. -/
  | cancelling (blockedCsg : List Nat)
  /-- HANDOVER COMMAND received, TS1RELOCOverall running. -/
  | executing (blockedCsg : List Nat)
  | done
  deriving DecidableEq, Repr

/-- The events. -/
inductive SrcInput where
  /-- The eNB decides to hand over, with a cause, a CSG target and whether some E-RABs require
  user plane integrity protection. -/
  | decide (cause : Cause) (csg : Option Nat) (integrityRequired : Bool)
  /-- HANDOVER COMMAND; `securityResult` when the target container carries the Security
  Result. -/
  | command (securityResult : Bool)
  | preparationFailure (preventCsg : Bool)
  | prepExpiry
  | cancelAcknowledge
  /-- The expected HANDOVER CANCEL ACKNOWLEDGE is missing. -/
  | cancelAcknowledgeMissing
  /-- An MME initiated E-RAB Management procedure; `cancelFirst`: the eNB's choice. -/
  | erabManagement (cancelFirst : Bool)
  | releaseCommand
  | overallExpiry
  | ueReturns
  deriving DecidableEq, Repr

/-- What the source eNB does. -/
inductive SrcOutput where
  | handoverRequired (cause : Cause) (sourceContainer : Bool)
  | startPrep
  | stopPrep
  | startOverall
  | stopOverall
  | executeHandover
  | handoverCancel (cause : Cause)
  | proceedErabManagement
  | terminateErabManagement (cause : Cause)
  | requestContextRelease
  | releaseContext
  | ignored
  deriving DecidableEq, Repr

/-- One step of the source eNB. -/
def srcStep : SrcState → SrcInput → SrcState × List SrcOutput
  | .serving b, .decide cause csg integrity =>
    if csg.any b.contains then (.serving b, [.ignored])
    else (.preparing csg integrity b, [.handoverRequired cause true, .startPrep])
  | .preparing _ integrity b, .command res =>
    if integrity && !res then
      (.cancelling b, [.stopPrep, .handoverCancel .handoverCancelled])
    else (.executing b, [.stopPrep, .startOverall, .executeHandover])
  | .preparing csg _ b, .preparationFailure prevent =>
    (.serving (if prevent then b ++ csg.toList else b), [.stopPrep])
  | .preparing _ _ b, .prepExpiry => (.cancelling b, [.handoverCancel .tS1relocPrepExpiry])
  | .preparing _ i b, .erabManagement false =>
    (.preparing none i b, [.terminateErabManagement .s1IntraSystemHandoverTriggered])
  | .preparing _ _ b, .erabManagement true =>
    (.cancelling b, [.stopPrep, .handoverCancel .handoverCancelled, .proceedErabManagement])
  | .cancelling b, .cancelAcknowledge => (.serving b, [])
  | .cancelling b, .cancelAcknowledgeMissing => (.serving b, [])
  | .cancelling b, .erabManagement _ => (.cancelling b, [.proceedErabManagement])
  | .executing _, .releaseCommand => (.done, [.stopOverall, .releaseContext])
  | .executing b, .overallExpiry => (.executing b, [.requestContextRelease])
  | .executing b, .ueReturns => (.serving b, [.stopOverall])
  | .serving b, .erabManagement _ => (.serving b, [.proceedErabManagement])
  | s, _ => (s, [.ignored])

/-- The source eNB as a machine. -/
def srcMachine : Core.Machine SrcState SrcInput SrcOutput where
  init := .serving []
  step := srcStep

/-- HANDOVER REQUIRED carries a cause and the Source to Target Transparent Container, and
starts TS1RELOCprep. -/
@[req "REQ-36413-8.4.1.2-001" "REQ-36413-8.4.1.2-002"]
theorem required_starts_prep (b : List Nat) (c : Cause) (csg : Option Nat) (i : Bool)
    (h : csg.any b.contains = false) :
    srcStep (.serving b) (.decide c csg i) =
      (.preparing csg i b, [.handoverRequired c true, .startPrep]) := by
  simp [srcStep, h]

/-- The HANDOVER COMMAND stops TS1RELOCprep and starts TS1RELOCOverall. -/
@[req "REQ-36413-8.4.1.2-009"]
theorem command_switches_timers (c : Option Nat) (i res : Bool) (b : List Nat)
    (h : i = false ∨ res = true) :
    srcStep (.preparing c i b) (.command res) =
      (.executing b, [.stopPrep, .startOverall, .executeHandover]) := by
  rcases h with h | h <;> simp [srcStep, h]

/-- Without the Security Result for E-RABs that require integrity protection the source eNB
cancels the handover. -/
@[req "REQ-36413-8.4.1.2-059"]
theorem missing_security_result_cancels (c : Option Nat) (b : List Nat) :
    srcStep (.preparing c true b) (.command false) =
      (.cancelling b, [.stopPrep, .handoverCancel .handoverCancelled]) := rfl

/-- A HANDOVER COMMAND or PREPARATION FAILURE received after the cancel was initiated is
ignored. -/
@[req "REQ-36413-8.4.1.3-004"]
theorem late_answers_ignored (b : List Nat) (res p : Bool) :
    srcStep (.cancelling b) (.command res) = (.cancelling b, [.ignored]) ∧
      srcStep (.cancelling b) (.preparationFailure p) = (.cancelling b, [.ignored]) :=
  ⟨rfl, rfl⟩

/-- A missing response before TS1RELOCprep expires: the preparation is cancelled with the
corresponding cause. -/
@[req "REQ-36413-8.4.1.3-003" "REQ-36413-8.4.5.2-001"]
theorem prep_expiry_cancels (c : Option Nat) (i : Bool) (b : List Nat) :
    srcStep (.preparing c i b) .prepExpiry =
      (.cancelling b, [.handoverCancel .tS1relocPrepExpiry]) := rfl

/-- A missing HANDOVER CANCEL ACKNOWLEDGE ends the cancellation successfully. -/
@[req "REQ-36413-8.4.5.4-001"]
theorem missing_ack_ends_cancel (b : List Nat) :
    srcStep (.cancelling b) .cancelAcknowledgeMissing =
      srcStep (.cancelling b) .cancelAcknowledge := rfl

/-- After a PREPARATION FAILURE for a CSG target, the eNB may prevent handover of this UE to
that CSG. -/
@[req "REQ-36413-8.4.1.3-002"]
theorem prevented_csg (c : Nat) (b : List Nat) (cause : Cause) (i : Bool) :
    srcStep (srcStep (.preparing (some c) i b) (.preparationFailure true)).1
      (.decide cause (some c) i) = (.serving (b ++ [c]), [.ignored]) := by
  simp [srcStep]

/-- An E-RAB Management procedure during the preparation: either cancel the handover and then
continue the procedure, or terminate it with a handover cause and go on with the handover. -/
@[req "REQ-36413-8.4.1.2-055" "REQ-36413-8.4.1.2-056"
  "REQ-36413-8.4.1.2-057" "REQ-36413-8.4.1.2-058"]
theorem erab_management_during_prep (c : Option Nat) (i : Bool) (b : List Nat) (cf : Bool) :
    (srcStep (.preparing c i b) (.erabManagement cf)).2 =
      if cf then [.stopPrep, .handoverCancel .handoverCancelled, .proceedErabManagement]
      else [.terminateErabManagement .s1IntraSystemHandoverTriggered] := by
  cases cf <;> rfl

/-- Release not initiated before TS1RELOCOverall expires: the eNB asks the MME to release the UE
context. -/
@[req "REQ-36413-8.3.3.3-001"]
theorem overall_expiry_requests_release (b : List Nat) :
    srcStep (.executing b) .overallExpiry = (.executing b, [.requestContextRelease]) := rfl

/-- The UE returns before the release or the expiry: TS1RELOCOverall stops and the eNB keeps
serving the UE. -/
@[req "REQ-36413-8.3.3.3-002"]
theorem ue_returns_keeps_serving (b : List Nat) :
    srcStep (.executing b) .ueReturns = (.serving b, [.stopOverall]) := rfl

/-- The HANDOVER COMMAND is obeyed only while a preparation is outstanding. -/
theorem execute_only_when_preparing (s : SrcState) (res : Bool)
    (h : SrcOutput.executeHandover ∈ (srcStep s (.command res)).2) :
    ∃ c i b, s = .preparing c i b := by
  cases s <;> simp [srcStep] at h
  exact ⟨_, _, _, rfl⟩

/-- The source eNB may try the handover again for the E-RABs that do not require integrity
protection. -/
@[req "REQ-36413-8.4.1.2-060"]
def retryErabs (erabs : List (ErabId × Bool)) : List ErabId :=
  (erabs.filter fun e => !e.2).map (·.1)

end FiveGLean.TS36413
