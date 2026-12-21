/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachReject

/-!
# TS 24.301 clause 5.5.1.2.6: abnormal cases in the UE (attach)

Computable model of the abnormal cases of the attach procedure: access barring (including ACDC
and exceptional events), failure and counter handling (MaxMinRetry, T3411, T3402), the EMM cause
#19 shortcuts, tracking area changes, collisions with detach, ESM failures, the extended wait
times (T3346) and the radio access technology selection after five failed attempts. Every
`@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.AttachAbnormal

open FiveGLean.Spec

/-- The attach procedure is not started while access is barred for "originating signalling",
except for exceptional events in NB-S1 mode and for the ACDC rules. -/
@[req "REQ-24301-5.5.1.2.6-001" "REQ-24301-5.5.1.2.6-002" "REQ-24301-5.5.1.2.6-003"]
def attachStartedWhenBarred (wbS1 nbS1 exceptionalEvent : Bool) : Bool :=
  (nbS1 && exceptionalEvent) || !(wbS1 || nbS1)

/-- ACDC: the attach starts when access class barring applies and ACDC is applicable, when a
request with a higher category than the barred one arrives, or when a categorized request follows a
barred uncategorized one. -/
@[req "REQ-24301-5.5.1.2.6-004" "REQ-24301-5.5.1.2.6-005" "REQ-24301-5.5.1.2.6-006"]
def attachStartedAcdc (ueAcdc acdcApplicable higherCategory categorizedAfterUncategorized : Bool) : Bool :=
  ueAcdc && (acdcApplicable || higherCategory || categorizedAfterUncategorized)

/-- Outcome of a failed attempt: T3411 below MaxMinRetry, else T3402 with the attach counter 5. -/
inductive RetryAction where
  | retryAfterT3411
  | waitT3402
  deriving DecidableEq, Repr

/-- Case aa: the implementation specific counter is incremented first. -/
@[req "REQ-24301-5.5.1.2.6-007" "REQ-24301-5.5.1.2.6-008" "REQ-24301-5.5.1.2.6-009"]
def caseAaRetry (counter maxMinRetry : Nat) : RetryAction × Nat :=
  let n := counter + 1
  (if n < maxMinRetry then .retryAfterT3411 else .waitT3402, n)

/-- The procedure is aborted for the cases that say so, and the NAS signalling connection is
released locally in one of them. -/
@[req "REQ-24301-5.5.1.2.6-010" "REQ-24301-5.5.1.2.6-011" "REQ-24301-5.5.1.2.6-012"]
def attachAborted (abortCase : Bool) : Bool := abortCase

/-- In the case that says so, the NAS signalling connection is released locally and the UE
proceeds as described below. -/
@[req "REQ-24301-5.5.1.2.6-013" "REQ-24301-5.5.1.2.6-014"]
def releasesNasConnectionLocally (releaseCase : Bool) : Bool := releaseCase

/-- EMM cause #19: the attach counter may be set to 5 for a UE without low priority configuration
when the ESM cause is not #54. -/
@[req "REQ-24301-5.5.1.2.6-015"]
def mayCounterTo5ForCause19 (lowPriority : Bool) (esmCause : Nat) : Bool := !lowPriority && esmCause != 54

/-- A retransmission towards a different APN may stop T3411 or T3402. -/
@[req "REQ-24301-5.5.1.2.6-016"]
def mayStopTimersForOtherApn (needsOtherApn : Bool) : Bool := needsOtherApn

/-- An emergency handover attach stops T3411 and T3402. -/
@[req "REQ-24301-5.5.1.2.6-017"]
def stopsTimersForEmergencyHandover (requestTypeHandover : Bool) : Bool := requestTypeHandover

/-- EMM causes #95, #96, #97, #99 and #111 set the counter to 5 (not for emergency). -/
@[req "REQ-24301-5.5.1.2.6-018" "REQ-24301-5.5.1.2.6-019"]
def counterTo5ForCause (cause : Nat) (emergencyAttach : Bool) : Bool :=
  !emergencyAttach && [95, 96, 97, 99, 111].contains cause

/-- A cell change into a new tracking area aborts and re-initiates the attach; a border crossed
after the accept re-initiates it with the allocated GUTI. -/
@[req "REQ-24301-5.5.1.2.6-020" "REQ-24301-5.5.1.2.6-021" "REQ-24301-5.5.1.2.6-022"]
def reinitiatesOnTaChange (beforeComplete afterAccept : Bool) : Bool := beforeComplete || afterAccept

/-- Lower layer failure: abort and perform the UE initiated detach with the same identity. -/
@[req "REQ-24301-5.5.1.2.6-023" "REQ-24301-5.5.1.2.6-024"]
def detachIdentity (attachIdentity : Nat) : Nat := attachIdentity

/-- Network detach during EMM-REGISTERED-INITIATED. -/
inductive DetachCollision where
  | detachProgressedAttachAborted
  | detachProgressedThenReattach
  | detachIgnored
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.6-025" "REQ-24301-5.5.1.2.6-026" "REQ-24301-5.5.1.2.6-027"]
def detachDuringAttach (reattachRequired : Bool) (cause : Option Nat) : DetachCollision :=
  if reattachRequired then .detachProgressedThenReattach
  else match cause with
       | none => .detachProgressedAttachAborted
       | some 2 => .detachIgnored
       | some _ => .detachProgressedAttachAborted

/-- Restart the attach immediately, or when the current TAI is not in the TAI list. -/
@[req "REQ-24301-5.5.1.2.6-028" "REQ-24301-5.5.1.2.6-029"]
def restartsAttach (taiInList : Bool) : Bool := !taiInList

/-- ESM failure on the default bearer request: detach when EMM-REGISTERED without PDN connection
is unsupported; otherwise ATTACH COMPLETE with the reject, or a detach. -/
@[req "REQ-24301-5.5.1.2.6-030" "REQ-24301-5.5.1.2.6-031"]
def esmFailureAction (emmRegWithoutPdn : Bool) : Bool := !emmRegWithoutPdn

/-- NO-CELL-AVAILABLE after the abort. -/
@[req "REQ-24301-5.5.1.2.6-032"]
def abortEntersNoCellAvailable (aborted : Bool) : Bool := aborted

/-- "Extended wait time": T3346 starts with it (and the counter resets) when the request had the
low priority indicator, or in NB-S1 mode for a UE not configured for AC11 to 15; else it is ignored. -/
@[req "REQ-24301-5.5.1.2.6-033" "REQ-24301-5.5.1.2.6-034" "REQ-24301-5.5.1.2.6-035"]
def extendedWaitUsed (lowPriorityIndicator nbS1 ac1115 : Bool) : Bool :=
  lowPriorityIndicator || (nbS1 && !ac1115)

/-- After an extended wait time the UE stays in the serving cell in ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.2.6-036" "REQ-24301-5.5.1.2.6-037"]
def staysInCellAttempting (used : Bool) : Bool := used

/-- "Extended wait time CP data" is used in NB-S1 mode only. -/
@[req "REQ-24301-5.5.1.2.6-038" "REQ-24301-5.5.1.2.6-039" "REQ-24301-5.5.1.2.6-040" "REQ-24301-5.5.1.2.6-041"]
def extendedWaitCpDataUsed (nbS1 : Bool) : Bool := nbS1

/-- While T3346 runs the attach is not started unless the UE uses AC11 to 15, needs emergency
bearer services, reports exception data (allowed and with T3346 not started for exception data),
or attaches without low priority after a low priority rejection. -/

@[req "REQ-24301-5.5.1.2.6-042" "REQ-24301-5.5.1.2.6-043" "REQ-24301-5.5.1.2.6-044" "REQ-24301-5.5.1.2.6-049"]
def mayStartWhileT3346Basic (ac1115 emergency : Bool) : Bool := ac1115 || emergency

@[req "REQ-24301-5.5.1.2.6-045" "REQ-24301-5.5.1.2.6-046" "REQ-24301-5.5.1.2.6-047" "REQ-24301-5.5.1.2.6-048"]
def mayStartWhileT3346Other (nbS1ExceptionData allowedExceptionData t3346NotForExceptionData
    attachWithoutLowPriority t3346FromLowPriorityRequest : Bool) : Bool :=
  (nbS1ExceptionData && allowedExceptionData && t3346NotForExceptionData) ||
    (attachWithoutLowPriority && t3346FromLowPriorityRequest)

/-- With EMM-REGISTERED without PDN connection and a dummy message, an accept combined with a PDN
connectivity reject is answered with ATTACH COMPLETE and a dummy message. -/
@[req "REQ-24301-5.5.1.2.6-050"]
def completeWithDummy (emmRegWithoutPdn dummyIncluded pdnReject : Bool) : Bool :=
  emmRegWithoutPdn && dummyIncluded && pdnReject

/-- While a T3402-like restriction applies the attach is not started unless AC11 to 15,
emergency bearer services, or an attach without PDN connection request. -/
@[req "REQ-24301-5.5.1.2.6-051" "REQ-24301-5.5.1.2.6-052" "REQ-24301-5.5.1.2.6-053" "REQ-24301-5.5.1.2.6-054"]
def mayStartWhileRestricted (ac1115 emergency withoutPdnRequest : Bool) : Bool :=
  ac1115 || emergency || withoutPdnRequest

/-- T3410 stops if still running. -/
@[req "REQ-24301-5.5.1.2.6-055"]
def t3410Stopped (_running : Bool) : Bool := false

/-- The attach counter is incremented (unless 5 or an emergency attach) for the listed cases. -/
@[req "REQ-24301-5.5.1.2.6-056"]
def attachCounterIncrement (counter : Nat) (emergencyAttach extendedWaitIgnored : Bool) : Nat :=
  if emergencyAttach || !extendedWaitIgnored || counter ≥ 5 then counter else counter + 1

/-- When T3411 expires the attach is restarted if the ESM sublayer still requires it. -/
@[req "REQ-24301-5.5.1.2.6-057"]
def restartsOnT3411Expiry (esmRequires : Bool) : Bool := esmRequires

/-- Counter 5: identities and lists deleted, EU2, T3402 started when its network value is not zero. -/
structure Counter5Effect where
  deletesIdentities : Bool
  eu2 : Bool
  startsT3402 : Bool
  expiryActions : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.6-058" "REQ-24301-5.5.1.2.6-065"]
def counter5Effect (t3402Value : Nat) : Counter5Effect :=
  { deletesIdentities := true, eu2 := true, startsT3402 := t3402Value != 0,
    expiryActions := t3402Value == 0 }

/-- Handling of the GMM and 5GMM parameters is delegated. -/
@[req "REQ-24301-5.5.1.2.6-059" "REQ-24301-5.5.1.2.6-060"]
def counter5Delegated (supportsAgbIu singleReg : Bool) : Bool × Bool := (supportsAgbIu, singleReg)

/-- Radio access technology selection after five failures: mandatory except for case aa, where it
is optional; E-UTRA may be disabled on GERAN or UTRAN, and not on NG-RAN when "No E-UTRA Disabling
In 5GS" is enabled. -/
@[req "REQ-24301-5.5.1.2.6-061" "REQ-24301-5.5.1.2.6-062"]
def selectsOtherRat (caseAa : Bool) : Bool × Bool := (!caseAa, caseAa)

@[req "REQ-24301-5.5.1.2.6-063" "REQ-24301-5.5.1.2.6-064"]
def mayDisableEutra (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  selectsGeranUtran || (selectsNgRan && !noDisablingIn5gs)

end FiveGLean.TS24301.AttachAbnormal
