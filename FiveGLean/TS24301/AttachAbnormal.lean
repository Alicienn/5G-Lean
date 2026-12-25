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
def attachStartedWhenBarred (wbS1 nbS1 exceptionalEvent : Bool) : Bool :=
  (nbS1 && exceptionalEvent) || !(wbS1 || nbS1)

/-- Whether the attach is started when access is barred for "originating signalling": not in WB-S1
mode, and in NB-S1 mode only for an exceptional event. `none`: these sentences do not apply. -/
@[req "REQ-24301-5.5.1.2.6-001" "REQ-24301-5.5.1.2.6-002" "REQ-24301-5.5.1.2.6-003"]
def attachStartedOriginatingBarred (barredForOriginatingSignalling wbS1 nbS1 exceptionalEvent : Bool) :
    Option Bool :=
  if barredForOriginatingSignalling && (wbS1 || nbS1) then
    some (attachStartedWhenBarred wbS1 nbS1 exceptionalEvent)
  else none

/-- ACDC: the attach starts when access class barring applies and ACDC is applicable, when a
request with a higher category than the barred one arrives, or when a categorized request follows a
barred uncategorized one. -/
@[req "REQ-24301-5.5.1.2.6-006"]
def attachStartedAcdc (ueAcdc acdcApplicable higherCategory categorizedAfterUncategorized : Bool) : Bool :=
  ueAcdc && (acdcApplicable || higherCategory || categorizedAfterUncategorized)

/-- What bars the access that ACDC can lift. -/
inductive AcdcBarring where
  | originatingSignallingByAccessClass
  | acdcCategory
  | uncategorizedByAcdc
  deriving DecidableEq, Repr

/-- What the request from the upper layers is, relative to the barring. -/
inductive AcdcRequest where
  | acdcApplicable
  | higherCategory
  | categorized
  deriving DecidableEq, Repr

/-- A UE supporting ACDC starts the attach although access is barred: under access class barring
for "originating signalling" for a request ACDC is applicable to, and under a barred ACDC category
for a request of a higher category. -/
@[req "REQ-24301-5.5.1.2.6-004" "REQ-24301-5.5.1.2.6-005"]
def attachStartedDespiteBarring (ueAcdc : Bool) (barring : AcdcBarring) (request : AcdcRequest) :
    Bool :=
  match barring, request with
  | .originatingSignallingByAccessClass, .acdcApplicable => ueAcdc
  | .acdcCategory, .higherCategory => ueAcdc
  | .uncategorizedByAcdc, .categorized => ueAcdc
  | _, _ => false

/-- The timer started after a failed attempt of case aa, with its duration. -/
inductive RetryTimer where
  | t3411 (duration : Nat)
  | t3402 (duration : Nat)
  deriving DecidableEq, Repr

/-- What case aa leaves behind: the timer started, the implementation specific attempt counter
and the attach attempt counter. -/
structure CaseAaOutcome where
  timer : Option RetryTimer
  implCounter : Nat
  attachCounter : Nat
  deriving DecidableEq, Repr

/-- Case aa: the implementation specific counter is incremented first. -/
def caseAaRetry (implCounter attachCounter maxMinRetry minRetryTimer maxRetryTimer : Nat) :
    CaseAaOutcome :=
  let n := implCounter + 1
  if n < maxMinRetry then ⟨some (.t3411 minRetryTimer), n, attachCounter⟩
  else if n == maxMinRetry then ⟨some (.t3402 maxRetryTimer), n, 5⟩
  else ⟨none, n, attachCounter⟩

/-- Case aa applies to a failure to establish the RRC connection of a UE in its home country or an
EHPLMN, for a request that is not for emergency services, when the UE supports CustomLLFailureRetry
and the leaf is present. Only then are the retry counter and timers of this case used. -/
@[req "REQ-24301-5.5.1.2.6-007" "REQ-24301-5.5.1.2.6-008" "REQ-24301-5.5.1.2.6-009"]
def caseAa (rrcEstablishmentFailed inHomeCountryOrEhplmn forEmergencyServices
    supportsCustomLLFailureRetry leafPresent : Bool)
    (implCounter attachCounter maxMinRetry minRetryTimer maxRetryTimer : Nat) :
    Option CaseAaOutcome :=
  if rrcEstablishmentFailed && inHomeCountryOrEhplmn && !forEmergencyServices &&
      supportsCustomLLFailureRetry && leafPresent then
    some (caseAaRetry implCounter attachCounter maxMinRetry minRetryTimer maxRetryTimer)
  else none

/-- EMM cause #19: the attach counter may be set to 5 for a UE without low priority configuration
when the ESM cause is not #54. -/
@[req "REQ-24301-5.5.1.2.6-015"]
def mayCounterTo5ForCause19 (cause : Nat) (lowPriority : Bool) (esmCause : Nat) : Bool :=
  cause == 19 && !lowPriority && esmCause != 54

/-- A retransmission towards a different APN may stop T3411 or T3402. -/
def mayStopTimersForOtherApn (needsOtherApn : Bool) : Bool := needsOtherApn

/-- An emergency handover attach stops T3411 and T3402. -/
def stopsTimersForEmergencyHandover (requestTypeHandover : Bool) : Bool := requestTypeHandover

/-- EMM causes #95, #96, #97, #99 and #111 set the counter to 5, unless the attach is for
emergency bearer services or initiates a PDN connection for them with an attach type other than
"EPS emergency attach". -/
@[req "REQ-24301-5.5.1.2.6-018"]
def counterTo5ForCause (cause : Nat)
    (attachForEmergencyBearerServices initiatesEmergencyPdnWithOtherAttachType : Bool) : Bool :=
  !attachForEmergencyBearerServices && !initiatesEmergencyPdnWithOtherAttachType &&
    [95, 96, 97, 99, 111].contains cause

/-- The re-initiated attach, with the GUTI it uses. -/
structure Reinitiation where
  guti : Option Nat
  deriving DecidableEq, Repr

/-- A cell change into a new tracking area before the attach procedure is completed, that is,
before ATTACH COMPLETE is sent (even after ATTACH ACCEPT was received), aborts the procedure and
re-initiates it, with the GUTI allocated during the procedure if there is one. -/
@[req "REQ-24301-5.5.1.2.6-020" "REQ-24301-5.5.1.2.6-021" "REQ-24301-5.5.1.2.6-022"]
def onTaChange (completeSent : Bool) (allocatedGuti previousGuti : Option Nat) :
    Option Reinitiation :=
  if completeSent then none else some ⟨allocatedGuti.or previousGuti⟩

/-- Network detach during EMM-REGISTERED-INITIATED. -/
inductive DetachCollision where
  | detachProgressedAttachAborted
  | detachProgressedReleaseLocallyThenReattach
  | detachIgnored
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.2.6-025" "REQ-24301-5.5.1.2.6-026" "REQ-24301-5.5.1.2.6-027"]
def detachDuringAttach (reattachRequired : Bool) (cause : Option Nat) : DetachCollision :=
  if reattachRequired then .detachProgressedReleaseLocallyThenReattach
  else match cause with
       | none => .detachProgressedAttachAborted
       | some 2 => .detachIgnored
       | some _ => .detachProgressedAttachAborted

/-- How a failed transmission of ATTACH COMPLETE is handled. -/
inductive CompleteFailure where
  | restartAttach
  | implementationSpecificRerun (esmNotified : Bool)
  deriving DecidableEq, Repr

/-- Transmission failure of ATTACH COMPLETE: restart when the current TAI is not in the TAI list. -/
@[req "REQ-24301-5.5.1.2.6-029"]
def onCompleteTransmissionFailure (taiInList : Bool) : CompleteFailure :=
  if taiInList then .implementationSpecificRerun true else .restartAttach

/-- What the UE sends when its ESM sublayer does not accept the default bearer request. -/
inductive DefaultBearerAnswer where
  | attachCompleteWithBearerReject
  | detachRequest
  deriving DecidableEq, Repr

/-- The permitted answers: only a detach when EMM-REGISTERED without PDN connection is not
supported by the UE and the MME; otherwise ATTACH COMPLETE with the reject, or a detach. -/
@[req "REQ-24301-5.5.1.2.6-030" "REQ-24301-5.5.1.2.6-031"]
def esmFailureAction (emmRegWithoutPdn : Bool) : List DefaultBearerAnswer :=
  if emmRegWithoutPdn then [.attachCompleteWithBearerReject, .detachRequest] else [.detachRequest]

/-- NO-CELL-AVAILABLE after the abort. -/
def abortEntersNoCellAvailable (aborted : Bool) : Bool := aborted

/-- The effect of an "Extended wait time": the value T3346 is started with, if it is, and the
attach attempt counter afterwards. -/
structure ExtendedWait where
  t3346 : Option Nat
  attachCounter : Nat
  deriving DecidableEq, Repr

/-- "Extended wait time": T3346 starts with it and the counter resets when the request had the
low priority indicator, or in NB-S1 mode for a UE not configured for AC11 to 15; else it is
ignored. -/
@[req "REQ-24301-5.5.1.2.6-033" "REQ-24301-5.5.1.2.6-034" "REQ-24301-5.5.1.2.6-035"]
def extendedWaitUsed (lowPriorityIndicator nbS1 ac1115 : Bool) (waitTime attachCounter : Nat) :
    ExtendedWait :=
  if lowPriorityIndicator || (nbS1 && !ac1115) then ⟨some waitTime, 0⟩ else ⟨none, attachCounter⟩

/-- While T3346 runs the attach is not started unless the UE uses AC11 to 15, needs emergency
bearer services, reports exception data (allowed and with T3346 not started for exception data),
or attaches without low priority after a low priority rejection. -/

@[req "REQ-24301-5.5.1.2.6-043" "REQ-24301-5.5.1.2.6-044"]
def mayStartWhileT3346Basic (t3346Running ac1115 emergency : Bool) : Bool :=
  !t3346Running || ac1115 || emergency

@[req "REQ-24301-5.5.1.2.6-045" "REQ-24301-5.5.1.2.6-046" "REQ-24301-5.5.1.2.6-047" "REQ-24301-5.5.1.2.6-048"]
def mayStartWhileT3346Other (t3346Running nbS1ExceptionData allowedExceptionData
    t3346NotForExceptionData attachWithoutLowPriority t3346FromLowPriorityRequest : Bool) : Bool :=
  !t3346Running ||
  (nbS1ExceptionData && allowedExceptionData && t3346NotForExceptionData) ||
    (attachWithoutLowPriority && t3346FromLowPriorityRequest)

/-- While T3346 runs the attach is not started unless one of the exceptions applies. -/
@[req "REQ-24301-5.5.1.2.6-042"]
def mayStartWhileT3346 (t3346Running ac1115 emergency nbS1ExceptionData allowedExceptionData
    t3346NotForExceptionData attachWithoutLowPriority t3346FromLowPriorityRequest : Bool) : Bool :=
  mayStartWhileT3346Basic t3346Running ac1115 emergency ||
    mayStartWhileT3346Other t3346Running nbS1ExceptionData allowedExceptionData
      t3346NotForExceptionData attachWithoutLowPriority t3346FromLowPriorityRequest

/-- With EMM-REGISTERED without PDN connection and a dummy message, an accept combined with a PDN
connectivity reject is answered with ATTACH COMPLETE and a dummy message. -/
@[req "REQ-24301-5.5.1.2.6-050"]
def completeWithDummy (emmRegWithoutPdn dummyIncluded pdnReject : Bool) : Bool :=
  emmRegWithoutPdn && dummyIncluded && pdnReject

/-- While T3447 is running the attach is not started unless AC11 to 15,
emergency bearer services, or an attach without PDN connection request. -/
@[req "REQ-24301-5.5.1.2.6-051" "REQ-24301-5.5.1.2.6-052" "REQ-24301-5.5.1.2.6-053" "REQ-24301-5.5.1.2.6-054"]
def mayStartWhileRestricted (t3447Running ac1115 emergency withoutPdnRequest : Bool) : Bool :=
  !t3447Running || ac1115 || emergency || withoutPdnRequest

/-- The attach counter is incremented for the listed cases unless it is already 5 or the request
is for emergency services. `extendedWaitApplied` holds in cases l and la when the extended wait
time is not ignored; it is false in the cases that carry no extended wait time. -/
@[req "REQ-24301-5.5.1.2.6-056"]
def attachCounterIncrement (counter : Nat) (emergencyAttach extendedWaitApplied : Bool) : Nat :=
  if emergencyAttach || extendedWaitApplied || counter ≥ 5 then counter else counter + 1

/-- When T3411 expires the attach is restarted if the ESM sublayer still requires it. -/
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

/-- Whether the attempt to select GERAN, UTRAN or NG-RAN is mandatory. -/
inductive RatSelection where
  | shallAttempt
  | mayAttempt
  deriving DecidableEq, Repr

/-- Radio access technology selection after five failures: mandatory except for case aa, where it
is optional; E-UTRA may be disabled on GERAN or UTRAN, and not on NG-RAN when "No E-UTRA Disabling
In 5GS" is enabled. -/
@[req "REQ-24301-5.5.1.2.6-061" "REQ-24301-5.5.1.2.6-062"]
def selectsOtherRat (caseAa : Bool) : RatSelection :=
  if caseAa then .mayAttempt else .shallAttempt

@[req "REQ-24301-5.5.1.2.6-063" "REQ-24301-5.5.1.2.6-064"]
def mayDisableEutra (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  selectsGeranUtran || (selectsNgRan && !noDisablingIn5gs)

end FiveGLean.TS24301.AttachAbnormal
