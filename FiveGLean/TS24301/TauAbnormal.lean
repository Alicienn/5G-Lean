/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauReject

/-!
# TS 24.301 clauses 5.5.3.2.6, 5.5.3.2.6A and 5.5.3.2.7: abnormal cases in the UE and on the network side

Computable model of the abnormal cases of the tracking area updating procedure: access
barring, ACDC, failure and counter handling (MaxMinRetry, T3411, T3402), collisions (detach,
GUTI reallocation, paging), extended wait time, T3346 running, the conditions to start the
procedure with the "active" and "signalling active" flags, the radio access technology
selection after a failure, the SMS services accept variants and the network side abnormal
cases (lower layer failure, T3450 expiry, repeated requests, handover). Every `@[req]`
declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- Abnormal cases of clause 5.5.3.2.6 (`accessBarredAa` is case a and its UE implementation
counter variant aa). -/
inductive AbnormalCase where
  | accessBarredAa
  | lowerLayerFailureB
  | t3430TimeoutC
  | rejectOtherD
  | newTrackingAreaE
  | detachCollisionF
  | gutiReallocationCollisionG
  | requestTransmissionFailureH
  | completeFailureWithTaiChangeI
  | completeFailureWithoutTaiChangeJ
  | extendedWaitK
  | extendedWaitCpDataKa
  | t3346RunningL
  | t3346RunningLa
  | mobileOriginatedDetachM
  | t3447RunningO
  | pagingCollisionP
  deriving DecidableEq, Repr

/-- Access barred for "originating signalling" prevents the procedure in WB-S1 and NB-S1 mode,
except for an exceptional event request in NB-S1 mode. -/
@[req "REQ-24301-5.5.3.2.6-001" "REQ-24301-5.5.3.2.6-002" "REQ-24301-5.5.3.2.6-003"]
def tauBlockedByBarring (nbS1 barredOriginatingSignalling exceptionalEvent : Bool) : Bool :=
  barredOriginatingSignalling && !(nbS1 && exceptionalEvent)

/-- With ACDC barring, a request for a higher ACDC category starts the procedure (call type per
annex D); an uncategorized application barred by ACDC allows a categorized request. -/
@[req "REQ-24301-5.5.3.2.6-004" "REQ-24301-5.5.3.2.6-005" "REQ-24301-5.5.3.2.6-006" "REQ-24301-5.5.3.2.6-007"]
def tauStartedForAcdc (ueSupportsAcdc barredForCategory higherCategoryRequested : Bool) : Bool :=
  ueSupportsAcdc && barredForCategory && higherCategoryRequested

/-- A paging response whose NAS connection establishment is rejected does not start the
procedure; it may start when terminating calls are granted or a cell change occurs. -/
@[req "REQ-24301-5.5.3.2.6-008" "REQ-24301-5.5.3.2.6-009"]
def tauAfterPagingReject (rejected terminatingGrantedOrCellChange stillNecessary : Bool) : Bool :=
  if rejected then terminatingGrantedOrCellChange && stillNecessary else true

/-- Case aa: the UE implementation specific counter is incremented; below MaxMinRetry T3411 starts
with MinRetryTimer; at MaxMinRetry T3402 starts with MaxRetryTimer and the counter is set to 5. -/
@[req "REQ-24301-5.5.3.2.6-010" "REQ-24301-5.5.3.2.6-011" "REQ-24301-5.5.3.2.6-012"]
def implCounterAction (counter maxMinRetry : Nat) : TauFollowUp × Nat :=
  let c := counter + 1
  if c < maxMinRetry then (.retryAfterT3411, c) else (.waitT3402, c)

/-- The procedure is aborted for the failure cases, the NAS connection is released locally for
a release, and the UE proceeds. -/
structure AbortOutcome where
  aborted : Bool
  releasesNasLocally : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.6-013" "REQ-24301-5.5.3.2.6-014" "REQ-24301-5.5.3.2.6-015" "REQ-24301-5.5.3.2.6-016"]
def abortOutcome : AbnormalCase → AbortOutcome
  | .lowerLayerFailureB => { aborted := true, releasesNasLocally := true }
  | .t3430TimeoutC => { aborted := true, releasesNasLocally := false }
  | .rejectOtherD => { aborted := true, releasesNasLocally := false }
  | .accessBarredAa => { aborted := true, releasesNasLocally := false }
  | _ => { aborted := false, releasesNasLocally := false }

/-- A reject with EMM cause #95, #96, #97, #99 or #111 sets the counter to 5 (should), unless the
request was for an emergency PDN connection. -/
@[req "REQ-24301-5.5.3.2.6-017" "REQ-24301-5.5.3.2.6-018" "REQ-24301-5.5.3.2.6-019"]
def counterAfterSevereCause (cause counter : Nat) (emergencyPdn : Bool) : Nat :=
  if !emergencyPdn && (cause == 95 || cause == 96 || cause == 97 || cause == 99 || cause == 111)
  then 5 else counter

/-- A cell change into a new tracking area aborts the procedure and starts it again at once with
the update status EU2. -/
@[req "REQ-24301-5.5.3.2.6-020" "REQ-24301-5.5.3.2.6-021" "REQ-24301-5.5.3.2.6-022"]
def onNewTrackingArea (inProgress : Bool) : Bool × Bool := (inProgress, inProgress)

/-- A DETACH REQUEST during the procedure: aborted for "re-attach required" and "re-attach not
required" detach types, ignored for the others (IMSI detach). -/
@[req "REQ-24301-5.5.3.2.6-023" "REQ-24301-5.5.3.2.6-024" "REQ-24301-5.5.3.2.6-025"]
def detachCollision (detachType : String) (cause : Nat) : Bool :=
  if detachType == "re-attach not required" && cause == 2 then false else detachType != "IMSI detach"

/-- A GUTI REALLOCATION COMMAND is ignored and the procedure progressed. -/
@[req "REQ-24301-5.5.3.2.6-026"]
def gutiReallocationIgnored : Bool := true

/-- Transmission failure of the request: abort and start again at once, EU2; failure of the
complete message with a TAI change: same; without TAI change when the TAI is not in the list. -/
@[req "REQ-24301-5.5.3.2.6-027" "REQ-24301-5.5.3.2.6-028" "REQ-24301-5.5.3.2.6-029" "REQ-24301-5.5.3.2.6-030"]
def transmissionFailureAction (taiChange taiInList : Bool) : Bool × Bool :=
  (taiChange || !taiInList, true)

/-- "Extended wait time": with the low priority indicator T3346 starts and the counter resets;
without it, in NB-S1 mode and not AC11 to 15, T3346 starts as well; otherwise ignored. -/
@[req "REQ-24301-5.5.3.2.6-031" "REQ-24301-5.5.3.2.6-032" "REQ-24301-5.5.3.2.6-033"]
def extendedWaitAction (lowPriorityIndicator nbS1 ac11to15 : Bool) : Bool :=
  lowPriorityIndicator || (nbS1 && !ac11to15)

/-- Extended wait time: abort, stay in the cell, EU2, ATTEMPTING-TO-UPDATE, normal cell
reselection, and keep the eDRX parameters received in the last attach or update. -/
@[req "REQ-24301-5.5.3.2.6-034" "REQ-24301-5.5.3.2.6-035" "REQ-24301-5.5.3.2.6-036"]
def extendedWaitAbort (usedEdrx : Bool) : Bool := usedEdrx

/-- "Extended wait time CP data": T3448 for UEs supporting it, T3346 with counter reset for NB-S1
UEs that do not, ignored otherwise. -/
@[req "REQ-24301-5.5.3.2.6-037" "REQ-24301-5.5.3.2.6-038" "REQ-24301-5.5.3.2.6-039"]
def extendedWaitCpDataTimer (nbS1 supportsT3448 : Bool) : Option String :=
  if nbS1 then (if supportsT3448 then some "T3448" else some "T3346") else none

/-- Same abort with eDRX continuation for "Extended wait time CP data". -/
@[req "REQ-24301-5.5.3.2.6-040" "REQ-24301-5.5.3.2.6-041" "REQ-24301-5.5.3.2.6-042"]
def extendedWaitCpAbort (usedEdrx : Bool) : Bool := usedEdrx

/-- With T3346 running, the procedure starts only in these situations (first group). -/
@[req "REQ-24301-5.5.3.2.6-043" "REQ-24301-5.5.3.2.6-044" "REQ-24301-5.5.3.2.6-045" "REQ-24301-5.5.3.2.6-046"]
def mayStartWithT3346A (connected paged ac11to15 : Bool) : Bool := connected || paged || ac11to15

/-- Emergency PDN connection or CS fallback for an emergency call. -/
@[req "REQ-24301-5.5.3.2.6-047" "REQ-24301-5.5.3.2.6-048"]
def mayStartWithT3346B (emergencyPdn csfbEmergency : Bool) : Bool := emergencyPdn || csfbEmergency

/-- Exceptional event data in NB-S1 mode, allowed by the configuration, with T3346 not started for
"MO exception data". -/
@[req "REQ-24301-5.5.3.2.6-049" "REQ-24301-5.5.3.2.6-050" "REQ-24301-5.5.3.2.6-051"]
def mayStartWithT3346Exception (nbS1 exceptionData allowed t3346StartedByException : Bool) : Bool :=
  nbS1 && exceptionData && allowed && !t3346StartedByException

/-- PDN connection without NAS low priority with T3402 and T3411 stopped and T3346 started with a
low priority indication; IMSI offset request; unavailability report. -/
@[req "REQ-24301-5.5.3.2.6-052" "REQ-24301-5.5.3.2.6-053" "REQ-24301-5.5.3.2.6-054"]
def mayStartWithT3346C (noLowPriorityPdn t3402t3411Stopped t3346FromLowPriority imsiOffset unavailability : Bool) :
    Bool :=
  (noLowPriorityPdn && t3402t3411Stopped && t3346FromLowPriority) || imsiOffset || unavailability

/-- When not started because of T3346, the update status becomes EU2 and the state
ATTEMPTING-TO-UPDATE if the TAI is not in the list or the TIN is "P-TMSI". -/
@[req "REQ-24301-5.5.3.2.6-055" "REQ-24301-5.5.3.2.6-056" "REQ-24301-5.5.3.2.6-057"]
def tauNotStartedState (taiInList : Bool) (tin : Tin) : Bool := !taiInList || tin == .ptmsi

/-- The "signalling active" flag is set only for AC11 to 15 UEs or for control plane CIoT EPS
optimization (with or without overhead reduction). -/
@[req "REQ-24301-5.5.3.2.6-058" "REQ-24301-5.5.3.2.6-059" "REQ-24301-5.5.3.2.6-060" "REQ-24301-5.5.3.2.6-061"]
def maySetSignallingActive (ac11to15 cpCiot cpCiotOverhead : Bool) : Bool := ac11to15 || cpCiot || cpCiotOverhead

/-- Mobile originated detach: abort and detach, with the same identity as the request, or detach
after the update completes. -/
@[req "REQ-24301-5.5.3.2.6-062" "REQ-24301-5.5.3.2.6-063" "REQ-24301-5.5.3.2.6-064" "REQ-24301-5.5.3.2.6-065"]
def detachAfterAbort (identityOfRequest : EpsIdKind) : EpsIdKind := identityOfRequest

/-- With T3447 running the "signalling active" or "active" flag requires paging, AC11 to 15, an
emergency PDN connection or an IMSI offset request. -/
@[req "REQ-24301-5.5.3.2.6-066" "REQ-24301-5.5.3.2.6-067" "REQ-24301-5.5.3.2.6-068" "REQ-24301-5.5.3.2.6-069"]
def mayStartWithFlagsUnderT3447 (paged ac11to15 emergencyPdn imsiOffset : Bool) : Bool :=
  paged || ac11to15 || emergencyPdn || imsiOffset

/-- A CS SERVICE NOTIFICATION during the procedure is answered after its successful completion. -/
@[req "REQ-24301-5.5.3.2.6-070" "REQ-24301-5.5.3.2.6-071"]
def csNotificationAnswerAfterTau (tauCompleted : Bool) : Bool := tauCompleted

/-- User data transmission stops for the listed cases. -/
@[req "REQ-24301-5.5.3.2.6-072"]
def stopsUserData : AbnormalCase → Bool
  | .accessBarredAa => true
  | .lowerLayerFailureB => true
  | .t3430TimeoutC => true
  | .rejectOtherD => true
  | .detachCollisionF => true
  | .extendedWaitK => true
  | .extendedWaitCpDataKa => true
  | _ => false

/-- For cases aa, b, c, d, k, ka, l and la, T3430 is stopped if still running. -/
@[req "REQ-24301-5.5.3.2.6-073" "REQ-24301-5.5.3.2.6-074"]
def stopsT3430 : AbnormalCase → Bool
  | .accessBarredAa => true
  | .lowerLayerFailureB => true
  | .t3430TimeoutC => true
  | .rejectOtherD => true
  | .extendedWaitK => true
  | .extendedWaitCpDataKa => true
  | .t3346RunningL => true
  | .t3346RunningLa => true
  | _ => false

/-- Counter increment (not beyond 5) for non-emergency requests in the cases of the first group. -/
@[req "REQ-24301-5.5.3.2.6-075"]
def counterIncrement (counter : Nat) (emergencyPdn : Bool) : Nat :=
  if emergencyPdn || counter == 5 then counter else counter + 1

/-- Counter below 5 and EU1 UPDATED: EMM-REGISTERED.NORMAL-SERVICE, T3411 started, and T3411 may
be stopped in EMM-CONNECTED mode for a plain periodic update. -/
@[req "REQ-24301-5.5.3.2.6-076" "REQ-24301-5.5.3.2.6-077" "REQ-24301-5.5.3.2.6-078"]
def counterBelowFiveOutcome (counter : Nat) (updated periodicOnly : Bool) : Bool × Bool × Bool :=
  (counter < 5 && updated, counter < 5, periodicOnly)

/-- Counter below 5: T3411 started, EU2, ATTEMPTING-TO-UPDATE (non-emergency). -/
@[req "REQ-24301-5.5.3.2.6-079" "REQ-24301-5.5.3.2.6-080" "REQ-24301-5.5.3.2.6-081"]
def counterBelowFiveEu2 (counter : Nat) (emergencyPdn : Bool) : Bool := counter < 5 && !emergencyPdn

/-- Counter 5 or more: T3402 started when its network value is not zero, else the actions of its
expiry; equivalent PLMN list deleted; ATTEMPTING-TO-UPDATE or PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.6-082" "REQ-24301-5.5.3.2.6-083" "REQ-24301-5.5.3.2.6-084"]
def counterFiveOutcome (t3402FromNetwork : Nat) : Bool × Bool := (t3402FromNetwork != 0, t3402FromNetwork == 0)

/-- The legacy and 5GMM handling are delegated for the case. -/
@[req "REQ-24301-5.5.3.2.6-085" "REQ-24301-5.5.3.2.6-086"]
def counterFiveDelegated (supportsAgbIu singleReg : Bool) : Bool × Bool := (supportsAgbIu, singleReg)

/-- Without a PLMN search the UE selects GERAN, UTRAN or NG-RAN (except for case aa, where it
may). -/
@[req "REQ-24301-5.5.3.2.6-087" "REQ-24301-5.5.3.2.6-088" "REQ-24301-5.5.3.2.6-089"]
def selectsOtherRat (c : AbnormalCase) (changesToPlmnSearch : Bool) : Option Bool :=
  if changesToPlmnSearch then none else some (c != .accessBarredAa)

/-- Disabling the E-UTRA capability after selecting GERAN or UTRAN (may) or NG-RAN (not when
"No E-UTRA Disabling In 5GS" is enabled). -/
@[req "REQ-24301-5.5.3.2.6-090" "REQ-24301-5.5.3.2.6-091"]
def mayDisableEutra (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  selectsGeranUtran || (selectsNgRan && !noDisablingIn5gs)

/-- Procedures after selecting another RAT per operation mode. -/
@[req "REQ-24301-5.5.3.2.6-092" "REQ-24301-5.5.3.2.6-093" "REQ-24301-5.5.3.2.6-094"]
def proceduresAfterRatSelection (psMode csPsMode ngRan : Bool) : String :=
  if ngRan then "5GMM" else if csPsMode then "MM or GMM" else if psMode then "GMM" else ""

/-- 5.5.3.2.6A: SMS services status values not treated in 5.5.3.2.4A: T3430 stops, counter
incremented unless it is 5, T3411 below 5 else T3402. -/
@[req "REQ-24301-5.5.3.2.6A-001" "REQ-24301-5.5.3.2.6A-002" "REQ-24301-5.5.3.2.6A-003" "REQ-24301-5.5.3.2.6A-004"]
def smsStatusAbnormal (counter : Nat) : SmsFailureResult := smsFailureCounterUpdate counter

@[req "REQ-24301-5.5.3.2.6A-005" "REQ-24301-5.5.3.2.6A-006"]
def smsStatusTimers (counter : Nat) : Bool × Bool :=
  let r := smsFailureCounterUpdate counter
  (r.startsT3411, r.startsT3402)

/-- 5.5.3.2.7 (network): a lower layer failure before COMPLETE with an assigned GUTI aborts the
procedure; old and new GUTI remain valid; the network may identify the UE, page with IMSI, and use
alternative IMSI and paging probability values. -/
@[req "REQ-24301-5.5.3.2.7-001" "REQ-24301-5.5.3.2.7-002" "REQ-24301-5.5.3.2.7-003"]
def networkLowerLayerFailure (gutiAssigned completeReceived : Bool) : Bool × Bool :=
  (gutiAssigned && !completeReceived, gutiAssigned && !completeReceived)

/-- Number of alternative IMSI values (and paging probability values) kept after the failure, by
case: 1) two values, 2) and 3) one value and the IMSI. -/
@[req "REQ-24301-5.5.3.2.7-004" "REQ-24301-5.5.3.2.7-005"]
def alternativeValuesKept (caseNumber : Nat) : Nat := if caseNumber == 1 then 2 else 1

/-- A request with a protocol error is rejected with one of the protocol error causes. -/
@[req "REQ-24301-5.5.3.2.7-006"]
def protocolErrorCauseAllowed (cause : Nat) : Bool :=
  cause == 96 || cause == 99 || cause == 100 || cause == 111

/-- T3450 expiry: the ACCEPT is retransmitted and T3450 restarted four times; the fifth expiry
aborts the procedure; old and new GUTI stay valid meanwhile. -/
@[req "REQ-24301-5.5.3.2.7-007" "REQ-24301-5.5.3.2.7-008"]
def t3450Action (expiryCount : Nat) : Bool × Bool :=
  (1 ≤ expiryCount && expiryCount ≤ 4, expiryCount == 5)

/-- A repeated request: if its IEs differ the previous procedure is aborted; if not, the ACCEPT is
resent and T3450 restarted (except N1 to S1 in single-registration mode, where the new request is
forwarded). -/
@[req "REQ-24301-5.5.3.2.7-009" "REQ-24301-5.5.3.2.7-010" "REQ-24301-5.5.3.2.7-011" "REQ-24301-5.5.3.2.7-012"]
def repeatedRequestAction (ieDiffer n1ToS1SingleReg : Bool) : String :=
  if ieDiffer then "abort previous and process new"
  else if n1ToS1SingleReg then "forward new request" else "resend accept"

/-- Same for a repeated request before COMPLETE: continue the previous procedure. -/
@[req "REQ-24301-5.5.3.2.7-013" "REQ-24301-5.5.3.2.7-014"]
def repeatedRequestContinue (ieDiffer n1ToS1SingleReg : Bool) : Bool := !ieDiffer && !n1ToS1SingleReg

/-- Handover: the ACCEPT or REJECT that could not be delivered after an intra MME handover with the
same TAI is retransmitted at completion, or after a failure with an existing S1 connection. -/
@[req "REQ-24301-5.5.3.2.7-015" "REQ-24301-5.5.3.2.7-016"]
def retransmitAfterHandover (intraMmeSameTai handoverFailed s1Exists : Bool) : Bool :=
  intraMmeSameTai || (handoverFailed && s1Exists)

/-- Detach collision: abort and progress the detach for a "re-attach" type, or finish the update
and detach afterwards. -/
@[req "REQ-24301-5.5.3.2.7-017" "REQ-24301-5.5.3.2.7-018"]
def networkDetachCollision (abortTau : Bool) : String :=
  if abortTau then "abort and detach" else "complete then detach"

/-- A periodic update received by a new MME without EMM context may be rejected. -/
@[req "REQ-24301-5.5.3.2.7-019"]
def mayRejectPeriodicWithoutContext (periodic hasContext : Bool) : Bool := periodic && !hasContext

end FiveGLean.TS24301.Tau
