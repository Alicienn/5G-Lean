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

/-- Access class barring for "originating signalling" does not hold back the procedure when an MO
MMTEL voice or video call or MO SMSoIP is started, the upper layers request an MO SMS over NAS or
S102, or they request user plane resources for a request to which ACDC applies and the UE supports
ACDC. -/
@[req "REQ-24301-5.5.3.2.6-004"]
def tauStartedDespiteBarring (accessClassBarred mmtelOrSmsoipStarted moSmsOverNasOrS102
    userPlaneWithAcdc ueSupportsAcdc : Bool) : Bool :=
  accessClassBarred && (mmtelOrSmsoipStarted || moSmsOverNasOrS102
    || (userPlaneWithAcdc && ueSupportsAcdc))

/-- An uncategorized application barred due to ACDC does not hold back a request for a certain
ACDC category. -/
@[req "REQ-24301-5.5.3.2.6-007"]
def tauStartedForUncategorizedBarred (uncategorizedBarred categoryRequested ueSupportsAcdc : Bool) :
    Bool :=
  uncategorizedBarred && categoryRequested && ueSupportsAcdc

/-- With a certain ACDC category barred, a request for a higher category starts the procedure. -/
@[req "REQ-24301-5.5.3.2.6-006"]
def tauStartedForAcdc (ueSupportsAcdc barredForCategory higherCategoryRequested : Bool) : Bool :=
  ueSupportsAcdc && barredForCategory && higherCategoryRequested

/-- A paging response whose NAS connection establishment is rejected does not start the
procedure; it may start when terminating calls are granted or a cell change occurs. -/
@[req "REQ-24301-5.5.3.2.6-008" "REQ-24301-5.5.3.2.6-009"]
def tauAfterPagingReject (rejected terminatingGrantedOrCellChange stillNecessary : Bool) : Bool :=
  if rejected then terminatingGrantedOrCellChange && stillNecessary else true

/-- What case aa does with the UE implementation specific attempt counter. -/
structure ImplCounterResult where
  implCounter : Nat
  startsT3411 : Option Nat := none
  startsT3402 : Option Nat := none
  setsTauCounter : Option Nat := none
  deriving DecidableEq, Repr

/-- Case aa: the UE implementation specific counter is incremented; below MaxMinRetry T3411 starts
with MinRetryTimer; at MaxMinRetry T3402 starts with MaxRetryTimer and the tracking area updating
attempt counter is set to 5. -/
@[req "REQ-24301-5.5.3.2.6-010" "REQ-24301-5.5.3.2.6-011" "REQ-24301-5.5.3.2.6-012"]
def implCounterAction (counter maxMinRetry minRetryTimer maxRetryTimer : Nat) : ImplCounterResult :=
  let c := counter + 1
  if c < maxMinRetry then { implCounter := c, startsT3411 := some minRetryTimer }
  else if c == maxMinRetry then
    { implCounter := c, startsT3402 := some maxRetryTimer, setsTauCounter := some 5 }
  else { implCounter := c }

/-- The procedure is aborted for the failure cases; on T3430 timeout the NAS signalling connection
is also released locally. -/
structure AbortOutcome where
  aborted : Bool
  releasesNasLocally : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.2.6-013" "REQ-24301-5.5.3.2.6-014" "REQ-24301-5.5.3.2.6-015" "REQ-24301-5.5.3.2.6-016"]
def abortOutcome : AbnormalCase → AbortOutcome
  | .lowerLayerFailureB => { aborted := true, releasesNasLocally := false }
  | .t3430TimeoutC => { aborted := true, releasesNasLocally := true }
  | .rejectOtherD => { aborted := true, releasesNasLocally := false }
  | .accessBarredAa => { aborted := true, releasesNasLocally := false }
  | _ => { aborted := false, releasesNasLocally := false }

/-- A reject with EMM cause #95, #96, #97, #99 or #111 sets the counter to 5 (should), unless the
request was for an emergency PDN connection. -/
@[req "REQ-24301-5.5.3.2.6-018"]
def counterAfterSevereCause (cause counter : Nat) (emergencyPdn : Bool) : Nat :=
  if !emergencyPdn && (cause == 95 || cause == 96 || cause == 97 || cause == 99 || cause == 111)
  then 5 else counter

/-- A DETACH REQUEST during the procedure: aborted for "re-attach required" and "re-attach not
required" detach types, ignored for the others (IMSI detach). -/
@[req "REQ-24301-5.5.3.2.6-023" "REQ-24301-5.5.3.2.6-024"]
def detachCollision (detachType : String) (cause : Nat) : Bool :=
  if detachType == "re-attach not required" && cause == 2 then false else detachType != "IMSI detach"

/-- Abort, immediate restart and new EPS update status. -/
structure RestartOutcome where
  aborted : Bool
  reinitiates : Bool
  eu : Option EuStatus
  deriving DecidableEq, Repr

/-- Case h, transmission failure of the request. -/
@[req "REQ-24301-5.5.3.2.6-027" "REQ-24301-5.5.3.2.6-028"]
def requestTransmissionFailure : RestartOutcome := ⟨true, true, some .eu2⟩

/-- Case i, transmission failure of the complete message with a TAI change: the same when the
current TAI is not in the TAI list; otherwise it is left to the implementation. -/
@[req "REQ-24301-5.5.3.2.6-029" "REQ-24301-5.5.3.2.6-030"]
def completeFailureWithTaiChange (taiInList : Bool) : Option RestartOutcome :=
  if taiInList then none else some ⟨true, true, some .eu2⟩

/-- What the UE does with a received wait time. -/
structure WaitOutcome where
  t3346 : Option Nat := none
  t3448 : Option Nat := none
  resetsTauCounter : Bool := false
  deriving DecidableEq, Repr

/-- "Extended wait time": with the low priority indicator T3346 starts with that value and the
counter is reset; without it, in NB-S1 mode and not AC11 to 15, likewise; otherwise the value is
ignored. -/
@[req "REQ-24301-5.5.3.2.6-031" "REQ-24301-5.5.3.2.6-032" "REQ-24301-5.5.3.2.6-033"]
def extendedWaitAction (lowPriorityIndicator nbS1 ac11to15 : Bool) (wait : Nat) : WaitOutcome :=
  if lowPriorityIndicator || (nbS1 && !ac11to15) then
    { t3346 := some wait, resetsTauCounter := true }
  else {}

/-- Extended wait time: abort, stay in the cell, EU2, ATTEMPTING-TO-UPDATE, normal cell
reselection, and keep the eDRX parameters received in the last attach or update. -/
def extendedWaitAbort (usedEdrx : Bool) : Bool := usedEdrx

/-- "Extended wait time CP data": T3448 with that value for NB-S1 UEs supporting it, T3346 with that
value and counter reset for NB-S1 UEs that do not, ignored otherwise. -/
@[req "REQ-24301-5.5.3.2.6-037" "REQ-24301-5.5.3.2.6-038" "REQ-24301-5.5.3.2.6-039"]
def extendedWaitCpDataTimer (nbS1 supportsT3448 : Bool) (wait : Nat) : WaitOutcome :=
  if nbS1 then
    (if supportsT3448 then { t3448 := some wait }
     else { t3346 := some wait, resetsTauCounter := true })
  else {}

/-- First group of the exceptions that let the procedure start while T3346 runs. -/
@[req "REQ-24301-5.5.3.2.6-044" "REQ-24301-5.5.3.2.6-045" "REQ-24301-5.5.3.2.6-046"]
def mayStartWithT3346A (t3346Running connected paged ac11to15 : Bool) : Bool :=
  !t3346Running || connected || paged || ac11to15

/-- Emergency PDN connection or CS fallback for an emergency call. -/
@[req "REQ-24301-5.5.3.2.6-047" "REQ-24301-5.5.3.2.6-048"]
def mayStartWithT3346B (t3346Running emergencyPdn csfbEmergency : Bool) : Bool :=
  !t3346Running || emergencyPdn || csfbEmergency

/-- Exceptional event data in NB-S1 mode, allowed by the configuration, with T3346 not started for
"MO exception data". -/
@[req "REQ-24301-5.5.3.2.6-049" "REQ-24301-5.5.3.2.6-050" "REQ-24301-5.5.3.2.6-051"]
def mayStartWithT3346Exception
    (t3346Running nbS1 exceptionData allowed t3346StartedByException : Bool) : Bool :=
  !t3346Running || (nbS1 && exceptionData && allowed && !t3346StartedByException)

/-- PDN connection without NAS low priority with T3402 and T3411 stopped and T3346 started with a
low priority indication; IMSI offset request; unavailability report. -/
@[req "REQ-24301-5.5.3.2.6-052" "REQ-24301-5.5.3.2.6-053" "REQ-24301-5.5.3.2.6-054"]
def mayStartWithT3346C (t3346Running noLowPriorityPdn t3402t3411Stopped t3346FromLowPriority
    imsiOffset unavailability : Bool) : Bool :=
  !t3346Running || (noLowPriorityPdn && t3402t3411Stopped && t3346FromLowPriority) || imsiOffset || unavailability

/-- The whole exception list under a running T3346: the procedure starts if any group allows it. -/
def mayStartWithT3346 (t3346Running connected paged ac11to15 emergencyPdn csfbEmergency nbS1
    exceptionData allowed t3346StartedByException noLowPriorityPdn t3402t3411Stopped
    t3346FromLowPriority imsiOffset unavailability : Bool) : Bool :=
  mayStartWithT3346A t3346Running connected paged ac11to15 ||
    mayStartWithT3346B t3346Running emergencyPdn csfbEmergency ||
    mayStartWithT3346Exception t3346Running nbS1 exceptionData allowed t3346StartedByException ||
    mayStartWithT3346C t3346Running noLowPriorityPdn t3402t3411Stopped t3346FromLowPriority
      imsiOffset unavailability

/-- States reached after a failed or held back tracking area update. -/
inductive TauRetryState where
  | registeredNormalService
  | registeredAttemptingToUpdate
  | registeredPlmnSearch
  deriving DecidableEq, Repr

/-- Update status, state and T3411 after a failed or held back tracking area update. -/
structure RetryOutcome where
  eu : EuStatus
  state : TauRetryState
  startsT3411 : Bool := false
  deriving DecidableEq, Repr

/-- When not started because of T3346, the update status becomes EU2 and the state
ATTEMPTING-TO-UPDATE if the TAI is not in the list or the TIN is "P-TMSI". -/
@[req "REQ-24301-5.5.3.2.6-055"]
def tauNotStartedState (taiInList : Bool) (tin : Tin) : Option RetryOutcome :=
  if !taiInList || tin == .ptmsi then
    some { eu := .eu2, state := .registeredAttemptingToUpdate }
  else none

/-- While T3448 runs the procedure carries the "signalling active" flag only for AC11 to 15 UEs,
for a UE only using control plane CIoT EPS optimization (with or without overhead reduction)
that received a paging, or for allowed exception data in NB-S1 mode. -/
@[req "REQ-24301-5.5.3.2.6-059" "REQ-24301-5.5.3.2.6-060" "REQ-24301-5.5.3.2.6-061"]
def maySetSignallingActive (t3448Running ac11to15 onlyCpCiot onlyCpCiotOverhead paged
    nbS1AllowedExceptionData : Bool) : Bool :=
  !t3448Running || ac11to15 || ((onlyCpCiot || onlyCpCiotOverhead) && paged) ||
    nbS1AllowedExceptionData

/-- With T3447 running the "signalling active" or "active" flag requires paging, AC11 to 15, an
emergency PDN connection or an IMSI offset request. -/
@[req "REQ-24301-5.5.3.2.6-067" "REQ-24301-5.5.3.2.6-068" "REQ-24301-5.5.3.2.6-069"]
def mayStartWithFlagsUnderT3447 (t3447Running paged ac11to15 emergencyPdn imsiOffset : Bool) :
    Bool :=
  !t3447Running || paged || ac11to15 || emergencyPdn || imsiOffset

/-- User data transmission stops for cases aa, b, c, d, e, k and ka, and for case f when the detach
type is "re-attach required", or "re-attach not required" with another cause than #2. -/
@[req "REQ-24301-5.5.3.2.6-072"]
def stopsUserData (c : AbnormalCase) (isCaseAa : Bool) (detachType : String) (cause : Nat) : Bool :=
  match c with
  | .accessBarredAa => isCaseAa
  | .lowerLayerFailureB => true
  | .t3430TimeoutC => true
  | .rejectOtherD => true
  | .newTrackingAreaE => true
  | .detachCollisionF => detachCollision detachType cause
  | .extendedWaitK => true
  | .extendedWaitCpDataKa => true
  | _ => false

/-- For cases aa, b, c, d, k, ka, l and la, T3430 is stopped if still running. -/
@[req "REQ-24301-5.5.3.2.6-074"]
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

/-- Cases that count an attempt: aa, b, c, d, la, and k and ka when the wait time is ignored. -/
def countsAttempt (c : AbnormalCase) (isCaseAa waitIgnored : Bool) : Bool :=
  match c with
  | .accessBarredAa => isCaseAa
  | .lowerLayerFailureB => true
  | .t3430TimeoutC => true
  | .rejectOtherD => true
  | .t3346RunningLa => true
  | .extendedWaitK => waitIgnored
  | .extendedWaitCpDataKa => waitIgnored
  | _ => false

/-- The attempt counter is incremented for a request that is not for an emergency PDN connection,
unless it was already set to 5. -/
@[req "REQ-24301-5.5.3.2.6-075"]
def counterIncrement (c : AbnormalCase) (isCaseAa waitIgnored emergencyPdn : Bool) (counter : Nat) :
    Nat :=
  if countsAttempt c isCaseAa waitIgnored && !emergencyPdn && counter != 5 then counter + 1
  else counter

/-- The circumstances that decide between items 3 and 4 of the abnormal cases. -/
structure RetryCtx where
  taiInList : Bool
  updated : Bool
  tinPtmsi : Bool := false
  fromN1 : Bool := false
  /-- The update was performed due to case g, m, n, za or zc of clause 5.5.3.2.2. -/
  forcedCase : Bool := false
  deriving DecidableEq, Repr

/-- Item 3: the registration can be kept as it is. -/
def keepsRegistration (counter : Nat) (x : RetryCtx) : Bool :=
  counter < 5 && x.taiInList && x.updated && !x.tinPtmsi && !x.fromN1 && !x.forcedCase

/-- Item 3: EU1 is kept, EMM-REGISTERED.NORMAL-SERVICE is entered and T3411 is started. -/
@[req "REQ-24301-5.5.3.2.6-076" "REQ-24301-5.5.3.2.6-077"]
def counterBelowFiveOutcome (counter : Nat) (x : RetryCtx) : Option RetryOutcome :=
  if keepsRegistration counter x then
    some { eu := .eu1, state := .registeredNormalService, startsT3411 := true }
  else none

/-- T3411 may also be stopped on entering EMM-CONNECTED mode for a periodic update, or a recovery
after "RRC Connection failure", with no other reason and without T3324, T3412 extended value or
Extended DRX parameters IE. -/
@[req "REQ-24301-5.5.3.2.6-078"]
def mayStopT3411InConnected (counter : Nat) (x : RetryCtx)
    (periodicOrRrcRecovery otherReason includedTimerOrDrxIe : Bool) : Bool :=
  keepsRegistration counter x && periodicOrRrcRecovery && !otherReason && !includedTimerOrDrxIe

/-- Item 4: below 5 and the registration cannot be kept: for the counted cases T3411 is started,
the status is EU2 and the state ATTEMPTING-TO-UPDATE (non-emergency requests). -/
@[req "REQ-24301-5.5.3.2.6-079"]
def counterBelowFiveEu2 (c : AbnormalCase) (isCaseAa waitIgnored emergencyPdn : Bool) (counter : Nat)
    (x : RetryCtx) : Option RetryOutcome :=
  if countsAttempt c isCaseAa waitIgnored && c != .t3346RunningLa && !emergencyPdn
      && counter < 5 && !keepsRegistration counter x then
    some { eu := .eu2, state := .registeredAttemptingToUpdate, startsT3411 := true }
  else none

/-- What the UE does when the attempt counter is equal to 5. -/
structure CounterFiveResult where
  startsT3402 : Option Nat
  performsT3402ExpiryActions : Bool
  eu : EuStatus
  deletesEplmn : Bool
  state : TauRetryState
  deriving DecidableEq, Repr

/-- Counter equal to 5: T3402 is started when the network value is not zero, otherwise the actions
of its expiry are performed; EU2; the equivalent PLMN list is deleted and the state is
ATTEMPTING-TO-UPDATE, or optionally PLMN-SEARCH. -/
@[req "REQ-24301-5.5.3.2.6-082" "REQ-24301-5.5.3.2.6-083" "REQ-24301-5.5.3.2.6-084"]
def counterFiveOutcome (t3402FromNetwork : Nat) (choosesPlmnSearch : Bool) : CounterFiveResult :=
  { startsT3402 := if t3402FromNetwork != 0 then some t3402FromNetwork else none,
    performsT3402ExpiryActions := t3402FromNetwork == 0, eu := .eu2, deletesEplmn := true,
    state := if choosesPlmnSearch then .registeredPlmnSearch else .registeredAttemptingToUpdate }

/-- Strength of an action. -/
inductive Strength where
  | shall
  | may
  deriving DecidableEq, Repr

/-- Without a PLMN search the UE attempts to select GERAN, UTRAN or NG-RAN; for case aa it may. -/
@[req "REQ-24301-5.5.3.2.6-088" "REQ-24301-5.5.3.2.6-089"]
def selectsOtherRat (isCaseAa changesToPlmnSearch : Bool) : Option Strength :=
  if changesToPlmnSearch then none else some (if isCaseAa then .may else .shall)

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
@[req "REQ-24301-5.5.3.2.6A-005" "REQ-24301-5.5.3.2.6A-006"]
def smsStatusAbnormal (counter : Nat) : SmsFailureResult := smsFailureCounterUpdate counter

/-- Temporary failure for SMS services: T3411 below 5, else T3402; EU1 UPDATED and
EMM-REGISTERED.NORMAL-SERVICE. -/
@[req "REQ-24301-5.5.3.2.4A-011" "REQ-24301-5.5.3.2.4A-012"]
def smsTemporaryFailure (counter : Nat) : SmsFailureResult := smsFailureCounterUpdate counter

/-- 5.5.3.2.7 (network): a lower layer failure before COMPLETE with an assigned GUTI aborts the
procedure; old and new GUTI remain valid; the network may identify the UE, page with IMSI, and use
alternative IMSI and paging probability values. -/
def networkLowerLayerFailure (gutiAssigned completeReceived : Bool) : Bool × Bool :=
  (gutiAssigned && !completeReceived, gutiAssigned && !completeReceived)

/-- After a lower layer failure before TRACKING AREA UPDATE COMPLETE, with WUS assistance
supported and accepted: the paging probability values that the network uses for paging the UE,
given the value the UE had and the one in the accept, without those it can consider invalid.
`none` when the accept does not change the value. -/
@[req "REQ-24301-5.5.3.2.7-005"]
def pagingProbabilitiesInUse (failedBeforeComplete ueSupportsWus mmeAcceptsWus : Bool)
    (previous included : Option Nat) (invalid : List Nat) : Option (List Nat) :=
  if !(failedBeforeComplete && ueSupportsWus && mmeAcceptsWus) then none
  else
    let values := match previous, included with
      | some a, some b => if a = b then none else some [a, b]
      | some a, none => some [a]
      | none, some b => some [b]
      | none, none => none
    values.map fun l => l.filter fun v => !invalid.contains v

/-- A request with a protocol error is rejected with one of the protocol error causes. -/
@[req "REQ-24301-5.5.3.2.7-006"]
def protocolErrorCauseAllowed (cause : Nat) : Bool :=
  cause == 96 || cause == 99 || cause == 100 || cause == 111

/-- T3450 expiry: the ACCEPT is retransmitted and T3450 restarted four times; the fifth expiry
aborts the procedure; old and new GUTI stay valid meanwhile. -/
def t3450Action (expiryCount : Nat) : Bool × Bool :=
  (1 ≤ expiryCount && expiryCount ≤ 4, expiryCount == 5)

/-- A repeated request: if its IEs differ the previous procedure is aborted; if not, the ACCEPT is
resent and T3450 restarted (except N1 to S1 in single-registration mode, where the new request is
forwarded). -/
@[req "REQ-24301-5.5.3.2.7-012"]
def repeatedRequestAction (ieDiffer n1ToS1SingleReg : Bool) : String :=
  if ieDiffer then "abort previous and process new"
  else if n1ToS1SingleReg then "forward new request" else "resend accept"

/-- What the network does with a repeated request. -/
structure RepeatedOutcome where
  continuesPrevious : Bool
  treatsNewRequest : Bool
  forwardsToSourceAmf : Bool
  deriving DecidableEq, Repr

/-- With identical IEs the previous procedure continues and the new request is not treated further;
after an N1 to S1 change in EMM-IDLE of a single-registration UE the MME forwards it to the source
AMF and continues the previous procedure. -/
@[req "REQ-24301-5.5.3.2.7-013" "REQ-24301-5.5.3.2.7-014"]
def repeatedRequestContinue (ieDiffer n1ToS1SingleReg : Bool) : RepeatedOutcome :=
  if ieDiffer then ⟨false, true, false⟩
  else ⟨true, n1ToS1SingleReg, n1ToS1SingleReg⟩

/-- Handover: the ACCEPT or REJECT that could not be delivered after an intra MME handover with the
same TAI is retransmitted at completion, or after a failure with an existing S1 connection. -/
@[req "REQ-24301-5.5.3.2.7-015" "REQ-24301-5.5.3.2.7-016"]
def retransmitAfterHandover (intraMmeSameTai succeeded failed s1Exists : Bool) : Bool :=
  (intraMmeSameTai && succeeded) || (failed && s1Exists)

/-- Detach collision: abort and progress the detach for a "re-attach" type, or finish the update
and detach afterwards. -/
def networkDetachCollision (abortTau : Bool) : String :=
  if abortTau then "abort and detach" else "complete then detach"

/-- A periodic update received by a new MME without EMM context may be rejected with cause #10. -/
@[req "REQ-24301-5.5.3.2.7-019"]
def mayRejectPeriodicWithoutContext (periodic hasContext : Bool) : Option Nat :=
  if periodic && !hasContext then some 10 else none

end FiveGLean.TS24301.Tau
