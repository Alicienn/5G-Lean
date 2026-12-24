/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequest
import FiveGLean.TS24301.ServiceRequestReject3
import FiveGLean.TS24301.EstablishmentCause

/-!
# TS 24.301 clause 5.6.1.6: service request, abnormal cases on the UE side

Computable model of the abnormal cases a) to p) of the service request procedure: access barring,
lower layer failure, expiry of T3417 and T3417ext, other reject causes, tracking area updating
triggered during the procedure, detach collision, transmission failure, extended wait times,
running back-off timers T3346, T3448 and T3447. Each decision takes the event that opens its case,
so that a rule of one case never answers for another. Every `@[req]` declaration cites at most
four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestAbnormal

open FiveGLean.Spec
open FiveGLean.TS24301.ServiceRequestReject
open FiveGLean.TS24301.ServiceRequest (SrCase)

/-- The service request timers of clause 5.6.1. -/
inductive SrTimer where
  | t3417 | t3417ext | t3417extMt
  deriving DecidableEq, Repr

def allSrTimers : List SrTimer := [.t3417, .t3417ext, .t3417extMt]

/-- The flag a TRACKING AREA UPDATE REQUEST sets to keep the connection (clause 5.5.3.2.2). -/
inductive TauFlag where
  | active | signallingActive
  deriving DecidableEq, Repr

/-- Effect of an abnormal case on the UE. -/
structure AbnEffect where
  eu : Option SrEu := none
  state : SrState := .unchanged
  abortsProcedure : Bool := false
  stoppedTimers : List SrTimer := []
  releasesResources : Bool := false
  releasesNasConnection : Bool := false
  incrementsCounter : Bool := false
  indicatesAbortToMm : Bool := false
  considersFailed : Bool := false
  staysConnected : Bool := false
  performsTau : Bool := false
  tauFlag : Option TauFlag := none
  sendsEsrAfterTau : Bool := false
  performsCellSelection : Bool := false
  restarts : Bool := false
  deriving DecidableEq, Repr

/-- EPS update status EU2 and ATTEMPTING-TO-UPDATE with an abort indication. -/
def failedIndicated : AbnEffect :=
  { eu := some .eu2, state := .regAttemptingToUpdate, indicatesAbortToMm := true }

/-- EPS update status EU2 and ATTEMPTING-TO-UPDATE. -/
def failedUpdate : AbnEffect := { eu := some .eu2, state := .regAttemptingToUpdate }

/-- Abort, stop the service request timers and release the resources locally. -/
def abortAndRelease : AbnEffect :=
  { abortsProcedure := true, stoppedTimers := allSrTimers, releasesResources := true }

/-- Selection of GERAN or UTRAN. -/
def geranUtranPlan : CsfbPlan :=
  { selectsGeranUtran := true, noAbortIfCellFound := true, abortIfNoCell := true }

/-- The detach types of a DETACH REQUEST from the network. -/
inductive DetachType where
  | reattachRequired | reattachNotRequired | imsiDetach
  deriving DecidableEq, Repr

/-- The event that opens an abnormal case. -/
inductive Trigger where
  /-- b) Lower layer failure or release, without extended wait time or redirection. -/
  | lowerLayerFailure
  | t3417Expiry
  | t3417extExpiry
  /-- e) SERVICE REJECT with a cause treated as abnormal. -/
  | otherCauseReject
  | tauTriggered
  | detachRequest (type : DetachType) (cause : Option Nat)
  | txFailureTaiChange
  | txFailureNoTaiChange
  | extendedWaitTime (value : Nat)
  | extendedWaitTimeCpData (value : Nat)
  /-- n) Redirection indication after which no GERAN or UTRAN cell is found. -/
  | redirectionNoCell
  deriving DecidableEq, Repr

/-- The NB-S1 exception data conditions that lift several restrictions. -/
structure ExceptionData where
  nbS1 : Bool := false
  /-- The upper layer requests to transmit user data related to an exceptional event. -/
  requested : Bool := false
  /-- ExceptionDataReportingAllowed leaf or USIM file EF_NASCONFIG. -/
  allowed : Bool := false
  deriving DecidableEq, Repr

def ExceptionData.applies (x : ExceptionData) : Bool := x.nbS1 && x.requested && x.allowed

/-! ## a) Access barring and rejected NAS signalling connection establishment -/

/-- What a rule of case a says about starting the procedure. -/
inductive StartRule where
  | shallNotStart | shallStart | mayStart | noRule
  deriving DecidableEq, Repr

/-- A paging response whose NAS signalling connection establishment is rejected by the network is
not started. -/
@[req "REQ-24301-5.6.1.6-001"]
def pagingResponseNotStarted (triggeredByPaging connectionRejected : Bool) : Bool :=
  triggeredByPaging && connectionRejected

/-- After such a rejection, during an implementation dependent time, the procedure may be started
when access for "terminating calls" is granted or on a cell change. -/
@[req "REQ-24301-5.6.1.6-002"]
def pagingRestart (triggeredByPaging connectionRejected withinImplementationPeriod
    terminatingAccessGranted cellChange : Bool) : StartRule :=
  if pagingResponseNotStarted triggeredByPaging connectionRejected &&
      withinImplementationPeriod && (terminatingAccessGranted || cellChange) then .mayStart
  else .noRule

/-- Access barring as reported by the lower layers. -/
structure Barring where
  /-- Access is barred for "mobile originating CS fallback". -/
  moCsfb : Bool := false
  /-- "the barring is due to CSFB specific access barring information". -/
  csfbSpecific : Bool := false
  /-- Access is barred for "originating calls". -/
  originating : Bool := false
  /-- The barring is because of access class barring. -/
  byAccessClass : Bool := false
  deriving DecidableEq, Repr

/-- CS fallback barred by CSFB specific barring: the procedure is not started. -/
@[req "REQ-24301-5.6.1.6-003"]
def csfbSpecificBar (csfb : Bool) (b : Barring) : StartRule :=
  if csfb && b.moCsfb && b.csfbSpecific then .shallNotStart else .noRule

/-- It may then be started, if still necessary, when access for "mobile originating CS fallback"
is granted or on a cell change. -/
@[req "REQ-24301-5.6.1.6-004"]
def csfbSpecificBarRestart (csfb : Bool) (b : Barring)
    (stillNecessary moCsfbAccessGranted cellChange : Bool) : StartRule :=
  if csfbSpecificBar csfb b == .shallNotStart && stillNecessary &&
      (moCsfbAccessGranted || cellChange) then .mayStart
  else .noRule

/-- CS fallback barred without CSFB specific barring: select GERAN or UTRAN. -/
@[req "REQ-24301-5.6.1.6-005" "REQ-24301-5.6.1.6-006" "REQ-24301-5.6.1.6-007"]
def csfbBarredPlan (c : SrCtx) (barredMoCsfb csfbSpecific : Bool) : CsfbPlan :=
  if barredMoCsfb && !csfbSpecific then csfbRatPlan c else {}

/-- 1xCS fallback barred for "originating calls": select cdma2000 1x. -/
@[req "REQ-24301-5.6.1.6-008"]
def onexBarredSelectsCdma (onex barredOriginating : Bool) : Bool := onex && barredOriginating

/-- The requests that start the procedure despite access class barring. -/
structure BarredRequest where
  /-- Request from upper layers for user plane radio resources. -/
  userPlane : Bool := false
  media : RrcCause.Media := .none
  /-- Mobile originated SMS over NAS or SMS over S102. -/
  moSmsOverNasOrS102 : Bool := false
  acdcApplicable : Bool := false
  supportsAcdc : Bool := false
  deriving DecidableEq, Repr

/-- The call type of annex D for such a request. -/
def BarredRequest.callType (r : BarredRequest) : RrcCause.CallType :=
  (RrcCause.packet
    { purpose := if r.moSmsOverNasOrS102 then .ulSignallingSms else .userPlane,
      media := r.media }).callType

/-- Access class barring for "originating calls": the procedure is started, with the call type of
annex D, for MMTEL voice, MMTEL video or SMSoIP, for SMS over NAS or S102, and for an ACDC
request of a UE that supports ACDC. `none` means that the rule does not apply. -/
@[req "REQ-24301-5.6.1.6-009" "REQ-24301-5.6.1.6-010"]
def startsDespiteAcb (b : Barring) (r : BarredRequest) : Option RrcCause.CallType :=
  if b.originating && b.byAccessClass &&
      ((r.userPlane && (r.media == .moVoice || r.media == .moVideo || r.media == .moSmsoip)) ||
        r.moSmsOverNasOrS102 || (r.userPlane && r.acdcApplicable && r.supportsAcdc))
  then some r.callType else none

/-- Barred ACDC category with a higher requested category, or an uncategorized application barred
by ACDC with a requested category, for a UE that supports ACDC: the procedure is started. -/
@[req "REQ-24301-5.6.1.6-011" "REQ-24301-5.6.1.6-012"]
def startsDespiteAcdc (barredCategory higherRequested uncategorizedBarred categoryRequested ueSupportsAcdc : Bool) :
    Bool :=
  ueSupportsAcdc && ((barredCategory && higherRequested) || (uncategorizedBarred && categoryRequested))

/-- The facts of case a that decide whether one of its specific rules applies, so that the
general rule after "Otherwise" does not. -/
structure BarredCase where
  csfb : Bool := false
  onexCsfb : Bool := false
  barring : Barring := {}
  request : BarredRequest := {}
  barredAcdcCategory : Bool := false
  higherCategoryRequested : Bool := false
  uncategorizedBarred : Bool := false
  categoryRequested : Bool := false
  deriving DecidableEq, Repr

/-- One of the rules before "Otherwise" applies. -/
def BarredCase.specific (k : BarredCase) : Bool :=
  (k.csfb && k.barring.moCsfb) || onexBarredSelectsCdma k.onexCsfb k.barring.originating ||
    (startsDespiteAcb k.barring k.request).isSome ||
    startsDespiteAcdc k.barredAcdcCategory k.higherCategoryRequested k.uncategorizedBarred
      k.categoryRequested k.request.supportsAcdc

/-- Otherwise, WB-S1 mode barred for "originating calls": the procedure is not started. -/
@[req "REQ-24301-5.6.1.6-013"]
def wbS1Barred (wbS1 : Bool) (k : BarredCase) : StartRule :=
  if wbS1 && k.barring.originating && !k.specific then .shallNotStart else .noRule

/-- It may then be started, if still necessary, when access for "originating calls" is granted or
on a cell change. -/
@[req "REQ-24301-5.6.1.6-014"]
def wbS1Restart (wbS1 : Bool) (k : BarredCase)
    (stillNecessary originatingAccessGranted cellChange : Bool) : StartRule :=
  if wbS1Barred wbS1 k == .shallNotStart && stillNecessary &&
      (originatingAccessGranted || cellChange) then .mayStart
  else .noRule

/-- Otherwise, NB-S1 mode barred for "originating calls": not started, unless the upper layers
request transmission for an exceptional event, in which case it is started. -/
@[req "REQ-24301-5.6.1.6-015" "REQ-24301-5.6.1.6-016"]
def nbS1Barred (nbS1 exceptionalEvent : Bool) (k : BarredCase) : StartRule :=
  if nbS1 && k.barring.originating && !k.specific then
    if exceptionalEvent then .shallStart else .shallNotStart
  else .noRule

/-! ## b) Lower layer failure or release of the NAS signalling connection -/

/-- CS fallback not cancelled: select GERAN or UTRAN; an abort is indicated, with EU2 and
ATTEMPTING-TO-UPDATE, only without a suitable cell. -/
@[req "REQ-24301-5.6.1.6-017" "REQ-24301-5.6.1.6-018" "REQ-24301-5.6.1.6-019"]
def lowerLayerCsfb (t : Trigger) (c : SrCtx) (cellFound : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t = .lowerLayerFailure ∧ c.csfb = true ∧ c.csfbCancelled = false then
    some (geranUtranPlan, if cellFound then {} else failedIndicated)
  else none

/-- A cancelled CS fallback leads to EU2 and ATTEMPTING-TO-UPDATE. -/
@[req "REQ-24301-5.6.1.6-020"]
def lowerLayerCancelled (t : Trigger) (c : SrCtx) : Option AbnEffect :=
  if t = .lowerLayerFailure ∧ c.csfb = true ∧ c.csfbCancelled = true then some failedUpdate
  else none

/-- The two options the UE has for 1xCS fallback. -/
inductive OnexChoice where
  | selectCdma | setNotUpdated
  deriving DecidableEq, Repr

/-- 1xCS fallback: either select cdma2000 1x (EU2 and ATTEMPTING-TO-UPDATE if that fails), or set
EU2 and ATTEMPTING-TO-UPDATE and perform cell selection. -/
@[req "REQ-24301-5.6.1.6-021" "REQ-24301-5.6.1.6-022" "REQ-24301-5.6.1.6-023"
  "REQ-24301-5.6.1.6-024"]
def lowerLayerOnex (t : Trigger) (c : SrCtx) (choice : OnexChoice) (cdmaSelected : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t = .lowerLayerFailure ∧ c.onexCsfb = true then
    match choice with
    | .selectCdma =>
      some ({ selectsCdma := true }, if cdmaSelected then {} else failedUpdate)
    | .setNotUpdated => some ({}, { failedUpdate with performsCellSelection := true })
  else none

/-- Every request of case b is aborted, its timers stopped and its resources released; one that is
not for CS or 1xCS fallback also enters EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.6-025" "REQ-24301-5.6.1.6-026"]
def lowerLayerGeneral (t : Trigger) (c : SrCtx) : Option AbnEffect :=
  if t = .lowerLayerFailure then
    some (if c.csfb || c.onexCsfb then abortAndRelease
      else { abortAndRelease with state := .registered })
  else none

/-- For case o) of clause 5.6.1.1 the UE may retry, up to 5 times. -/
@[req "REQ-24301-5.6.1.6-027"]
def mayRetryCaseO (t : Trigger) (srCase : SrCase) (reattempts : Nat) : Bool :=
  t == .lowerLayerFailure && srCase == .o && reattempts < 5

/-! ## c) T3417 expired -/

/-- Conditions that exempt a request from the attempt counter and from the T3325 restriction. -/
structure CounterExemption where
  emergencyPdnRequested : Bool := false
  hasEmergencyPdn : Bool := false
  ac11to15 : Bool := false
  pagingResponse : Bool := false
  newPlmn : Bool := false
  exception : ExceptionData := {}
  deriving DecidableEq, Repr

/-- The request is not counted. -/
def CounterExemption.notCounted (e : CounterExemption) : Bool :=
  e.emergencyPdnRequested || e.hasEmergencyPdn || e.ac11to15 || e.pagingResponse ||
    e.exception.applies

/-- The UE enters EMM-REGISTERED; for packet services from EMM-IDLE the counter is incremented,
unless exempted, and the procedure is aborted with local release. -/
@[req "REQ-24301-5.6.1.6-028" "REQ-24301-5.6.1.6-029"]
def t3417Expired (t : Trigger) (idle packetServices : Bool) (e : CounterExemption) :
    Option AbnEffect :=
  if t = .t3417Expiry then
    some { state := .registered, abortsProcedure := idle && packetServices,
           releasesResources := idle && packetServices,
           incrementsCounter := idle && packetServices && !e.notCounted }
  else none

/-- The counter is not incremented for a request to establish, or a UE that has, an emergency PDN
connection, nor for a UE using AC11 to 15. -/
@[req "REQ-24301-5.6.1.6-030" "REQ-24301-5.6.1.6-031" "REQ-24301-5.6.1.6-032"
  "REQ-24301-5.6.1.6-033"]
theorem emergency_and_access_class_not_counted (idle packetServices : Bool) (e : CounterExemption)
    (h : (e.emergencyPdnRequested || e.hasEmergencyPdn || e.ac11to15) = true) :
    (t3417Expired .t3417Expiry idle packetServices e).map (·.incrementsCounter) = some false := by
  have : e.notCounted = true := by simp [CounterExemption.notCounted, h]
  simp [t3417Expired, this]

/-- The counter is not incremented for a paging response, nor for exception data reporting in
NB-S1 mode. -/
@[req "REQ-24301-5.6.1.6-034" "REQ-24301-5.6.1.6-035"]
theorem paging_and_exception_not_counted (idle packetServices : Bool) (e : CounterExemption)
    (h : (e.pagingResponse || e.exception.applies) = true) :
    (t3417Expired .t3417Expiry idle packetServices e).map (·.incrementsCounter) = some false := by
  have : e.notCounted = true := by
    simp only [Bool.or_eq_true] at h
    rcases h with h | h <;> simp [CounterExemption.notCounted, h]
  simp [t3417Expired, this]

/-- From the fifth attempt T3325 is started. -/
@[req "REQ-24301-5.6.1.6-036"]
def startsT3325 (t : Trigger) (counter : Nat) : Bool := t == .t3417Expiry && 5 ≤ counter

/-- What else happens when T3325 is started. -/
inductive T3325Followup where
  /-- Upper layers are told the request was not accepted and that T3325 is running. -/
  | notifyNotAcceptedAndT3325Running
  | mayTryOtherRat
  | nothing
  deriving DecidableEq, Repr

/-- An originating MMTEL voice or video request is notified; for another request, on an upper
layer request, the UE may try cells of another RAT. -/
@[req "REQ-24301-5.6.1.6-037" "REQ-24301-5.6.1.6-038"]
def t3325Followup (t : Trigger) (counter : Nat) (media : RrcCause.Media)
    (upperLayerRequest : Bool) : Option T3325Followup :=
  if startsT3325 t counter then
    some (if media == .moVoice || media == .moVideo then .notifyNotAcceptedAndT3325Running
      else if upperLayerRequest then .mayTryOtherRat else .nothing)
  else none

/-- Whether a service request may be attempted: while T3325 runs, only for paging, AC11 to 15,
emergency PDN connections, a new PLMN or exception data reporting. -/
@[req "REQ-24301-5.6.1.6-039" "REQ-24301-5.6.1.6-040" "REQ-24301-5.6.1.6-041"
  "REQ-24301-5.6.1.6-042"]
def mayAttemptDuringT3325 (t3325Running : Bool) (e : CounterExemption) : Bool :=
  !t3325Running || e.pagingResponse || e.ac11to15 || e.emergencyPdnRequested ||
    e.hasEmergencyPdn || e.newPlmn || e.exception.applies

/-- An established emergency PDN connection, a new PLMN and exception data reporting also lift the
T3325 restriction. -/
@[req "REQ-24301-5.6.1.6-043" "REQ-24301-5.6.1.6-044" "REQ-24301-5.6.1.6-045"]
theorem mayAttempt_during_t3325_also (running : Bool) (e : CounterExemption)
    (h : (e.hasEmergencyPdn || e.newPlmn || e.exception.applies) = true) :
    mayAttemptDuringT3325 running e = true := by
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> simp [mayAttemptDuringT3325, h]

/-- An MMTEL voice request while T3325 runs gets a notification. -/
@[req "REQ-24301-5.6.1.6-046"]
def t3325MmtelNotification (mmtelVoice t3325Running : Bool) : Bool := mmtelVoice && t3325Running

/-- Other than packet services from EMM-IDLE: abort and release locally. -/
@[req "REQ-24301-5.6.1.6-047"]
def t3417OtherServicesIdle (t : Trigger) (idle packetServices : Bool) : Option AbnEffect :=
  if t = .t3417Expiry ∧ idle = true ∧ packetServices = false then
    some { abortsProcedure := true, releasesResources := true }
  else none

/-- In EMM-CONNECTED mode: abort, the request with "active" flag or the 1xCS fallback is failed,
and the UE stays in EMM-CONNECTED mode. -/
@[req "REQ-24301-5.6.1.6-048" "REQ-24301-5.6.1.6-049"]
def t3417Connected (t : Trigger) (connected activeFlag onexCsfb : Bool) : Option AbnEffect :=
  if t = .t3417Expiry ∧ connected = true then
    some { abortsProcedure := true, considersFailed := activeFlag || onexCsfb,
           staysConnected := true }
  else none

/-! ## d) T3417ext or T3417ext-mt expired -/

/-- Without a cancellation request GERAN or UTRAN is selected, and without a suitable cell the
abort is indicated with EU2 and ATTEMPTING-TO-UPDATE; with one, only EU2 and
ATTEMPTING-TO-UPDATE. -/
@[req "REQ-24301-5.6.1.6-050" "REQ-24301-5.6.1.6-051" "REQ-24301-5.6.1.6-052"
  "REQ-24301-5.6.1.6-053"]
def t3417extExpired (t : Trigger) (cancellationReceived cellFound : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t = .t3417extExpiry then
    some (if cancellationReceived then ({}, failedUpdate)
      else (geranUtranPlan, if cellFound then {} else failedIndicated))
  else none

/-! ## e) Other reject causes -/

@[req "REQ-24301-5.6.1.6-054" "REQ-24301-5.6.1.6-055" "REQ-24301-5.6.1.6-056"]
def otherCauseCsfb (t : Trigger) (c : SrCtx) (cellFound : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t = .otherCauseReject ∧ c.csfb = true ∧ c.csfbCancelled = false then
    some (geranUtranPlan, if cellFound then {} else failedIndicated)
  else none

@[req "REQ-24301-5.6.1.6-057"]
def otherCauseCancelled (t : Trigger) (c : SrCtx) : Option AbnEffect :=
  if t = .otherCauseReject ∧ c.csfb = true ∧ c.csfbCancelled = true then some failedUpdate
  else none

/-- 1xCS fallback selects cdma2000 1x; with dual Rx/Tx and enhanced 1xCS fallback a tracking area
update follows on entering EMM-IDLE. -/
@[req "REQ-24301-5.6.1.6-058" "REQ-24301-5.6.1.6-059"]
def otherCauseOnex (t : Trigger) (c : SrCtx) (enteringIdle : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t = .otherCauseReject ∧ c.onexCsfb = true then
    some ({ selectsCdma := true }, { performsTau := c.dualRxTx && c.supportsEnhanced1xCsfb && enteringIdle })
  else none

/-- Every request of case e is aborted, its timers stopped and its resources released; one that is
not for CS or 1xCS fallback also enters EMM-REGISTERED. -/
@[req "REQ-24301-5.6.1.6-060" "REQ-24301-5.6.1.6-061"]
def otherCauseGeneral (t : Trigger) (c : SrCtx) : Option AbnEffect :=
  if t = .otherCauseReject then
    some (if c.csfb || c.onexCsfb then abortAndRelease
      else { abortAndRelease with state := .registered })
  else none

/-! ## f) Tracking area updating triggered -/

/-- The UE aborts, stops the timers, performs the tracking area update with the "active" or
"signalling active" flag set, and for a CS or 1xCS fallback that was not cancelled sends the
EXTENDED SERVICE REQUEST on the existing connection afterwards. -/
@[req "REQ-24301-5.6.1.6-062" "REQ-24301-5.6.1.6-063" "REQ-24301-5.6.1.6-064"]
def onTauTriggered (t : Trigger) (flag : TauFlag) (c : SrCtx) : Option AbnEffect :=
  if t = .tauTriggered then
    some { abortsProcedure := true, stoppedTimers := allSrTimers, performsTau := true,
           tauFlag := some flag,
           sendsEsrAfterTau := (c.csfb || c.onexCsfb) && !c.csfbCancelled }
  else none

/-! ## h) Detach procedure collision -/

/-- What the UE does with a DETACH REQUEST that collides with the service request. -/
structure DetachPlan where
  selectsGeranUtran : Bool := false
  selectsCdma : Bool := false
  abortsServiceRequest : Bool := false
  progressesDetach : Bool := false
  indicatesAbortToMm : Bool := false
  /-- To the MM sublayer or the cdma2000 upper layers. -/
  indicatesFallbackFailed : Bool := false
  deriving DecidableEq, Repr

/-- "re-attach required" in EMM-SERVICE-REQUEST-INITIATED: CS fallback selects GERAN or UTRAN and
indicates the abort only without a suitable cell, 1xCS fallback selects cdma2000 1x, anything else
aborts the service request and progresses the detach. -/
@[req "REQ-24301-5.6.1.6-067" "REQ-24301-5.6.1.6-068" "REQ-24301-5.6.1.6-069"
  "REQ-24301-5.6.1.6-070"]
def detachReattachRequired (t : Trigger) (serviceRequestInitiated : Bool) (c : SrCtx)
    (cellFound : Bool) : Option DetachPlan :=
  match t with
  | .detachRequest .reattachRequired _ =>
    if !serviceRequestInitiated then none
    else if c.csfb then some { selectsGeranUtran := true, indicatesAbortToMm := !cellFound }
    else if c.onexCsfb then some { selectsCdma := true }
    else some { abortsServiceRequest := true, progressesDetach := true }
  | _ => none

/-- With "re-attach required", a request for neither CS nor 1xCS fallback is aborted and the
detach progressed. -/
@[req "REQ-24301-5.6.1.6-073"]
theorem detach_reattach_other (cause : Option Nat) (c : SrCtx) (cellFound : Bool)
    (h1 : c.csfb = false) (h2 : c.onexCsfb = false) :
    detachReattachRequired (.detachRequest .reattachRequired cause) true c cellFound =
      some { abortsServiceRequest := true, progressesDetach := true } := by
  simp [detachReattachRequired, h1, h2]

/-- "re-attach not required" with a cause other than #2 or none: abort and progress the detach,
and report a failed CS or 1xCS fallback that was not for an emergency call. -/
@[req "REQ-24301-5.6.1.6-074" "REQ-24301-5.6.1.6-075" "REQ-24301-5.6.1.6-076"]
def detachNoReattach (t : Trigger) (serviceRequestInitiated : Bool) (c : SrCtx)
    (emergencyCall : Bool) : Option DetachPlan :=
  match t with
  | .detachRequest .reattachNotRequired cause =>
    if !serviceRequestInitiated || cause == some 2 then none
    else some { abortsServiceRequest := true, progressesDetach := true,
                indicatesFallbackFailed := (c.csfb || c.onexCsfb) && !emergencyCall }
  | _ => none

/-- A detach handled as "IMSI detach": that detach type, or "re-attach not required" with
cause #2. -/
def Trigger.isImsiDetach : Trigger → Bool
  | .detachRequest .imsiDetach _ => true
  | .detachRequest .reattachNotRequired cause => cause == some 2
  | _ => false

/-- IMSI detach: a request for SMS over NAS or non-emergency CS fallback is aborted and the detach
progressed; otherwise both procedures are progressed. -/
@[req "REQ-24301-5.6.1.6-077" "REQ-24301-5.6.1.6-078" "REQ-24301-5.6.1.6-079"]
def detachImsi (t : Trigger) (serviceRequestInitiated smsOverNas : Bool) (c : SrCtx)
    (emergencyCall : Bool) : Option DetachPlan :=
  if t.isImsiDetach && serviceRequestInitiated then
    some (if smsOverNas || (c.csfb && !emergencyCall) then
      { abortsServiceRequest := true, progressesDetach := true }
    else { progressesDetach := true })
  else none

/-! ## i), j) Transmission failure -/

/-- TAI change and current TAI not in the TAI list: abort to perform tracking area updating with
the "active" or "signalling active" flag, then send the EXTENDED SERVICE REQUEST for a CS or 1xCS
fallback that was not cancelled. -/
@[req "REQ-24301-5.6.1.6-081" "REQ-24301-5.6.1.6-082" "REQ-24301-5.6.1.6-083"]
def txFailureTaiOutside (t : Trigger) (taiInList : Bool) (flag : TauFlag) (c : SrCtx) :
    Option AbnEffect :=
  if t = .txFailureTaiChange ∧ taiInList = false then
    some { abortsProcedure := true, performsTau := true, tauFlag := some flag,
           sendsEsrAfterTau := (c.csfb || c.onexCsfb) && !c.csfbCancelled }
  else none

/-- Restart, except for cases p) and q) which abort, enter EMM-REGISTERED, stop T3417 and release
the connection and resources locally. -/
def restartUnlessPOrQ (srCase : SrCase) : AbnEffect :=
  if srCase == .p || srCase == .q then
    { abortsProcedure := true, state := .registered, stoppedTimers := [.t3417],
      releasesNasConnection := true, releasesResources := true }
  else { restarts := true }

@[req "REQ-24301-5.6.1.6-084" "REQ-24301-5.6.1.6-085"]
def txFailureTaiInList (t : Trigger) (taiInList : Bool) (srCase : SrCase) : Option AbnEffect :=
  if t = .txFailureTaiChange ∧ taiInList = true then some (restartUnlessPOrQ srCase) else none

@[req "REQ-24301-5.6.1.6-086" "REQ-24301-5.6.1.6-087"]
def txFailureWithoutTaiChange (t : Trigger) (srCase : SrCase) : Option AbnEffect :=
  if t = .txFailureNoTaiChange then some (restartUnlessPOrQ srCase) else none

/-! ## l) "Extended wait time" from the lower layers -/

/-- Abort, enter EMM-REGISTERED and stop T3417, T3417ext and T3417ext-mt. -/
@[req "REQ-24301-5.6.1.6-089"]
def extendedWaitAbort (t : Trigger) : Option AbnEffect :=
  match t with
  | .extendedWaitTime _ =>
    some { abortsProcedure := true, stoppedTimers := allSrTimers, state := .registered }
  | _ => none

/-- The message the request was carried in, with its low priority indicator where it has one. -/
inductive SentMessage where
  | extendedServiceRequest (lowPriorityIndicator : Bool)
  | controlPlaneServiceRequest (lowPriorityIndicator : Bool)
  | serviceRequest
  | emmTransport
  deriving DecidableEq, Repr

/-- What the UE does with a wait time received from the lower layers. -/
inductive WaitHandling where
  | startT3346 (value : Nat)
  | startT3448 (value : Nat)
  | ignored
  deriving DecidableEq, Repr

/-- The low priority indicator of the message, or the configuration where the message has
none. -/
def SentMessage.lowPriority (configured : Bool) : SentMessage → Bool
  | .extendedServiceRequest i | .controlPlaneServiceRequest i => i
  | .serviceRequest | .emmTransport => configured

/-- T3346 is started with the "Extended wait time" for low priority requests, and for other
requests in NB-S1 mode of a UE not using AC11 to 15; otherwise the value is ignored. -/
@[req "REQ-24301-5.6.1.6-090" "REQ-24301-5.6.1.6-091" "REQ-24301-5.6.1.6-092"
  "REQ-24301-5.6.1.6-093"]
def extendedWaitTimer (t : Trigger) (message : SentMessage)
    (configuredLowPriority nbS1 ac11to15 : Bool) : Option WaitHandling :=
  match t with
  | .extendedWaitTime v =>
    some (if message.lowPriority configuredLowPriority || (nbS1 && !ac11to15) then .startT3346 v
      else .ignored)
  | _ => none

/-- CS fallback not cancelled in CS/PS mode 1: select GERAN or UTRAN; the abort is indicated only
without a suitable cell. -/
@[req "REQ-24301-5.6.1.6-094" "REQ-24301-5.6.1.6-095" "REQ-24301-5.6.1.6-096"]
def extendedWaitCsfb (t : Trigger) (c : SrCtx) (csPsMode1 cellFound : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  match t with
  | .extendedWaitTime _ =>
    if c.csfb && !c.csfbCancelled && csPsMode1 then
      some (geranUtranPlan, { indicatesAbortToMm := !cellFound })
    else none
  | _ => none

/-- CS fallback for emergency call not cancelled: the UE may select GERAN or UTRAN and does not
indicate an abort. -/
@[req "REQ-24301-5.6.1.6-097" "REQ-24301-5.6.1.6-098"]
def extendedWaitCsfbEmergency (t : Trigger) (c : SrCtx) (emergencyCall selects : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  match t with
  | .extendedWaitTime _ =>
    if c.csfb && emergencyCall && !c.csfbCancelled then
      some ({ selectsGeranUtran := selects }, { indicatesAbortToMm := false })
    else none
  | _ => none

/-- A request of the SMS entity with T3246 not running, in CS/PS mode 1: the UE may select GERAN
or UTRAN. -/
@[req "REQ-24301-5.6.1.6-101"]
def extendedWaitSms (t : Trigger) (smsEntityRequest t3246Running csPsMode1 selects : Bool) :
    Option CsfbPlan :=
  match t with
  | .extendedWaitTime _ =>
    if smsEntityRequest && !t3246Running && csPsMode1 then
      some { selectsGeranUtran := selects }
    else none
  | _ => none

/-! ## la) "Extended wait time CP data" from the lower layers -/

@[req "REQ-24301-5.6.1.6-102"]
def extendedWaitCpDataAbort (t : Trigger) (forControlPlaneUserData : Bool) : Option AbnEffect :=
  match t with
  | .extendedWaitTimeCpData _ =>
    if forControlPlaneUserData then
      some { abortsProcedure := true, stoppedTimers := [.t3417], state := .registered }
    else none
  | _ => none

/-- NB-S1 mode: T3448 if supported, otherwise T3346, started with the "Extended wait time CP
data"; in other cases the value is ignored. -/
@[req "REQ-24301-5.6.1.6-103" "REQ-24301-5.6.1.6-104" "REQ-24301-5.6.1.6-105"]
def extendedWaitCpDataTimer (t : Trigger) (nbS1 supportsT3448 : Bool) : Option WaitHandling :=
  match t with
  | .extendedWaitTimeCpData v =>
    some (if !nbS1 then .ignored else if supportsT3448 then .startT3448 v else .startT3346 v)
  | _ => none

/-! ## m) Timer T3346 is running -/

/-- Exceptions to the T3346 restriction. -/
structure T3346Exemptions where
  paging : Bool := false
  ac11to15 : Bool := false
  /-- An emergency PDN connection is established or being established. -/
  emergencyPdn : Bool := false
  /-- CS or 1xCS fallback for emergency call requested by the upper layer. -/
  emergencyFallback : Bool := false
  /-- A PDN connection without low priority indication is established or being established. -/
  pdnWithoutLowPriority : Bool := false
  /-- T3346 was started by the rejection of a request with the low priority indicator. -/
  startedByLowPriorityReject : Bool := false
  exception : ExceptionData := {}
  /-- T3346 was started while the connection used establishment cause "MO exception data". -/
  startedOnMoExceptionData : Bool := false
  /-- A MUSIM UE in EMM-CONNECTED mode asks the network to release the connection. -/
  musimRelease : Bool := false
  deriving DecidableEq, Repr

/-- While T3346 runs the procedure is started only for the listed exceptions. -/
@[req "REQ-24301-5.6.1.6-106" "REQ-24301-5.6.1.6-107" "REQ-24301-5.6.1.6-108"
  "REQ-24301-5.6.1.6-109"]
def mayStartDuringT3346 (t3346Running : Bool) (e : T3346Exemptions) : Bool :=
  !t3346Running || e.paging || e.ac11to15 || e.emergencyPdn || e.emergencyFallback ||
    (e.pdnWithoutLowPriority && e.startedByLowPriorityReject) ||
    (e.exception.applies && !e.startedOnMoExceptionData) || e.musimRelease

/-- Emergency fallback, a PDN connection without low priority after a low priority rejection, and
exception data reporting when T3346 was not started on "MO exception data" also lift the
restriction. -/
@[req "REQ-24301-5.6.1.6-110" "REQ-24301-5.6.1.6-111" "REQ-24301-5.6.1.6-112"
  "REQ-24301-5.6.1.6-113"]
theorem mayStart_during_t3346_also (running : Bool) (e : T3346Exemptions)
    (h : e.emergencyFallback = true ∨
      (e.pdnWithoutLowPriority = true ∧ e.startedByLowPriorityReject = true) ∨
      (e.exception.applies = true ∧ e.startedOnMoExceptionData = false)) :
    mayStartDuringT3346 running e = true := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [mayStartDuringT3346, h]
  · simp [mayStartDuringT3346, h1, h2]
  · simp [mayStartDuringT3346, h1, h2]

/-- A MUSIM UE that asks for the release of the connection is not restricted. -/
@[req "REQ-24301-5.6.1.6-114"]
theorem mayStart_during_t3346_musim (running : Bool) (e : T3346Exemptions)
    (h : e.musimRelease = true) : mayStartDuringT3346 running e = true := by
  simp [mayStartDuringT3346, h]

/-- While T3346 runs, a mobile originated CS fallback that is not an emergency call, in CS/PS
mode 1: select GERAN or UTRAN; the abort is indicated only without a suitable cell. -/
@[req "REQ-24301-5.6.1.6-115" "REQ-24301-5.6.1.6-116" "REQ-24301-5.6.1.6-117"]
def t3346MoCsfb (t3346Running moCsfbRequest emergencyCall csPsMode1 cellFound : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t3346Running && moCsfbRequest && !emergencyCall && csPsMode1 then
    some (geranUtranPlan, { indicatesAbortToMm := !cellFound })
  else none

/-- While T3346 runs, a CS fallback for emergency call: the UE may select GERAN or UTRAN and does
not indicate an abort. -/
@[req "REQ-24301-5.6.1.6-118" "REQ-24301-5.6.1.6-119"]
def t3346CsfbEmergency (t3346Running emergencyCsfbRequest selects : Bool) :
    Option (CsfbPlan × AbnEffect) :=
  if t3346Running && emergencyCsfbRequest then
    some ({ selectsGeranUtran := selects }, { indicatesAbortToMm := false })
  else none

/-- While T3346 runs, a request of the SMS entity with T3246 not running, in CS/PS mode 1: the UE
may select GERAN or UTRAN. -/
@[req "REQ-24301-5.6.1.6-120"]
def t3346Sms (t3346Running smsEntityRequest t3246Running csPsMode1 selects : Bool) :
    Option CsfbPlan :=
  if t3346Running && smsEntityRequest && !t3246Running && csPsMode1 then
    some { selectsGeranUtran := selects }
  else none

/-- While T3346 runs, a mobile originated 1xCS fallback selects cdma2000 1x; for an emergency call
the UE may. -/
@[req "REQ-24301-5.6.1.6-121" "REQ-24301-5.6.1.6-122"]
def t3346Onex (t3346Running onexRequest emergencyCall selects : Bool) : Option CsfbPlan :=
  if t3346Running && onexRequest then
    some { selectsCdma := !emergencyCall || selects }
  else none

/-! ## n) No suitable GERAN or UTRAN cell found -/

/-- CS fallback redirected and no cell found: indicate the abort with EU2 and
ATTEMPTING-TO-UPDATE, abort, stop T3417ext or T3417ext-mt and release locally. -/
@[req "REQ-24301-5.6.1.6-124" "REQ-24301-5.6.1.6-125"]
def noSuitableCell (t : Trigger) (c : SrCtx) : Option AbnEffect :=
  if t = .redirectionNoCell ∧ c.csfb = true then
    some { failedIndicated with
      abortsProcedure := true, stoppedTimers := [.t3417ext, .t3417extMt],
      releasesResources := true }
  else none

/-! ## o) Timer T3448 is running -/

/-- The control plane optimizations a UE is using. -/
inductive CpUsage where
  | onlyCpCiot
  | onlyCpCiotAndOverheadReduction
  | other
  deriving DecidableEq, Repr

/-- While T3448 runs a UE in EMM-IDLE mode does not request user data over the control plane
unless it uses AC11 to 15, uses only control plane optimizations and received a paging, or reports
exception data. -/
@[req "REQ-24301-5.6.1.6-126" "REQ-24301-5.6.1.6-127" "REQ-24301-5.6.1.6-128"
  "REQ-24301-5.6.1.6-129"]
def mayInitiateCpUserData (t3448Running idle ac11to15 : Bool) (usage : CpUsage) (paging : Bool)
    (x : ExceptionData) : Bool :=
  !(t3448Running && idle) || ac11to15 ||
    ((usage == .onlyCpCiot || usage == .onlyCpCiotAndOverheadReduction) && paging) || x.applies

/-! ## p) Timer T3447 is running -/

/-- Exceptions to the T3447 restriction. -/
structure T3447Exemptions where
  paging : Bool := false
  ac11to15 : Bool := false
  emergencyPdn : Bool := false
  musimRelease : Bool := false
  exception : ExceptionData := {}
  deriving DecidableEq, Repr

/-- While T3447 runs no service request is started except for the listed exceptions. -/
@[req "REQ-24301-5.6.1.6-130" "REQ-24301-5.6.1.6-131" "REQ-24301-5.6.1.6-132"
  "REQ-24301-5.6.1.6-133"]
def mayStartDuringT3447 (t3447Running : Bool) (e : T3447Exemptions) : Bool :=
  !t3447Running || e.paging || e.ac11to15 || e.emergencyPdn || e.musimRelease ||
    e.exception.applies

/-- A MUSIM release request and exception data reporting also lift the T3447 restriction. -/
@[req "REQ-24301-5.6.1.6-134" "REQ-24301-5.6.1.6-135"]
theorem mayStart_during_t3447_also (running : Bool) (e : T3447Exemptions)
    (h : (e.musimRelease || e.exception.applies) = true) :
    mayStartDuringT3447 running e = true := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h <;> simp [mayStartDuringT3447, h]

end FiveGLean.TS24301.ServiceRequestAbnormal
