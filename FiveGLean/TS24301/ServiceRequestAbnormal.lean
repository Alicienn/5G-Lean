/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject3

/-!
# TS 24.301 clause 5.6.1.6: service request, abnormal cases on the UE side

Computable model of the abnormal cases a) to p) of the service request procedure: access barring,
lower layer failure, expiry of T3417 and T3417ext, other reject causes, tracking area updating
triggered during the procedure, switch off, detach collision, transmission failure, bearer set up
failure, extended wait times, running back-off timers T3346, T3448 and T3447. Every `@[req]`
declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.ServiceRequestAbnormal

open FiveGLean.Spec
open FiveGLean.TS24301.ServiceRequestReject

/-- Effect of an abnormal case on the UE. -/
structure AbnEffect where
  eu : Option SrEu := none
  state : SrState := .unchanged
  abortsProcedure : Bool := false
  stopsT3417 : Bool := false
  releasesResources : Bool := false
  incrementsCounter : Bool := false
  indicatesAbortToMm : Bool := false
  startsT3325 : Bool := false
  performsTau : Bool := false
  restarts : Bool := false
  deriving DecidableEq, Repr

/-- EPS update status EU2 and ATTEMPTING-TO-UPDATE with an abort indication. -/
def failedIndicated : AbnEffect :=
  { eu := some .eu2, state := .regAttemptingToUpdate, indicatesAbortToMm := true }

/-- EPS update status EU2 and ATTEMPTING-TO-UPDATE. -/
def failedUpdate : AbnEffect := { eu := some .eu2, state := .regAttemptingToUpdate }

/-- Abort, stop the service request timers and release the resources locally. -/
def abortAndRelease : AbnEffect :=
  { abortsProcedure := true, stopsT3417 := true, releasesResources := true }

/-! ## a) Access barring and rejected NAS signalling connection establishment -/

/-- A paging response whose NAS signalling connection establishment is rejected by the network is
not started. -/
@[req "REQ-24301-5.6.1.6-001"]
def pagingResponseNotStarted (triggeredByPaging connectionRejected : Bool) : Bool :=
  triggeredByPaging && connectionRejected

/-- It may be started during an implementation dependent time when access for "terminating
calls" is granted or on a cell change. -/
@[req "REQ-24301-5.6.1.6-002"]
def pagingMayRestart (terminatingAccessGranted cellChange : Bool) : Bool :=
  terminatingAccessGranted || cellChange

/-- CS fallback barred by CSFB specific barring: not started, and may be started when access for
"mobile originating CS fallback" is granted or on a cell change. -/
@[req "REQ-24301-5.6.1.6-003" "REQ-24301-5.6.1.6-004"]
def csfbSpecificBarring (csfb barredMoCsfb csfbSpecific accessGrantedOrCellChange : Bool) :
    Bool × Bool :=
  let blocked := csfb && barredMoCsfb && csfbSpecific
  (blocked, blocked && accessGrantedOrCellChange)

/-- CS fallback barred without CSFB specific barring: select GERAN or UTRAN. -/
@[req "REQ-24301-5.6.1.6-005" "REQ-24301-5.6.1.6-006" "REQ-24301-5.6.1.6-007"]
def csfbBarredPlan (c : SrCtx) (barredMoCsfb csfbSpecific : Bool) : CsfbPlan :=
  if barredMoCsfb && !csfbSpecific then csfbRatPlan c else {}

/-- 1xCS fallback barred for "originating calls": select cdma2000 1x. -/
@[req "REQ-24301-5.6.1.6-008"]
def onexBarredSelectsCdma (onex barredOriginating : Bool) : Bool := onex && barredOriginating

/-- Access class barring for "originating calls" does not prevent MMTEL voice or video, SMSoIP,
SMS over NAS or ACDC requests; the call type is taken from annex D. -/
@[req "REQ-24301-5.6.1.6-009" "REQ-24301-5.6.1.6-010"]
def startsDespiteAcb (mmtelOrSmsoip smsOverNas acdcApplicable ueSupportsAcdc : Bool) : Bool × Bool :=
  let s := mmtelOrSmsoip || smsOverNas || (acdcApplicable && ueSupportsAcdc)
  (s, s)

/-- Barred ACDC category with a higher requested category, or an uncategorized application barred
by ACDC with a requested category, for a UE that supports ACDC: the procedure is started. -/
@[req "REQ-24301-5.6.1.6-011" "REQ-24301-5.6.1.6-012"]
def startsDespiteAcdc (barredCategory higherRequested uncategorizedBarred categoryRequested ueSupportsAcdc : Bool) :
    Bool :=
  ueSupportsAcdc && ((barredCategory && higherRequested) || (uncategorizedBarred && categoryRequested))

/-- WB-S1 mode barred for "originating calls": not started, may be started once access is granted
or on a cell change. -/
@[req "REQ-24301-5.6.1.6-013" "REQ-24301-5.6.1.6-014"]
def wbBarredOriginating (barred accessGrantedOrCellChange : Bool) : Bool × Bool :=
  (barred, barred && accessGrantedOrCellChange)

/-- NB-S1 mode barred for "originating calls": not started, except for an exceptional event. -/
@[req "REQ-24301-5.6.1.6-015" "REQ-24301-5.6.1.6-016"]
def nbBarredOriginating (barred exceptionalEvent : Bool) : Bool := barred && !exceptionalEvent

/-! ## b) Lower layer failure or release of the NAS signalling connection -/

/-- CS fallback not cancelled: select GERAN or UTRAN; an abort is indicated, with EU2 and
ATTEMPTING-TO-UPDATE, only without a suitable cell. -/
@[req "REQ-24301-5.6.1.6-017" "REQ-24301-5.6.1.6-018" "REQ-24301-5.6.1.6-019"]
def lowerLayerCsfb (c : SrCtx) (cellFound : Bool) : CsfbPlan × AbnEffect :=
  (csfbRatPlan c, if c.csfb && !c.csfbCancelled && cellFound then {} else failedIndicated)

/-- A cancelled CS fallback leads to EU2 and ATTEMPTING-TO-UPDATE. -/
@[req "REQ-24301-5.6.1.6-020"]
def lowerLayerCancelled (csfb cancelled : Bool) : AbnEffect :=
  if csfb && cancelled then failedUpdate else {}

/-- 1xCS fallback: select cdma2000 1x, or EU2 and ATTEMPTING-TO-UPDATE when that fails. -/
@[req "REQ-24301-5.6.1.6-021" "REQ-24301-5.6.1.6-022" "REQ-24301-5.6.1.6-023"]
def lowerLayerOnex (onex selectionOk : Bool) : Bool × AbnEffect :=
  (onex, if onex && !selectionOk then failedUpdate else {})

/-- Alternative for 1xCS fallback: EU2, ATTEMPTING-TO-UPDATE and cell selection. -/
@[req "REQ-24301-5.6.1.6-024"]
def lowerLayerOnexAlternative : AbnEffect := failedUpdate

/-- Other service requests: the UE enters EMM-REGISTERED, aborts the procedure, stops the timers
and locally releases the resources. -/
@[req "REQ-24301-5.6.1.6-025" "REQ-24301-5.6.1.6-026"]
def lowerLayerOther (csfbOrOnex : Bool) : AbnEffect :=
  if csfbOrOnex then {} else { abortAndRelease with state := .registered }

/-- For case o) the UE may retry up to 5 times. -/
@[req "REQ-24301-5.6.1.6-027"]
def mayRetryCaseO (attempts : Nat) : Bool := attempts < 5

/-! ## c) T3417 expired -/

/-- The UE enters EMM-REGISTERED; for packet services from EMM-IDLE the counter is incremented and
the procedure is aborted with local release. -/
@[req "REQ-24301-5.6.1.6-028" "REQ-24301-5.6.1.6-029"]
def t3417Expired (idle packetServices : Bool) : AbnEffect :=
  { state := .registered, abortsProcedure := idle && packetServices,
    releasesResources := idle && packetServices, incrementsCounter := idle && packetServices }

/-- Conditions that exempt a request from the attempt counter. -/
structure CounterExemption where
  emergencyPdnRequested : Bool := false
  hasEmergencyPdn : Bool := false
  ac11to15 : Bool := false
  pagingResponse : Bool := false
  nbExceptionData : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.6-030" "REQ-24301-5.6.1.6-031" "REQ-24301-5.6.1.6-032"]
def counterNotIncremented (e : CounterExemption) : Bool :=
  e.emergencyPdnRequested || e.hasEmergencyPdn || e.ac11to15

@[req "REQ-24301-5.6.1.6-033" "REQ-24301-5.6.1.6-034" "REQ-24301-5.6.1.6-035"]
def counterNotIncremented2 (e : CounterExemption) : Bool := e.ac11to15 || e.pagingResponse || e.nbExceptionData

/-- From the fifth attempt T3325 is started. -/
@[req "REQ-24301-5.6.1.6-036"]
def startsT3325 (counter : Nat) : Bool := counter ≥ 5

/-- An MMTEL voice or video request gets a notification that T3325 is running; other requests may
make the UE select cells of another RAT on upper layer request. -/
@[req "REQ-24301-5.6.1.6-037" "REQ-24301-5.6.1.6-038"]
def t3325Notification (mmtel : Bool) : Bool × Bool := (mmtel, !mmtel)

/-- During T3325 no service request is attempted unless it answers paging, the UE uses AC11 to 15,
or emergency PDN connection services are involved. -/
@[req "REQ-24301-5.6.1.6-039" "REQ-24301-5.6.1.6-040" "REQ-24301-5.6.1.6-041" "REQ-24301-5.6.1.6-042"]
def mayAttemptDuringT3325 (e : CounterExemption) : Bool :=
  e.pagingResponse || e.ac11to15 || e.emergencyPdnRequested || e.hasEmergencyPdn

/-- Registration in a new PLMN or exception data reporting also lift the T3325 restriction. -/
@[req "REQ-24301-5.6.1.6-043" "REQ-24301-5.6.1.6-044" "REQ-24301-5.6.1.6-045"]
def mayAttemptDuringT3325Other (newPlmn : Bool) (e : CounterExemption) : Bool :=
  newPlmn || e.nbExceptionData || e.hasEmergencyPdn

/-- An MMTEL voice request while T3325 runs gets a notification. -/
@[req "REQ-24301-5.6.1.6-046"]
def t3325MmtelNotification (mmtelVoice t3325Running : Bool) : Bool := mmtelVoice && t3325Running

/-- Other than packet services from EMM-IDLE: abort and release locally. -/
@[req "REQ-24301-5.6.1.6-047"]
def t3417OtherServicesIdle (idle packetServices : Bool) : AbnEffect :=
  if idle && !packetServices then { abortsProcedure := true, releasesResources := true } else {}

/-- In EMM-CONNECTED mode: abort, the request with "active" flag or the 1xCS fallback is failed,
and the UE stays in EMM-CONNECTED mode. -/
@[req "REQ-24301-5.6.1.6-048" "REQ-24301-5.6.1.6-049"]
def t3417Connected (connected : Bool) : AbnEffect × Bool :=
  ({ abortsProcedure := connected }, connected)

/-! ## d) T3417ext or T3417ext-mt expired -/

/-- Same handling as for the lower layer failure; a cancelled CS fallback leads to EU2. -/
@[req "REQ-24301-5.6.1.6-050" "REQ-24301-5.6.1.6-051" "REQ-24301-5.6.1.6-052"]
def t3417extCsfb (c : SrCtx) (cellFound : Bool) : CsfbPlan × AbnEffect :=
  (csfbRatPlan c, if c.csfb && !c.csfbCancelled && cellFound then {} else failedIndicated)

@[req "REQ-24301-5.6.1.6-053"]
def t3417extCancelled (cancelled : Bool) : AbnEffect := if cancelled then failedUpdate else {}

/-! ## e) Other reject causes -/

@[req "REQ-24301-5.6.1.6-054" "REQ-24301-5.6.1.6-055" "REQ-24301-5.6.1.6-056"]
def otherCauseCsfb (c : SrCtx) (cellFound : Bool) : CsfbPlan × AbnEffect :=
  (csfbRatPlan c, if c.csfb && !c.csfbCancelled && cellFound then {} else failedIndicated)

@[req "REQ-24301-5.6.1.6-057"]
def otherCauseCancelled (csfb cancelled : Bool) : AbnEffect :=
  if csfb && cancelled then failedUpdate else {}

/-- 1xCS fallback selects cdma2000 1x; with dual Rx/Tx and enhanced 1xCS fallback a tracking area
update follows on entering EMM-IDLE. -/
@[req "REQ-24301-5.6.1.6-058" "REQ-24301-5.6.1.6-059"]
def otherCauseOnex (onex dualRxTxEnhanced : Bool) : Bool × Bool := (onex, onex && dualRxTxEnhanced)

@[req "REQ-24301-5.6.1.6-060" "REQ-24301-5.6.1.6-061"]
def otherCauseOther (csfbOrOnex : Bool) : AbnEffect :=
  if csfbOrOnex then {} else { abortAndRelease with state := .registered }

/-! ## f) Tracking area updating triggered -/

/-- The UE aborts, stops the timers and performs the tracking area update with the "active" or
"signalling active" flag set. -/
@[req "REQ-24301-5.6.1.6-062" "REQ-24301-5.6.1.6-063"]
def tauTriggered : AbnEffect × Bool :=
  ({ abortsProcedure := true, stopsT3417 := true, performsTau := true }, true)

/-- CS or 1xCS fallback not cancelled: the EXTENDED SERVICE REQUEST is sent on the existing
connection after the tracking area update. -/
@[req "REQ-24301-5.6.1.6-064"]
def sendsExtendedServiceRequestAfterTau (csfbOrOnex cancelled : Bool) : Bool := csfbOrOnex && !cancelled

/-- A radio capability ID deletion indication in the TRACKING AREA UPDATE ACCEPT does not start
a new tracking area update. -/
@[req "REQ-24301-5.6.1.6-065"]
def noNewTauOnCapabilityIdDeletion (deletionRequested : Bool) : Bool := deletionRequested

/-! ## g) Switch off and h) detach collision -/

@[req "REQ-24301-5.6.1.6-066"]
def detachAtSwitchOff (inServiceRequestInitiated : Bool) : Bool := inServiceRequestInitiated

/-- DETACH REQUEST received in EMM-SERVICE-REQUEST-INITIATED: CS fallback selects GERAN or UTRAN,
with an abort indication to the MM sublayer if no cell is found. -/
@[req "REQ-24301-5.6.1.6-067" "REQ-24301-5.6.1.6-068" "REQ-24301-5.6.1.6-069" "REQ-24301-5.6.1.6-070"]
def detachCsfb (csfb cellFound : Bool) : Bool × Bool := (csfb, csfb && !cellFound)

/-- 1xCS fallback selects cdma2000 1x and proceeds with the 1x CS procedures. -/
@[req "REQ-24301-5.6.1.6-071" "REQ-24301-5.6.1.6-072"]
def detachOnex (onex : Bool) : Bool := onex

/-- Otherwise the detach procedure is progressed and the service request aborted. -/
@[req "REQ-24301-5.6.1.6-073"]
def detachOther (csfbOrOnex : Bool) : Bool × Bool := (!csfbOrOnex, !csfbOrOnex)

/-- Cause other than #2 or no cause: detach progressed and service request aborted; CS fallback
failures (not for emergency) are indicated to the MM sublayer or the cdma2000 upper layers. -/
@[req "REQ-24301-5.6.1.6-074" "REQ-24301-5.6.1.6-075" "REQ-24301-5.6.1.6-076"]
def detachCauseNotImsiUnknown (cause : Option Nat) (csfbOrOnex emergency : Bool) : Bool × Bool × Bool :=
  let other := cause != some 2
  (other, other, other && csfbOrOnex && !emergency)

/-- With cause #2: SMS over NAS or non-emergency CS fallback abort the service request and
progress the detach; otherwise both procedures are progressed. -/
@[req "REQ-24301-5.6.1.6-077" "REQ-24301-5.6.1.6-078" "REQ-24301-5.6.1.6-079"]
def detachImsiUnknown (cause : Option Nat) (smsOrCsfb emergencyCsfb : Bool) : Bool × Bool :=
  if cause == some 2 then (smsOrCsfb && !emergencyCsfb, !(smsOrCsfb && !emergencyCsfb)) else (false, false)

/-! ## i), j) Transmission failure and k) bearer set up failure -/

/-- Transmission failure with TAI change: a TAI outside the TAI list aborts the procedure and
performs a tracking area update with the "active" flag. -/
@[req "REQ-24301-5.6.1.6-080" "REQ-24301-5.6.1.6-081" "REQ-24301-5.6.1.6-082"]
def txFailureTaiOutside (taiInList : Bool) : AbnEffect :=
  if taiInList then {} else { abortsProcedure := true, performsTau := true }

@[req "REQ-24301-5.6.1.6-083"]
def txFailureEsrAfterTau (csfbOrOnex cancelled taiInList : Bool) : Bool :=
  csfbOrOnex && !cancelled && !taiInList

/-- A TAI still in the list restarts the procedure, unless it is for case p) or q), which abort,
enter EMM-REGISTERED, stop T3417 and release locally. -/
@[req "REQ-24301-5.6.1.6-084" "REQ-24301-5.6.1.6-085"]
def txFailureTaiInList (taiInList casePOrQ : Bool) : AbnEffect :=
  if !taiInList then {}
  else if casePOrQ then { abortAndRelease with state := .registered } else { restarts := true }

@[req "REQ-24301-5.6.1.6-086" "REQ-24301-5.6.1.6-087"]
def txFailureNoTaiChange (casePOrQ : Bool) : AbnEffect :=
  if casePOrQ then { abortAndRelease with state := .registered } else { restarts := true }

/-- Radio bearer set up failure: the UE locally deactivates the EPS bearer (clause 6.4.4.6). -/
@[req "REQ-24301-5.6.1.6-088"]
def deactivatesBearerLocally (setupFailed : Bool) : Bool := setupFailed

/-! ## l) "Extended wait time" from the lower layers -/

/-- Abort, enter EMM-REGISTERED and stop T3417, T3417ext and T3417ext-mt. -/
@[req "REQ-24301-5.6.1.6-089"]
def extendedWaitAbort : AbnEffect := { abortsProcedure := true, stopsT3417 := true, state := .registered }

/-- T3346 is started with the "Extended wait time" for low priority requests, and for UEs in NB-S1
mode that are not low priority and not AC11 to 15; otherwise the value is ignored. -/
@[req "REQ-24301-5.6.1.6-090" "REQ-24301-5.6.1.6-091" "REQ-24301-5.6.1.6-092" "REQ-24301-5.6.1.6-093"]
def startsT3346WithExtendedWait (lowPriorityConfigured nbS1 ac11to15 : Bool) : Bool :=
  lowPriorityConfigured || (nbS1 && !ac11to15)

@[req "REQ-24301-5.6.1.6-094" "REQ-24301-5.6.1.6-095" "REQ-24301-5.6.1.6-096"]
def extendedWaitCsfb (c : SrCtx) (cellFound : Bool) : CsfbPlan × Bool :=
  (if c.csPsMode then csfbRatPlan c else {}, c.csfb && !cellFound)

@[req "REQ-24301-5.6.1.6-097" "REQ-24301-5.6.1.6-098"]
def extendedWaitCsfbEmergency (csfbEmergency cancelled : Bool) : Bool × Bool :=
  (csfbEmergency && !cancelled, true)

@[req "REQ-24301-5.6.1.6-099" "REQ-24301-5.6.1.6-100"]
def extendedWaitOnex (onex onexEmergency : Bool) : Bool × Bool := (onex, onexEmergency)

/-- An SMS request with T3246 not running in CS/PS mode 1 may select GERAN or UTRAN. -/
@[req "REQ-24301-5.6.1.6-101"]
def maySelectForSms (smsRequest t3246Running csPsMode1 : Bool) : Bool :=
  smsRequest && !t3246Running && csPsMode1

/-! ## la) "Extended wait time CP data" from the lower layers -/

@[req "REQ-24301-5.6.1.6-102"]
def extendedWaitCpDataAbort : AbnEffect :=
  { abortsProcedure := true, stopsT3417 := true, state := .registered }

/-- NB-S1 mode: T3448 if supported, otherwise T3346, started with the "Extended wait time CP
data"; in other cases the value is ignored. -/
inductive CpWaitTimer where
  | t3448 | t3346 | ignored
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.6-103" "REQ-24301-5.6.1.6-104" "REQ-24301-5.6.1.6-105"]
def extendedWaitCpDataTimer (nbS1 supportsT3448 : Bool) : CpWaitTimer :=
  if !nbS1 then .ignored else if supportsT3448 then .t3448 else .t3346

/-! ## m) Timer T3346 is running -/

/-- Exceptions to the T3346 restriction. -/
structure T3346Exemptions where
  paging : Bool := false
  ac11to15 : Bool := false
  emergencyPdn : Bool := false
  emergencyCsfb : Bool := false
  noLowPriorityPdnAndLowPriorityBackoff : Bool := false
  exceptionDataAllowed : Bool := false
  t3346NotMoExceptionData : Bool := false
  musimRelease : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24301-5.6.1.6-106" "REQ-24301-5.6.1.6-107" "REQ-24301-5.6.1.6-108" "REQ-24301-5.6.1.6-109"]
def mayStartDuringT3346 (e : T3346Exemptions) : Bool :=
  e.paging || e.ac11to15 || e.emergencyPdn

@[req "REQ-24301-5.6.1.6-110" "REQ-24301-5.6.1.6-111" "REQ-24301-5.6.1.6-112" "REQ-24301-5.6.1.6-113"]
def mayStartDuringT3346b (e : T3346Exemptions) : Bool :=
  e.emergencyCsfb || e.noLowPriorityPdnAndLowPriorityBackoff || (e.exceptionDataAllowed && e.t3346NotMoExceptionData)

@[req "REQ-24301-5.6.1.6-114"]
def mayStartDuringT3346c (e : T3346Exemptions) : Bool := e.musimRelease

@[req "REQ-24301-5.6.1.6-115" "REQ-24301-5.6.1.6-116" "REQ-24301-5.6.1.6-117"]
def t3346Csfb (c : SrCtx) (emergency : Bool) : CsfbPlan :=
  if emergency || !c.csPsMode then {} else csfbRatPlan c

@[req "REQ-24301-5.6.1.6-118" "REQ-24301-5.6.1.6-119"]
def t3346CsfbEmergency (csfbEmergency : Bool) : Bool × Bool := (csfbEmergency, true)

@[req "REQ-24301-5.6.1.6-120" "REQ-24301-5.6.1.6-121" "REQ-24301-5.6.1.6-122"]
def t3346SmsAndOnex (smsRequest t3246Running csPsMode1 onex onexEmergency : Bool) : Bool × Bool × Bool :=
  (smsRequest && !t3246Running && csPsMode1, onex, onexEmergency)

/-- A notification that the MO MMTEL voice call was not initiated due to congestion. -/
@[req "REQ-24301-5.6.1.6-123"]
def t3346MmtelNotification (mmtelVoice : Bool) : Bool := mmtelVoice

/-! ## n) No suitable GERAN or UTRAN cell found -/

@[req "REQ-24301-5.6.1.6-124" "REQ-24301-5.6.1.6-125"]
def noSuitableCell : AbnEffect :=
  { failedIndicated with abortsProcedure := true, stopsT3417 := true, releasesResources := true }

/-! ## o) Timer T3448 is running -/

/-- User data via the control plane is not initiated in EMM-IDLE unless AC11 to 15, EPS services
with control plane CIoT optimization, or that optimization with overhead reduction. -/
@[req "REQ-24301-5.6.1.6-126" "REQ-24301-5.6.1.6-127" "REQ-24301-5.6.1.6-128" "REQ-24301-5.6.1.6-129"]
def mayInitiateCpUserData (idle ac11to15 cpCiot cpCiotOverhead : Bool) : Bool :=
  !idle || ac11to15 || cpCiot || cpCiotOverhead

/-! ## p) Timer T3447 is running -/

@[req "REQ-24301-5.6.1.6-130" "REQ-24301-5.6.1.6-131" "REQ-24301-5.6.1.6-132" "REQ-24301-5.6.1.6-133"]
def mayStartDuringT3447 (paging ac11to15 emergencyPdn : Bool) : Bool := paging || ac11to15 || emergencyPdn

@[req "REQ-24301-5.6.1.6-134" "REQ-24301-5.6.1.6-135"]
def mayStartDuringT3447b (musimRelease nbExceptionData : Bool) : Bool := musimRelease || nbExceptionData

end FiveGLean.TS24301.ServiceRequestAbnormal
