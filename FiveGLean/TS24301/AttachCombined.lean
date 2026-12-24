/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachMore
import FiveGLean.TS24301.TauCombinedReject

/-!
# TS 24.301 clause 5.5.1.3: combined attach (UE and MME behaviour)

Computable model of the combined attach procedure: initiation (5.5.1.3.1, 5.5.1.3.2), common
procedures (5.5.1.3.3), the accept (5.5.1.3.4.2), the "EPS services only" success with an EMM
cause (5.5.1.3.4.3), the reject per EMM cause (5.5.1.3.5) and the abnormal cases (5.5.1.3.6). The
pieces shared with the normal attach (`AttachReject`) and with the combined tracking area update
(`TauCombined`) are reused. Every `@[req]` declaration cites at most four requirements, all of
which it encodes.
-/

namespace FiveGLean.TS24301.AttachCombined

open FiveGLean.Spec
open FiveGLean.TS24301.AttachReject
open FiveGLean.TS24301.Tau

/-- A combined attach indicates "combined EPS/IMSI attach" in the EPS attach type IE. -/
def combinedAttachType (combined : Bool) : Bool := combined

/-- IEs added by a combined attach: TMSI status without a valid TMSI, Old LAI with a valid LAI,
TMSI based NRI container with a valid TMSI, and "SMS only" in the additional update type. -/
@[req "REQ-24301-5.5.1.3.2-001" "REQ-24301-5.5.1.3.2-002" "REQ-24301-5.5.1.3.2-003"]
def combinedAttachIes (validTmsi validLai : Bool) : CombinedIes := combinedIes validTmsi validLai

def combinedAttachSmsOnly (requestedSmsOnly : Bool) : Bool := requestedSmsOnly

/-- The network may initiate EMM common procedures depending on IMSI, GUTI and KSI. -/
def mayInitiateCommonProcedures (imsiOrGutiOrKsiReceived : Bool) : Bool := imsiOrGutiOrKsiReceived

/-- The accept follows the attach accept for EPS services. -/
def combinedAcceptBase (followsEpsAccept : Bool) : Bool := followsEpsAccept

/-- A TMSI reallocation starts T3450 and moves the MME to EMM-COMMON-PROCEDURE-INITIATED. -/
@[req "REQ-24301-5.5.1.3.4.2-003"]
def combinedMmeTmsiRealloc (reallocate : Bool) : MmeAfterTmsiRealloc := mmeTmsiReallocation reallocate

/-- Whether a TAI list conforms: under the operator policy, without "SMS only" it spans at most one
location area. -/
@[req "REQ-24301-5.5.1.3.4.2-004" "REQ-24301-5.5.3.3.4.2-005"]
def combinedTaiListConforms (operatorPolicy smsOnlyIndicated : Bool) (areas : Nat) : Bool :=
  !(operatorPolicy && !smsOnlyIndicated) || areas ≤ 1

/-- TMSI handling at the UE and reset of the "SIM/USIM considered invalid for non-GPRS" counter. -/
@[req "REQ-24301-5.5.1.3.4.2-005" "REQ-24301-5.5.1.3.4.2-006" "REQ-24301-5.5.1.3.4.2-007" "REQ-24301-5.5.1.3.4.2-008"]
def combinedAttachTmsi (oldTmsi : Option Nat) (imsiIncluded : Bool) (newTmsi : Option Nat) :
    Option Nat :=
  combinedTmsiAfterAccept oldTmsi imsiIncluded newTmsi

def combinedAttachResetsCounter (maintainsCounter : Bool) : Bool := maintainsCounter

/-- The non-EPS part of the ATTACH ACCEPT of a UE accepted for EPS services and "SMS only". -/
structure SmsAcceptIes where
  smsOnlyInResult : Bool
  nonBroadcastLai : Bool
  newTmsi : Option Nat
  deriving DecidableEq, Repr

/-- "SMS only" is indicated when requested or decided by the network; SMS in MME then needs a
non-broadcast LAI; an allocated TMSI differs from all assigned ones. -/
@[req "REQ-24301-5.5.1.3.4.2-010" "REQ-24301-5.5.1.3.4.2-011" "REQ-24301-5.5.1.3.4.2-012"]
def combinedAttachSmsAccept (requestedSmsOnly requestedCombined decidesSmsOnly smsInMme allocatesTmsi : Bool)
    (assignedTmsis : List Nat) : SmsAcceptIes :=
  let smsOnly := requestedSmsOnly || (requestedCombined && decidesSmsOnly)
  { smsOnlyInResult := smsOnly, nonBroadcastLai := smsOnly && smsInMme,
    newTmsi := if allocatesTmsi then some (assignedTmsis.foldl max 0 + 1) else none }

/-- CS fallback and T3246 rules after the accept. -/
structure CsfbRules where
  mayAttemptCsfbForMo : Bool
  mayStopT3246 : Bool
  deriving DecidableEq, Repr

/-- With "SMS only" a mode 2 UE, or a mode 1 UE with IMS voice, does not attempt CS fallback for
mobile originating services; without it and without low priority a running T3246 may stop. -/
@[req "REQ-24301-5.5.1.3.4.2-013" "REQ-24301-5.5.1.3.4.2-014"]
def combinedAttachCsfbRules (mode : CsPsMode) (smsOnly lowPriority t3246Running : Bool) : CsfbRules :=
  { mayAttemptCsfbForMo := mayUseCsfbForMo mode smsOnly,
    mayStopT3246 := t3246Running && mayStopT3246 smsOnly lowPriority }

/-- A LAI in a forbidden list is removed; the CS PLMN joins the equivalent PLMN list. -/
@[req "REQ-24301-5.5.1.3.4.2-015" "REQ-24301-5.5.1.3.4.2-016"]
def combinedAttachLaiLists (regional roaming : List Nat) (lai : Nat) (eplmn : List Nat)
    (csPlmn gutiPlmn : Nat) : (List Nat × List Nat) × List Nat :=
  (removeForbiddenLai regional roaming lai, eplmnWithCsPlmn eplmn csPlmn gutiPlmn)

/-- What the UE does when the accept carries the default bearer request it asked for. -/
structure AfterAccept where
  sendsCompleteWithBearerAccept : Bool
  emmRegistered : Bool
  mmIdle : Bool
  eu : EuStatus
  deriving DecidableEq, Repr

/-- ATTACH COMPLETE with ACTIVATE DEFAULT EPS BEARER CONTEXT ACCEPT, then EMM-REGISTERED, MM-IDLE
and EU1 UPDATED. -/
@[req "REQ-24301-5.5.1.3.4.2-017" "REQ-24301-5.5.1.3.4.2-018"]
def combinedUeOnAccept (requestedPdn carriesDefaultBearerRequest : Bool) : Option AfterAccept :=
  if requestedPdn && carriesDefaultBearerRequest then
    some { sendsCompleteWithBearerAccept := true, emmRegistered := true, mmIdle := true, eu := .eu1 }
  else none

/-- A move to another radio access technology. -/
structure RatMove where
  attemptsGeranOrUtran : Bool
  disablesEutra : Bool
  deriving DecidableEq, Repr

/-- A mode 1 UE without IMS voice moves to GERAN or UTRAN and disables E-UTRA on "SMS only" or
"CS Fallback not preferred". -/
@[req "REQ-24301-5.5.1.3.4.2-019" "REQ-24301-5.5.3.3.4.2-018"]
def combinedRatAfterSmsOnly (mode : CsPsMode) (smsOnlyOrNotPreferred : Bool) : RatMove :=
  let move := disablesEutraOnSmsOnly mode smsOnlyOrNotPreferred
  { attemptsGeranOrUtran := move, disablesEutra := move }

/-- The MME on ATTACH COMPLETE. -/
structure MmeOnComplete where
  stopsT3450 : Bool
  emmRegistered : Bool
  deriving DecidableEq, Repr

/-- ATTACH COMPLETE stops T3450 and moves the MME to EMM-REGISTERED. -/
@[req "REQ-24301-5.5.1.3.4.2-020"]
def combinedMmeOnComplete : MmeOnComplete := { stopsT3450 := true, emmRegistered := true }

/-- After an N1 to S1 change, identification or security mode control is needed for an SRVCC capable
UE with an emergency PDN connection and no IMEI or IMEISV, when the network supports SRVCC for IMS
emergency sessions. -/
@[req "REQ-24301-5.5.1.3.4.2-021"]
def combinedMmeNeedsImei (afterN1ToS1 networkSrvccEmergency emergencyPdn ueSrvccToGeranUtran hasImeiOrImeisv : Bool) :
    Bool :=
  afterN1ToS1 && networkSrvccEmergency && emergencyPdn && ueSrvccToGeranUtran && !hasImeiOrImeisv

/-- An "EPS services only" outcome of the combined attach, where T3410 (not T3430) runs. -/
structure AttachEpsOnly where
  stopsT3410 : Bool := true
  outcome : EpsOnlyOutcome
  deriving DecidableEq, Repr

/-- The tracking area updating outcome with T3410 stopped instead of T3430. -/
def attachEpsOnly (o : EpsOnlyOutcome) : AttachEpsOnly := { outcome := { o with stopsT3430 := false } }

/-- An outcome that changes nothing. -/
def noAttachEpsOnly : AttachEpsOnly := { stopsT3410 := false, outcome := {} }

/-- Cause #2: T3410 stops, the counter is reset, U3, identities deleted, NORMAL-SERVICE. -/
@[req "REQ-24301-5.5.1.3.4.3-003" "REQ-24301-5.5.1.3.4.3-004" "REQ-24301-5.5.1.3.4.3-005"]
def ca2State (cause : Nat) : AttachEpsOnly :=
  if cause == 2 then attachEpsOnly (eoCause2State cause) else noAttachEpsOnly

/-- Cause #2: a maintained non-GPRS counter is set to its maximum. -/
@[req "REQ-24301-5.5.1.3.4.3-007"]
def ca2Usim (cause : Nat) (maintainsNonGprsCounter : Bool) : EpsOnlyOutcome :=
  if cause == 2 then cause2Usim cause maintainsNonGprsCounter else {}

/-- Cause #2: the USIM is invalid for non-EPS services until switch off, USIM removal or T3245
expiry. -/
@[req "REQ-24301-5.5.1.3.4.3-006"]
def ca2UsimInvalidity (cause : Nat) : Option UsimInvalidity :=
  if cause == 2 then some { eps := false, nonEps := true } else none

/-- Cause #2: a pending CS fallback emergency call leads to GERAN or UTRAN; a mode 1 UE without IMS
voice disables E-UTRA. -/
@[req "REQ-24301-5.5.1.3.4.3-008" "REQ-24301-5.5.1.3.4.3-009"]
def ca2Fallback (cause : Nat) (c : CombinedCtx) : EpsOnlyOutcome :=
  if cause == 2 then
    { selectGeranUtran := c.emergencyCsfbPending, attemptEmergencyCall := c.emergencyCsfbPending,
      disableEutra := c.mode == .mode1ImsVoiceNotAvailable }
  else {}

/-- Causes #16 and #17: T3410 stops, MM idle, counter incremented unless 5. -/
@[req "REQ-24301-5.5.1.3.4.3-010" "REQ-24301-5.5.1.3.4.3-011"]
def ca1617Counter (cause counter : Nat) : AttachEpsOnly × Nat :=
  if cause == 16 || cause == 17 then
    (attachEpsOnly (cause1617Counter cause counter).1, (cause1617Counter cause counter).2)
  else (noAttachEpsOnly, counter)

/-- Counter below 5: T3411; counter 5: T3402 (modes 2 and 1 with IMS voice) or GERAN/UTRAN. -/
@[req "REQ-24301-5.5.1.3.4.3-012" "REQ-24301-5.5.1.3.4.3-013" "REQ-24301-5.5.1.3.4.3-014"]
def ca1617Timers (cause : Nat) (c : CombinedCtx) (counter : Nat) : EpsOnlyOutcome :=
  if cause != 16 && cause != 17 then {}
  else if counter < 5 then cause1617Below5 cause counter
  else if counter == 5 then
    match c.mode with
    | .mode2 | .mode1ImsVoiceAvailable =>
        { startsT3402 := true, eu := some .eu1, state := some .attemptingToUpdateMm }
    | .mode1ImsVoiceNotAvailable => { selectGeranUtran := true, disableEutra := true }
  else {}

/-- Cause #18: T3410 stops, counter reset, EU1, NORMAL-SERVICE, MM idle with U2. -/
@[req "REQ-24301-5.5.1.3.4.3-015" "REQ-24301-5.5.1.3.4.3-016"]
def ca18State (cause : Nat) : AttachEpsOnly :=
  if cause == 18 then attachEpsOnly (eoCause18State cause) else noAttachEpsOnly

@[req "REQ-24301-5.5.1.3.4.3-017" "REQ-24301-5.5.1.3.4.3-018"]
def ca18Rest (cause : Nat) (c : CombinedCtx) : EpsOnlyOutcome :=
  if cause == 18 then
    { selectGeranUtran := c.mode == .mode1ImsVoiceNotAvailable,
      disableEutra := c.mode == .mode1ImsVoiceNotAvailable,
      notifyCsUnavailable := c.mode != .mode1ImsVoiceNotAvailable, noFurtherCombined := true }
  else {}

/-- Cause #18: no combined attach or update with this PLMN until switch off or USIM removal. -/
@[req "REQ-24301-5.5.1.3.4.3-019"]
def ca18CombinedBarred (cause : Nat) (samePlmn switchedOff uiccRemoved : Bool) : Bool :=
  cause == 18 && samePlmn && !switchedOff && !uiccRemoved

/-- Cause #22: T3410 stops, counter 5, T3402, EU1, ATTEMPTING-TO-UPDATE-MM, MM idle. -/
@[req "REQ-24301-5.5.1.3.4.3-020" "REQ-24301-5.5.1.3.4.3-021" "REQ-24301-5.5.1.3.4.3-022"]
def ca22State (cause : Nat) : AttachEpsOnly :=
  if cause == 22 then attachEpsOnly (eoCause22State cause) else noAttachEpsOnly

/-- No EMM cause or an untreated one: the combined attach failed for non-EPS services. -/
@[req "REQ-24301-5.5.1.3.4.3-023"]
def untreatedCauseFailsAttachNonEps (emmCause : Option Nat) : Bool :=
  (untreatedCauseFailsNonEps emmCause).failedForNonEps

/-- How a successful combined attach is taken. -/
inductive CombinedResult where
  | epsAndSmsOnly
  | epsAndNonEps
  deriving DecidableEq, Repr

/-- After an "SMS only" request, an accept for EPS and non-EPS services is taken as "SMS only". -/
@[req "REQ-24301-5.5.1.3.6-002"]
def combinedResultAfterAccept (requestedSmsOnly : Bool) (indicated : CombinedResult) : CombinedResult :=
  if requestedSmsOnly && indicated == .epsAndNonEps then .epsAndSmsOnly else indicated

/-- EPS only success with no EMM cause or one not treated in 5.5.1.3.4.3: T3410 stops, MM idle,
counter incremented unless 5. -/
@[req "REQ-24301-5.5.1.3.6-003" "REQ-24301-5.5.1.3.6-004" "REQ-24301-5.5.1.3.6-005"]
def combinedAbnormalEpsOnly (emmCause : Option Nat) (counter : Nat) : Option (AttachEpsOnly × Nat) :=
  if untreatedCause emmCause then
    some (attachEpsOnly (abnormalEpsOnly emmCause counter).1,
      (abnormalEpsOnly emmCause counter).2)
  else none

@[req "REQ-24301-5.5.1.3.6-006" "REQ-24301-5.5.1.3.6-007"]
def combinedAbnormalTimers (emmCause : Option Nat) (mode : CsPsMode) (counter t3402Value : Nat) :
    EpsOnlyOutcome :=
  if !untreatedCause emmCause then {}
  else if counter < 5 then abnormalBelow5 emmCause counter
  else if counter == 5 then
    match mode with
    | .mode2 | .mode1ImsVoiceAvailable =>
        { startsT3402 := t3402Value != 0, eu := some .eu1, state := some .attemptingToUpdateMm }
    | .mode1ImsVoiceNotAvailable => { selectGeranUtran := true }
  else {}

/-- At counter 5 with a zero T3402 value, a UE that would run T3402 acts as at its expiry. -/
@[req "REQ-24301-5.5.1.3.6-008" "REQ-24301-5.5.3.3.6-008"]
def combinedActsAsT3402Expired (emmCause : Option Nat) (mode : CsPsMode)
    (counter t3402Value : Nat) : Bool :=
  untreatedCause emmCause && counter == 5 && mode != .mode1ImsVoiceNotAvailable && t3402Value == 0

/-- A radio access technology the UE tries to select. -/
inductive OtherRat where
  | geran
  | utran
  | ngRan
  deriving DecidableEq, Repr

/-- A mode 1 UE without IMS voice attempts to select GERAN, UTRAN or NG-RAN. -/
@[req "REQ-24301-5.5.1.3.6-009"]
def combinedAbnormalTargets (emmCause : Option Nat) (mode : CsPsMode) (counter : Nat) :
    List OtherRat :=
  if untreatedCause emmCause && counter == 5 && mode == .mode1ImsVoiceNotAvailable then
    [.geran, .utran, .ngRan]
  else []

/-- In the case of 5.5.1.2.6 with a modification, the UE attempts to select GERAN, UTRAN or
NG-RAN. -/
@[req "REQ-24301-5.5.1.3.6-016"]
def combinedAbnormalTargets5 : List OtherRat := [.geran, .utran, .ngRan]

/-- A mode 1 UE without IMS voice selects GERAN, UTRAN or NG-RAN; E-UTRA may be disabled on GERAN
or UTRAN, and must not be disabled on NG-RAN when "No E-UTRA Disabling In 5GS" is enabled. -/
@[req "REQ-24301-5.5.1.3.6-010" "REQ-24301-5.5.1.3.6-011"]
def combinedAbnormalRat (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  AttachAbnormal.mayDisableEutra selectsGeranUtran selectsNgRan noDisablingIn5gs

/-- With a CS fallback call or emergency call pending, GERAN or UTRAN is selected: MM and CC
procedures on a suitable cell, else the abort is indicated to the MM sublayer. -/
def attachCsfbOnAbnormal (callPending cellFound : Bool) : CsfbOutcome :=
  { selectGeranUtran := callPending, proceedMmCc := callPending && cellFound,
    abortToMm := callPending && !cellFound }

@[req "REQ-24301-5.5.1.3.6-012" "REQ-24301-5.5.1.3.6-013"]
def combinedAbnormalCsfb (callPending cellFound : Bool) : CsfbOutcome :=
  attachCsfbOnAbnormal callPending cellFound

/-- The update status after the abnormal case depends on the attach attempt counter. -/
@[req "REQ-24301-5.5.1.3.6-014" "REQ-24301-5.5.1.3.6-015"]
def combinedAbnormalStatus (counter : Nat) : AbnormalStatus :=
  abnormalUpdateStatus counter false

/-- Counter 5 variant: RAT selection and CS fallback. -/
@[req "REQ-24301-5.5.1.3.6-017" "REQ-24301-5.5.1.3.6-018"]
def combinedAbnormalRat5 (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  AttachAbnormal.mayDisableEutra selectsGeranUtran selectsNgRan noDisablingIn5gs

@[req "REQ-24301-5.5.1.3.6-019" "REQ-24301-5.5.1.3.6-020"]
def combinedAbnormalCsfb5 (callPending cellFound : Bool) : CsfbOutcome :=
  attachCsfbOnAbnormal callPending cellFound

/-! ### Reject (5.5.1.3.5) -/

/-- A request accepted neither for EPS nor for non-EPS services is answered with ATTACH REJECT. -/
@[req "REQ-24301-5.5.1.3.5-001"]
def mmeAnswerCombinedAttach (epsAcceptable nonEpsAcceptable : Bool) (cause : Nat) : Option AttachRejectMsg :=
  if !epsAcceptable && !nonEpsAcceptable then some { emmCause := cause } else none

/-- A failed default bearer rejects a combined attach as in `AttachReject.mmePdnAttachReject`. -/
@[req "REQ-24301-5.5.1.3.5-003" "REQ-24301-5.5.1.3.5-004" "REQ-24301-5.5.1.3.5-005" "REQ-24301-5.5.1.3.5-006"]
def mmeCombinedPdnReject (ueSupportsNoPdn mmeSupportsNoPdn includedPdnRequest : Bool)
    (failure : Option DefaultBearerFailure) (esmCause : Nat) (policyUses15 addsExtendedCause : Bool) :
    Option AttachRejectMsg :=
  mmePdnAttachReject ueSupportsNoPdn mmeSupportsNoPdn includedPdnRequest failure esmCause policyUses15
    addsExtendedCause

/-- Congestion and service gap control give #22 with T3346. -/
@[req "REQ-24301-5.5.1.3.5-007" "REQ-24301-5.5.1.3.5-008"]
def mmeCombinedCongestionReject (nasCongestion serviceGap assignsRemaining : Bool)
    (backoff t3447Remaining : Nat) : Option AttachRejectMsg :=
  mmeCongestionReject nasCongestion false false serviceGap assignsRemaining backoff t3447Remaining

/-- CIoT core network redirection gives #31 by operator policy. -/
@[req "REQ-24301-5.5.1.3.5-009"]
def mmeCombinedRejectCause (congestion serviceGap redirection : Bool) : Option Nat :=
  mmeAttachRejectCause congestion false serviceGap redirection

/-- As for the normal attach, and the UE also enters MM IDLE when it stops T3410. -/
@[req "REQ-24301-5.5.1.3.5-010" "REQ-24301-5.5.1.3.5-011"]
def ueCombinedAttachRejectReceived (integrityProtected : Bool) (cause : Nat) : RejectReception :=
  let r := ueOnAttachRejectReceived integrityProtected cause
  { r with entersMmIdle := r.stopsT3410 }

/-- Effect of a combined attach reject: the EPS part of the normal attach reject plus the extras
of the combined procedure (MM update status, PLMN selection, E-UTRA handling). -/
structure CombinedAttachReject where
  base : AttachRejectEffect := {}
  extra : CombinedExtra := {}
  deriving DecidableEq, Repr

def CombinedAttachReject.merge (a b : CombinedAttachReject) : CombinedAttachReject :=
  { base := AttachRejectEffect.merge a.base b.base, extra := CombinedExtra.merge a.extra b.extra }

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS and non-EPS, EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.1.3.5-013" "REQ-24301-5.5.1.3.5-015"]
def cr368State (cause : Nat) : CombinedAttachReject :=
  if cause == 3 || cause == 6 || cause == 8 then { base := c368State cause } else {}

/-- #3, #6, #8: the USIM is invalid for EPS and non-EPS services. -/
@[req "REQ-24301-5.5.1.3.5-014"]
def cr368Usim (cause : Nat) : Option UsimInvalidity :=
  if cause == 3 || cause == 6 || cause == 8 then c368UsimInvalidity cause else none

@[req "REQ-24301-5.5.1.3.5-016" "REQ-24301-5.5.1.3.5-017" "REQ-24301-5.5.1.3.5-018" "REQ-24301-5.5.1.3.5-019"]
def cr368Counters (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 3 || cause == 6 || cause == 8 then { base := c368Counters cause c } else {}

@[req "REQ-24301-5.5.1.3.5-020"]
def cr8FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 8 then c8FiveGs cause singleReg else none

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.1.3.5-021" "REQ-24301-5.5.1.3.5-023" "REQ-24301-5.5.1.3.5-024"]
def cr7State (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 7 then { base := c7State cause c } else {}

/-- #7: the USIM is invalid for EPS services. -/
@[req "REQ-24301-5.5.1.3.5-022"]
def cr7Usim (cause : Nat) : Option UsimInvalidity :=
  if cause == 7 then c7UsimInvalidity cause else none

/-- #7: a UE already IMSI attached for non-EPS services stays so with U2; GERAN or UTRAN is
selected and the MM procedure proceeds. -/
@[req "REQ-24301-5.5.1.3.5-025" "REQ-24301-5.5.1.3.5-026"]
def cr7Fallback (cause : Nat) (imsiAttachedForNonEps : Bool) : CombinedAttachReject :=
  if cause == 7 then
    { extra := { mmUpdate := if imsiAttachedForNonEps then some 2 else none,
                 selectGeranUtran := true, proceedMmCc := true } }
  else {}

/-- #7: E-UTRAN is reselected only after switch off or USIM removal. -/
@[req "REQ-24301-5.5.1.3.5-027"]
def cr7MayReselectEutran (cause : Nat) (switchedOff uiccRemoved : Bool) : Bool :=
  cause != 7 || switchedOff || uiccRemoved

@[req "REQ-24301-5.5.1.3.5-028" "REQ-24301-5.5.1.3.5-029"]
def cr7Delegated (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 7 then { base := c7Delegated cause c } else {}

/-- #11 and #35: EU3, identities deleted, counter reset, equivalent PLMNs deleted, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.1.3.5-030" "REQ-24301-5.5.1.3.5-031" "REQ-24301-5.5.1.3.5-032" "REQ-24301-5.5.1.3.5-033"]
def cr1135State (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 11 || cause == 35 then
    { base := AttachRejectEffect.merge (c1135State cause) (c1135Plmn cause c) }
  else {}

@[req "REQ-24301-5.5.1.3.5-034" "REQ-24301-5.5.1.3.5-035" "REQ-24301-5.5.1.3.5-036"]
def cr1135Rest (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 11 || cause == 35 then
    { base := c1135Delegated cause c, extra := { plmnSelection := true } }
  else {}

/-- #35 in 5GMM, including the reset of the registration attempt counter. -/
@[req "REQ-24301-5.5.1.3.5-037" "REQ-24301-5.5.1.3.5-038" "REQ-24301-5.5.3.3.5-056" "REQ-24301-5.5.3.3.5-057"]
def cr35FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 35 then c35FiveGs cause singleReg else none

/-- #12: EU3, identities deleted, counter reset, LIMITED-SERVICE, the TAI is forbidden for
regional provision. -/
@[req "REQ-24301-5.5.1.3.5-039" "REQ-24301-5.5.1.3.5-040" "REQ-24301-5.5.1.3.5-041" "REQ-24301-5.5.1.3.5-042"]
def cr12State (cause : Nat) (c : RejectCtx) (integrityProtected : Bool) : CombinedAttachReject :=
  if cause == 12 then { base := c12State cause c integrityProtected } else {}

@[req "REQ-24301-5.5.1.3.5-043" "REQ-24301-5.5.1.3.5-044"]
def cr12Delegated (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 12 then { base := c12Delegated cause c } else {}

/-- #13: EU3, identities and equivalent PLMNs deleted, counter reset, LIMITED-SERVICE or optionally
PLMN-SEARCH, and the TAI is forbidden for roaming. -/
@[req "REQ-24301-5.5.1.3.5-045" "REQ-24301-5.5.1.3.5-046" "REQ-24301-5.5.1.3.5-047" "REQ-24301-5.5.1.3.5-048"]
def cr13State (cause : Nat) (c : RejectCtx) (integrityProtected optionalPlmnSearch : Bool) :
    CombinedAttachReject :=
  if cause == 13 then
    { base := AttachRejectEffect.merge (c13State cause c integrityProtected)
        (c13State2 cause c optionalPlmnSearch) }
  else {}

@[req "REQ-24301-5.5.1.3.5-050" "REQ-24301-5.5.1.3.5-051"]
def cr13Rest (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 13 then { base := c13Delegated cause c } else {}

/-- #13: a PLMN selection, unless the UE is registered in N1 mode in dual-registration mode. -/
@[req "REQ-24301-5.5.1.3.5-049"]
def cr13Selection (cause : Nat) (registeredInN1 dualRegistration : Bool) : CombinedAttachReject :=
  if cause == 13 then
    { extra := { plmnSelection := !(registeredInN1 && dualRegistration) } }
  else {}

/-- #14: EU3, identities deleted, counter reset, PLMN-SEARCH and forbidden PLMNs for GPRS. -/
@[req "REQ-24301-5.5.1.3.5-052" "REQ-24301-5.5.1.3.5-053" "REQ-24301-5.5.1.3.5-054"]
def cr14State (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 14 then { base := c14State cause c } else {}

/-- #14: an integrity protected reject sets a maintained PLMN-specific PS-attempt counter to its
maximum. -/
@[req "REQ-24301-5.5.1.3.5-055"]
def cr14SetsPsAttemptCounterMax (cause : Nat) (c : RejectCtx) (maintainsCounter : Bool) : Bool :=
  cause == 14 && c14SetsPsAttemptCounterMax cause c maintainsCounter

/-- What a UE may do after #14. -/
inductive Cause14Option where
  | geranUtranDisablingEutra
  | plmnSelection
  deriving DecidableEq, Repr

structure Cause14Fallback where
  mmUpdate : Option Nat
  options : List Cause14Option
  deriving DecidableEq, Repr

/-- #14: a mode 1 or 2 UE already IMSI attached sets U2; a mode 1 UE supporting A/Gb or Iu mode may
select GERAN or UTRAN (then disabling E-UTRA) or select a PLMN. -/
@[req "REQ-24301-5.5.1.3.5-056" "REQ-24301-5.5.1.3.5-057" "REQ-24301-5.5.1.3.5-058" "REQ-24301-5.5.1.3.5-059"]
def cr14Fallback (cause : Nat) (mode : CsPsMode) (imsiAttachedForNonEps supportsAgbIu : Bool) :
    Option Cause14Fallback :=
  if cause != 14 then none else
  some { mmUpdate := if imsiAttachedForNonEps then some 2 else none,
         options :=
           if mode != .mode2 && supportsAgbIu then [.geranUtranDisablingEutra, .plmnSelection]
           else [] }

/-- #14: a mode 1 UE supporting S1 mode only, or a mode 2 UE, deletes the equivalent PLMN list and
selects a PLMN; legacy handling. -/
@[req "REQ-24301-5.5.1.3.5-060" "REQ-24301-5.5.1.3.5-061"]
def cr14Rest (cause : Nat) (c : RejectCtx) (mode1S1Only mode2 : Bool) : CombinedAttachReject :=
  if cause == 14 then
    { base := { legacyHandled := c.supportsAgbIu },
      extra := { deletesEplmn := mode1S1Only || mode2, plmnSelection := mode1S1Only || mode2 } }
  else {}

/-- #14 in 5GMM, including the reset of the registration attempt counter. -/
@[req "REQ-24301-5.5.1.3.5-062" "REQ-24301-5.5.1.3.5-063" "REQ-24301-5.5.3.3.5-083" "REQ-24301-5.5.3.3.5-084"]
def cr14FiveGs (cause : Nat) (singleReg : Bool) : Option FiveGmmSet :=
  if cause == 14 then c14FiveGs cause singleReg else none

/-- #15: EU3, identities deleted, counter reset, LIMITED-SERVICE, and the TAI stored (and
memorized when unprotected) as in the normal attach. -/
@[req "REQ-24301-5.5.1.3.5-064" "REQ-24301-5.5.1.3.5-065" "REQ-24301-5.5.1.3.5-066" "REQ-24301-5.5.1.3.5-067"]
def cr15State (cause : Nat) (c : RejectCtx) (integrityProtected satelliteNotAllowed atucIncluded : Bool) :
    CombinedAttachReject :=
  if cause == 15 then
    { base := AttachRejectEffect.merge (c15State cause)
        (c15Tai cause c integrityProtected satelliteNotAllowed atucIncluded) }
  else {}

/-- #15 with the Extended EMM cause: as for the normal attach, except that E-UTRA disabling is
followed by a search in another location area or 5GS tracking area. -/
@[req "REQ-24301-5.5.1.3.5-069" "REQ-24301-5.5.1.3.5-070" "REQ-24301-5.5.1.3.5-071" "REQ-24301-5.5.1.3.5-072"]
def cr15Extended (cause : Nat) (wbS1 nbS1 eutraDisablingSupported eutraDisablingEnabled
    satelliteDisablingConfigured integrityOk : Bool) (extended : Option ExtendedEmmCause) :
    ExtendedReaction :=
  if cause != 15 then {} else
  let r := c15Extended cause wbS1 nbS1 eutraDisablingSupported eutraDisablingEnabled
    satelliteDisablingConfigured integrityOk extended
  if r.disablesEutra then { r with search := some .otherLocationAreaOr5gsTrackingArea } else r

/-- #15: without a reaction to the Extended EMM cause, another tracking or location area is
searched. -/
@[req "REQ-24301-5.5.1.3.5-073"]
def cr15Search (cause : Nat) (reaction : ExtendedReaction) : Option CellSearch :=
  if cause != 15 then none else some (reaction.search.getD .otherTrackingOrLocationArea)

@[req "REQ-24301-5.5.1.3.5-074" "REQ-24301-5.5.1.3.5-075"]
def cr15Delegated (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 15 then { base := delegated c } else {}

/-- #22: a usable T3346 is required; the procedure is aborted, counter reset, EU2,
ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.3.5-076" "REQ-24301-5.5.1.3.5-077"]
def cr22State (cause : Nat) (c : RejectCtx) : Option CombinedAttachReject :=
  if cause == 22 && c.t3346.any (fun v => AttachReject.t3346Usable true v c.t3346Deactivated) then
    some { base := c22State cause c }
  else none

/-- #22: a running T3346 is stopped before it is started again. -/
@[req "REQ-24301-5.5.1.3.5-078"]
def cr22T3346Actions (cause : Nat) (running integrityProtected : Bool) (received random : Nat) :
    List T3346Action :=
  if cause == 22 then c22T3346Actions cause running integrityProtected received random else []

/-- #22: the value with which T3346 is started. -/
@[req "REQ-24301-5.5.1.3.5-079" "REQ-24301-5.5.1.3.5-080"]
def cr22Timer (cause : Nat) (integrityProtected : Bool) (received random : Nat) : Option Nat :=
  if cause == 22 then AttachReject.t3346Start cause integrityProtected received random else none

@[req "REQ-24301-5.5.1.3.5-081" "REQ-24301-5.5.1.3.5-082"]
def cr22Delegated (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 22 then { base := c22Delegated cause c } else {}

/-- #25 from a CSG cell, integrity protected: EU3, counter reset, LIMITED-SERVICE. -/
@[req "REQ-24301-5.5.1.3.5-083" "REQ-24301-5.5.1.3.5-084"]
def cr25State (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 25 && c.csgCell && !c.notProtected then { base := c25State cause c } else {}

@[req "REQ-24301-5.5.1.3.5-085"]
def cr25Csg (cause : Nat) (c : RejectCtx) (allowed : List (Nat × Nat)) (csgId plmn : Nat) :
    List (Nat × Nat) :=
  if cause == 25 then c25Csg cause c allowed csgId plmn else allowed

@[req "REQ-24301-5.5.1.3.5-087" "REQ-24301-5.5.1.3.5-088"]
def cr25Delegated (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 25 && c.csgCell && !c.notProtected then { base := c25Delegated cause c } else {}

@[req "REQ-24301-5.5.1.3.5-089"]
def cr25FiveGs (cause : Nat) (csgCell singleReg : Bool) : Option FiveGmmSet :=
  if cause == 25 then c25FiveGs cause csgCell singleReg else none

/-- #31 in a UE that indicated CIoT optimizations and N1 mode: EU3, identities deleted, counter
reset, N1 mode enabled, E-UTRA disabled. -/
@[req "REQ-24301-5.5.1.3.5-090" "REQ-24301-5.5.1.3.5-091" "REQ-24301-5.5.1.3.5-092" "REQ-24301-5.5.1.3.5-093"]
def cr31State (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 31 && c.ciotAndN1Indicated then { base := c31State cause c } else {}

/-- #36: EU3, identities and equivalent PLMNs deleted, forbidden PLMN list, PLMN selection. -/
@[req "REQ-24301-5.5.1.3.5-094" "REQ-24301-5.5.1.3.5-095" "REQ-24301-5.5.1.3.5-096"]
def cr36State (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 36 then { base := c36State cause c } else {}

@[req "REQ-24301-5.5.1.3.5-097" "REQ-24301-5.5.1.3.5-098" "REQ-24301-5.5.1.3.5-099"]
def cr36Rest (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  if cause == 36 then { base := c36Rest cause c, extra := { plmnSelection := true } } else {}

/-- #42: EU2, identities and equivalent PLMNs deleted, counter 5, E-UTRA disabled, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.1.3.5-100" "REQ-24301-5.5.1.3.5-102"]
def cr42State (cause : Nat) : CombinedAttachReject :=
  if cause == 42 then { base := c42State cause } else {}

@[req "REQ-24301-5.5.1.3.5-101"]
def cr42EutraDisabledFor (cause : Nat) (tValue : Option Nat) (implementationValue : Nat) :
    Option Nat :=
  if cause == 42 then c42EutraDisabledFor cause tValue implementationValue else none

/-- The combined attach reject effect of a cause, composed from the pieces above. -/
def combinedAttachRejectFor (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  let parts : List CombinedAttachReject :=
    match cause with
    | 3 | 6 => [cr368State cause, cr368Counters cause c]
    | 8 => [cr368State cause, cr368Counters cause c]
    | 7 => [cr7State cause c, cr7Fallback cause true, cr7Delegated cause c]
    | 11 | 35 => [cr1135State cause c, cr1135Rest cause c]
    | 12 => [cr12State cause c c.notProtected.not, cr12Delegated cause c]
    | 13 => [cr13State cause c c.notProtected.not false, cr13Rest cause c,
        cr13Selection cause false false]
    | 14 => [cr14State cause c]
    | 15 => [cr15State cause c c.notProtected.not false false, cr15Delegated cause c]
    | 22 => [(cr22State cause c).getD {}]
    | 25 => [cr25State cause c, cr25Delegated cause c]
    | 31 => [cr31State cause c]
    | 36 => [cr36State cause c, cr36Rest cause c]
    | 42 => [cr42State cause, { base := delegated c }]
    | _ => []
  parts.foldl CombinedAttachReject.merge {}

end FiveGLean.TS24301.AttachCombined
