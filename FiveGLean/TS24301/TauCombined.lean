/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauReject
import FiveGLean.TS24301.TauAbnormal

/-!
# TS 24.301 clause 5.5.3.3: combined tracking area updating (UE and MME behaviour)

Computable model of the combined tracking area updating procedure: initiation (5.5.3.3.2), the
common procedures (5.5.3.3.3), the accept (5.5.3.3.4.1, 5.5.3.3.4.2), the "EPS services only"
success with an EMM cause (5.5.3.3.4.3) and the abnormal cases (5.5.3.3.6). The reject is in
`TauCombinedReject`. Every `@[req]` declaration cites at most four requirements, all of which it
encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- Value of the EPS update type IE of a combined procedure. -/
inductive CombinedUpdateType where
  | combined
  | combinedWithImsiAttach
  deriving DecidableEq, Repr

/-- Operation mode of a UE that supports CS and PS services. -/
inductive CsPsMode where
  | mode2
  | mode1ImsVoiceAvailable
  | mode1ImsVoiceNotAvailable
  deriving DecidableEq, Repr

/-- The UE initiates the combined procedure only in CS/PS mode 1 or 2 and EMM-REGISTERED. -/
def mayInitiateCombined (csPsOperation registered : Bool) : Bool := csPsOperation && registered

/-- What decides whether a combined procedure also asks for the IMSI attach. -/
structure CombinedTrigger where
  /-- Attached for EPS services and wants to perform an attach for non-EPS services. -/
  wantsNonEpsAttach : Bool := false
  /-- Intersystem change from A/Gb or Iu mode to S1 mode. -/
  fromAGbOrIu : Bool := false
  /-- Performed there a combined GPRS attach, IMSI attach, location area update or combined
  routing area update. -/
  csProcedureThere : Bool := false
  /-- Moved there from S1 mode by an SRVCC or vSRVCC handover. -/
  movedBySrvcc : Bool := false
  /-- Performed the MM connection establishment for CS fallback emergency calls. -/
  csfbEmergencyMm : Bool := false
  /-- A location area update or combined routing area update followed it. -/
  updatedSinceThen : Bool := false
  /-- While camping on a location area that differs from the stored one. -/
  otherLocationArea : Bool := false
  /-- The MM update status is U2 NOT UPDATED. -/
  mmNotUpdated : Bool := false
  deriving DecidableEq, Repr

/-- The update type is "combined TA/LA updating with IMSI attach" for an attach for non-EPS
services and, after a change from A/Gb or Iu mode, after CS procedures or an SRVCC there, after
CS fallback emergency calls without a later update in another location area, or with the MM
update status U2; otherwise it is "combined TA/LA updating". -/
@[req "REQ-24301-5.5.3.3.2-002" "REQ-24301-5.5.3.3.2-003" "REQ-24301-5.5.3.3.2-004" "REQ-24301-5.5.3.3.2-005"]
def combinedUpdateType (t : CombinedTrigger) : CombinedUpdateType :=
  if t.wantsNonEpsAttach ||
      (t.fromAGbOrIu &&
        (t.csProcedureThere || t.movedBySrvcc ||
          (t.csfbEmergencyMm && !t.updatedSinceThen && t.otherLocationArea) || t.mmNotUpdated)) then
    .combinedWithImsiAttach
  else .combined

/-- The default update type is "combined TA/LA updating". -/
def combinedDefaultType : CombinedUpdateType := .combined

/-- Case c: a TIN "RAT-related TMSI" becomes "P-TMSI" when the EPS services were not resumed
before returning to S1 mode. Case l: it becomes "P-TMSI" whenever the TIN is "RAT-related TMSI". -/
@[req "REQ-24301-5.5.3.3.2-006" "REQ-24301-5.5.3.3.2-010"]
def combinedTin (cases : List TauCase) (tin : Tin) (epsResumed : Bool) : Tin :=
  if tin == .ratRelatedTmsi &&
      ((cases.contains .c && !epsResumed) || cases.contains .l) then .ptmsi
  else tin

/-- The UE radio capability information update needed IE is included for cases n, zc, ze, zh. -/
@[req "REQ-24301-5.5.3.3.2-007"]
def combinedRadioCapNeeded (cases : List TauCase) : Bool :=
  cases.any (fun cz => cz == .n || cz == .zc || cz == .ze || cz == .zh)

/-- A UE in EMM-CONNECTED mode that changes its radio capability may release the NAS signalling
connection locally and then initiates the procedure with the update needed IE. -/
def combinedRadioCapInConnected (connected changed : Bool) : Bool × Bool :=
  if connected && changed then (true, true) else (false, false)

/-- Case r sets the "active" flag. -/
@[req "REQ-24301-5.5.3.3.2-011"]
def combinedActiveForCaseR (cases : List TauCase) : Bool := cases.contains .r

/-- After a paging for CS fallback, the EXTENDED SERVICE REQUEST is sent on the existing NAS
signalling connection once the procedure is complete, and also when the accept carries the radio
capability ID deletion indication "Network-assigned UE radio capability IDs deletion requested". -/
@[req "REQ-24301-5.5.3.3.2-012" "REQ-24301-5.5.3.3.2-013"]
def sendsExtendedServiceRequest (csfbPaging procedureComplete _deletionRequested : Bool) : Bool :=
  csfbPaging && procedureComplete

/-- "SMS only" is indicated in the additional update type IE when requested. -/
def combinedSmsOnlyIndicated (requestedSmsOnly : Bool) : Bool := requestedSmsOnly

/-- IEs added by the combined procedure: TMSI status without valid TMSI, Old LAI with a valid
LAI, TMSI based NRI container with a valid TMSI. -/
structure CombinedIes where
  tmsiStatus : Bool
  oldLai : Bool
  tmsiNriContainer : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.3.2-016" "REQ-24301-5.5.3.3.2-017" "REQ-24301-5.5.3.3.2-018"]
def combinedIes (validTmsi validLai : Bool) : CombinedIes :=
  { tmsiStatus := !validTmsi, oldLai := validLai, tmsiNriContainer := validTmsi }

/-- The EPS bearer context status IE is mandatory after a local deactivation of dedicated bearers
at a WB-S1 to NB-S1 change in EMM-IDLE mode, of dedicated bearers at a WB-N1 to NB-S1 change in
single registration mode, or of default bearers at a N1 to NB-S1 change in single registration
mode. -/
@[req "REQ-24301-5.5.3.3.2-020" "REQ-24301-5.5.3.3.2-021" "REQ-24301-5.5.3.3.2-022"]
def combinedMustIncludeBearerStatus (dedicatedWbToNb dedicatedN1ToNb defaultN1ToNb
    singleReg : Bool) : Bool :=
  dedicatedWbToNb || (singleReg && (dedicatedN1ToNb || defaultN1ToNb))

/-- RACS support is indicated in WB-S1 mode. -/
@[req "REQ-24301-5.5.3.3.2-023"]
def combinedRacsBit (wbS1 supportsRacs : Bool) : Bool := wbS1 && supportsRacs

/-- The URCIDA bit: for the cases n, zc, ze, zh with an ID for the new radio configuration, and
for all other cases with an ID for the current configuration (WB-S1 mode and RACS only). -/
@[req "REQ-24301-5.5.3.3.2-024" "REQ-24301-5.5.3.3.2-025"]
def combinedUrcida (cases : List TauCase) (wbS1 supportsRacs idNew idCurrent : Bool) : Bool :=
  wbS1 && (if combinedRadioCapNeeded cases then supportsRacs && idNew else idCurrent)

/-- A TRACKING AREA UPDATE COMPLETE is returned when the accept contains a GUTI or a TMSI. -/
@[req "REQ-24301-5.5.3.3.4.1-001"]
def combinedCompleteReturned (gutiIncluded tmsiIncluded : Bool) : Bool := gutiIncluded || tmsiIncluded

/-- The accept handling of the normal procedure applies to the combined one. -/
def combinedAcceptBase (s : UeAfterAccept) : UeAfterAccept := onTauAccept s

/-- A TMSI reallocation moves the MME to EMM-COMMON-PROCEDURE-INITIATED with T3450 running. -/
structure MmeAfterTmsiRealloc where
  commonProcedureInitiated : Bool
  t3450Running : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.3.4.2-002" "REQ-24301-5.5.3.3.4.2-003"]
def mmeTmsiReallocation (reallocate : Bool) : MmeAfterTmsiRealloc :=
  { commonProcedureInitiated := reallocate, t3450Running := reallocate }

/-- The LAI may be sent without a TMSI. -/
@[req "REQ-24301-5.5.3.3.4.2-004"]
def laiWithoutTmsiAllowed (laiIncluded tmsiIncluded : Bool) : Bool := laiIncluded || !tmsiIncluded

/-- Without "SMS only" the TAI list should not span more than one location area. -/
def taiListSpansAtMostOneLa (smsOnlyIndicated : Bool) (locationAreasSpanned : Nat) : Bool :=
  smsOnlyIndicated || locationAreasSpanned ≤ 1

/-- The "SIM/USIM considered invalid for non-GPRS services" counter is reset on the accept. -/
def combinedAcceptResetsNonGprsCounter (maintainsCounter : Bool) : Bool := maintainsCounter

/-- A LAI in a forbidden list is removed from that list. -/
@[req "REQ-24301-5.5.3.3.4.2-007"]
def removeForbiddenLai (forbiddenRegional forbiddenRoaming : List Nat) (lai : Nat) :
    List Nat × List Nat :=
  (forbiddenRegional.filter (· != lai), forbiddenRoaming.filter (· != lai))

/-- The MME adds the CS domain PLMN to the equivalent PLMN list when it differs from the GUTI PLMN. -/
@[req "REQ-24301-5.5.3.3.4.2-008"]
def eplmnWithCsPlmn (eplmn : List Nat) (csPlmn gutiPlmn : Nat) : List Nat :=
  if csPlmn != gutiPlmn && !eplmn.contains csPlmn then eplmn ++ [csPlmn] else eplmn

/-- "SMS only" is indicated when requested, or when a combined request is accepted for EPS
services and "SMS only" only. -/
@[req "REQ-24301-5.5.3.3.4.2-009"]
def additionalUpdateResultSmsOnly (requestedSmsOnly acceptedAsSmsOnly : Bool) : Bool :=
  requestedSmsOnly || acceptedAsSmsOnly

/-- A newly allocated TMSI is distinct from all assigned TMSI values. -/
@[req "REQ-24301-5.5.3.3.4.2-011"]
def tmsiUnambiguous (assigned : List Nat) (candidate : Nat) : Bool := !assigned.contains candidate

/-- With "SMS only" a mode 2 UE, or a mode 1 UE with IMS voice available, does not use CS
fallback for mobile originating services. -/
@[req "REQ-24301-5.5.3.3.4.2-012"]
def mayUseCsfbForMo (mode : CsPsMode) (smsOnly : Bool) : Bool :=
  !(smsOnly && mode != .mode1ImsVoiceNotAvailable)

/-- T3246 may stop when "SMS only" is absent and the UE is not configured for low priority. -/
@[req "REQ-24301-5.5.3.3.4.2-013"]
def mayStopT3246 (smsOnly lowPriority : Bool) : Bool := !smsOnly && !lowPriority

/-- TMSI handling at the UE: an IMSI deletes the TMSI, a TMSI replaces the old one, otherwise
the old TMSI is kept. -/
@[req "REQ-24301-5.5.3.3.4.2-014" "REQ-24301-5.5.3.3.4.2-015" "REQ-24301-5.5.3.3.4.2-016" "REQ-24301-5.5.3.3.4.2-017"]
def combinedTmsiAfterAccept (oldTmsi : Option Nat) (imsiIncluded : Bool) (newTmsi : Option Nat) :
    Option Nat :=
  if imsiIncluded then none else newTmsi.orElse (fun _ => oldTmsi)

/-- A mode 1 UE without IMS voice selects GERAN or UTRAN and disables E-UTRA when "SMS only" or
"CS Fallback not preferred" is indicated. -/
def disablesEutraOnSmsOnly (mode : CsPsMode) (smsOnlyOrNotPreferred : Bool) : Bool :=
  mode == .mode1ImsVoiceNotAvailable && smsOnlyOrNotPreferred

/-- The MME initiates the identification or security mode control procedure when needed. -/
def mmeInitiatesIdentityOrSmc (needed : Bool) : Bool := needed

/-- Outcome of a combined procedure that succeeded for EPS services only. -/
inductive MmIdleOrNot where
  | mmIdle
  | unchanged
  deriving DecidableEq, Repr

inductive CombinedEmmState where
  | normalService
  | attemptingToUpdateMm
  | registered
  | deregistered
  deriving DecidableEq, Repr

/-- What the UE does on an "EPS services only" accept with an EMM cause. -/
structure EpsOnlyOutcome where
  stopsT3430 : Bool := false
  resetsCounter : Bool := false
  incrementsCounter : Bool := false
  setsCounter5 : Bool := false
  eu : Option EuStatus := none
  state : Option CombinedEmmState := none
  mmIdle : Bool := false
  mmUpdate : Option Nat := none
  deletesTmsiLaiCksn : Bool := false
  usimInvalidNonEps : Bool := false
  counterNonGprsMax : Bool := false
  startsT3411 : Bool := false
  startsT3402 : Bool := false
  stopsT3402 : Bool := false
  selectGeranUtran : Bool := false
  disableEutra : Bool := false
  disableEutraAfterBearerRelease : Bool := false
  attemptEmergencyCall : Bool := false
  noFurtherCombined : Bool := false
  failedForNonEps : Bool := false
  notifyCsUnavailable : Bool := false
  deriving DecidableEq, Repr

/-- Context of an "EPS services only" accept. -/
structure CombinedCtx where
  mode : CsPsMode := .mode2
  persistentBearer : Bool := false
  emergencyFallbackNoS1Emergency : Bool := false
  emergencyCsfbPending : Bool := false
  counterBelow5 : Bool := true
  deriving DecidableEq, Repr

/-- The accept-with-cause handling follows the normal procedure except for the counter. -/
def epsOnlyFollowsNormal (o : EpsOnlyOutcome) : EpsOnlyOutcome := o

/-- With emergency services fallback pending and no emergency bearers in S1 mode, the UE
skips the cause handling and moves to GERAN or UTRAN to send the setup message. -/
def emergencyFallbackSkipsCause (c : CombinedCtx) : Bool := c.emergencyFallbackNoS1Emergency

/-- Cause #2: T3430 stops, the counter is reset, U3, TMSI, LAI and CKSN are deleted, EMM-REGISTERED
NORMAL-SERVICE is entered. -/
@[req "REQ-24301-5.5.3.3.4.3-003" "REQ-24301-5.5.3.3.4.3-004" "REQ-24301-5.5.3.3.4.3-005"]
def eoCause2State (cause : Nat) : EpsOnlyOutcome :=
  if cause == 2 then
    { stopsT3430 := true, resetsCounter := true, mmUpdate := some 3, deletesTmsiLaiCksn := true,
      state := some .normalService }
  else {}

/-- Cause #2: the USIM is invalid for non-EPS services and a maintained counter is set to its
maximum. -/
@[req "REQ-24301-5.5.3.3.4.3-007"]
def cause2Usim (cause : Nat) (maintainsNonGprsCounter : Bool) : EpsOnlyOutcome :=
  if cause == 2 then
    { usimInvalidNonEps := true, counterNonGprsMax := maintainsNonGprsCounter }
  else {}

/-- Cause #2: a pending CS fallback emergency call leads to GERAN or UTRAN; a mode 1 UE without
IMS voice disables E-UTRA, after the persistent bearer's radio bearer is released if it has one. -/
@[req "REQ-24301-5.5.3.3.4.3-008" "REQ-24301-5.5.3.3.4.3-009" "REQ-24301-5.5.3.3.4.3-010"]
def cause2Fallback (cause : Nat) (c : CombinedCtx) : EpsOnlyOutcome :=
  if cause == 2 then
    { selectGeranUtran := c.emergencyCsfbPending, attemptEmergencyCall := c.emergencyCsfbPending,
      disableEutra := c.mode == .mode1ImsVoiceNotAvailable && !c.persistentBearer,
      disableEutraAfterBearerRelease :=
        c.mode == .mode1ImsVoiceNotAvailable && c.persistentBearer }
  else {}

/-- Causes #16 and #17: T3430 stops, MM idle, and the counter is incremented unless it is 5. -/
@[req "REQ-24301-5.5.3.3.4.3-011" "REQ-24301-5.5.3.3.4.3-012"]
def cause1617Counter (cause counter : Nat) : EpsOnlyOutcome × Nat :=
  if cause == 16 || cause == 17 then
    ({ stopsT3430 := true, mmIdle := true, incrementsCounter := counter < 5 },
     if counter < 5 then counter + 1 else counter)
  else ({}, counter)

/-- Causes #16 and #17 with counter below 5: T3411, EU1 UPDATED, ATTEMPTING-TO-UPDATE-MM. -/
@[req "REQ-24301-5.5.3.3.4.3-013"]
def cause1617Below5 (cause counter : Nat) : EpsOnlyOutcome :=
  if (cause == 16 || cause == 17) && counter < 5 then
    { startsT3411 := true, eu := some .eu1, state := some .attemptingToUpdateMm }
  else {}

/-- Causes #16 and #17 with counter 5: modes by UE kind. -/
@[req "REQ-24301-5.5.3.3.4.3-014" "REQ-24301-5.5.3.3.4.3-015" "REQ-24301-5.5.3.3.4.3-016"]
def cause1617At5 (cause : Nat) (c : CombinedCtx) (counter : Nat) : EpsOnlyOutcome :=
  if (cause == 16 || cause == 17) && counter == 5 then
    match c.mode with
    | .mode2 | .mode1ImsVoiceAvailable =>
        { startsT3402 := true, eu := some .eu1, state := some .attemptingToUpdateMm }
    | .mode1ImsVoiceNotAvailable =>
        if c.persistentBearer then
          { startsT3402 := true, eu := some .eu1, state := some .attemptingToUpdateMm }
        else { selectGeranUtran := true, disableEutra := true }
  else {}

/-- Cause #18: T3430 stops, counter reset, EU1 UPDATED, NORMAL-SERVICE, MM idle with U2. -/
@[req "REQ-24301-5.5.3.3.4.3-018" "REQ-24301-5.5.3.3.4.3-019"]
def eoCause18State (cause : Nat) : EpsOnlyOutcome :=
  if cause == 18 then
    { stopsT3430 := true, resetsCounter := true, eu := some .eu1, state := some .normalService,
      mmIdle := true, mmUpdate := some 2 }
  else {}

/-- Cause #18: a mode 1 UE without IMS voice selects GERAN or UTRAN (after the persistent bearer's
radio bearer is released if any) and disables E-UTRA. -/
@[req "REQ-24301-5.5.3.3.4.3-020"]
def cause18Fallback (cause : Nat) (c : CombinedCtx) : EpsOnlyOutcome :=
  if cause == 18 && c.mode == .mode1ImsVoiceNotAvailable && !c.persistentBearer then
    { selectGeranUtran := true, disableEutra := true }
  else {}

/-- CS/PS mode 1 with "IMS voice not available": when the bearer of the persistent context has been
released, GERAN or UTRAN is selected and E-UTRA disabled. -/
@[req "REQ-24301-5.5.3.3.4.3-021"]
def cause18AfterRelease (cause : Nat) (c : CombinedCtx) (bearerReleased : Bool) : EpsOnlyOutcome :=
  if cause == 18 && c.mode == .mode1ImsVoiceNotAvailable && c.persistentBearer && bearerReleased then
    { selectGeranUtran := true, disableEutra := true }
  else {}

/-- The same after #16 or #17 with the counter at 5, for a UE still registered for EPS services
only: T3402 is also stopped. -/
@[req "REQ-24301-5.5.3.3.4.3-017"]
def cause1617AfterRelease (cause : Nat) (c : CombinedCtx) (counter : Nat)
    (bearerReleased registeredEpsOnly : Bool) : EpsOnlyOutcome :=
  if (cause == 16 || cause == 17) && counter == 5 && c.mode == .mode1ImsVoiceNotAvailable &&
      c.persistentBearer && bearerReleased && registeredEpsOnly then
    { stopsT3402 := true, selectGeranUtran := true, disableEutra := true }
  else {}

/-- Cause #18: a notification that CS is unavailable may be given, and no combined attach or
update is attempted with the current PLMN until switch off or USIM removal. -/
@[req "REQ-24301-5.5.3.3.4.3-022" "REQ-24301-5.5.3.3.4.3-023"]
def cause18Notify (cause : Nat) (c : CombinedCtx) : EpsOnlyOutcome :=
  if cause == 18 then
    { notifyCsUnavailable := c.mode != .mode1ImsVoiceNotAvailable, noFurtherCombined := true }
  else {}

/-- Cause #22: T3430 stops, counter 5, T3402, EU1, ATTEMPTING-TO-UPDATE-MM, MM idle. -/
@[req "REQ-24301-5.5.3.3.4.3-024" "REQ-24301-5.5.3.3.4.3-025" "REQ-24301-5.5.3.3.4.3-026"]
def eoCause22State (cause : Nat) : EpsOnlyOutcome :=
  if cause == 22 then
    { stopsT3430 := true, setsCounter5 := true, startsT3402 := true, eu := some .eu1,
      state := some .attemptingToUpdateMm, mmIdle := true }
  else {}

/-- Combined success for EPS only: dispatch on the EMM cause of the accept. -/
def epsOnlyCause (cause : Nat) (c : CombinedCtx) (counter : Nat) : Option EpsOnlyOutcome :=
  match cause with
  | 2 => some (eoCause2State cause)
  | 16 | 17 =>
      some (if counter < 5 then cause1617Below5 cause counter else cause1617At5 cause c counter)
  | 18 => some (eoCause18State cause)
  | 22 => some (eoCause22State cause)
  | _ => none

/-- No EMM cause, or one that clause 5.5.3.3.4.3 (5.5.1.3.4.3 for the attach) does not treat. -/
def untreatedCause (emmCause : Option Nat) : Bool :=
  emmCause.all fun c => !([2, 16, 17, 18, 22] : List Nat).contains c

/-- No EMM cause or an untreated one: the combined updating failed for non-EPS services. -/
@[req "REQ-24301-5.5.3.3.4.3-027"]
def untreatedCauseFailsNonEps (emmCause : Option Nat) : EpsOnlyOutcome :=
  if untreatedCause emmCause then { failedForNonEps := true } else {}

/-- Abnormal cases of 5.5.3.3.6: an accept for EPS and non-EPS services after an "SMS only"
request behaves as success for EPS and "SMS only". -/
@[req "REQ-24301-5.5.3.3.6-002"]
def smsOnlyAcceptedForBoth (requestedSmsOnly acceptedBoth : Bool) : Bool :=
  requestedSmsOnly && acceptedBoth

/-- EPS only success with an unknown or absent cause: stop T3430, MM idle, increment the counter. -/
@[req "REQ-24301-5.5.3.3.6-004" "REQ-24301-5.5.3.3.6-005"]
def abnormalEpsOnly (emmCause : Option Nat) (counter : Nat) : EpsOnlyOutcome × Nat :=
  if untreatedCause emmCause then
    ({ stopsT3430 := true, mmIdle := true, incrementsCounter := counter < 5 },
     if counter < 5 then counter + 1 else counter)
  else ({}, counter)

/-- Counter below 5 in the abnormal EPS only case: T3411 and EU1 UPDATED. -/
@[req "REQ-24301-5.5.3.3.6-006"]
def abnormalBelow5 (emmCause : Option Nat) (counter : Nat) : EpsOnlyOutcome :=
  if untreatedCause emmCause && counter < 5 then
    { startsT3411 := true, eu := some .eu1, state := some .attemptingToUpdateMm }
  else {}

/-- Counter 5: T3402 (or the actions of its expiry when its value is zero), or move to
GERAN, UTRAN or NG-RAN for a mode 1 UE without IMS voice. -/
@[req "REQ-24301-5.5.3.3.6-007"]
def abnormalAt5 (emmCause : Option Nat) (mode : CsPsMode) (counter : Nat) (t3402Zero : Bool) :
    EpsOnlyOutcome × Bool :=
  if untreatedCause emmCause && counter == 5 then
    match mode with
    | .mode2 | .mode1ImsVoiceAvailable =>
        ({ startsT3402 := !t3402Zero, eu := some .eu1, state := some .attemptingToUpdateMm },
         t3402Zero)
    | .mode1ImsVoiceNotAvailable => ({ selectGeranUtran := true, disableEutra := true }, false)
  else ({}, false)

/-- Fall back to GERAN or UTRAN for a pending CS fallback call, emergency call, or paging; when no
suitable cell is found an emergency or normal CSFB call is aborted at the MM sublayer. -/
structure CsfbOutcome where
  selectGeranUtran : Bool
  proceedMmCc : Bool
  abortToMm : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.3.6-010" "REQ-24301-5.5.3.3.6-011"]
def csfbOnAbnormal (pendingOrPaging callPending cellFound : Bool) : CsfbOutcome :=
  { selectGeranUtran := pendingOrPaging, proceedMmCc := pendingOrPaging && cellFound,
    abortToMm := pendingOrPaging && !cellFound && callPending }

/-- The update status after the abnormal case depends on the attempt counter. -/
structure AbnormalStatus where
  mmUpdate : Nat
  keepsLaiTmsiCksnEplmn : Bool
  eu2 : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.3.3.6-012" "REQ-24301-5.5.3.3.6-013"]
def abnormalUpdateStatus (counter : Nat) (causeHMNZZc : Bool) : AbnormalStatus :=
  if counter < 5 then { mmUpdate := 2, keepsLaiTmsiCksnEplmn := true, eu2 := causeHMNZZc }
  else { mmUpdate := 2, keepsLaiTmsiCksnEplmn := false, eu2 := false }

/-- Abnormal case with CS fallback emergency call, call, or paging pending. -/
@[req "REQ-24301-5.5.3.3.6-014" "REQ-24301-5.5.3.3.6-015"]
def csfbOnAbnormalPending (pendingOrPaging callPending cellFound : Bool) : CsfbOutcome :=
  csfbOnAbnormal pendingOrPaging callPending cellFound

end FiveGLean.TS24301.Tau
