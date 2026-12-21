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
@[req "REQ-24301-5.5.1.3.1-001"]
def combinedAttachType (combined : Bool) : Bool := combined

/-- IEs added by a combined attach: TMSI status without a valid TMSI, Old LAI with a valid LAI,
TMSI based NRI container with a valid TMSI, and "SMS only" in the additional update type. -/
@[req "REQ-24301-5.5.1.3.2-001" "REQ-24301-5.5.1.3.2-002" "REQ-24301-5.5.1.3.2-003"]
def combinedAttachIes (validTmsi validLai : Bool) : CombinedIes := combinedIes validTmsi validLai

@[req "REQ-24301-5.5.1.3.2-004"]
def combinedAttachSmsOnly (requestedSmsOnly : Bool) : Bool := requestedSmsOnly

/-- The network may initiate EMM common procedures depending on IMSI, GUTI and KSI. -/
@[req "REQ-24301-5.5.1.3.3-001"]
def mayInitiateCommonProcedures (imsiOrGutiOrKsiReceived : Bool) : Bool := imsiOrGutiOrKsiReceived

/-- The accept follows the attach accept for EPS services. -/
@[req "REQ-24301-5.5.1.3.4.2-001"]
def combinedAcceptBase (followsEpsAccept : Bool) : Bool := followsEpsAccept

/-- A TMSI reallocation starts T3450 and moves the MME to EMM-COMMON-PROCEDURE-INITIATED. -/
@[req "REQ-24301-5.5.1.3.4.2-002" "REQ-24301-5.5.1.3.4.2-003"]
def combinedMmeTmsiRealloc (reallocate : Bool) : MmeAfterTmsiRealloc := mmeTmsiReallocation reallocate

/-- Without "SMS only" the TAI list should not span more than one location area. -/
@[req "REQ-24301-5.5.1.3.4.2-004"]
def combinedTaiListOneLa (smsOnlyIndicated : Bool) (areas : Nat) : Bool := taiListSpansAtMostOneLa smsOnlyIndicated areas

/-- TMSI handling at the UE and reset of the "SIM/USIM considered invalid for non-GPRS" counter. -/
@[req "REQ-24301-5.5.1.3.4.2-005" "REQ-24301-5.5.1.3.4.2-006" "REQ-24301-5.5.1.3.4.2-007" "REQ-24301-5.5.1.3.4.2-008"]
def combinedAttachTmsi (oldTmsi : Option Nat) (imsiIncluded : Bool) (newTmsi : Option Nat) :
    Option Nat :=
  combinedTmsiAfterAccept oldTmsi imsiIncluded newTmsi

@[req "REQ-24301-5.5.1.3.4.2-009"]
def combinedAttachResetsCounter (maintainsCounter : Bool) : Bool := maintainsCounter

/-- "SMS only" in the additional update result, a non-broadcast LAI with SMS in MME, an
unambiguous TMSI. -/
@[req "REQ-24301-5.5.1.3.4.2-010" "REQ-24301-5.5.1.3.4.2-011" "REQ-24301-5.5.1.3.4.2-012"]
def combinedAttachSmsAccept (requestedSmsOnly acceptedAsSmsOnly smsInMme : Bool) : Bool × Bool :=
  (additionalUpdateResultSmsOnly requestedSmsOnly acceptedAsSmsOnly, smsInMme)

/-- CS fallback is not used for MO services after "SMS only"; T3246 may stop otherwise. -/
@[req "REQ-24301-5.5.1.3.4.2-013" "REQ-24301-5.5.1.3.4.2-014"]
def combinedAttachCsfbRules (mode : CsPsMode) (smsOnly lowPriority : Bool) : Bool × Bool :=
  (mayUseCsfbForMo mode smsOnly, mayStopT3246 smsOnly lowPriority)

/-- A LAI in a forbidden list is removed; the CS PLMN joins the equivalent PLMN list. -/
@[req "REQ-24301-5.5.1.3.4.2-015" "REQ-24301-5.5.1.3.4.2-016"]
def combinedAttachLaiLists (regional roaming : List Nat) (lai : Nat) (eplmn : List Nat)
    (csPlmn gutiPlmn : Nat) : (List Nat × List Nat) × List Nat :=
  (removeForbiddenLai regional roaming lai, eplmnWithCsPlmn eplmn csPlmn gutiPlmn)

/-- The UE answers the default bearer request with ATTACH COMPLETE, enters EMM-REGISTERED and MM
idle with EU1 UPDATED. -/
@[req "REQ-24301-5.5.1.3.4.2-017" "REQ-24301-5.5.1.3.4.2-018"]
def combinedUeAfterComplete (requestedPdn : Bool) : Bool × Bool × Bool × Bool :=
  (requestedPdn, true, true, true)

/-- A mode 1 UE without IMS voice moves to GERAN or UTRAN on "SMS only" or "CS Fallback not
preferred". -/
@[req "REQ-24301-5.5.1.3.4.2-019"]
def combinedDisablesEutra (mode : CsPsMode) (smsOnlyOrNotPreferred : Bool) : Bool :=
  disablesEutraOnSmsOnly mode smsOnlyOrNotPreferred

/-- The MME stops T3450 on ATTACH COMPLETE and may run identification or security mode control. -/
@[req "REQ-24301-5.5.1.3.4.2-020" "REQ-24301-5.5.1.3.4.2-021"]
def combinedMmeOnComplete (needsIdentityOrSmc : Bool) : Bool × Bool × Bool := (false, true, needsIdentityOrSmc)

/-- The accept with a cause follows the attach accept except for the counter; emergency services
fallback may skip the cause handling. -/
@[req "REQ-24301-5.5.1.3.4.3-001" "REQ-24301-5.5.1.3.4.3-002"]
def combinedEpsOnlyFollowsAccept (emergencyFallbackNoS1Emergency : Bool) : Bool :=
  emergencyFallbackNoS1Emergency

/-- Cause #2: T3410 stops, the counter is reset, U3, identities deleted, NORMAL-SERVICE. -/
@[req "REQ-24301-5.5.1.3.4.3-003" "REQ-24301-5.5.1.3.4.3-004" "REQ-24301-5.5.1.3.4.3-005"]
def ca2State : EpsOnlyOutcome := eoCause2State

@[req "REQ-24301-5.5.1.3.4.3-006" "REQ-24301-5.5.1.3.4.3-007"]
def ca2Usim : EpsOnlyOutcome := cause2Usim

@[req "REQ-24301-5.5.1.3.4.3-008" "REQ-24301-5.5.1.3.4.3-009"]
def ca2Fallback (c : CombinedCtx) : EpsOnlyOutcome :=
  { attemptEmergencyCall := c.emergencyCsfbPending,
    disableEutra := c.mode == .mode1ImsVoiceNotAvailable }

/-- Causes #16 and #17: T3410 stops, MM idle, counter incremented unless 5. -/
@[req "REQ-24301-5.5.1.3.4.3-010" "REQ-24301-5.5.1.3.4.3-011"]
def ca1617Counter (counter : Nat) : EpsOnlyOutcome × Nat := cause1617Counter counter

/-- Counter below 5: T3411; counter 5: T3402 (modes 2 and 1 with IMS voice) or GERAN/UTRAN. -/
@[req "REQ-24301-5.5.1.3.4.3-012" "REQ-24301-5.5.1.3.4.3-013" "REQ-24301-5.5.1.3.4.3-014"]
def ca1617Timers (c : CombinedCtx) (counter : Nat) : EpsOnlyOutcome :=
  if counter < 5 then cause1617Below5
  else match c.mode with
       | .mode2 | .mode1ImsVoiceAvailable =>
           { startsT3402 := true, eu := some .eu1, state := some .attemptingToUpdateMm }
       | .mode1ImsVoiceNotAvailable => { selectGeranUtran := true, disableEutra := true }

/-- Cause #18: counter reset, EU1, NORMAL-SERVICE, MM idle with U2. -/
@[req "REQ-24301-5.5.1.3.4.3-015" "REQ-24301-5.5.1.3.4.3-016"]
def ca18State : EpsOnlyOutcome := eoCause18State

@[req "REQ-24301-5.5.1.3.4.3-017" "REQ-24301-5.5.1.3.4.3-018" "REQ-24301-5.5.1.3.4.3-019"]
def ca18Rest (c : CombinedCtx) : EpsOnlyOutcome :=
  { selectGeranUtran := c.mode == .mode1ImsVoiceNotAvailable,
    disableEutra := c.mode == .mode1ImsVoiceNotAvailable,
    notifyCsUnavailable := c.mode != .mode1ImsVoiceNotAvailable, noFurtherCombined := true }

/-- Cause #22: counter 5, T3402, EU1, ATTEMPTING-TO-UPDATE-MM, MM idle; failed for non-EPS. -/
@[req "REQ-24301-5.5.1.3.4.3-020" "REQ-24301-5.5.1.3.4.3-021" "REQ-24301-5.5.1.3.4.3-022" "REQ-24301-5.5.1.3.4.3-023"]
def ca22State : EpsOnlyOutcome := eoCause22State

/-- Abnormal cases: an accept for both after an "SMS only" request behaves as EPS and "SMS only". -/
@[req "REQ-24301-5.5.1.3.6-001" "REQ-24301-5.5.1.3.6-002"]
def combinedAttachSmsOnlyBoth (requestedSmsOnly acceptedBoth : Bool) : Bool :=
  smsOnlyAcceptedForBoth requestedSmsOnly acceptedBoth

/-- EPS only success with an unknown or absent cause: T3410 stops, MM idle, counter incremented. -/
@[req "REQ-24301-5.5.1.3.6-003" "REQ-24301-5.5.1.3.6-004" "REQ-24301-5.5.1.3.6-005"]
def combinedAbnormalEpsOnly (counter : Nat) : EpsOnlyOutcome × Nat := abnormalEpsOnly counter

@[req "REQ-24301-5.5.1.3.6-006" "REQ-24301-5.5.1.3.6-007" "REQ-24301-5.5.1.3.6-008"]
def combinedAbnormalTimers (mode : CsPsMode) (counter t3402Value : Nat) : EpsOnlyOutcome :=
  if counter < 5 then abnormalBelow5
  else match mode with
       | .mode2 | .mode1ImsVoiceAvailable =>
           { startsT3402 := t3402Value != 0, eu := some .eu1, state := some .attemptingToUpdateMm }
       | .mode1ImsVoiceNotAvailable => { selectGeranUtran := true }

/-- A mode 1 UE without IMS voice selects GERAN, UTRAN or NG-RAN; E-UTRA may be disabled on GERAN
or UTRAN, and must not be disabled on NG-RAN when "No E-UTRA Disabling In 5GS" is enabled. -/
@[req "REQ-24301-5.5.1.3.6-009" "REQ-24301-5.5.1.3.6-010" "REQ-24301-5.5.1.3.6-011"]
def combinedAbnormalRat (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  AttachAbnormal.mayDisableEutra selectsGeranUtran selectsNgRan noDisablingIn5gs

/-- CS fallback calls pending lead to GERAN or UTRAN selection or an abort at the MM sublayer. -/
@[req "REQ-24301-5.5.1.3.6-012" "REQ-24301-5.5.1.3.6-013"]
def combinedAbnormalCsfb (pending callPending cellFound : Bool) : CsfbOutcome :=
  csfbOnAbnormal pending callPending cellFound

/-- The update status after the abnormal case depends on the attach attempt counter. -/
@[req "REQ-24301-5.5.1.3.6-014" "REQ-24301-5.5.1.3.6-015"]
def combinedAbnormalStatus (counter : Nat) : AbnormalStatus :=
  abnormalUpdateStatus counter false

/-- Counter 5 variant: RAT selection and CS fallback. -/
@[req "REQ-24301-5.5.1.3.6-016" "REQ-24301-5.5.1.3.6-017" "REQ-24301-5.5.1.3.6-018"]
def combinedAbnormalRat5 (selectsGeranUtran selectsNgRan noDisablingIn5gs : Bool) : Bool :=
  AttachAbnormal.mayDisableEutra selectsGeranUtran selectsNgRan noDisablingIn5gs

@[req "REQ-24301-5.5.1.3.6-019" "REQ-24301-5.5.1.3.6-020"]
def combinedAbnormalCsfb5 (pending callPending cellFound : Bool) : CsfbOutcome :=
  csfbOnAbnormal pending callPending cellFound

/-! ### Reject (5.5.1.3.5) -/

/-- Network side: the MME rejects with #19 or #15 after a default bearer setup failure, with #22
for congestion or the service gap timer, and with #31 for CIoT redirection. -/
@[req "REQ-24301-5.5.1.3.5-001" "REQ-24301-5.5.1.3.5-002" "REQ-24301-5.5.1.3.5-003" "REQ-24301-5.5.1.3.5-004"]
def mmeCombinedAttachRejectCause (esmCause29 : Bool) : Nat := mmeCauseForPdnReject esmCause29

@[req "REQ-24301-5.5.1.3.5-005" "REQ-24301-5.5.1.3.5-006"]
def mmeCombinedMayAddExtended (esmCause29 : Bool) : Bool := mmeMayAddExtendedCause esmCause29

@[req "REQ-24301-5.5.1.3.5-007" "REQ-24301-5.5.1.3.5-008" "REQ-24301-5.5.1.3.5-009"]
def mmeCombinedRejectCause (congestion serviceGap redirection : Bool) : Option Nat :=
  mmeAttachRejectCause congestion false serviceGap redirection

/-- On receipt the UE stops T3410 and enters MM idle; unprotected #25 and #78 are discarded. -/
@[req "REQ-24301-5.5.1.3.5-010" "REQ-24301-5.5.1.3.5-011" "REQ-24301-5.5.1.3.5-012"]
def ueCombinedAttachRejectReceived (integrityProtected : Bool) (cause : Nat) : Bool × Bool :=
  ueOnAttachRejectReceived integrityProtected cause

/-- Effect of a combined attach reject: the EPS part of the normal attach reject plus the extras
of the combined procedure (MM update status, PLMN selection, E-UTRA handling). -/
structure CombinedAttachReject where
  base : AttachRejectEffect := {}
  extra : CombinedExtra := {}
  deriving DecidableEq, Repr

def CombinedAttachReject.merge (a b : CombinedAttachReject) : CombinedAttachReject :=
  { base := AttachRejectEffect.merge a.base b.base, extra := CombinedExtra.merge a.extra b.extra }

/-- #3, #6, #8: EU3, identities deleted, USIM invalid for EPS and non-EPS, EMM-DEREGISTERED.NO-IMSI. -/
@[req "REQ-24301-5.5.1.3.5-013" "REQ-24301-5.5.1.3.5-014" "REQ-24301-5.5.1.3.5-015"]
def cr368State (c : RejectCtx) : CombinedAttachReject := { base := c368State c }

@[req "REQ-24301-5.5.1.3.5-016" "REQ-24301-5.5.1.3.5-017" "REQ-24301-5.5.1.3.5-018" "REQ-24301-5.5.1.3.5-019"]
def cr368Counters (c : RejectCtx) : CombinedAttachReject := { base := c368Counters c }

@[req "REQ-24301-5.5.1.3.5-020"]
def cr8FiveGs (c : RejectCtx) : CombinedAttachReject := { base := c8FiveGs c }

/-- #7: EU3, identities deleted, USIM invalid for EPS, EMM-DEREGISTERED. -/
@[req "REQ-24301-5.5.1.3.5-021" "REQ-24301-5.5.1.3.5-022" "REQ-24301-5.5.1.3.5-023" "REQ-24301-5.5.1.3.5-024"]
def cr7State (c : RejectCtx) : CombinedAttachReject := { base := c7State c }

/-- #7: an IMSI attached UE stays IMSI attached with U2 and selects GERAN or UTRAN; E-UTRAN is
not reselected until switch off. -/
@[req "REQ-24301-5.5.1.3.5-025" "REQ-24301-5.5.1.3.5-026" "REQ-24301-5.5.1.3.5-027"]
def cr7Fallback (_c : RejectCtx) : CombinedAttachReject :=
  { extra := { mmUpdate := some 2, selectGeranUtran := true } }

@[req "REQ-24301-5.5.1.3.5-028" "REQ-24301-5.5.1.3.5-029"]
def cr7Delegated (c : RejectCtx) : CombinedAttachReject := { base := c7Delegated c }

/-- #11 and #35: EU3, identities deleted, counter reset, equivalent PLMNs deleted, PLMN-SEARCH. -/
@[req "REQ-24301-5.5.1.3.5-030" "REQ-24301-5.5.1.3.5-031" "REQ-24301-5.5.1.3.5-032" "REQ-24301-5.5.1.3.5-033"]
def cr1135State (c : RejectCtx) : CombinedAttachReject :=
  { base := AttachRejectEffect.merge (c1135State c) (c1135Plmn c) }

@[req "REQ-24301-5.5.1.3.5-034" "REQ-24301-5.5.1.3.5-035" "REQ-24301-5.5.1.3.5-036" "REQ-24301-5.5.1.3.5-037"]
def cr1135Rest (c : RejectCtx) : CombinedAttachReject :=
  { base := c1135Delegated c, extra := { plmnSelection := true } }

@[req "REQ-24301-5.5.1.3.5-038"]
def cr35Counter : CombinedAttachReject := { base := { resetsAttachCounter := true } }

/-- #12: EU3, identities deleted, counter reset, LIMITED-SERVICE, the TAI is forbidden for
regional provision. -/
@[req "REQ-24301-5.5.1.3.5-039" "REQ-24301-5.5.1.3.5-040" "REQ-24301-5.5.1.3.5-041" "REQ-24301-5.5.1.3.5-042"]
def cr12State (c : RejectCtx) (integrityProtected : Bool) : CombinedAttachReject :=
  { base := c12State c integrityProtected }

@[req "REQ-24301-5.5.1.3.5-043" "REQ-24301-5.5.1.3.5-044"]
def cr12Delegated (c : RejectCtx) : CombinedAttachReject := { base := c12Delegated c }

/-- #13: EU3, identities and equivalent PLMNs deleted, counter reset, the TAI is forbidden for
roaming; otherwise a PLMN selection. -/
@[req "REQ-24301-5.5.1.3.5-045" "REQ-24301-5.5.1.3.5-046" "REQ-24301-5.5.1.3.5-047" "REQ-24301-5.5.1.3.5-048"]
def cr13State (c : RejectCtx) (integrityProtected : Bool) : CombinedAttachReject :=
  { base := c13State c integrityProtected }

@[req "REQ-24301-5.5.1.3.5-049" "REQ-24301-5.5.1.3.5-050" "REQ-24301-5.5.1.3.5-051"]
def cr13Rest (c : RejectCtx) : CombinedAttachReject :=
  { base := c13Delegated c, extra := { plmnSelection := true } }

/-- #14: EU3, identities deleted, counter reset, PLMN-SEARCH and forbidden PLMNs for GPRS. -/
@[req "REQ-24301-5.5.1.3.5-052" "REQ-24301-5.5.1.3.5-053" "REQ-24301-5.5.1.3.5-054" "REQ-24301-5.5.1.3.5-055"]
def cr14State (c : RejectCtx) : CombinedAttachReject := { base := c14State c }

/-- #14: an IMSI attached CS/PS UE sets U2; a mode 1 UE supporting A/Gb or Iu may select GERAN or
UTRAN (and then disables E-UTRA) or select a PLMN; others delete the equivalent PLMN list. -/
@[req "REQ-24301-5.5.1.3.5-056" "REQ-24301-5.5.1.3.5-057" "REQ-24301-5.5.1.3.5-058" "REQ-24301-5.5.1.3.5-059"]
def cr14Fallback (mode1 supportsAgbIu : Bool) : CombinedAttachReject :=
  { extra := { mmUpdate := some 2, selectGeranUtran := mode1 && supportsAgbIu,
               disableEutra := mode1 && supportsAgbIu,
               mayPlmnSelectionNonEps := mode1 && supportsAgbIu } }

@[req "REQ-24301-5.5.1.3.5-060" "REQ-24301-5.5.1.3.5-061" "REQ-24301-5.5.1.3.5-062" "REQ-24301-5.5.1.3.5-063"]
def cr14Rest (c : RejectCtx) (mode1S1Only mode2 : Bool) : CombinedAttachReject :=
  { base := c14FiveGs c,
    extra := { deletesEplmn := mode1S1Only || mode2, plmnSelection := mode1S1Only || mode2 } }

/-- #15: EU3, identities deleted, counter reset, LIMITED-SERVICE, the TAI is forbidden for
roaming (unless an ATUC IE applies). -/
@[req "REQ-24301-5.5.1.3.5-064" "REQ-24301-5.5.1.3.5-065" "REQ-24301-5.5.1.3.5-066" "REQ-24301-5.5.1.3.5-067"]
def cr15State (c : RejectCtx) (integrityProtected : Bool) : CombinedAttachReject :=
  { base := c15Tai c integrityProtected }

/-- #15 with the Extended EMM cause IE or otherwise a search in another tracking area or
location area. -/
@[req "REQ-24301-5.5.1.3.5-068" "REQ-24301-5.5.1.3.5-069" "REQ-24301-5.5.1.3.5-070" "REQ-24301-5.5.1.3.5-071"]
def cr15Extended (wbS1 nbS1 eutraDisablingAllowed satelliteDisablingAllowed integrityOk : Bool)
    (extended : Option Nat) : CombinedAttachReject :=
  { base := c15Extended wbS1 nbS1 eutraDisablingAllowed satelliteDisablingAllowed integrityOk extended }

@[req "REQ-24301-5.5.1.3.5-072" "REQ-24301-5.5.1.3.5-073"]
def cr15Search : CombinedAttachReject := { base := { searchSuitableCell := true } }

@[req "REQ-24301-5.5.1.3.5-074" "REQ-24301-5.5.1.3.5-075"]
def cr15Delegated (c : RejectCtx) : CombinedAttachReject := { base := delegated c }

/-- #22: a usable T3346 is required; the procedure is aborted, counter reset, EU2,
ATTEMPTING-TO-ATTACH, T3346 stopped and restarted. -/
@[req "REQ-24301-5.5.1.3.5-076" "REQ-24301-5.5.1.3.5-077" "REQ-24301-5.5.1.3.5-078"]
def cr22State (c : RejectCtx) (present : Bool) (value : Nat) (deactivated : Bool) :
    Option CombinedAttachReject :=
  if AttachReject.t3346Usable present value deactivated then some { base := c22State c } else none

@[req "REQ-24301-5.5.1.3.5-079" "REQ-24301-5.5.1.3.5-080"]
def cr22Timer (integrityProtected : Bool) (received random : Nat) : Nat :=
  AttachReject.t3346Start integrityProtected received random

@[req "REQ-24301-5.5.1.3.5-081" "REQ-24301-5.5.1.3.5-082"]
def cr22Delegated (c : RejectCtx) : CombinedAttachReject := { base := c22Delegated c }

/-- #25: EU3, counter reset, LIMITED-SERVICE; the CSG leaves the Allowed CSG list; cell search. -/
@[req "REQ-24301-5.5.1.3.5-083" "REQ-24301-5.5.1.3.5-084"]
def cr25State (c : RejectCtx) : CombinedAttachReject := { base := c25State c }

@[req "REQ-24301-5.5.1.3.5-085" "REQ-24301-5.5.1.3.5-086" "REQ-24301-5.5.1.3.5-087"]
def cr25Csg (allowed : List (Nat × Nat)) (csgId plmn : Nat) : List (Nat × Nat) :=
  c25Csg allowed csgId plmn

@[req "REQ-24301-5.5.1.3.5-088" "REQ-24301-5.5.1.3.5-089"]
def cr25Delegated (c : RejectCtx) : CombinedAttachReject := { base := c25Delegated c }

/-- #31: EU3, identities deleted, counter reset, N1 mode enabled, E-UTRA disabled. -/
@[req "REQ-24301-5.5.1.3.5-090" "REQ-24301-5.5.1.3.5-091" "REQ-24301-5.5.1.3.5-092" "REQ-24301-5.5.1.3.5-093"]
def cr31State (c : RejectCtx) : CombinedAttachReject := { base := c31State c }

/-- #36: EU3, identities and equivalent PLMNs deleted, forbidden PLMN list, PLMN selection. -/
@[req "REQ-24301-5.5.1.3.5-094" "REQ-24301-5.5.1.3.5-095" "REQ-24301-5.5.1.3.5-096" "REQ-24301-5.5.1.3.5-097"]
def cr36State (c : RejectCtx) : CombinedAttachReject := { base := c36State c }

@[req "REQ-24301-5.5.1.3.5-098" "REQ-24301-5.5.1.3.5-099"]
def cr36Rest (c : RejectCtx) : CombinedAttachReject :=
  { base := c36Rest c, extra := { plmnSelection := true } }

/-- #42: EU2, identities and equivalent PLMNs deleted, counter 5, E-UTRA disabled for twice T,
PLMN-SEARCH. -/
@[req "REQ-24301-5.5.1.3.5-100" "REQ-24301-5.5.1.3.5-101" "REQ-24301-5.5.1.3.5-102"]
def cr42State (c : RejectCtx) : CombinedAttachReject := { base := c42State c }

@[req "REQ-24301-5.5.1.3.5-103" "REQ-24301-5.5.1.3.5-104"]
def cr42Delegated (c : RejectCtx) : CombinedAttachReject := { base := c42Delegated c }

/-- The combined attach reject effect of a cause, composed from the pieces above. -/
def combinedAttachRejectFor (cause : Nat) (c : RejectCtx) : CombinedAttachReject :=
  let parts : List CombinedAttachReject :=
    match cause with
    | 3 | 6 => [cr368State c, cr368Counters c]
    | 8 => [cr368State c, cr368Counters c, cr8FiveGs c]
    | 7 => [cr7State c, cr7Fallback c, cr7Delegated c]
    | 11 | 35 => [cr1135State c, cr1135Rest c]
    | 12 => [cr12State c false, cr12Delegated c]
    | 13 => [cr13State c false, cr13Rest c]
    | 14 => [cr14State c]
    | 22 => [{ base := c22State c }]
    | 25 => [cr25State c, cr25Delegated c]
    | 31 => [cr31State c]
    | 36 => [cr36State c, cr36Rest c]
    | 42 => [cr42State c, cr42Delegated c]
    | _ => []
  parts.foldl CombinedAttachReject.merge {}

end FiveGLean.TS24301.AttachCombined
