/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachRequest

/-!
# TS 24.301 clauses 5.5.3.1 and 5.5.3.2.3: tracking area updating, general rules

Computable models of the general rules of the tracking area updating procedure: MUSIM
restrictions for emergency bearer services, manual CSG selection, bearer re-establishment
requests, shared network PLMN choice, storage after a reject, the tracking area updating
attempt counter and the reset rules of its related counters, and the network side rules of
the EMM common procedures during the procedure. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- A MUSIM UE attached for emergency bearer services that initiates tracking area updating:
the network does not indicate support of NAS signalling connection release or of the paging
indication for voice services. -/
@[req "REQ-24301-5.5.3.1-002" "REQ-24301-5.5.3.1-003"]
def tauMusimEmergencyRestrictionA (musim emergencyAttached : Bool) (offered : AcceptSupport) :
    AcceptSupport :=
  if musim && emergencyAttached then
    { offered with nasSignallingConnectionRelease := false, pagingIndicationForVoice := false }
  else offered

/-- Likewise for the reject paging request, the paging restriction and the paging timing
collision control. -/
@[req "REQ-24301-5.5.3.1-004" "REQ-24301-5.5.3.1-005" "REQ-24301-5.5.3.1-006"]
def tauMusimEmergencyRestrictionB (musim emergencyAttached : Bool) (offered : AcceptSupport) :
    AcceptSupport :=
  if musim && emergencyAttached then
    { offered with rejectPagingRequest := false
                   pagingRestriction := false
                   pagingTimingCollisionControl := false }
  else offered

/-- All five supports are off for a MUSIM UE with an emergency attach. -/
theorem tau_musim_emergency_none (offered : AcceptSupport) :
    tauMusimEmergencyRestrictionB true true (tauMusimEmergencyRestrictionA true true offered) =
    { nasSignallingConnectionRelease := false, pagingIndicationForVoice := false,
      rejectPagingRequest := false, pagingRestriction := false,
      pagingTimingCollisionControl := false } := rfl

/-- While a UE has a PDN connection for emergency bearer services it does not perform manual
CSG selection. -/
@[req "REQ-24301-5.5.3.1-007"]
def manualCsgSelectionAllowed (hasEmergencyPdn : Bool) : Bool := !hasEmergencyPdn

/-- Scope of the bearers whose radio and S1 bearers the UE may ask to re-establish. -/
inductive ReestablishScope where
  | allActiveBearers
  | bearersWithoutControlPlaneOnly
  deriving DecidableEq, Repr

/-- A UE in EMM-IDLE mode may request re-establishment: of all active EPS bearer contexts when
control plane CIoT EPS optimization is not used, of those established without control plane
only indication otherwise. -/
@[req "REQ-24301-5.5.3.1-008" "REQ-24301-5.5.3.1-009"]
def mayRequestReestablishment (cpCiotUsed idle : Bool) : Option ReestablishScope :=
  if idle then
    some (if cpCiotUsed then .bearersWithoutControlPlaneOnly else .allActiveBearers)
  else none

/-- In a shared network the UE chooses a PLMN identity, builds the TAI from it and the TAC
broadcast for it, and indicates the chosen PLMN to E-UTRAN. -/
@[req "REQ-24301-5.5.3.1-010" "REQ-24301-5.5.3.1-011" "REQ-24301-5.5.3.1-012"]
def tauSharedNetworkChoice (choose : List Nat → Option Nat) (broadcast : List (Nat × Nat)) :
    Option (Tai × Nat) :=
  sharedNetworkChoice choose broadcast

/-- Cause #11 stores the chosen PLMN in the "forbidden PLMN list" and starts T3245 if
configured. -/
@[req "REQ-24301-5.5.3.1-013"]
def tauStorageForCause11 (cause : Nat) (t3245Configured : Bool) : RejectStorage :=
  if cause == 11 then .forbiddenPlmnList t3245Configured else .nothing

/-- Cause #14 stores the chosen PLMN in the "forbidden PLMNs for GPRS service". -/
@[req "REQ-24301-5.5.3.1-014"]
def tauStorageForCause14 (cause : Nat) : RejectStorage :=
  if cause == 14 then .forbiddenPlmnsForGprs false else .nothing

/-- Causes #12, #13 and #15 store the constructed TAI in the suitable list. -/
@[req "REQ-24301-5.5.3.1-015"]
def tauStorageForCause12_13_15 (cause : Nat) : RejectStorage :=
  if cause == 12 || cause == 13 || cause == 15 then .suitableList else .nothing

/-- The tracking area updating attempt counter and its companions. -/
structure TauCounters where
  tau : Nat := 0
  stopT3411Attempts : Nat := 0
  tauWhileT3402 : Nat := 0
  implSpecific : Nat := 0
  deriving DecidableEq, Repr

/-- The attempt counter is incremented (clause 5.5.3.2.6). -/
def TauCounters.increment (c : TauCounters) : TauCounters := { c with tau := c.tau + 1 }

/-- Follow-up of a failed attempt, depending on the counter (limit of five attempts). -/
inductive TauFollowUp where
  | retryAfterT3411
  | waitT3402
  deriving DecidableEq, Repr

/-- The action depends on the value of the attempt counter. -/
def tauFollowUp (c : TauCounters) : TauFollowUp :=
  if c.tau < 5 then .retryAfterT3411 else .waitT3402

/-- Events that reset the tracking area updating attempt counter. -/
inductive TauResetEvent where
  | procedureCompleted
  | combinedCompletedEpsOnly (cause : Nat)
  | newPlmnSelected
  | newTrackingAreaEntered
  | t3402Expired
  | t3346Started
  deriving DecidableEq, Repr

/-- Events that always reset the counter. -/
@[req "REQ-24301-5.5.3.1-019" "REQ-24301-5.5.3.1-020" "REQ-24301-5.5.3.1-021"]
def resetsTauCounter : TauResetEvent → Bool
  | .procedureCompleted => true
  | .combinedCompletedEpsOnly cause => cause == 2 || cause == 18
  | .newPlmnSelected => true
  | _ => false

/-- Events that reset the counter only in EMM-REGISTERED.ATTEMPTING-TO-UPDATE or
EMM-REGISTERED.ATTEMPTING-TO-UPDATE-MM. -/
@[req "REQ-24301-5.5.3.1-023" "REQ-24301-5.5.3.1-024" "REQ-24301-5.5.3.1-025"]
def resetsTauCounterWhenAttempting (attempting : Bool) : TauResetEvent → Bool
  | .newTrackingAreaEntered => attempting
  | .t3402Expired => attempting
  | .t3346Started => attempting
  | _ => false

/-- The counter of attempts to stop T3411 and the counter of attempts while T3402 runs are
reset when T3402 is started or when the attempt counter is reset. -/
def TauCounters.resetCompanions (c : TauCounters) : TauCounters :=
  { c with stopT3411Attempts := 0, tauWhileT3402 := 0 }

/-- The two companion counters are reset when T3402 is started or when the tracking area updating
attempt counter is reset. -/
@[req "REQ-24301-5.5.3.1-026"]
def TauCounters.resetCompanionsOn (t3402Started attemptCounterReset : Bool) (c : TauCounters) :
    TauCounters :=
  if t3402Started || attemptCounterReset then c.resetCompanions else c

/-- Resetting the attempt counter clears it and its companions. -/
def TauCounters.reset (c : TauCounters) : TauCounters :=
  { c.resetCompanions with tau := 0 }

theorem reset_clears (c : TauCounters) :
    c.reset.tau = 0 ∧ c.reset.stopT3411Attempts = 0 ∧ c.reset.tauWhileT3402 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Events that reset the UE implementation specific attempt counter. -/
inductive ImplEvent where
  | poweredOn
  | usimInserted
  | enteredConnected
  | tauFailedAbnormal (abnormalCase : String) (extendedWaitIgnored : Bool)
  | gprsRoutingAreaUpdateCompleted
  | n1RegistrationCompleted (singleRegistration : Bool)
  | newSuitableCellOrPlmnInS1
  deriving DecidableEq, Repr

/-- Power on, USIM insertion, entering EMM-CONNECTED mode and failures due to the abnormal
cases b, c, d, k (extended wait time ignored) or ka (extended wait time CP data ignored). -/
@[req "REQ-24301-5.5.3.1-028" "REQ-24301-5.5.3.1-029" "REQ-24301-5.5.3.1-030"]
def resetsImplCounterA : ImplEvent → Bool
  | .poweredOn => true
  | .usimInserted => true
  | .enteredConnected => true
  | _ => false

@[req "REQ-24301-5.5.3.1-031"]
def resetsImplCounterAbnormal : ImplEvent → Bool
  | .tauFailedAbnormal c ignored =>
    c == "b" || c == "c" || c == "d" || ((c == "k" || c == "ka") && ignored)
  | _ => false

/-- Completed GPRS routing area update, N1 mode registration (single-registration mode) and
new suitable cell or PLMN in S1 mode. -/
@[req "REQ-24301-5.5.3.1-032" "REQ-24301-5.5.3.1-033" "REQ-24301-5.5.3.1-034"]
def resetsImplCounterB : ImplEvent → Bool
  | .gprsRoutingAreaUpdateCompleted => true
  | .n1RegistrationCompleted single => single
  | .newSuitableCellOrPlmnInS1 => true
  | _ => false

/-- Whether an event resets the implementation specific counter. -/
def resetsTauImplCounter (e : ImplEvent) : Bool :=
  resetsImplCounterA e || resetsImplCounterAbnormal e || resetsImplCounterB e

/-- With the Old GUTI type IE, a network that does not follow the most significant bit rule
tells a native from a mapped GUTI. -/
@[req "REQ-24301-5.5.3.2.3-001"]
def tauOldGutiKind (followsMsbRule msbMapped : Bool) (oldGutiType : GutiType) : GutiType :=
  gutiKind followsMsbRule msbMapped oldGutiType

/-- An MME configured to do so may skip authentication, even without an EPS security context, for
a UE that only has a PDN connection for emergency bearer services or RLOS. -/
@[req "REQ-24301-5.5.3.2.3-003"]
def mmeMaySkipAuthentication (configuredToSkip onlyEmergencyOrRlosPdn _contextAvailable : Bool) :
    Bool :=
  configuredToSkip && onlyEmergencyOrRlosPdn

/-- The GUTI provided has a PLMN different from the selected PLMN of the target cell. -/
def gutiPlmnDiffers (gutiPlmn targetPlmn : Nat) : Bool := gutiPlmn != targetPlmn

/-- The P-TMSI and RAI were mapped into the Old GUTI IE, no Additional GUTI IE was included and
the PLMN of the RAI differs from the selected PLMN of the target cell. -/
@[req "REQ-24301-5.5.3.2.3-008"]
def mappedPtmsiPlmnDiffers (additionalGutiIncluded : Bool) (raiPlmn targetPlmn : Nat) : Bool :=
  !additionalGutiIncluded && raiPlmn != targetPlmn

/-- The MME does not initiate authentication before the procedure completes after a handover
into a shared network cell when the identity PLMN differs from the selected PLMN. -/
@[req "REQ-24301-5.5.3.2.3-004" "REQ-24301-5.5.3.2.3-005" "REQ-24301-5.5.3.2.3-006"]
def mmeMustNotAuthenticateBeforeCompletion (afterHandover sharedNetworkCell plmnDiffers : Bool) :
    Bool :=
  afterHandover && sharedNetworkCell && plmnDiffers

end FiveGLean.TS24301.Tau
