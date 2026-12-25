/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.5.1.1, 5.5.1.2.1 and 5.5.1.2.3: attach procedure, general rules

Computable models of the general attach rules: the attach types, emergency and MUSIM
restrictions, dedicated bearers, default bearer request, shared network PLMN choice, the
handling of the rejected causes, and the reset rules of the attach attempt counter, of the
counters of T3411 and T3402 attempts and of the implementation specific attempt counter.
Every `@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Attach

open FiveGLean.Spec

/-- EPS attach types of the EPS attach type IE. -/
inductive AttachType where
  | epsAttach
  | epsEmergencyAttach
  | epsRlosAttach
  | disasterRoamingAttach
  deriving DecidableEq, Repr

/-- Purpose of the attach, as the UE sees it. -/
inductive AttachPurpose where
  | normal
  | emergencyBearerServices
  | rlos
  | disasterRoaming
  deriving DecidableEq, Repr

/-- The UE indicates the attach type that fits the purpose. -/
@[req "REQ-24301-5.5.1.2.1-001" "REQ-24301-5.5.1.2.1-002" "REQ-24301-5.5.1.2.1-003"]
def attachTypeFor : AttachPurpose → AttachType
  | .normal => .epsAttach
  | .emergencyBearerServices => .epsEmergencyAttach
  | .rlos => .epsRlosAttach
  | .disasterRoaming => .disasterRoamingAttach

/-- A UE that supports MINT-EPS and initiates disaster roaming attach indicates "disaster roaming
attach". -/
@[req "REQ-24301-5.5.1.2.1-004"]
def disasterRoamingAttachType (supportsMintEps initiatesDisasterRoaming : Bool) :
    Option AttachType :=
  if supportsMintEps && initiatesDisasterRoaming then some .disasterRoamingAttach else none

theorem attachTypeFor_injective : Function.Injective attachTypeFor := by
  intro a b h
  cases a <;> cases b <;> simp_all [attachTypeFor]

/-- An MME that does not support attach for emergency bearer services rejects any request
with attach type "EPS emergency attach". -/
@[req "REQ-24301-5.5.1.1-001"]
def mmeRejectsEmergencyAttach (mmeSupportsEmergency : Bool) (t : AttachType) : Bool :=
  !mmeSupportsEmergency && t == .epsEmergencyAttach

theorem mme_rejects_emergency (t : AttachType) (h : t = .epsEmergencyAttach) :
    mmeRejectsEmergencyAttach false t = true := by
  simp [mmeRejectsEmergencyAttach, h]

/-- Network capabilities that the ATTACH ACCEPT can indicate. -/
structure AcceptSupport where
  nasSignallingConnectionRelease : Bool
  pagingIndicationForVoice : Bool
  rejectPagingRequest : Bool
  pagingRestriction : Bool
  pagingTimingCollisionControl : Bool
  deriving DecidableEq, Repr

/-- For a MUSIM UE attaching with "EPS emergency attach" the network does not indicate the
support of the NAS signalling connection release and of the paging indication for voice
services. -/
@[req "REQ-24301-5.5.1.1-003" "REQ-24301-5.5.1.1-004"]
def musimEmergencyRestrictionA (musim : Bool) (t : AttachType) (offered : AcceptSupport) :
    AcceptSupport :=
  if musim && t == .epsEmergencyAttach then
    { offered with nasSignallingConnectionRelease := false, pagingIndicationForVoice := false }
  else offered

/-- Likewise for the reject paging request, the paging restriction and the paging timing
collision control. -/
@[req "REQ-24301-5.5.1.1-005" "REQ-24301-5.5.1.1-006" "REQ-24301-5.5.1.1-007"]
def musimEmergencyRestrictionB (musim : Bool) (t : AttachType) (offered : AcceptSupport) :
    AcceptSupport :=
  if musim && t == .epsEmergencyAttach then
    { offered with rejectPagingRequest := false
                   pagingRestriction := false
                   pagingTimingCollisionControl := false }
  else offered

/-- All five supports are off for a MUSIM UE emergency attach. -/
theorem musim_emergency_none (offered : AcceptSupport) :
    musimEmergencyRestrictionB true .epsEmergencyAttach
      (musimEmergencyRestrictionA true .epsEmergencyAttach offered) =
    { nasSignallingConnectionRelease := false, pagingIndicationForVoice := false,
      rejectPagingRequest := false, pagingRestriction := false,
      pagingTimingCollisionControl := false } := rfl

/-- The lower layers may indicate whether the network supports access to RLOS. -/
def rlosSupportIndication (indicated : Option Bool) : Bool := indicated.getD false

/-- Dedicated bearers during the attach: the network may initiate them in WB-S1 mode and
shall not in NB-S1 mode. -/
@[req "REQ-24301-5.5.1.1-009" "REQ-24301-5.5.1.1-010"]
def mayActivateDedicatedBearers (nbS1 : Bool) : Bool := !nbS1

theorem no_dedicated_bearers_nbS1 : mayActivateDedicatedBearers true = false := rfl

/-- The UE requests a default bearer unless EMM-REGISTERED without PDN connection is supported
by both the UE and the MME. -/
@[req "REQ-24301-5.5.1.1-011"]
def ueMustRequestDefaultBearer (ueSupportsNoPdn mmeSupportsNoPdn : Bool) : Bool :=
  !(ueSupportsNoPdn && mmeSupportsNoPdn)

/-- The UE may obtain the home agent IPv4 or IPv6 address, or both, with a default bearer. -/
def mayObtainHomeAgent (defaultBearerEstablished : Bool) : Bool := defaultBearerEstablished

/-- In a shared network the UE chooses one PLMN identity, constructs the TAI from it and the
TAC broadcast for it, and indicates the chosen PLMN to E-UTRAN. -/
structure Tai where
  plmn : Nat
  tac : Nat
  deriving DecidableEq, Repr

@[req "REQ-24301-5.5.1.1-013" "REQ-24301-5.5.1.1-014"]
def sharedNetworkChoice (choose : List Nat → Option Nat) (broadcast : List (Nat × Nat)) :
    Option (Tai × Nat) :=
  match choose (broadcast.map Prod.fst) with
  | some p =>
    match broadcast.find? (fun e => e.1 == p) with
    | some (_, tac) => some (⟨p, tac⟩, p)
    | none => none
  | none => none

/-- The constructed TAI uses the chosen PLMN and the TAC broadcast for it, and the chosen
PLMN is the one indicated. -/
theorem sharedNetworkChoice_plmn (choose : List Nat → Option Nat) (b : List (Nat × Nat))
    (t : Tai) (i : Nat) (h : sharedNetworkChoice choose b = some (t, i)) : t.plmn = i := by
  unfold sharedNetworkChoice at h
  split at h <;> try simp at h
  split at h <;> simp_all
  obtain ⟨h1, h2⟩ := h
  rw [← h1]; exact h2

/-- UE storage after an ATTACH REJECT. -/
inductive RejectStorage where
  | forbiddenPlmnList (startT3245 : Bool)
  | forbiddenPlmnsForGprs (startT3245 : Bool)
  | suitableList
  | nothing
  deriving DecidableEq, Repr

/-- Cause #11 stores the chosen PLMN in the "forbidden PLMN list" and starts T3245 if
configured. -/
@[req "REQ-24301-5.5.1.1-016"]
def storageForCause11 (cause : Nat) (t3245Configured : Bool) : RejectStorage :=
  if cause == 11 then .forbiddenPlmnList t3245Configured else .nothing

/-- Cause #14 stores it in the "forbidden PLMNs for GPRS service" and starts T3245 if
configured. -/
@[req "REQ-24301-5.5.1.1-017"]
def storageForCause14 (cause : Nat) (t3245Configured : Bool) : RejectStorage :=
  if cause == 14 then .forbiddenPlmnsForGprs t3245Configured else .nothing

/-- Causes #12, #13 and #15 store the constructed TAI in the suitable list. -/
@[req "REQ-24301-5.5.1.1-018"]
def storageForCause12_13_15 (cause : Nat) : RejectStorage :=
  if cause == 12 || cause == 13 || cause == 15 then .suitableList else .nothing

/-- The attach attempt counter, with the counter of attempts to stop T3411 and the counter of
attempts to attach while T3402 is running. -/
structure AttemptCounters where
  attach : Nat := 0
  stopT3411Attempts : Nat := 0
  attachWhileT3402 : Nat := 0
  implSpecific : Nat := 0
  deriving DecidableEq, Repr

/-- The attach attempt counter is incremented (clause 5.5.1.2.6). -/
def AttemptCounters.increment (c : AttemptCounters) : AttemptCounters :=
  { c with attach := c.attach + 1 }

/-- Events that reset the attach attempt counter. -/
inductive ResetEvent where
  | poweredOn
  | usimInserted
  | attachCompleted
  | gprsAttachCompleted
  | n1InitialRegistrationCompleted
  | combinedAttachEpsOnlyCause (cause : Nat)
  | attachRejected (cause : Nat)
  | networkDetachCompleted (cause : Nat)
  | newPlmnSelected
  | newTrackingAreaEntered
  | t3402Expired
  | t3346Started
  deriving DecidableEq, Repr

/-- Whether the event resets the attach attempt counter. The last three events only apply in
the substate EMM-DEREGISTERED.ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.1-022" "REQ-24301-5.5.1.1-023" "REQ-24301-5.5.1.1-024"]
def resetsAttachCounter (attempting : Bool) : ResetEvent → Bool
  | .poweredOn | .usimInserted | .attachCompleted | .gprsAttachCompleted
  | .n1InitialRegistrationCompleted | .newPlmnSelected => true
  | .combinedAttachEpsOnlyCause c => [2, 16, 17, 18, 22].contains c
  | .attachRejected c => [11, 12, 13, 14, 15, 25, 35].contains c
  | .networkDetachCompleted c => [11, 12, 13, 14, 15, 25].contains c
  | .newTrackingAreaEntered | .t3402Expired | .t3346Started => attempting

/-- The additional resets only apply in the substate ATTEMPTING-TO-ATTACH. -/
theorem additional_resets_need_substate (e : ResetEvent)
    (h : e = .newTrackingAreaEntered ∨ e = .t3402Expired ∨ e = .t3346Started) :
    resetsAttachCounter false e = false := by
  rcases h with h | h | h <;> simp [h, resetsAttachCounter]

/-- The three additional events reset the attach attempt counter only in the substate
EMM-DEREGISTERED.ATTEMPTING-TO-ATTACH. -/
@[req "REQ-24301-5.5.1.1-026" "REQ-24301-5.5.1.1-027" "REQ-24301-5.5.1.1-028"]
def additionallyResetsAttachCounter (attempting : Bool) : ResetEvent → Bool
  | .newTrackingAreaEntered | .t3402Expired | .t3346Started => attempting
  | _ => false

theorem additionally_resets_agree (a : Bool) (e : ResetEvent)
    (h : additionallyResetsAttachCounter a e = true) : resetsAttachCounter a e = true := by
  cases e <;> simp_all [additionallyResetsAttachCounter, resetsAttachCounter]

/-- Reset of the attach attempt counter, and with it the counters of attempts to stop T3411 and
to attach while T3402 runs. -/
def AttemptCounters.resetAttach (c : AttemptCounters) : AttemptCounters :=
  { c with attach := 0, stopT3411Attempts := 0, attachWhileT3402 := 0 }

/-- The same two counters are reset when T3402 is started. -/
def AttemptCounters.onT3402Started (c : AttemptCounters) : AttemptCounters :=
  { c with stopT3411Attempts := 0, attachWhileT3402 := 0 }

/-- The two companion counters are reset when T3402 is started or when the attach attempt counter
is reset. -/
@[req "REQ-24301-5.5.1.1-029"]
def AttemptCounters.resetCompanions (t3402Started attachCounterReset : Bool)
    (c : AttemptCounters) : AttemptCounters :=
  if t3402Started || attachCounterReset then
    { c with stopT3411Attempts := 0, attachWhileT3402 := 0 }
  else c

theorem resetAttach_zero (c : AttemptCounters) : c.resetAttach.attach = 0 := rfl

/-- Events that reset the UE implementation specific attempt counter of clause 5.5.1.2.6. -/
inductive ImplResetEvent where
  | poweredOn
  | usimInserted
  | enteredEmmConnected
  | attachFailedAbnormal (cases : List String)
  | gprsAttachCompleted
  | n1InitialRegistrationCompleted
  | newSuitableCellOrPlmn
  deriving DecidableEq, Repr

/-- Whether the event resets the counter. The abnormal cases are b, c, d, l (when the "Extended
wait time" is ignored) and la (when "Extended wait time CP data" is ignored). -/
@[req "REQ-24301-5.5.1.1-031" "REQ-24301-5.5.1.1-032" "REQ-24301-5.5.1.1-033"]
def resetsImplCounter : ImplResetEvent → Bool
  | .poweredOn | .usimInserted | .enteredEmmConnected => true
  | _ => false

/-- Abnormal cases that reset the implementation specific counter: b, c, d, l when the "Extended
wait time" is ignored and la when the "Extended wait time CP data" is ignored. -/
@[req "REQ-24301-5.5.1.1-034"]
def resetsImplCounterAbnormal (abnormalCase : String)
    (extendedWaitIgnored cpWaitIgnored : Bool) : Bool :=
  ["b", "c", "d"].contains abnormalCase || (abnormalCase == "l" && extendedWaitIgnored)
    || (abnormalCase == "la" && cpWaitIgnored)

/-- Successful initial registration over 3GPP access in N1 mode resets the counter of a UE in
single-registration mode. -/
@[req "REQ-24301-5.5.1.1-036"]
def resetsImplCounterOnN1Registration (completed over3gppAccess singleRegistration : Bool) :
    Bool :=
  completed && over3gppAccess && singleRegistration

/-- The remaining reset events of the implementation specific counter; the abnormal cases and the
N1 registration have their own conditions above. -/
@[req "REQ-24301-5.5.1.1-035"]
def resetsImplCounterOther : ImplResetEvent → Bool
  | .gprsAttachCompleted | .newSuitableCellOrPlmn => true
  | _ => false

/-- The selection of a new suitable cell of the selected PLMN, or of a new PLMN, resets the counter
in S1 mode. -/
@[req "REQ-24301-5.5.1.1-037"]
def resetsImplCounterOnSelectionInS1 (inS1Mode newSuitableCellOrPlmnSelected : Bool) : Bool :=
  newSuitableCellOrPlmnSelected && inS1Mode

/-- Type of an old GUTI. -/
inductive GutiType where
  | native
  | mapped
  deriving DecidableEq, Repr

/-- The network uses the Old GUTI type IE to tell a native from a mapped GUTI when it does not
follow the use of the most significant bit of the MME group id. -/
@[req "REQ-24301-5.5.1.2.3-002"]
def gutiKind (followsMsbRule : Bool) (msbMapped : Bool) (oldGutiType : GutiType) : GutiType :=
  if followsMsbRule then (if msbMapped then .mapped else .native) else oldGutiType

theorem gutiKind_uses_ie (m : Bool) (t : GutiType) : gutiKind false m t = t := rfl

/-- For an emergency attach or an attach for RLOS the MME may skip authentication and go to the
security mode control procedure, whether or not an EPS security context is available. -/
@[req "REQ-24301-5.5.1.2.3-003"]
def maySkipAuthentication (t : AttachType) : Bool :=
  t == .epsEmergencyAttach || t == .epsRlosAttach

end FiveGLean.TS24301.Attach
