/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdAccept

/-!
# Properties of the REGISTRATION ACCEPT of a mobility or periodic registration update

AMF side (clause 5.5.1.3.4):

* `gutiIe_mobility`, `gutiIe_periodic`: the 5G-GUTI reallocation is part of the
  mobility registration update, and of the periodic one only by choice.
* `micoEnabledAfter_not_requested`: no MICO indication IE in the request disables
  MICO mode.
* `reactivateOne_refused`: in a non-allowed area the PDU session is not
  re-established and the cause is #28 (a "shall" guard); `reactivateOne_not_refused`
  gives the SMF's result otherwise.
* `uplinkStatusIgnored_emergency`: the Uplink data status IE of an emergency PDU
  session is never ignored.
* `emergencyRestrictedAccept_not_emergency`: the emergency PDU session is never
  released.
* `pathSwitchRelease_nsonr`: with the old non-3GPP resources kept, a session of the
  Uplink data status IE is not
  released.
* `securityDecision_fails`, `securityDecision_no_s1`: the integrity failure of the
  inter-system change.
* `unavailabilityOutcome_periodic`, `build_periodic_no_unavailability`: no
  Unavailability configuration IE for a periodic registration update.
* `build_guti`, `build_pduSessionStatus`: `build` uses the rule functions.

UE side (`ueHandle`):

* `ueState_serviceRequestAttempts`: the service request attempt counter is reset.
* `ueState_nonAllowed`: the PDU session reactivation result error cause #28 enters
  5GMM-REGISTERED.NON-ALLOWED-SERVICE.
* `uePduSync_ignored`, `uePduSync_none`, `releaseOnFeatureLoss_inactive`.
* `onEmergencyPduReleased_plmn`: the equivalent PLMNs contain no forbidden PLMN once
  the emergency PDU session is released.
* `registeredAccesses_single`: case o of clause 5.5.1.3.7.
-/

namespace FiveGLean.TS24501.MM.Upd.Accept

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (Kind AcceptView)
open FiveGLean.TS24501.MM.Reg.Accept (RegistrationAccept AmfConfig ReqFacts UeConfig)

/-! ## AMF side -/

theorem gutiIe_mobility (c : UpdConfig) (f : UpdFacts) (h : f.periodic = false)
    (h2 : c.base.gutiAllocatedByConfigUpdate = false) : gutiIe c f = c.base.newGuti := by
  simp [gutiIe, h, h2]

theorem gutiIe_periodic (c : UpdConfig) (f : UpdFacts) (h : f.periodic = true)
    (h2 : c.reallocateGutiOnPeriodic = false) : gutiIe c f = none := by
  simp [gutiIe, h, h2]

theorem gutiIe_configUpdate (c : UpdConfig) (f : UpdFacts)
    (h : c.base.gutiAllocatedByConfigUpdate = true) : gutiIe c f = none := by
  simp [gutiIe, h]

theorem taiListIe_not_included (c : UpdConfig) (f : UpdFacts) (a : List Bytes)
    (m : Option Reg.Accept.MicoIndication) (h : c.includeTaiList = false) : taiListIe c f a m = none := by
  simp [taiListIe, h]

theorem taiListIe_allPlmn (c : UpdConfig) (f : UpdFacts) (a : List Bytes)
    (h : c.includeTaiList = true) :
    taiListIe c f a (some { allPlmnRegistrationArea := true }) = none := by
  simp [taiListIe, h]

theorem micoEnabledAfter_not_requested (c : UpdConfig) (f : UpdFacts)
    (h : f.base.micoRequested = none) : micoEnabledAfter c f = false := by
  simp [micoEnabledAfter, Reg.Accept.micoIe, h]

theorem timersOnRequest_t3565 (c : UpdConfig) (f : UpdFacts) (h : c.t3565Running = true) :
    TimerCmd.stop AmfTimer.t3565 ∈ timersOnRequest c f := by
  simp [timersOnRequest, h]

theorem timersOnRequest_idle (c : UpdConfig) (f : UpdFacts) (h1 : c.t3513Running = false)
    (h2 : c.t3565Running = false) : timersOnRequest c f = [] := by
  simp [timersOnRequest, h1, h2]

/-- The paging restriction is stored only if the MUSIM UE included the IE and the
AMF accepts it. -/
theorem pagingRestrictionStored_musim (c : UpdConfig) (f : UpdFacts) (old : Bool) (h : f.musim = true) :
    pagingRestrictionStored c f old = (f.pagingRestrictionIe && (c.supportsPagingRestriction && c.acceptPagingRestriction)) := by
  cases h1 : f.pagingRestrictionIe <;> simp [pagingRestrictionStored, h, h1]

theorem pagingRestrictionStored_absent (c : UpdConfig) (f : UpdFacts) (old : Bool) (h : f.musim = true)
    (h1 : f.pagingRestrictionIe = false) : pagingRestrictionStored c f old = false := by
  simp [pagingRestrictionStored, h, h1]

/-- In a non-allowed area (without high priority access) a PDU session of the Uplink
data status IE is not re-established, with the cause #28. -/
theorem reactivateOne_refused (c : UpdConfig) (p : Nat) (h : c.nonAllowedArea = true)
    (h2 : c.base.highPriorityAccess = false) :
    reactivateOne c p = { result := [(p, false)], causes := [(p, causeRestrictedServiceArea)] } := by
  simp [reactivateOne, h, h2]

theorem reactivateOne_refused_no_smf (c : UpdConfig) (p : Nat) (h : c.nonAllowedArea = true)
    (h2 : c.base.highPriorityAccess = false) : (reactivateOne c p).toSmf = [] := by
  simp [reactivateOne, h, h2]

theorem reactivateOne_not_refused (c : UpdConfig) (p : Nat) (h : c.nonAllowedArea = false) :
    (reactivateOne c p).toSmf = [p] ∧ (reactivateOne c p).result = [(p, c.smf p == .established)] := by
  simp [reactivateOne, h]

theorem errorCauseOf_ladn (c : UpdConfig) : errorCauseOf c .outOfLadnArea = some 43 := rfl
theorem errorCauseOf_prioritized (c : UpdConfig) : errorCauseOf c .prioritizedServicesOnly = some 28 := rfl
theorem errorCauseOf_upf (c : UpdConfig) : errorCauseOf c .upfResourceUnavailable = some 92 := rfl
theorem errorCauseOf_nsac (c : UpdConfig) : errorCauseOf c .nsacUnavailable = some 69 := rfl
theorem errorCauseOf_established (c : UpdConfig) : errorCauseOf c .established = none := rfl

/-- A successful re-establishment has no error cause. -/
theorem reactivateOne_established (c : UpdConfig) (p : Nat) (h : c.nonAllowedArea = false)
    (h2 : c.smf p = .established) : (reactivateOne c p).causes = [] := by
  simp [reactivateOne, h, h2, errorCauseOf]

theorem uplinkStatusIgnored_emergency (c : UpdConfig) (f : UpdFacts)
    (h : (f.uplinkDataStatus.getD []).any (isEmergencyPsi c) = true) :
    uplinkStatusIgnored c f = false := by
  simp [uplinkStatusIgnored, t3447Exempt, h]

theorem uplinkStatusIgnored_not_t3447 (c : UpdConfig) (f : UpdFacts) (h : c.base.t3447Running = false) :
    effectiveUplinkStatus c f = f.uplinkDataStatus := by
  simp [effectiveUplinkStatus, uplinkStatusIgnored, h]

theorem pathSwitchRelease_nsonr (c : UpdConfig) (f : UpdFacts) (h : f.nsonr = true)
    (h2 : c.supportsOldNon3gppResources = true) (p : Nat) (hp : p ∈ pathSwitchRelease c f) :
    p ∉ f.uplinkDataStatus.getD [] := by
  simp only [pathSwitchRelease, h, h2] at hp
  split at hp
  · simp at hp
  · simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨s, ⟨_, hs⟩, rfl⟩ := hp
    simp_all

theorem pathSwitchRelease_not_switching (c : UpdConfig) (f : UpdFacts) (h : f.pathSwitch = false) :
    pathSwitchRelease c f = [] := by
  simp [pathSwitchRelease, h]

theorem pduSync_none (c : UpdConfig) (f : UpdFacts) (h : f.pduSessionStatus = none) : pduSync c f = {} := by
  simp [pduSync, h]

/-- The PDU sessions released by the synchronization were indicated inactive by the
UE. -/
theorem pduSync_released_inactive (c : UpdConfig) (f : UpdFacts) (ue : List Nat)
    (h : f.pduSessionStatus = some ue) (p : Nat) (hp : p ∈ (pduSync c f).released) : p ∉ ue := by
  simp [pduSync, h] at hp
  rcases hp with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact hs.2.2
  · exact hs.2.2.2

theorem pduStatusIe_unknown_identity (c : UpdConfig) (f : UpdFacts) (h : f.identityDerivable = false)
    (h2 : c.inactiveOnUnknownIdentity = true) : pduStatusIe c f = some [] := by
  simp [pduStatusIe, h, h2]

theorem epsBearerContextStatusIe_no_n26 (c : UpdConfig) (h : c.base.supportsN26 = false) :
    epsBearerContextStatusIe c = none := by
  simp [epsBearerContextStatusIe, h]

/-- The released PDU sessions of the emergency-only case are not emergency PDU
sessions. -/
theorem emergencyRestrictedAccept_not_emergency (c : UpdConfig) (f : UpdFacts) (p : Nat)
    (hp : p ∈ (emergencyRestrictedAccept c f).released) :
    ∃ s ∈ c.pdus, s.psi = p ∧ s.emergency = false := by
  simp only [emergencyRestrictedAccept] at hp
  by_cases h : (f.accessRestricted && f.emergencyPduEstablished && c.acceptWithEmergencyOnly) = true
  · simp only [h, ite_true, List.mem_map, List.mem_filter] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    refine ⟨s, hs.1, rfl, ?_⟩
    have := hs.2
    simp at this
    exact this.1
  · simp [h] at hp

theorem emergencyRestrictedAccept_registered (c : UpdConfig) (f : UpdFacts) :
    (emergencyRestrictedAccept c f).emergencyRegistered = (emergencyRestrictedAccept c f).accepted := rfl

theorem securityDecision_fails (c : UpdConfig) (f : UpdFacts) (h : (securityDecision c f).integrityFails = true) :
    (securityDecision c f).mode = none := by
  simp only [securityDecision] at h ⊢
  simp [h]

theorem securityDecision_no_s1 (c : UpdConfig) (f : UpdFacts) (h : f.s1ToN1 = false) :
    (securityDecision c f).integrityFails = false := by
  simp [securityDecision, h]

theorem securityDecision_connected (c : UpdConfig) (f : UpdFacts) (h : f.idle = false) :
    (securityDecision c f).integrityFails = false := by
  simp [securityDecision, h]

theorem unavailabilityOutcome_periodic (c : UpdConfig) (f : UpdFacts) (h : f.periodic = true) :
    (unavailabilityOutcome c f).config = none := by
  simp [unavailabilityOutcome, h]

theorem build_periodic_no_unavailability (c : UpdConfig) (f : UpdFacts) (cr : Nat) (h : f.periodic = true) :
    (build c f cr).base.unavailabilityConfiguration = none := by
  simp [build, unavailabilityOutcome, h]

theorem build_guti (c : UpdConfig) (f : UpdFacts) (cr : Nat) : (build c f cr).base.guti = gutiIe c f := rfl

theorem build_pduSessionStatus (c : UpdConfig) (f : UpdFacts) (cr : Nat) :
    (build c f cr).pduSessionStatus = pduStatusIe c f := rfl

theorem build_reactivation (c : UpdConfig) (f : UpdFacts) (cr : Nat) :
    ((build c f cr).reactivationResult, (build c f cr).reactivationErrorCause) = reactivationIes c f := rfl

theorem build_taiList_notIncluded (c : UpdConfig) (f : UpdFacts) (cr : Nat) (h : c.includeTaiList = false) :
    (build c f cr).base.taiList = none := by
  simp [build, taiListIe, h]

theorem acceptWhenReady_not_ready (c : UpdConfig) (f : UpdFacts) (cr : Nat)
    (h : Reg.Accept.readyToSend c.base f.base = false) : acceptWhenReady c f cr = none := by
  simp [acceptWhenReady, h]

/-! ## UE side -/

theorem ueState_serviceRequestAttempts (cfg : UeUpdConfig) (u : UeMm) (m : UpdAccept) :
    (ueState cfg u m).serviceRequestAttempts = 0 := by
  simp [ueState]

theorem ueState_state (cfg : UeUpdConfig) (u : UeMm) (m : UpdAccept) :
    ((ueState cfg u m).acc cfg.base.access).state = .registered (substateAfter cfg m) := by
  cases h : cfg.base.access <;> simp [ueState, UeMm.modAcc, UeMm.setAcc, UeMm.acc, h]

theorem ueState_nonAllowed (cfg : UeUpdConfig) (u : UeMm) (m : UpdAccept)
    (h1 : cagOutcome cfg m.base = none) (h2 : hasRestrictedAreaCause m = true) :
    ((ueState cfg u m).acc cfg.base.access).state = .registered .nonAllowedService := by
  rw [ueState_state]
  simp [substateAfter, h1, h2]

theorem substateAfter_normal (cfg : UeUpdConfig) (m : UpdAccept)
    (h1 : cagOutcome cfg m.base = none) (h2 : hasRestrictedAreaCause m = false) :
    substateAfter cfg m = .normalService := by
  simp [substateAfter, h1, h2]

theorem uePduSync_ignored (cfg : UeUpdConfig) (m : UpdAccept) (amf : List Nat)
    (h : m.pduSessionStatus = some amf) (h2 : ueIgnoresPduStatus cfg m = true) : uePduSync cfg m = {} := by
  simp [uePduSync, h, h2]

theorem uePduSync_none (cfg : UeUpdConfig) (m : UpdAccept) (h : m.pduSessionStatus = none) :
    uePduSync cfg m = {} := by
  simp [uePduSync, h]

theorem releaseOnFeatureLoss_inactive (nf : Reg.Accept.NetworkFeatureSupport) (s : UePdu) :
    releaseOnFeatureLoss nf s true = true := by
  simp [releaseOnFeatureLoss]

theorem releaseOnFeatureLoss_persistent (nf : Reg.Accept.NetworkFeatureSupport) (s : UePdu)
    (h : s.persistent = true) (h2 : nf.imsVoPs = false) : releaseOnFeatureLoss nf s false = false := by
  simp [releaseOnFeatureLoss, h, h2]

theorem t3512Restart_not_running (cfg : UeUpdConfig) (m : RegistrationAccept) (h : cfg.t3512Running = false) :
    t3512Restart cfg m = false := by
  simp [t3512Restart, h]

theorem t3512Restart_same_value (cfg : UeUpdConfig) (m : RegistrationAccept) (v : Reg.Accept.Gt)
    (h : m.t3512 = some v) (h2 : cfg.storedT3512 = some v) : t3512Restart cfg m = false := by
  simp [t3512Restart, h, h2]

theorem effectiveT3512_received (cfg : UeUpdConfig) (m : RegistrationAccept) (v : Reg.Accept.Gt)
    (h : m.t3512 = some v) : effectiveT3512 cfg m = some v := by
  simp [effectiveT3512, h]

theorem effectiveNon3gppTimer_default (cfg : UeUpdConfig) (m : RegistrationAccept)
    (h : m.nonThreeGppDeregistrationTimer = none) (h2 : cfg.storedNon3gppTimer = none) :
    effectiveNon3gppTimer cfg m = cfg.defaultNon3gppTimer := by
  simp [effectiveNon3gppTimer, h, h2]

theorem stopT3448_requires_running (cfg : UeUpdConfig) (m : RegistrationAccept) (h : cfg.t3448Running = false) :
    stopT3448 cfg m = false := by
  simp [stopT3448, h]

/-- After the release of the emergency PDU session the list of equivalent PLMNs
contains no forbidden PLMN. -/
theorem onEmergencyPduReleased_plmn (cfg : UeUpdConfig) (u : UeMm) (h : u.net = .plmn)
    (h1 : (cfg.base.kind == Kind.emergency) = false) (h2 : (cfg.base.kind == Kind.disasterRoaming) = false)
    (h3 : cfg.registeredForEmergency = false)
    (p : Bytes) (hp : p ∈ (onEmergencyPduReleased cfg u).ePlmns) : p ∉ cfg.base.forbiddenPlmns := by
  simp [onEmergencyPduReleased, h, h1, h2, h3] at hp
  exact hp.2

theorem newEquivalentPlmns_keeps_while_emergency (cfg : UeUpdConfig) (m : RegistrationAccept) (l : List Bytes)
    (h : m.equivalentPlmns = some l) (h1 : cfg.emergencyPdu = true) :
    newEquivalentPlmns cfg m = l ++ (if cfg.base.registeredNet ∈ l then [] else [cfg.base.registeredNet]) := by
  simp [newEquivalentPlmns, h, h1]

theorem cagOutcome_emergency (cfg : UeUpdConfig) (m : RegistrationAccept) (h : cfg.emergencyPdu = true)
    (h2 : Reg.Accept.cagOutcome cfg.base m = some RegSub.plmnSearch) :
    cagOutcome cfg m = some RegSub.limitedService := by
  simp [cagOutcome, h, h2]

theorem cagLocalRelease_no_emergency_pdu (cfg : UeUpdConfig) (m : RegistrationAccept) (h : cfg.emergencyPdu = false) :
    cagLocalRelease cfg m = [] := by
  simp [cagLocalRelease, h]

/-- Case o of clause 5.5.1.3.7: only the access where the message is received. -/
theorem registeredAccesses_single (u : UeMm) (a : Access) (m : UpdAccept)
    (h : m.base.registrationResult.access = .both)
    (h2 : ¬ ∃ s, (u.acc (Reg.Reject.otherOf a)).state = UeState.registered s) :
    registeredAccesses u a m = [a] := by
  have h3 : ∀ s, (u.acc (Reg.Reject.otherOf a)).state ≠ UeState.registered s := fun s hs => h2 ⟨s, hs⟩
  simp only [registeredAccesses, Reg.Abnormal.registeredAccesses, h]
  cases hst : (u.acc (Reg.Reject.otherOf a)).state with
  | registered s => exact absurd hst (h3 s)
  | _ => simp

theorem sliceAction_no_match (cfg : UeUpdConfig) (allowed : List (Bytes × Bytes)) (s : UePdu) (h : Bytes)
    (h1 : s.hplmnSnssai = some h) (h2 : allowed.find? (·.2 == h) = none)
    (h3 : s.emergency = true) : sliceAction cfg allowed s = .keep := by
  simp [sliceAction, h1, h2, h3]

end FiveGLean.TS24501.MM.Upd.Accept
