/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegAccept

/-!
# Properties of the REGISTRATION ACCEPT of an initial registration

UE side (`ueHandle`, clause 5.5.1.2.4):

* `ueState_taiList`, `ueState_guti`: the stored TAI list and 5G-GUTI equal those
  of the message when present (the TAI list unless "all PLMN registration area
  allocated" is indicated, which deletes it: `ueState_taiList_allPlmn`).
* `ueState_registrationAttempts`, `ueState_counters3gpp`: the counters are reset.
* `ueState_state`, `ueState_updateStatus`: 5GMM-REGISTERED and 5U1 UPDATED.
* `ueState_suci`: the SUCI is deleted when a 5G-GUTI is received.
* `newEquivalentPlmns_registered`, `newEquivalentPlmns_forbidden`: the list of
  equivalent PLMNs contains the registered PLMN and no forbidden PLMN.
* `guti_needs_complete`: a 5G-GUTI always requires a REGISTRATION COMPLETE.

AMF side (`build`):

* `build_t3512_nonThreeGpp`, `build_nonThreeGppTimer_threeGpp`: the T3512 value IE
  only over 3GPP access, the non-3GPP de-registration timer only over non-3GPP.
* `build_no_equivalent_snpns_in_plmn`, `build_no_equivalent_plmns_in_snpn`.
* `build_mico_only_if_requested`, `build_no_taiList_allPlmn`.
* `build_onboarding_no_rejected`, `build_rejectedNssai_exclusive`,
  `build_nonExtended_no_maxUes`: the rejected NSSAI rules.
* `build_taiList_single_nonThreeGpp`: a single TAI over non-3GPP access.
* `build_guti_acknowledged`: the AMF starts T3550 whenever it sends a 5G-GUTI.
-/

namespace FiveGLean.TS24501.MM.Reg.Accept

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## UE side -/

theorem acc_finish (cfg : UeConfig) (m : RegistrationAccept) (u : UeMm) (a : Access) :
    (finish cfg m u).acc a = u.acc a := by
  cases a <;> rfl

theorem acc_setLists (cfg : UeConfig) (m : RegistrationAccept) (u : UeMm) (a : Access) :
    (setLists cfg m u).acc a = u.acc a := by
  unfold setLists
  split <;> cases a <;> rfl

/-- The access data of the handled access after `ueState`. -/
theorem ueState_acc (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) :
    (ueState cfg u m).acc cfg.access =
      newAccessData cfg m ((otherAccessUpdate cfg u m).acc cfg.access) := by
  unfold ueState
  rw [acc_finish, acc_setLists]
  exact UeMm.acc_setAcc _ _ _

/-- The stored TAI list is the one of the message, unless the message indicates
"all PLMN registration area allocated" (then it is deleted). -/
theorem ueState_taiList (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) (l : List Bytes)
    (hl : m.taiList = some l)
    (hm : (m.micoIndication.map (·.allPlmnRegistrationArea)).getD false = false) :
    ((ueState cfg u m).acc cfg.access).taiList = l := by
  rw [ueState_acc]
  simp [newAccessData, newTaiList, hl, hm]

/-- With "all PLMN registration area allocated" the stored TAI list is empty. -/
theorem ueState_taiList_allPlmn (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (hm : (m.micoIndication.map (·.allPlmnRegistrationArea)).getD false = true) :
    ((ueState cfg u m).acc cfg.access).taiList = [] := by
  rw [ueState_acc]
  simp [newAccessData, newTaiList, hm]

/-- The stored 5G-GUTI is the one of the message. -/
theorem ueState_guti (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) (g : Bytes)
    (hg : m.guti = some g) : ((ueState cfg u m).acc cfg.access).guti = some g := by
  rw [ueState_acc]
  simp [newAccessData, hg]

/-- The SUCI is deleted when the message contains a 5G-GUTI. -/
theorem ueState_suci (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) (g : Bytes)
    (hg : m.guti = some g) : (ueState cfg u m).suci = none := by
  unfold ueState finish
  simp [hg]

/-- The registration attempt counter is reset. -/
theorem ueState_registrationAttempts (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) :
    (ueState cfg u m).registrationAttempts = 0 := by
  unfold ueState
  rfl

theorem resetCounters_3gpp (cfg : UeConfig) (c : Counters)
    (h : cfg.access = .threeGpp) (hk : cfg.kind ≠ .disasterRoaming) :
    (resetCounters cfg .plmn c).gprs = 0 ∧ (resetCounters cfg .plmn c).nonGprs = 0 := by
  simp [resetCounters, h, hk]

theorem resetCounters_non3gpp (cfg : UeConfig) (c : Counters)
    (h : cfg.access = .nonThreeGpp) (hk : cfg.kind ≠ .disasterRoaming) :
    (resetCounters cfg .plmn c).nonThreeGpp = 0 := by
  simp [resetCounters, h, hk]

/-- From a PLMN, over 3GPP access and not for disaster roaming, the counters for
"SIM/USIM considered invalid for GPRS services" and "for non-GPRS services" are
reset. -/
theorem ueState_counters3gpp (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : cfg.access = .threeGpp) (hk : cfg.kind ≠ .disasterRoaming)
    (hn : (setLists cfg m ((otherAccessUpdate cfg u m).modAcc cfg.access (newAccessData cfg m))).net = .plmn) :
    (ueState cfg u m).counters.gprs = 0 ∧ (ueState cfg u m).counters.nonGprs = 0 := by
  unfold ueState finish
  simp only [hn]
  exact resetCounters_3gpp cfg _ h hk

/-- From a PLMN, over non-3GPP access and not for disaster roaming, the counter for
"USIM considered invalid for 5GS services over non-3GPP" is reset. -/
theorem ueState_countersNon3gpp (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : cfg.access = .nonThreeGpp) (hk : cfg.kind ≠ .disasterRoaming)
    (hn : (setLists cfg m ((otherAccessUpdate cfg u m).modAcc cfg.access (newAccessData cfg m))).net = .plmn) :
    (ueState cfg u m).counters.nonThreeGpp = 0 := by
  unfold ueState finish
  simp only [hn]
  exact resetCounters_non3gpp cfg _ h hk

/-- The UE is in a 5GMM-REGISTERED state. -/
theorem ueState_state (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) :
    ∃ s, ((ueState cfg u m).acc cfg.access).state = .registered s := by
  rw [ueState_acc]
  exact ⟨_, rfl⟩

/-- The 5GS update status is 5U1 UPDATED. -/
theorem ueState_updateStatus (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) :
    ((ueState cfg u m).acc cfg.access).updateStatus = .updated := by
  rw [ueState_acc]
  rfl

/-- Without a CAG information list the UE is in 5GMM-REGISTERED.NORMAL-SERVICE. -/
theorem ueState_normalService (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : m.cagInformation = none) :
    ((ueState cfg u m).acc cfg.access).state = .registered .normalService := by
  rw [ueState_acc]
  simp [newAccessData, cagOutcome, h]

theorem mem_registered (l1 : List Bytes) (r : Bytes) : r ∈ l1 ++ (if r ∈ l1 then [] else [r]) := by
  by_cases h : r ∈ l1 <;> simp [h]

/-- The list of equivalent PLMNs contains the registered PLMN when the message
has a list. -/
theorem newEquivalentPlmns_registered (cfg : UeConfig) (m : RegistrationAccept) (l : List Bytes)
    (h : m.equivalentPlmns = some l) : cfg.registeredNet ∈ newEquivalentPlmns cfg m := by
  unfold newEquivalentPlmns
  simp only [h]
  exact mem_registered _ _

/-- Without a list in the message the stored list of equivalent PLMNs is deleted. -/
theorem newEquivalentPlmns_none (cfg : UeConfig) (m : RegistrationAccept)
    (h : m.equivalentPlmns = none) : newEquivalentPlmns cfg m = [] := by
  unfold newEquivalentPlmns
  simp [h]

/-- A forbidden PLMN other than the registered one is not in the stored list of
equivalent PLMNs (for a registration neither for emergency services nor for
disaster roaming). -/
theorem newEquivalentPlmns_forbidden (cfg : UeConfig) (m : RegistrationAccept) (l : List Bytes)
    (h : m.equivalentPlmns = some l) (he : cfg.kind ≠ .emergency) (hd : cfg.kind ≠ .disasterRoaming)
    (p : Bytes) (hp : p ∈ cfg.forbiddenPlmns) (hr : p ≠ cfg.registeredNet) :
    p ∉ newEquivalentPlmns cfg m := by
  unfold newEquivalentPlmns
  simp only [h]
  simp [he, hd, hp, hr]

/-- Same for the equivalent SNPNs: the registered SNPN is in the list. -/
theorem newEquivalentSnpns_registered (cfg : UeConfig) (m : RegistrationAccept) (l : List Bytes)
    (h : m.equivalentSnpns = some l) : cfg.registeredNet ∈ newEquivalentSnpns cfg m := by
  unfold newEquivalentSnpns
  simp only [h]
  exact mem_registered _ _

/-- A message with a 5G-GUTI always requires a REGISTRATION COMPLETE. -/
theorem guti_needs_complete (cfg : UeConfig) (m : RegistrationAccept) (g : Bytes)
    (h : m.guti = some g) : completeNeeded cfg m = true := by
  simp [completeNeeded, h]

/-- The view's complete flag is the clause's rule. -/
theorem view_needsComplete (cfg : UeConfig) (m : RegistrationAccept) :
    (view cfg m).needsComplete = completeNeeded cfg m := rfl

/-- The hook ignores undecodable messages. -/
theorem hook_none (cfg : UeConfig) (dec : Bytes → Option RegistrationAccept) (u : UeMm)
    (v : AcceptView) (ies : Bytes) (h : dec ies = none) : hook cfg dec u v ies = u := by
  simp [hook, h]

/-- The hook is the context part of `ueHandle`. -/
theorem hook_some (cfg : UeConfig) (dec : Bytes → Option RegistrationAccept) (u : UeMm)
    (v : AcceptView) (ies : Bytes) (m : RegistrationAccept) (h : dec ies = some m) :
    hook cfg dec u v ies = ueState cfg u m := by
  simp [hook, h, ueHandle]

/-! ## AMF side -/

/-- The T3512 value IE is never included over non-3GPP access. -/
theorem build_t3512_nonThreeGpp (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : f.access = .nonThreeGpp) : (build c f r).t3512 = none := by
  simp [build, t3512Ie, h]

/-- The non-3GPP de-registration timer value IE is never included over 3GPP
access. -/
theorem build_nonThreeGppTimer_threeGpp (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : f.access = .threeGpp) : (build c f r).nonThreeGppDeregistrationTimer = none := by
  simp [build, nonThreeGppTimerIe, h]

/-- The AMF of a PLMN never includes a list of equivalent SNPNs. -/
theorem build_no_equivalent_snpns_in_plmn (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : c.isSnpn = false) : (build c f r).equivalentSnpns = none := by
  simp [build, equivalentSnpnsIe, h]

/-- The AMF of an SNPN never includes a list of equivalent PLMNs. -/
theorem build_no_equivalent_plmns_in_snpn (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : c.isSnpn = true) : (build c f r).equivalentPlmns = none := by
  simp [build, equivalentPlmnsIe, h]

/-- No list of equivalent SNPNs for onboarding services in SNPN. -/
theorem build_onboarding_no_equivalent_snpns (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : f.kind = .snpnOnboarding) : (build c f r).equivalentSnpns = none := by
  simp [build, equivalentSnpnsIe, h]

/-- The MICO indication IE only if it was in the request. -/
theorem build_mico_only_if_requested (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : f.micoRequested = none) : (build c f r).micoIndication = none := by
  simp [build, micoIe, h]

/-- With "all PLMN registration area allocated" no TAI list is included. -/
theorem build_no_taiList_allPlmn (c : AmfConfig) (f : ReqFacts) (r : Nat) (m : MicoIndication)
    (h : (build c f r).micoIndication = some m) (ha : m.allPlmnRegistrationArea = true) :
    (build c f r).taiList = none := by
  simp only [build] at h ⊢
  simp [taiListIe, h, ha]

/-- No rejected NSSAI (in either IE) for onboarding services in SNPN. -/
theorem build_onboarding_no_rejected (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : f.kind = .snpnOnboarding) :
    (build c f r).rejectedNssai = none ∧ (build c f r).extendedRejectedNssai = none := by
  simp [build, nssaiIes, rejectedList, someIfNonempty, h]

/-- The rejected NSSAI is in the Extended rejected NSSAI IE iff the UE supports
it, never in both. -/
theorem build_rejectedNssai_exclusive (c : AmfConfig) (f : ReqFacts) (r : Nat) :
    (f.caps.erNssai = true → (build c f r).rejectedNssai = none) ∧
    (f.caps.erNssai = false → (build c f r).extendedRejectedNssai = none) := by
  constructor <;> intro h <;> simp [build, nssaiIes, h]

/-- Over non-3GPP access the TAI list contains a single TAI at most. -/
theorem build_taiList_single_nonThreeGpp (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (h : f.access = .nonThreeGpp) (l : List Bytes) (hl : (build c f r).taiList = some l) :
    l.length ≤ 1 := by
  simp only [build, taiListIe] at hl
  split at hl
  · split at hl <;> simp [assignTaiList, h] at hl <;> subst hl <;> simp <;> omega
  · simp [assignTaiList, h] at hl; subst hl; simp; omega

/-- A UE not supporting extended rejected NSSAI never gets the cause "maximum
number of UEs reached" nor a back-off timer in the rejected NSSAI. -/
theorem rejectedList_nonExtended (s : SliceCfg) (f : ReqFacts) (h : f.caps.erNssai = false) :
    ∀ x ∈ rejectedList s f, x.cause ≠ .maxUes ∧ x.backoff = none := by
  intro x hx
  unfold rejectedList at hx
  split at hx
  · simp at hx
  · simp only [h, List.mem_map, List.mem_filter] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h2 := hy.2
    simp at h2
    rcases h2.2 with h1 | h1 <;> simp [h1]

/-- Whenever the AMF sends a 5G-GUTI it starts T3550. -/
theorem build_guti_acknowledged (f : ReqFacts) (m : RegistrationAccept) (g : Bytes)
    (h : m.guti = some g) : startsT3550 f m = true := by
  simp [startsT3550, h]

/-- After the REGISTRATION COMPLETE the AMF is in 5GMM-REGISTERED and T3550 is
stopped. -/
theorem amfOnComplete_state (a : AmfCtx) (m : RegistrationAccept) :
    (amfOnComplete a m).1.state = .registered ∧ (amfOnComplete a m).2 = [.stop .t3550] := by
  exact ⟨rfl, rfl⟩

/-- A 5G-GUTI sent in the ACCEPT is valid after the REGISTRATION COMPLETE. -/
theorem amfOnComplete_guti (a : AmfCtx) (m : RegistrationAccept) (g : Bytes)
    (h : m.guti = some g) : (amfOnComplete a m).1.validGuti = some g := by
  simp [amfOnComplete, h]

/-- The AMF is in 5GMM-COMMON-PROCEDURE-INITIATED with T3550 running exactly when
the message needs acknowledging. -/
theorem amfAfterSend_state (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept) :
    ((amfAfterSend c f a m).1.state = .commonProcedureInitiated ↔ startsT3550 f m = true) := by
  unfold amfAfterSend
  by_cases h : startsT3550 f m = true <;> simp [h]

/-- The SMS allowed bit is set only if the UE requested SMS over NAS. -/
theorem registrationResult_sms (c : AmfConfig) (f : ReqFacts) (n : Bool)
    (h : (registrationResultIe c f n).smsAllowed = true) : f.smsRequested = some true := by
  simp [registrationResultIe] at h
  exact h.1.1.1.1

/-- Every TAI of the assigned list supports all S-NSSAIs of the allowed NSSAI. -/
theorem assignTaiList_allowed (c : AmfConfig) (f : ReqFacts) (allowed : List Bytes) :
    ∀ t ∈ assignTaiList c f allowed, ∀ x ∈ allowed, c.taiSupportsSnssai t x = true := by
  intro t ht x hx
  unfold assignTaiList at ht
  have h : t ∈ c.candidateTais.filter fun t => c.isNbN1Tai t == f.nbN1Mode && allowed.all (c.taiSupportsSnssai t) := by
    revert ht
    cases f.access <;> intro ht
    · exact ht
    · exact List.mem_of_mem_take ht
  have h2 := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, List.all_eq_true] at h2
  exact h2.2 x hx

/-- With a running T3447 the follow-on request indicator is ignored (no high
priority access, no emergency registration): the AMF releases the connection if
nothing else keeps it. -/
theorem releasesImmediately_t3447 (c : AmfConfig) (f : ReqFacts) (h1 : c.t3447Running = true)
    (h2 : c.highPriorityAccess = false) (h3 : f.kind ≠ .emergency) (h4 : c.dlSignallingPending = false)
    (h5 : c.v2xOrA2xOrProSeAuthorized = false) : releasesImmediately c f = true := by
  simp [releasesImmediately, effectiveFollowOn, h1, h2, h3, h4, h5]

/-- The ACCEPT is not sent while the SMSF has neither confirmed nor failed the
activation of the SMS service. -/
theorem acceptWhenReady_waits (c : AmfConfig) (f : ReqFacts) (r : Nat) (h1 : f.smsRequested = some true)
    (h2 : c.smsfSelectionOk = true) (h3 : c.smsfConfirmed = false) (h4 : c.smsfActivationFailed = false) :
    acceptWhenReady c f r = none := by
  simp [acceptWhenReady, readyToSend, h1, h2, h3, h4]

/-- No acknowledgement of the SOR transparent container unless one is requested. -/
theorem sorAck_requested (cfg : UeConfig) (m : RegistrationAccept) (a : Bool × Bool × Bool)
    (h : sorAck cfg m = some a) : ∃ s, m.sorTransparentContainer = some s ∧ s.ackRequested = true := by
  unfold sorAck at h
  split at h
  · rename_i hc
    cases hm : m.sorTransparentContainer with
    | none => simp [hm] at hc
    | some s => exact ⟨s, rfl, by simp [hm] at hc; exact hc.1.1⟩
  · simp at h

/-- No default S-NSSAI is put in the allowed NSSAI for onboarding services in SNPN
when no S-NSSAI of the requested NSSAI is allowed (and no alternative NSSAI). -/
theorem allowedList_onboarding (s : SliceCfg) (f : ReqFacts) (h : f.kind = .snpnOnboarding)
    (h0 : allowedFromRequested s f = []) (ha : f.caps.sliceReplacement = false) : allowedList s f = [] := by
  simp [allowedList, h0, h, alternativeSnssais, ha]

/-- Outside an initial registration for emergency services or for onboarding, the
stored list of equivalent SNPNs holds, besides the registered SNPN, no SNPN of the
permanently or temporarily forbidden lists that apply to it: the lists for
localized services for an SNPN selected for localized services, the others
otherwise. -/
@[req "REQ-24501-5.5.1.2.4-021" "REQ-24501-5.5.1.2.4-022"]
theorem newEquivalentSnpns_not_forbidden (cfg : UeConfig) (m : RegistrationAccept)
    (permanent temporary permanentLs temporaryLs : List Bytes)
    (h : cfg.forbiddenSnpns = permanent ++ temporary)
    (hls : cfg.forbiddenSnpnsLs = permanentLs ++ temporaryLs)
    (he : cfg.kind ≠ .emergency) (ho : cfg.kind ≠ .snpnOnboarding)
    (s : Bytes) (hs : s ∈ newEquivalentSnpns cfg m) (hr : s ≠ cfg.registeredNet) :
    (cfg.isLsSnpn s = false → s ∉ permanent ∧ s ∉ temporary) ∧
      (cfg.isLsSnpn s = true → s ∉ permanentLs ∧ s ∉ temporaryLs) := by
  unfold newEquivalentSnpns at hs
  split at hs
  · simp at hs
  · have hk : (cfg.kind != .emergency && cfg.kind != .snpnOnboarding) = true := by
      simp [he, ho]
    simp only [hk, ite_true] at hs
    rcases List.mem_append.mp hs with hf | hf
    · have hb := (List.mem_filter.mp hf).2
      constructor <;> intro hl <;> simp [hl, h, hls] at hb <;> exact hb
    · split at hf
      · simp at hf
      · exact absurd (List.mem_singleton.mp hf) hr

/-! ### REGISTRATION COMPLETE -/

/-- The UE's actions contain the REGISTRATION COMPLETE when one is needed. -/
theorem complete_sent (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : completeNeeded cfg m = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  simp [ueActions, h]

/-- New network slicing information is acknowledged with a REGISTRATION COMPLETE. -/
@[req "REQ-24501-5.5.1.2.4-113"]
theorem complete_for_slicing (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : m.networkSlicingSubscriptionChanged = some true ∨ m.configuredNssai.isSome = true ∨
      m.nssrgInformation.isSome = true ∨ m.alternativeNssai.isSome = true ∨
      (m.type6.bind (·.snssaiLocationValidity)).isSome = true ∨
      m.snssaiTimeValidity.isSome = true ∨ m.onDemandNssai.isSome = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  apply complete_sent
  rcases h with h | h | h | h | h | h | h <;> simp [completeNeeded, h]

/-- NSAG information is acknowledged by a UE that announced it will (RCMAN). -/
@[req "REQ-24501-5.5.1.2.4-114"]
theorem complete_for_nsag (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (hc : cfg.caps.rcman = true) (h : m.nsagInformation.isSome = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  apply complete_sent
  simp [completeNeeded, hc, h]

/-- Access category definitions, emergency numbers and CAG information are
acknowledged. -/
@[req "REQ-24501-5.5.1.2.4-125"]
theorem complete_for_lists (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : m.operatorDefinedAccessCategories.isSome = true ∨
      m.extendedEmergencyNumberList.isSome = true ∨ m.cagInformation.isSome = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  apply complete_sent
  rcases h with h | h | h <;> simp [completeNeeded, h]

/-- Negotiated PEIPS assistance information is acknowledged by a UE that announced
it will (RCMAP). -/
@[req "REQ-24501-5.5.1.2.4-126"]
theorem complete_for_peips (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (hc : cfg.caps.rcmap = true) (h : m.negotiatedPeipsAssistance.isSome = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  apply complete_sent
  simp [completeNeeded, hc, h]

/-- Negotiated LP-WUSPS assistance information is acknowledged by a UE supporting
it. -/
@[req "REQ-24501-5.5.1.2.4-127"]
theorem complete_for_lpWusps (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (hc : cfg.caps.lpWuspsaiSi = true) (h : m.negotiatedLpWuspsAssistance.isSome = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  apply complete_sent
  simp [completeNeeded, hc, h]

/-- A UE radio capability ID or its deletion indication is acknowledged. -/
@[req "REQ-24501-5.5.1.2.4-130"]
theorem complete_for_radioCapabilityId (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : m.ueRadioCapabilityId.isSome = true ∨ m.ueRadioCapabilityIdDeletion = true) :
    .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  apply complete_sent
  rcases h with h | h <;> simp [completeNeeded, h]

/-! ### S-NSSAI IEs -/

/-- Without the extended rejected NSSAI IE, no rejected NSSAI (for the PLMN or SNPN,
or for the registration area) holds an S-NSSAI associated with multiple mapped
S-NSSAIs of which some but not all are not allowed. -/
@[req "REQ-24501-5.5.1.2.4-153" "REQ-24501-5.5.1.2.4-154"]
theorem rejectedList_not_partiallyAllowedMapping (s : SliceCfg) (f : ReqFacts)
    (mapped : Bytes → List Bytes) (allowed : Bytes → Bool)
    (hmap : ∀ x, x ∈ s.partiallyMapped ↔ 2 ≤ (mapped x).length ∧
      (∃ y ∈ mapped x, allowed y = false) ∧ (∃ y ∈ mapped x, allowed y = true))
    (hext : f.caps.erNssai = false) (x : Bytes) (hlen : 2 ≤ (mapped x).length)
    (hsome : ∃ y ∈ mapped x, allowed y = false) (hnotAll : ∃ y ∈ mapped x, allowed y = true) :
    ∀ r ∈ rejectedList s f, r.snssai ≠ x := by
  intro r hr he
  have hx : x ∈ s.partiallyMapped := (hmap x).mpr ⟨hlen, hsome, hnotAll⟩
  unfold rejectedList at hr
  split at hr
  · simp at hr
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    have hok := (List.mem_filter.mp hq).2
    simp [hext] at hok he
    exact hok.1 (he ▸ hx)

/-- An S-NSSAI with the maximum number of UEs reached is sent with that cause in the
Extended rejected NSSAI IE to a UE supporting it. -/
@[req "REQ-24501-5.5.1.2.4-175"]
theorem maxUes_in_extendedRejected (c : AmfConfig) (f : ReqFacts) (x : Bytes) (t : Option Gt)
    (hext : f.caps.erNssai = true) (hk : f.kind ≠ .snpnOnboarding)
    (h : (x, t) ∈ c.slice.maxUesReached) :
    ({ snssai := x, cause := .maxUes, backoff := t } : RejectedSnssai) ∈
      (nssaiIes c f).extendedRejected.getD [] := by
  have hm : ({ snssai := x, cause := .maxUes, backoff := t } : RejectedSnssai) ∈
      rejectedList c.slice f := by
    simp [rejectedList, hk, hext]
    exact Or.inr h
  have hne : (rejectedList c.slice f).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hm)
  simpa [nssaiIes, someIfNonempty, hext, hne] using hm

/-- A requested S-NSSAI that is not valid in the serving network, or has incorrect
mapped S-NSSAI(s), allows the AMF to send a new configured NSSAI. -/
@[req "REQ-24501-5.5.1.2.4-184" "REQ-24501-5.5.1.2.4-185"]
theorem configuredTrigger_invalid (s : SliceCfg) (f : ReqFacts) (valid badMapped : Bytes → Bool)
    (noCommonNssrg : Bool)
    (h : s.requestedInvalid =
      ((f.requestedNssai.getD []).any (fun y => !valid y || badMapped y) || noCommonNssrg))
    (x : Bytes) (hx : x ∈ f.requestedNssai.getD [])
    (hbad : valid x = false ∨ badMapped x = true) : configuredTrigger s f = true := by
  have hany : (f.requestedNssai.getD []).any (fun y => !valid y || badMapped y) = true := by
    refine List.any_eq_true.mpr ⟨x, hx, ?_⟩
    rcases hbad with hb | hb <;> simp [hb]
  simp [configuredTrigger, h, hany]

/-! ### The Registration accept type 6 IE container and the registration result -/

/-- The partially rejected NSSAI determined by the AMF is sent in the type 6 IE
container to a UE supporting partial network slices. -/
@[req "REQ-24501-5.5.1.2.4-151"]
theorem build_partiallyRejected_in_type6 (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (hc : f.caps.partialNssai = true) (h : c.slice.partiallyRejected ≠ []) :
    (build c f r).type6.bind (·.partiallyRejectedNssai) = some c.slice.partiallyRejected := by
  have hn : (nssaiIes c f).partiallyRejected = some c.slice.partiallyRejected := by
    simp [nssaiIes, someIfNonempty, hc, h]
  simp [build, hn]

/-- New S-NSSAI location validity information is sent in the type 6 IE container to
a UE supporting it. -/
@[req "REQ-24501-5.5.1.2.4-197"]
theorem build_locationValidity_in_type6 (c : AmfConfig) (f : ReqFacts) (r : Nat) (v : Bytes)
    (hc : f.caps.locationValidity = true) (h : c.slice.locationValidityUpdate = some v) :
    (build c f r).type6.bind (·.snssaiLocationValidity) = some v := by
  have hn : (nssaiIes c f).locationValidity = some v := by
    simp [nssaiIes, hc, h]
  simp [build, hn]

/-- Available extended LADN information is sent in the type 6 IE container to a UE
supporting LADN per DNN and S-NSSAI. -/
@[req "REQ-24501-5.5.1.2.4-045"]
theorem build_extendedLadn_in_type6 (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (area nssai : List Bytes) (hc : f.caps.ladnDs = true)
    (ha : area = (build c f r).taiList.getD c.candidateTais)
    (hn : nssai = (build c f r).allowedNssai.getD [] ++ (nssaiIes c f).partiallyAllowed.getD [])
    (h : extendedLadnInfo c f area nssai ≠ []) :
    (build c f r).type6.bind (·.extendedLadn) = some (extendedLadnInfo c f area nssai) := by
  subst ha hn
  have hl : (ladnIes c f ((build c f r).taiList.getD c.candidateTais)
      ((build c f r).allowedNssai.getD [] ++ (nssaiIes c f).partiallyAllowed.getD [])).2 =
      some (extendedLadnInfo c f ((build c f r).taiList.getD c.candidateTais)
        ((build c f r).allowedNssai.getD [] ++ (nssaiIes c f).partiallyAllowed.getD [])) := by
    simp [ladnIes, hc, h]
  simp only [build] at hl ⊢
  simp [hl]

/-- A pending NSSAI without an allowed NSSAI sets the "NSSAA to be performed"
indicator of the 5GS registration result IE. -/
@[req "REQ-24501-5.5.1.2.4-161"]
theorem build_nssaaToBePerformed (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (hp : (build c f r).pendingNssai.isSome = true) (ha : (build c f r).allowedNssai = none) :
    (build c f r).registrationResult.nssaaToBePerformed = true := by
  have hn : (nssaiIes c f).nssaaToBePerformed = true := by
    simp only [build, nssaiIes, someIfNonempty] at hp ha ⊢
    split at hp <;> split at ha <;> simp_all
  simp [build, registrationResultIe, hn]

/-- The partially allowed NSSAI is sent in the type 6 IE container to a UE
supporting partial network slices. -/
@[req "REQ-24501-5.5.1.2.4-208"]
theorem build_partiallyAllowed_in_type6 (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (hc : f.caps.partialNssai = true)
    (h : c.slice.partiallyAllowed.filter (· ∉ c.slice.replacedOutsideAos) ≠ []) :
    (build c f r).type6.bind (·.partiallyAllowedNssai) =
      some (c.slice.partiallyAllowed.filter (· ∉ c.slice.replacedOutsideAos)) := by
  have hn : (nssaiIes c f).partiallyAllowed =
      some (c.slice.partiallyAllowed.filter (· ∉ c.slice.replacedOutsideAos)) := by
    simp only [nssaiIes, someIfNonempty, hc, ite_true]
    rw [List.isEmpty_eq_false_iff.mpr h]
    rfl
  simp only [build, hn]
  simp

/-- A disaster condition that applies to a UE allowed to register for disaster
roaming gives "no additional information" in the registration result IE. -/
@[req "REQ-24501-5.5.1.2.4-351"]
theorem build_disaster_noAdditionalInformation (c : AmfConfig) (f : ReqFacts) (r : Nat)
    (applies allowed : Bool) (h : c.disasterRoamingAllowed = (applies && allowed))
    (ha : applies = true) (hl : allowed = true) (hk : f.kind = .disasterRoaming) :
    (build c f r).registrationResult.disaster = some .noAdditionalInformation := by
  simp [build, registrationResultIe, disasterResultValue, hk, h, ha, hl]

/-! ### The restriction on use of enhanced coverage -/

/-- WB-N1 mode, CE mode B restricted. -/
@[req "REQ-24501-5.5.1.2.4-281"]
theorem restrictEc_ceModeB (c : AmfConfig) (f : ReqFacts) (hc : f.caps.restrictEc = true)
    (hm : f.nbN1Mode = false) (h : c.features.restrictEc = .ceModeB) :
    (networkFeatures c f).restrictEc = .ceModeB := by
  simp [networkFeatures, restrictEcFor, hc, hm, h]

/-- WB-N1 mode, both CE mode A and CE mode B restricted. -/
@[req "REQ-24501-5.5.1.2.4-282"]
theorem restrictEc_bothCeModes (c : AmfConfig) (f : ReqFacts) (hc : f.caps.restrictEc = true)
    (hm : f.nbN1Mode = false) (h : c.features.restrictEc = .bothCeModes) :
    (networkFeatures c f).restrictEc = .bothCeModes := by
  simp [networkFeatures, restrictEcFor, hc, hm, h]

/-- NB-N1 mode, use of enhanced coverage restricted. -/
@[req "REQ-24501-5.5.1.2.4-283"]
theorem restrictEc_nbN1 (c : AmfConfig) (f : ReqFacts) (hc : f.caps.restrictEc = true)
    (hm : f.nbN1Mode = true) (h : c.features.restrictEc = .enhancedCoverage) :
    (networkFeatures c f).restrictEc = .enhancedCoverage := by
  simp [networkFeatures, restrictEcFor, hc, hm, h]

/-! ### Features provided to the upper layers -/

/-- A UE with IMS voice over PS session capability provides the three indicators to
the upper layers. -/
@[req "REQ-24501-5.5.1.2.4-262"]
theorem upperLayers_ims (cfg : UeConfig) (m : RegistrationAccept) (n : NetworkFeatureSupport)
    (hm : m.networkFeatureSupport = some n) (hc : cfg.imsVoicePsCapable = true) :
    ∃ p, .provideToUpperLayers p ∈ featureActions cfg m ∧
      p.imsVoPs = n.imsVoPs ∧ p.emc = n.emc ∧ p.emf = n.emf := by
  refine ⟨upperLayerFeatures cfg n, by simp [featureActions, hm], ?_⟩
  simp [upperLayerFeatures, hc]

/-- A UE with LCS capability provides the location services indicator to the upper
layers. -/
@[req "REQ-24501-5.5.1.2.4-263"]
theorem upperLayers_lcs (cfg : UeConfig) (m : RegistrationAccept) (n : NetworkFeatureSupport)
    (hm : m.networkFeatureSupport = some n) (hc : cfg.lcsCapable = true) :
    ∃ p, .provideToUpperLayers p ∈ featureActions cfg m ∧ p.lcs = n.lcs := by
  refine ⟨upperLayerFeatures cfg n, by simp [featureActions, hm], ?_⟩
  simp [upperLayerFeatures, hc]

/-- A UE with ATSSS capability provides the network support for ATSSS to the upper
layers. -/
@[req "REQ-24501-5.5.1.2.4-264"]
theorem upperLayers_atsss (cfg : UeConfig) (m : RegistrationAccept) (n : NetworkFeatureSupport)
    (hm : m.networkFeatureSupport = some n) (hc : cfg.atsssCapable = true) :
    ∃ p, .provideToUpperLayers p ∈ featureActions cfg m ∧ p.atsss = n.atsss := by
  refine ⟨upperLayerFeatures cfg n, by simp [featureActions, hm], ?_⟩
  simp [upperLayerFeatures, hc]

/-- A UE supporting non-3GPP access path switching provides the network support for
it to the upper layers. -/
@[req "REQ-24501-5.5.1.2.4-266"]
theorem upperLayers_naps (cfg : UeConfig) (m : RegistrationAccept) (n : NetworkFeatureSupport)
    (hm : m.networkFeatureSupport = some n) (hc : cfg.napsCapable = true) :
    ∃ p, .provideToUpperLayers p ∈ featureActions cfg m ∧ p.naps = n.naps := by
  refine ⟨upperLayerFeatures cfg n, by simp [featureActions, hm], ?_⟩
  simp [upperLayerFeatures, hc]

/-! ### The service gap timer T3447 -/

/-- A UE that indicated support for service gap control stores a received T3447 value;
the action replaces the previous one, and the stored value is used the next time T3447
is started. -/
@[req "REQ-24501-5.5.1.2.4-331" "REQ-24501-5.5.1.3.4-468"]
theorem t3447_stored (cfg : UeConfig) (m : RegistrationAccept) (v : Gt)
    (hc : cfg.caps.serviceGap = true) (h : m.t3447 = some v) :
    .storeT3447 v ∈ miscActions cfg m := by
  simp [miscActions, hc, h]

/-! ### Local release after steering of roaming -/

/-- The UE's actions contain the local release when the steering of roaming rules
ask for it. -/
theorem release_sent (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (h : releasesAfterSor cfg m = true) : .releaseN1Locally ∈ ueActions cfg u m := by
  simp [ueActions, h]

/-- Not in SNPN access operation mode: an expected SOR transparent container is
absent and the UE seeks another PLMN, so it releases the connection. -/
@[req "REQ-24501-5.5.1.2.4-300"]
theorem release_sor_absent_plmn (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (usim me : Bool) (h : cfg.sorExpected = (if cfg.snpnAccessMode then me else usim))
    (hs : cfg.snpnAccessMode = false) (hu : usim = true)
    (hn : m.sorTransparentContainer = none) (ho : cfg.seeksOtherNet = true) :
    .releaseN1Locally ∈ ueActions cfg u m := by
  apply release_sent
  simp [releasesAfterSor, hn, h, hs, hu, ho]

/-- SNPN access operation mode: the ME expects the steering information, the
container fails the integrity check and the UE seeks another SNPN, so it releases
the connection, after the REGISTRATION COMPLETE. -/
@[req "REQ-24501-5.5.1.2.4-301"]
theorem release_sor_integrity_snpn (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (usim me : Bool) (h : cfg.sorExpected = (if cfg.snpnAccessMode then me else usim))
    (hs : cfg.snpnAccessMode = true) (hme : me = true) (s : SorContainer)
    (hc : m.sorTransparentContainer = some s) (hi : cfg.sorIntegrityOk = false)
    (ho : cfg.seeksOtherNet = true) :
    .releaseN1Locally ∈ ueActions cfg u m ∧
      .sendRegistrationComplete (sorAck cfg m) ∈ ueActions cfg u m := by
  refine ⟨release_sent cfg u m ?_, complete_sent cfg u m ?_⟩
  · simp [releasesAfterSor, hc, hi, h, hs, hme, ho]
  · simp [completeNeeded, hc]

/-- SNPN access operation mode: the expected container is absent and the UE seeks
another SNPN, so it releases the connection. -/
@[req "REQ-24501-5.5.1.2.4-303" "REQ-24501-5.5.1.2.4-304"]
theorem release_sor_absent_snpn (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept)
    (usim me : Bool) (h : cfg.sorExpected = (if cfg.snpnAccessMode then me else usim))
    (hs : cfg.snpnAccessMode = true) (hme : me = true)
    (hn : m.sorTransparentContainer = none) (ho : cfg.seeksOtherNet = true) :
    .releaseN1Locally ∈ ueActions cfg u m := by
  apply release_sent
  simp [releasesAfterSor, hn, h, hs, hme, ho]

/-- A REGISTRATION REQUEST received over non-3GPP access starts no UUAA-MM
procedure: the context becomes "UUAA pending" only if it already was. -/
@[req "REQ-24501-5.5.1.2.4-083"]
theorem amfAfterSend_no_uuaa_over_non3gpp (c : AmfConfig) (f : ReqFacts) (a : AmfCtx)
    (h : f.access ≠ .threeGpp)
    (hp : (amfAfterSend c f a (build c f)).1.uuaaPending = true) : a.uuaaPending = true := by
  have hb : (build c f).serviceLevelAa = serviceLevelAaIe c f := rfl
  unfold amfAfterSend at hp
  split at hp <;> simp only [hb, serviceLevelAaIe, h, ite_false] at hp <;>
    split at hp <;> try split at hp
  all_goals simp_all

/-- With no NSSRG restriction, an S-NSSAI of the base of the allowed NSSAI that is
not replaced outside its area of service makes the Allowed NSSAI IE present, and
is in it. -/
theorem allowed_ie_of_base (c : AmfConfig) (f : ReqFacts) (x : Bytes)
    (hs : c.slice.nssrgSelect = id) (hc : ∀ l, c.slice.nssrgCommon l = true)
    (hr : x ∉ c.slice.replacedOutsideAos)
    (hx : x ∈ (if (allowedFromRequested c.slice f).isEmpty then
        (if f.kind = .snpnOnboarding then []
         else (nonNssaa c.slice c.slice.defaultSnssais).filter (· ∉ c.slice.nsac))
      else allowedFromRequested c.slice f ++
        (if c.slice.addSubscribed then
          c.slice.subscribedAllowed.filter (· ∉ allowedFromRequested c.slice f)
         else []))) :
    ∃ l, (nssaiIes c f).allowed = some l ∧ x ∈ l := by
  have hm : x ∈ allowedList c.slice f := by
    unfold allowedList
    simp only [hs, hc, ite_true, id_eq]
    refine List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hx, ?_⟩, ?_⟩)
    · simpa using hx
    · simpa using hr
  have ha : (nssaiIes c f).allowed = someIfNonempty (allowedList c.slice f) := rfl
  refine ⟨allowedList c.slice f, ?_, hm⟩
  rw [ha]
  unfold someIfNonempty
  cases h : allowedList c.slice f with
  | nil => simp [h] at hm
  | cons _ _ => rfl

/-- The Allowed NSSAI IE is included when an S-NSSAI of the requested NSSAI is not
subject to NSSAA and is allowed by the AMF. -/
@[req "REQ-24501-8.2.7.5-003"]
theorem allowed_ie_requested (c : AmfConfig) (f : ReqFacts) (x : Bytes)
    (hs : c.slice.nssrgSelect = id) (hc : ∀ l, c.slice.nssrgCommon l = true)
    (hr : x ∉ c.slice.replacedOutsideAos) (hq : f.requestedNssai.isSome = true)
    (ha : x ∈ c.slice.allowedOfRequested) (hn : x ∉ c.slice.nssaaSubject)
    (hm : x ∉ c.slice.maxUesReached.map (·.1)) :
    ∃ l, (nssaiIes c f).allowed = some l ∧ x ∈ l := by
  have hx : x ∈ allowedFromRequested c.slice f := by
    unfold allowedFromRequested nonNssaa
    simp only [hq, ite_true]
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨ha, ?_⟩, ?_⟩
    · simp [hn]
    · simpa using hm
  refine allowed_ie_of_base c f x hs hc hr ?_
  have he : (allowedFromRequested c.slice f).isEmpty = false := by
    cases h : allowedFromRequested c.slice f with
    | nil => simp [h] at hx
    | cons _ _ => rfl
  simp only [he]
  exact List.mem_append_left _ hx

/-- The Allowed NSSAI IE is included when no requested S-NSSAI is allowed, the
registration is not for onboarding and a default S-NSSAI is not subject to NSSAA
(nor to network slice admission control, clause 5.5.1.2.4). -/
@[req "REQ-24501-8.2.7.5-006"]
theorem allowed_ie_default (c : AmfConfig) (f : ReqFacts) (x : Bytes)
    (hs : c.slice.nssrgSelect = id) (hc : ∀ l, c.slice.nssrgCommon l = true)
    (hr : x ∉ c.slice.replacedOutsideAos) (hq : allowedFromRequested c.slice f = [])
    (hk : f.kind ≠ .snpnOnboarding) (hd : x ∈ c.slice.defaultSnssais)
    (hn : x ∉ c.slice.nssaaSubject) (ha : x ∉ c.slice.nsac) :
    ∃ l, (nssaiIes c f).allowed = some l ∧ x ∈ l := by
  refine allowed_ie_of_base c f x hs hc hr ?_
  simp only [hq, List.isEmpty_nil, ite_true, hk, ite_false]
  refine List.mem_filter.2 ⟨?_, by simpa using ha⟩
  unfold nonNssaa
  exact List.mem_filter.2 ⟨hd, by simp [hn]⟩

end FiveGLean.TS24501.MM.Reg.Accept
