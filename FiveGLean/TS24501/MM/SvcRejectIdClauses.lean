import FiveGLean.TS24501.MM.SvcRejectClauses

/-!
# TS 24.501 clause 5.6.1.5: what a SERVICE REJECT with #9, #10, #11, #27 or #36 does

The sentences of the clause, stated on the result of `Svc.Reject.causeN`.
-/

namespace FiveGLean.TS24501.MM.Svc.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject (adapt otherOf onboarding snpnMode)

variable (cfg : Cfg) (f : RFacts) (u : UeMm)

/-- Whether a registration reject action is an EMM one. -/
def isEmmAction : Reg.Reject.UeAction → Bool
  | .emm _ => true
  | _ => false

/-- A registration reject action other than an EMM one, as an action of the service request. -/
theorem mem_lift_base {a : Reg.Reject.UeAction} {l : List Reg.Reject.UeAction} (h : a ∈ l)
    (ha : isEmmAction a = false := by rfl) :
    Action.upd (.base a) ∈ lift (Upd.Reject.lift l) := by
  refine List.mem_map.2 ⟨.base a, List.mem_map.2 ⟨a, h, ?_⟩, rfl⟩
  cases a <;> first | rfl | cases ha

/-- The EMM handling "attach rejected with the same cause" of the registration reject is, for the
service request, that of a rejected service request. -/
theorem mem_lift_emm {c : Nat} {l : List Reg.Reject.UeAction}
    (h : Reg.Reject.UeAction.emm (.attachRejectedSameCause c) ∈ l) :
    Action.emmAsServiceRejected c ∈ lift (Upd.Reject.lift l) :=
  List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩

theorem acc_modAcc (a : Access) (g : AccessData → AccessData) :
    (u.modAcc a g).acc a = g (u.acc a) := by
  cases a <;> rfl

/-! ## #9 -/

/-- #9: 5U2, the 5G-GUTI, last visited registered TAI, TAI list and ngKSI are deleted, and the state
is 5GMM-DEREGISTERED (the model takes the substate NORMAL-SERVICE). -/
@[req "REQ-24501-5.6.1.5-061" "REQ-24501-5.6.1.5-062"]
theorem reject9_deletes :
    let d := (cause9 cfg f u).1.acc cfg.upd.base.access
    d.updateStatus = .notUpdated ∧ d.guti = none ∧ d.lastVisitedTai = none ∧ d.taiList = [] ∧
      d.store = (u.acc cfg.upd.base.access).store.deleteKsi ∧
      d.state = .deregistered .normalService := by
  intro d
  have h : d = { Reg.Reject.delAllIds (Reg.Reject.set5U2 (u.acc cfg.upd.base.access)) with
      state := .deregistered .normalService } := acc_modAcc u _ _
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- #9 for an emergency services fallback: the UE attempts to select an E-UTRA cell, and the UE in
single-registration mode that has changed to S1 mode disables the N1 mode capability for 3GPP
access. -/
@[req "REQ-24501-5.6.1.5-063" "REQ-24501-5.6.1.5-064"]
theorem reject9_fallback (he : f.upd.esFallback = true) :
    .upd .selectEutraForEsFallback ∈ (cause9 cfg f u).2.2 ∧
      (f.upd.changedToS1 = true → cfg.upd.base.singleRegistration = true →
        .upd (.base (.disableN1 .threeGpp)) ∈ (cause9 cfg f u).2.2) := by
  constructor
  · simp [cause9, fromUpd, Upd.Reject.cause9, Upd.Reject.esFallbackActions, he, lift, ofUpd]
  · intro hc hs
    simp [cause9, fromUpd, Upd.Reject.cause9, Upd.Reject.esFallbackActions, he, hc, hs, lift, ofUpd]

/-- #9 for any reason other than emergency services fallback or initiating an emergency PDU session:
a new initial registration. -/
@[req "REQ-24501-5.6.1.5-065"]
theorem reject9_reregisters (he : f.upd.esFallback = false) (hp : f.upd.emergencyPdu = false) :
    .upd .initiateInitialRegistration ∈ (cause9 cfg f u).2.2 := by
  simp [cause9, fromUpd, Upd.Reject.cause9, Upd.Reject.reRegister, he, hp, lift, ofUpd]

/-- #9 over 3GPP access in single-registration mode: the EMM parameters are handled as for a service
request rejected with the EMM cause of the same value. -/
@[req "REQ-24501-5.6.1.5-066"]
theorem reject9_emm (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) :
    .emmAsServiceRejected 9 ∈ (cause9 cfg f u).2.2 := by
  simp [cause9, fromUpd, Upd.Reject.cause9, Upd.Reject.emmU, hs, ha, lift, ofUpd]

/-! ## #10 -/

theorem reject10_actions : (cause10 cfg f u).2.2 =
    (lift (Upd.Reject.cause10 cfg.upd f.upd u).2.2).map emmStateAsServiceRejected := rfl

/-- #10: the state is 5GMM-DEREGISTERED.NORMAL-SERVICE, and no mapped and no partial native 5G NAS
security context is left. -/
@[req "REQ-24501-5.6.1.5-067" "REQ-24501-5.6.1.5-068"]
theorem reject10_state :
    let d := (cause10 cfg f u).1.acc cfg.upd.base.access
    d.state = .deregistered .normalService ∧
      (∀ c ∈ d.store.current, c.isMapped = false ∧ c.isPartial = false) ∧
      (∀ c ∈ d.store.nonCurrent, c.isMapped = false ∧ c.isPartial = false) := by
  intro d
  have h : d = { u.acc cfg.upd.base.access with
      store := Upd.Reject.dropMappedAndPartial (u.acc cfg.upd.base.access).store,
      state := .deregistered .normalService } := acc_modAcc u _ _
  rw [h]
  refine ⟨rfl, ?_, ?_⟩ <;>
    · intro c hc
      simp only [Upd.Reject.dropMappedAndPartial] at hc
      have := (Option.mem_filter_iff.1 hc).2
      simpa using this

/-- #10 for an emergency services fallback: as for #9. -/
@[req "REQ-24501-5.6.1.5-069" "REQ-24501-5.6.1.5-070"]
theorem reject10_fallback (he : f.upd.esFallback = true) :
    .upd .selectEutraForEsFallback ∈ (cause10 cfg f u).2.2 ∧
      (f.upd.changedToS1 = true → cfg.upd.base.singleRegistration = true →
        .upd (.base (.disableN1 .threeGpp)) ∈ (cause10 cfg f u).2.2) := by
  rw [reject10_actions]
  constructor
  · simp [Upd.Reject.cause10, Upd.Reject.esFallbackActions, he, lift, ofUpd,
      emmStateAsServiceRejected]
  · intro hc hs
    simp [Upd.Reject.cause10, Upd.Reject.esFallbackActions, he, hc, hs, lift, ofUpd,
      emmStateAsServiceRejected]

/-- #10, neither for an emergency PDU session nor for emergency services fallback: a new initial
registration. -/
@[req "REQ-24501-5.6.1.5-071"]
theorem reject10_reregisters (he : f.upd.esFallback = false) (hp : f.upd.emergencyPdu = false) :
    .upd .initiateInitialRegistration ∈ (cause10 cfg f u).2.2 := by
  rw [reject10_actions]
  simp [Upd.Reject.cause10, Upd.Reject.reRegister, he, hp, lift, ofUpd, emmStateAsServiceRejected]

/-- #10 over 3GPP access in single-registration mode: the EMM state is handled as for a service
request rejected with the EMM cause of the same value. -/
@[req "REQ-24501-5.6.1.5-072"]
theorem reject10_emm (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) :
    .emmAsServiceRejected 10 ∈ (cause10 cfg f u).2.2 := by
  rw [reject10_actions]
  simp [Upd.Reject.cause10, Upd.Reject.emmU, hs, ha, lift, ofUpd, emmStateAsServiceRejected]

/-! ## #11

#11 from an SNPN cell in SNPN access operation mode is an abnormal case. -/

theorem reject11_eq (h : (f.upd.base.cellSnpn && snpnMode u) = false) :
    (cause11 cfg f u).1 = (Reg.Reject.cause11 cfg.upd.base f.upd.base u).1 ∧
      (cause11 cfg f u).2.2 =
        lift (Upd.Reject.lift (Reg.Reject.cause11 cfg.upd.base f.upd.base u).2.2) ++
          lift (Upd.Reject.disasterStore cfg.upd f.upd) := by
  have hk : (Reg.Reject.cause11 cfg.upd.base f.upd.base u).2.1 = .handled := by
    simp [Reg.Reject.cause11, h]
  have e : (Upd.Reject.wrap (Reg.Reject.cause11 cfg.upd.base f.upd.base u)).2.1 = .handled := hk
  constructor <;>
    simp [cause11, fromUpd, Upd.Reject.cause11, Upd.Reject.wrap, lift, hk]

/-- #11: 5U3, the 5G-GUTI, last visited registered TAI, TAI list and ngKSI are deleted, so is the
list of equivalent PLMNs, the PLMN is stored in the forbidden PLMN list, and T3245 is started if
configured. -/
@[req "REQ-24501-5.6.1.5-073" "REQ-24501-5.6.1.5-074"]
theorem reject11_forbids (h : (f.upd.base.cellSnpn && snpnMode u) = false) :
    let r := cause11 cfg f u
    let d := r.1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = (u.acc cfg.upd.base.access).store.deleteKsi ∧
      r.1.ePlmns = [] ∧
      .upd (.base (.storeForbidden .forbiddenPlmn u.servingNet {})) ∈ r.2.2 ∧
      (cfg.upd.base.t3245Configured = true → .upd (.base .startT3245) ∈ r.2.2) := by
  intro r d
  have e := reject11_eq cfg f u h
  have hd : d = { Reg.Reject.delAllIds (Reg.Reject.set5U3 (u.acc cfg.upd.base.access)) with
      state := adapt cfg.upd.base.access (.deregistered .plmnSearch) } := by
    have : r.1.acc cfg.upd.base.access = (Reg.Reject.onAccess cfg.upd.base u
        (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d)) (.deregistered .plmnSearch)
        (Reg.Reject.otherToo cfg.upd.base f.upd.base true)).acc cfg.upd.base.access := by
      simp only [r, e.1, Reg.Reject.cause11, h]
      cases cfg.upd.base.access <;> rfl
    rw [onAccess_acc_self] at this
    exact this
  have hp : r.1.ePlmns = [] := by
    simp only [r, e.1, Reg.Reject.cause11, h]
    rfl
  refine ⟨by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl,
    hp, ?_, ?_⟩
  · simp only [r, e.2]
    exact List.mem_append_left _ (mem_lift_base (by simp [Reg.Reject.cause11, h]))
  · intro ht
    simp only [r, e.2]
    exact List.mem_append_left _ (mem_lift_base (by simp [Reg.Reject.cause11, h, ht]))

/-- #11: over 3GPP access PLMN-SEARCH and a PLMN selection, over non-3GPP access LIMITED-SERVICE and
a network selection. -/
@[req "REQ-24501-5.6.1.5-075"]
theorem reject11_selects (h : (f.upd.base.cellSnpn && snpnMode u) = false) :
    let r := cause11 cfg f u
    (cfg.upd.base.access = .threeGpp → (r.1.acc .threeGpp).state = .deregistered .plmnSearch ∧
      .upd (.base .plmnSelection) ∈ r.2.2) ∧
    (cfg.upd.base.access = .nonThreeGpp →
      (r.1.acc .nonThreeGpp).state = .deregistered .limitedService ∧
      .upd (.base .networkSelectionNon3gpp) ∈ r.2.2) := by
  intro r
  have e := reject11_eq cfg f u h
  have hs : (r.1.acc cfg.upd.base.access).state =
      adapt cfg.upd.base.access (.deregistered .plmnSearch) := by
    have : r.1.acc cfg.upd.base.access = (Reg.Reject.onAccess cfg.upd.base u
        (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d)) (.deregistered .plmnSearch)
        (Reg.Reject.otherToo cfg.upd.base f.upd.base true)).acc cfg.upd.base.access := by
      simp only [r, e.1, Reg.Reject.cause11, h]
      cases cfg.upd.base.access <;> rfl
    rw [this, onAccess_acc_self]
  constructor
  · intro ha
    rw [ha] at hs
    refine ⟨hs, ?_⟩
    simp only [r, e.2]
    exact List.mem_append_left _ (mem_lift_base (by simp [Reg.Reject.cause11, h, ha]))
  · intro ha
    rw [ha] at hs
    refine ⟨hs, ?_⟩
    simp only [r, e.2]
    exact List.mem_append_left _ (mem_lift_base (by simp [Reg.Reject.cause11, h, ha]))

/-- #11, integrity checked, the PLMN-specific attempt counters maintained: both are set to the
maximum value. -/
@[req "REQ-24501-5.6.1.5-076"]
theorem reject11_counters (h : (f.upd.base.cellSnpn && snpnMode u) = false)
    (hi : f.upd.base.integrityChecked = true)
    (hm : cfg.upd.base.maintainsPlmnCounters = true) :
    .upd (.base (.setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp])) ∈
      (cause11 cfg f u).2.2 := by
  rw [(reject11_eq cfg f u h).2]
  exact List.mem_append_left _ (mem_lift_base (by simp [Reg.Reject.cause11, h, hi, hm]))

/-- #11 over 3GPP access in single-registration mode: the EMM parameters are handled as for a
rejected service request. -/
@[req "REQ-24501-5.6.1.5-077"]
theorem reject11_emm (h : (f.upd.base.cellSnpn && snpnMode u) = false)
    (hs : cfg.upd.base.singleRegistration = true) (ha : cfg.upd.base.access = .threeGpp) :
    .emmAsServiceRejected 11 ∈ (cause11 cfg f u).2.2 := by
  rw [(reject11_eq cfg f u h).2]
  exact List.mem_append_left _ (mem_lift_emm (by
    simp [Reg.Reject.cause11, h, Reg.Reject.emmFor, hs, ha]))

/-- #11 with the Disaster return wait range IE, a UE that supports MINT: the stored range is replaced
by the received one. -/
@[req "REQ-24501-5.6.1.5-079"]
theorem reject11_disaster (h : (f.upd.base.cellSnpn && snpnMode u) = false) (x : Bytes)
    (hx : f.upd.disasterReturnWait = some x) (hm : cfg.upd.supportsMint = true) :
    .upd (.storeDisasterReturnWait x) ∈ (cause11 cfg f u).2.2 := by
  rw [(reject11_eq cfg f u h).2]
  refine List.mem_append_right _ ?_
  simp [Upd.Reject.disasterStore, hx, hm, lift, ofUpd]

/-! ## #27 -/

/-- #27: 5U3 and 5GMM-REGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24501-5.6.1.5-123"]
theorem reject27_state :
    let d := (cause27 cfg f u).1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.state = .registered .limitedService := by
  intro d
  have h : d = { Reg.Reject.set5U3 (u.acc cfg.upd.base.access) with
      state := .registered .limitedService } := by
    simp only [d, cause27, fromUpd, Upd.Reject.cause27, Reg.Reject.resetAttempts]
    exact acc_modAcc u _ _
  rw [h]
  exact ⟨rfl, rfl⟩

/-- #27, integrity checked: the PLMN-specific N1 mode attempt counters of both accesses (PLMN), or
the SNPN-specific attempt counters of both accesses (SNPN), are set to the maximum value. -/
@[req "REQ-24501-5.6.1.5-124" "REQ-24501-5.6.1.5-125" "REQ-24501-5.6.1.5-126"]
theorem reject27_counters (hi : f.upd.base.integrityChecked = true) :
    (snpnMode u = false → .upd (.base (.setCounterMax .plmnN1Mode [.threeGpp, .nonThreeGpp])) ∈
      (cause27 cfg f u).2.2) ∧
    (snpnMode u = true → .upd (.base (.setCounterMax .snpnSpecific [.threeGpp, .nonThreeGpp])) ∈
      (cause27 cfg f u).2.2) := by
  constructor <;> intro h <;>
    simp [cause27, fromUpd, Upd.Reject.cause27, h, hi, lift, ofUpd, Upd.Reject.lift]

/-- #27: the N1 mode capability is disabled for the access of the message, and for the other access
too if the message is integrity checked. -/
@[req "REQ-24501-5.6.1.5-127" "REQ-24501-5.6.1.5-128"]
theorem reject27_disables :
    .upd (.base (.disableN1 cfg.upd.base.access)) ∈ (cause27 cfg f u).2.2 ∧
      (f.upd.base.integrityChecked = true →
        .upd (.base (.disableN1 (otherOf cfg.upd.base.access))) ∈ (cause27 cfg f u).2.2) := by
  constructor
  · simp [cause27, fromUpd, Upd.Reject.cause27, lift, ofUpd, Upd.Reject.lift]
  · intro hi
    simp [cause27, fromUpd, Upd.Reject.cause27, hi, lift, ofUpd, Upd.Reject.lift]

/-- #27 over 3GPP access in single-registration mode: EPS update status EU3 and EMM-REGISTERED (the
4G-GUTI and the TAI list are kept). -/
@[req "REQ-24501-5.6.1.5-129"]
theorem reject27_emm (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) :
    .upd (.emm (.eps true false true)) ∈ (cause27 cfg f u).2.2 := by
  simp [cause27, fromUpd, Upd.Reject.cause27, Upd.Reject.emmU, hs, ha, lift, ofUpd]

/-! ## #36

#36 applies over 3GPP access to an IAB-node; otherwise it is an abnormal case. -/

section
variable (ha : cfg.upd.base.access = .threeGpp) (hiab : cfg.upd.base.iabNode = true)
include ha hiab

omit ha hiab in
theorem reject36_ue : (cause36 cfg f u).1 = (Reg.Reject.cause36 cfg.upd.base f.upd.base u).1 := rfl

omit ha hiab in
theorem reject36_actions : (cause36 cfg f u).2.2 =
    lift (Upd.Reject.lift (Reg.Reject.cause36 cfg.upd.base f.upd.base u).2.2) := rfl

theorem reject36_acc : (cause36 cfg f u).1.acc .threeGpp =
    { Reg.Reject.delAllIds (Reg.Reject.set5U3 u.tg) with state := .deregistered .plmnSearch } := by
  have h : (cause36 cfg f u).1.acc .threeGpp = (Reg.Reject.onAccess cfg.upd.base u
      (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d)) (.deregistered .plmnSearch)
      false).acc .threeGpp := by
    rw [reject36_ue cfg f u]
    unfold Reg.Reject.cause36
    simp only [ha, hiab]
    cases snpnMode u <;> rfl
  have := onAccess_acc_self u cfg.upd.base
    (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d)) (.deregistered .plmnSearch) false
  rw [ha] at this
  rw [h, this]
  rfl

/-- #36: 5U3, and the 5G-GUTI, last visited registered TAI, TAI list and ngKSI are deleted. -/
@[req "REQ-24501-5.6.1.5-138"]
theorem reject36_deletes :
    let d := (cause36 cfg f u).1.acc .threeGpp
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = u.tg.store.deleteKsi := by
  intro d
  simp only [d, reject36_acc cfg f u ha hiab]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- #36 in a PLMN: the list of equivalent PLMNs is deleted, the PLMN is stored in the forbidden PLMN
list, T3245 is started if configured, the state is PLMN-SEARCH and a PLMN selection follows. -/
@[req "REQ-24501-5.6.1.5-139" "REQ-24501-5.6.1.5-140"]
theorem reject36_plmn (h : snpnMode u = false) :
    let r := cause36 cfg f u
    r.1.ePlmns = [] ∧ (r.1.acc .threeGpp).state = .deregistered .plmnSearch ∧
      .upd (.base (.storeForbidden .forbiddenPlmn u.servingNet {})) ∈ r.2.2 ∧
      (cfg.upd.base.t3245Configured = true → .upd (.base .startT3245) ∈ r.2.2) ∧
      .upd (.base .plmnSelection) ∈ r.2.2 := by
  intro r
  refine ⟨?_, by simp only [r, reject36_acc cfg f u ha hiab], ?_, ?_, ?_⟩
  · simp [r, reject36_ue cfg f u, Reg.Reject.cause36, ha, hiab, h, Reg.Reject.resetAttempts]
  · simp only [r, reject36_actions]
    exact mem_lift_base (by simp [Reg.Reject.cause36, ha, hiab, h])
  · intro ht
    simp only [r, reject36_actions]
    exact mem_lift_base (by simp [Reg.Reject.cause36, ha, hiab, h, ht])
  · simp only [r, reject36_actions]
    exact mem_lift_base (by simp [Reg.Reject.cause36, ha, hiab, h])

/-- #36 in a PLMN, integrity checked, the counter maintained: the PLMN-specific attempt counter for
3GPP access is set to the maximum value. -/
@[req "REQ-24501-5.6.1.5-141"]
theorem reject36_plmn_counter (h : snpnMode u = false) (hi : f.upd.base.integrityChecked = true)
    (hm : cfg.upd.base.maintainsPlmnCounters = true) :
    .upd (.base (.setCounterMax .plmnSpecific [.threeGpp])) ∈ (cause36 cfg f u).2.2 := by
  rw [reject36_actions]
  exact mem_lift_base (by
    simp [Reg.Reject.cause36, Reg.Reject.counterMaxFor, ha, hiab, h, hi, hm])

/-- #36 in a PLMN, single-registration mode: the EMM parameters are handled as for a rejected service
request. -/
@[req "REQ-24501-5.6.1.5-142"]
theorem reject36_emm (h : snpnMode u = false) (hs : cfg.upd.base.singleRegistration = true) :
    .emmAsServiceRejected 36 ∈ (cause36 cfg f u).2.2 := by
  rw [reject36_actions]
  exact mem_lift_emm (by simp [Reg.Reject.cause36, Reg.Reject.emmFor, ha, hiab, h, hs])

/-- #36 in an SNPN: the list of equivalent SNPNs is deleted, the state is PLMN-SEARCH and an SNPN
selection follows. -/
@[req "REQ-24501-5.6.1.5-143" "REQ-24501-5.6.1.5-147"]
theorem reject36_snpn (h : snpnMode u = true) :
    let r := cause36 cfg f u
    r.1.eSnpns = [] ∧ (r.1.acc .threeGpp).state = .deregistered .plmnSearch ∧
      .upd (.base .snpnSelection) ∈ r.2.2 := by
  intro r
  refine ⟨?_, by simp only [r, reject36_acc cfg f u ha hiab], ?_⟩
  · simp [r, reject36_ue cfg f u, Reg.Reject.cause36, ha, hiab, h, Reg.Reject.resetAttempts]
  · simp only [r, reject36_actions]
    exact mem_lift_base (by simp [Reg.Reject.cause36, ha, hiab, h])

/-- #36 in an SNPN: the SNPN is stored in the temporarily forbidden list for 3GPP access (the list
for onboarding services when the UE is performing initial registration for onboarding services,
that for localized services when it is selected for them), with the selected entry of the
subscriber data if the UE supports credentials holders or equivalent SNPNs. -/
@[req "REQ-24501-5.6.1.5-144"]
theorem reject36_snpn_store (h : snpnMode u = true) :
    .upd (.base (.storeForbidden
      (if onboarding u then .snpnTemporaryOnboarding
        else if f.upd.base.localizedSnpn then .snpnTemporaryLocalized else .snpnTemporary)
      u.servingNet
      { accesses := [.threeGpp],
        subscriberEntry :=
          cfg.upd.base.supportsCredentialsHolder || Reg.Reject.credHolderOrEquiv u })) ∈
      (cause36 cfg f u).2.2 := by
  rw [reject36_actions]
  refine mem_lift_base ?_
  simp [Reg.Reject.cause36, Reg.Reject.snpnForbid, ha, hiab, h]

/-- #36 in an SNPN: with credentials holder support the SNPN is stored with the GINs in the
temporarily forbidden list, and in the list for localized services when that access is enabled and
the SNPN is selected for it. -/
@[req "REQ-24501-5.6.1.5-145" "REQ-24501-5.6.1.5-146"]
theorem reject36_snpn_gins (h : snpnMode u = true) :
    (cfg.upd.base.supportsCredentialsHolder = true →
      .upd (.base (.storeForbidden .snpnTemporary u.servingNet
        { accesses := [.threeGpp], subscriberEntry := true, gins := f.upd.base.gins })) ∈
        (cause36 cfg f u).2.2) ∧
    (cfg.upd.base.supportsLocalizedServices = true → f.upd.base.localizedSnpn = true →
      .upd (.base (.storeForbidden .snpnTemporaryLocalized u.servingNet
        { accesses := [.threeGpp], subscriberEntry := true, gins := f.upd.base.gins })) ∈
        (cause36 cfg f u).2.2) := by
  rw [reject36_actions]
  constructor
  · intro hc
    refine mem_lift_base ?_
    simp [Reg.Reject.cause36, Reg.Reject.snpnForbid, ha, hiab, h, hc]
  · intro hs hl
    refine mem_lift_base ?_
    simp [Reg.Reject.cause36, Reg.Reject.snpnForbid, ha, hiab, h, hs, hl]

/-- #36 in an SNPN, integrity checked: the SNPN-specific attempt counter for 3GPP access is set to
the maximum value. -/
@[req "REQ-24501-5.6.1.5-148"]
theorem reject36_snpn_counter (h : snpnMode u = true) (hi : f.upd.base.integrityChecked = true) :
    .upd (.base (.setCounterMax .snpnSpecific [.threeGpp])) ∈ (cause36 cfg f u).2.2 := by
  rw [reject36_actions]
  refine mem_lift_base ?_
  simp [Reg.Reject.cause36, ha, hiab, h, hi]

end

end FiveGLean.TS24501.MM.Svc.Reject
