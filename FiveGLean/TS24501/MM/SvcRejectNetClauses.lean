import FiveGLean.TS24501.MM.SvcRejectIdClauses

/-!
# TS 24.501 clause 5.6.1.5: what a SERVICE REJECT with #72, #73, #74 or #75 does

The sentences of the clause, stated on the result of `Svc.Reject.causeN`.
-/

namespace FiveGLean.TS24501.MM.Svc.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject (adapt onboarding snpnMode)

variable (cfg : Cfg) (f : RFacts) (u : UeMm)

/-! ## #72

#72 over 3GPP access is an abnormal case. -/

/-- #72 received over 3GPP access: an abnormal case, nothing is changed. -/
@[req "REQ-24501-5.6.1.5-157"]
theorem reject72_abnormal (ha : cfg.upd.base.access = .threeGpp) :
    cause72 cfg f u = (u, .abnormal, []) := by
  simp [cause72, fromUpd, Upd.Reject.cause72, Upd.Reject.abn, ha, kindOf, lift]

section
variable (ha : cfg.upd.base.access = .nonThreeGpp)
include ha

theorem reject72_acc : (cause72 cfg f u).1.acc .nonThreeGpp =
    { (if f.upd.base.samePlmnBothAccesses then Reg.Reject.delTai (Reg.Reject.set5U3 u.ntg)
        else Reg.Reject.delGutiKsi (Reg.Reject.delTai (Reg.Reject.set5U3 u.ntg))) with
      state :=
        if cfg.upd.base.plmnSearchOnCause72 && !Reg.Reject.registeredOver3gpp u then
          .deregistered .plmnSearch
        else .deregistered .normalService } := by
  simp only [cause72, fromUpd, Upd.Reject.cause72, ha, Reg.Reject.resetAttempts,
    Reg.Reject.onAccessRaw]
  rfl

/-- #72 over non-3GPP access: 5U3, the last visited registered TAI and TAI list are deleted, and the
5G-GUTI and ngKSI too unless registered to the same PLMN over both accesses. -/
@[req "REQ-24501-5.6.1.5-149" "REQ-24501-5.6.1.5-150"]
theorem reject72_deletes :
    let d := (cause72 cfg f u).1.acc .nonThreeGpp
    d.updateStatus = .roamingNotAllowed ∧ d.lastVisitedTai = none ∧ d.taiList = [] ∧
      (f.upd.base.samePlmnBothAccesses = false → d.guti = none ∧ d.store = u.ntg.store.deleteKsi) := by
  intro d
  simp only [d, reject72_acc cfg f u ha]
  cases f.upd.base.samePlmnBothAccesses
  · exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, fun h => by cases h⟩

/-- #72 over non-3GPP access: the state is a substate of 5GMM-DEREGISTERED. -/
@[req "REQ-24501-5.6.1.5-151"]
theorem reject72_deregistered :
    ∃ s, ((cause72 cfg f u).1.acc .nonThreeGpp).state = .deregistered s := by
  simp only [reject72_acc cfg f u ha]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- #72, integrity checked: the PLMN-specific N1 mode attempt counter (PLMN) or the SNPN-specific
attempt counter (SNPN) for non-3GPP access is set to the maximum value. -/
@[req "REQ-24501-5.6.1.5-152" "REQ-24501-5.6.1.5-153" "REQ-24501-5.6.1.5-154"]
theorem reject72_counters (hi : f.upd.base.integrityChecked = true) :
    (snpnMode u = false →
      .upd (.base (.setCounterMax .plmnN1Mode [.nonThreeGpp])) ∈ (cause72 cfg f u).2.2) ∧
    (snpnMode u = true →
      .upd (.base (.setCounterMax .snpnSpecific [.nonThreeGpp])) ∈ (cause72 cfg f u).2.2) := by
  constructor <;> intro h <;>
    simp [cause72, fromUpd, Upd.Reject.cause72, ha, h, hi, lift, ofUpd, Upd.Reject.lift]

/-- #72 over non-3GPP access: the N1 mode capability is disabled for non-3GPP access. -/
@[req "REQ-24501-5.6.1.5-155"]
theorem reject72_disables :
    .upd (.base (.disableN1 .nonThreeGpp)) ∈ (cause72 cfg f u).2.2 := by
  simp [cause72, fromUpd, Upd.Reject.cause72, ha, lift, ofUpd, Upd.Reject.lift]

/-- #72, a UE not registered over 3GPP access that takes the implementation option: PLMN-SEARCH and a
PLMN selection. -/
@[req "REQ-24501-5.6.1.5-156"]
theorem reject72_search (ho : cfg.upd.base.plmnSearchOnCause72 = true)
    (hr : Reg.Reject.registeredOver3gpp u = false) :
    ((cause72 cfg f u).1.acc .nonThreeGpp).state = .deregistered .plmnSearch ∧
      .upd (.base .plmnSelection) ∈ (cause72 cfg f u).2.2 := by
  constructor
  · simp [reject72_acc cfg f u ha, ho, hr]
  · simp [cause72, fromUpd, Upd.Reject.cause72, ha, ho, hr, lift, ofUpd, Upd.Reject.lift]

end

/-! ## #73

#73 from an SNPN cell in SNPN access operation mode is an abnormal case. -/

section
variable (h : (f.upd.base.cellSnpn && snpnMode u) = false)
include h

omit h in
theorem reject73_eq :
    (cause73 cfg f u).1 = (Reg.Reject.cause73 cfg.upd.base f.upd.base u).1 ∧
      (cause73 cfg f u).2.2 =
        lift (Upd.Reject.lift (Reg.Reject.cause73 cfg.upd.base f.upd.base u).2.2) :=
  ⟨rfl, rfl⟩

theorem reject73_acc : (cause73 cfg f u).1.acc cfg.upd.base.access =
    { Reg.Reject.delAllIds (Reg.Reject.set5U3 (u.acc cfg.upd.base.access)) with
      state := adapt cfg.upd.base.access (.deregistered .plmnSearch) } := by
  have e : (cause73 cfg f u).1.acc cfg.upd.base.access = (Reg.Reject.onAccess cfg.upd.base u
      (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d)) (.deregistered .plmnSearch)
      false).acc cfg.upd.base.access := by
    rw [(reject73_eq cfg f u).1]
    simp only [Reg.Reject.cause73, h]
    cases cfg.upd.base.access <;> rfl
  rw [e, onAccess_acc_self]

/-- #73: 5U3, the 5G-GUTI, last visited registered TAI, TAI list and ngKSI are deleted, so is the
list of equivalent PLMNs, and the PLMN is stored in the forbidden PLMN list. -/
@[req "REQ-24501-5.6.1.5-158" "REQ-24501-5.6.1.5-159"]
theorem reject73_forbids :
    let r := cause73 cfg f u
    let d := r.1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = (u.acc cfg.upd.base.access).store.deleteKsi ∧
      r.1.ePlmns = [] ∧
      .upd (.base (.storeForbidden .forbiddenPlmn u.servingNet {})) ∈ r.2.2 := by
  intro r d
  have hd := reject73_acc cfg f u h
  have hp : r.1.ePlmns = [] := by
    simp [r, (reject73_eq cfg f u).1, Reg.Reject.cause73, h, Reg.Reject.resetAttempts]
  refine ⟨by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl,
    by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl,
    hp, ?_⟩
  simp only [r, (reject73_eq cfg f u).2]
  exact mem_lift_base (by simp [Reg.Reject.cause73, h])

/-- #73: over 3GPP access PLMN-SEARCH and a PLMN selection, over non-3GPP access LIMITED-SERVICE and
a network selection. -/
@[req "REQ-24501-5.6.1.5-160"]
theorem reject73_selects :
    let r := cause73 cfg f u
    (cfg.upd.base.access = .threeGpp → (r.1.acc .threeGpp).state = .deregistered .plmnSearch ∧
      .upd (.base .plmnSelection) ∈ r.2.2) ∧
    (cfg.upd.base.access = .nonThreeGpp →
      (r.1.acc .nonThreeGpp).state = .deregistered .limitedService ∧
      .upd (.base .networkSelectionNon3gpp) ∈ r.2.2) := by
  intro r
  have hs := congrArg AccessData.state (reject73_acc cfg f u h)
  constructor
  · intro ha
    rw [ha] at hs
    refine ⟨hs, ?_⟩
    simp only [r, (reject73_eq cfg f u).2]
    exact mem_lift_base (by simp [Reg.Reject.cause73, h, ha])
  · intro ha
    rw [ha] at hs
    refine ⟨hs, ?_⟩
    simp only [r, (reject73_eq cfg f u).2]
    exact mem_lift_base (by simp [Reg.Reject.cause73, h, ha])

/-- #73, integrity checked: the PLMN-specific attempt counters of both accesses are set to the maximum
value. -/
@[req "REQ-24501-5.6.1.5-161"]
theorem reject73_counters (hi : f.upd.base.integrityChecked = true) :
    .upd (.base (.setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp])) ∈
      (cause73 cfg f u).2.2 := by
  rw [(reject73_eq cfg f u).2]
  exact mem_lift_base (by simp [Reg.Reject.cause73, h, hi])

/-- #73 over 3GPP access in single-registration mode: EPS update status EU3, EMM-DEREGISTERED, and the
4G-GUTI, last visited registered TAI, TAI list and eKSI are deleted. -/
@[req "REQ-24501-5.6.1.5-162"]
theorem reject73_emm (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) :
    .upd (.emm (.eps true true false)) ∈ (cause73 cfg f u).2.2 := by
  rw [(reject73_eq cfg f u).2]
  have m : Reg.Reject.UeAction.emm .eu3Deregistered ∈
      (Reg.Reject.cause73 cfg.upd.base f.upd.base u).2.2 := by
    simp [Reg.Reject.cause73, h, Reg.Reject.emmFor, hs, ha]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩

end

/-! ## #74 and #75 -/

theorem alsoInList_ue (l : Reg.Reject.ForbiddenList) (r : Res) :
    (alsoInList cfg f u l r).1 = r.1 := by
  unfold alsoInList
  split <;> rfl

theorem mem_alsoInList {a : Action} (l : Reg.Reject.ForbiddenList) (r : Res) (h : a ∈ r.2.2) :
    a ∈ (alsoInList cfg f u l r).2.2 := by
  unfold alsoInList
  split
  · exact List.mem_append_left _ h
  · exact h

/-- Without the onboarding registration, the SNPN is stored in the list `l`: by the registration
reject when it is not selected for localized services, by `alsoInList` when it is. -/
theorem mem_alsoInList_main (l : Reg.Reject.ForbiddenList) (r : Res) (hk : r.2.1 = .handled)
    (ho : onboarding u = false)
    (h : f.upd.base.localizedSnpn = false →
      Action.upd (.base (.storeForbidden l u.servingNet
        { accesses := [cfg.upd.base.access], subscriberEntry := true })) ∈ r.2.2) :
    Action.upd (.base (.storeForbidden l u.servingNet
      { accesses := [cfg.upd.base.access], subscriberEntry := true })) ∈
        (alsoInList cfg f u l r).2.2 := by
  cases hl : f.upd.base.localizedSnpn
  · exact mem_alsoInList cfg f u l r (h hl)
  · unfold alsoInList
    simp [hk, hl, ho]

section
variable (h : (f.upd.base.cellSnpn && snpnMode u) = true)
include h

theorem reject74_kind :
    (fromUpd (Upd.Reject.cause74 cfg.upd f.upd u)).2.1 = .handled := by
  have : (Reg.Reject.cause74 cfg.upd.base f.upd.base u).2.1 = .handled := by
    simp [Reg.Reject.cause74, h]
  simp [fromUpd, Upd.Reject.cause74, Upd.Reject.wrap, this, kindOf]

omit h in
theorem reject74_ue : (cause74 cfg f u).1 =
    (Reg.Reject.cause74 cfg.upd.base f.upd.base u).1 :=
  alsoInList_ue cfg f u _ _

omit h in
theorem reject74_mem {a : Reg.Reject.UeAction}
    (m : a ∈ (Reg.Reject.cause74 cfg.upd.base f.upd.base u).2.2)
    (ha : isEmmAction a = false := by rfl) :
    .upd (.base a) ∈ (cause74 cfg f u).2.2 :=
  mem_alsoInList cfg f u _ _ (mem_lift_base m ha)

theorem reject74_acc : (cause74 cfg f u).1.acc cfg.upd.base.access =
    { Reg.Reject.delAllIds (Reg.Reject.set5U3 (u.acc cfg.upd.base.access)) with
      state := adapt cfg.upd.base.access (Reg.Reject.snpnTail cfg.upd.base f.upd.base u).1 } := by
  have e : (cause74 cfg f u).1.acc cfg.upd.base.access = (Reg.Reject.onAccess cfg.upd.base u
      (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d))
      (Reg.Reject.snpnTail cfg.upd.base f.upd.base u).1
      (Reg.Reject.otherToo cfg.upd.base f.upd.base true)).acc cfg.upd.base.access := by
    rw [reject74_ue cfg f u]
    simp only [Reg.Reject.cause74, h]
    cases cfg.upd.base.access <;> rfl
  rw [e, onAccess_acc_self]

/-- #74: 5U3, the 5G-GUTI, last visited registered TAI, TAI list, ngKSI and the list of equivalent
SNPNs are deleted. -/
@[req "REQ-24501-5.6.1.5-163"]
theorem reject74_deletes :
    let r := cause74 cfg f u
    let d := r.1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = (u.acc cfg.upd.base.access).store.deleteKsi ∧
      r.1.eSnpns = [] := by
  intro r d
  have hd := reject74_acc cfg f u h
  have hp : r.1.eSnpns = [] := by
    simp [r, reject74_ue cfg f u, Reg.Reject.cause74, h, Reg.Reject.resetAttempts]
  exact ⟨by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl,
    by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl, hp⟩

/-- #74: the SNPN is stored in the temporarily forbidden list for the access of the message, with the
selected entry of the subscriber data; in the list for onboarding services if the UE is registered
for them. -/
@[req "REQ-24501-5.6.1.5-164"]
theorem reject74_store :
    .upd (.base (.storeForbidden
      (if onboarding u then .snpnTemporaryOnboarding else .snpnTemporary) u.servingNet
      { accesses := [cfg.upd.base.access], subscriberEntry := true })) ∈ (cause74 cfg f u).2.2 := by
  cases ho : onboarding u
  · refine mem_alsoInList_main cfg f u _ _ (reject74_kind cfg f u h) ho (fun hl => ?_)
    refine mem_lift_base ?_
    simp [Reg.Reject.cause74, Reg.Reject.snpnForbid, h, ho, hl]
  · refine reject74_mem cfg f u ?_
    simp [Reg.Reject.cause74, Reg.Reject.snpnForbid, h, ho]

/-- #74: with credentials holder support the SNPN is stored with the GINs in the temporarily forbidden
list, and in the list for localized services when that access is enabled and the SNPN is selected for
it. -/
@[req "REQ-24501-5.6.1.5-165" "REQ-24501-5.6.1.5-166"]
theorem reject74_gins :
    (cfg.upd.base.supportsCredentialsHolder = true →
      .upd (.base (.storeForbidden .snpnTemporary u.servingNet
        { accesses := [cfg.upd.base.access], subscriberEntry := true, gins := f.upd.base.gins })) ∈
        (cause74 cfg f u).2.2) ∧
    (cfg.upd.base.supportsLocalizedServices = true → f.upd.base.localizedSnpn = true →
      .upd (.base (.storeForbidden .snpnTemporaryLocalized u.servingNet
        { accesses := [cfg.upd.base.access], subscriberEntry := true, gins := f.upd.base.gins })) ∈
        (cause74 cfg f u).2.2) := by
  constructor
  · intro hc
    refine reject74_mem cfg f u ?_
    simp [Reg.Reject.cause74, Reg.Reject.snpnForbid, h, hc]
  · intro hs hl
    refine reject74_mem cfg f u ?_
    simp [Reg.Reject.cause74, Reg.Reject.snpnForbid, h, hs, hl]

/-- #74, not registered for onboarding services: PLMN-SEARCH and an SNPN selection. Non-3GPP access
has no PLMN-SEARCH substate and no SNPN selection: the substate is then replaced as in clause
5.1.3, and the selection is stated for 3GPP access. -/
@[req "REQ-24501-5.6.1.5-167"]
theorem reject74_selects (ho : onboarding u = false) :
    ((cause74 cfg f u).1.acc cfg.upd.base.access).state =
        adapt cfg.upd.base.access (.deregistered .plmnSearch) ∧
      (cfg.upd.base.access = .threeGpp → .upd (.base .snpnSelection) ∈ (cause74 cfg f u).2.2) := by
  constructor
  · rw [reject74_acc cfg f u h]
    cases ha : cfg.upd.base.access <;> simp [Reg.Reject.snpnTail, ho, ha, adapt] <;> rfl
  · intro ha
    refine reject74_mem cfg f u ?_
    simp [Reg.Reject.cause74, Reg.Reject.snpnTail, h, ho, ha]

/-- #74, registered for onboarding services: PLMN-SEARCH (as far as the access has it) and an SNPN
selection or an SNPN selection for onboarding services. -/
@[req "REQ-24501-5.6.1.5-168"]
theorem reject74_onboarding (ho : onboarding u = true) :
    ((cause74 cfg f u).1.acc cfg.upd.base.access).state =
        adapt cfg.upd.base.access (.deregistered .plmnSearch) ∧
      .upd (.base .snpnSelectionOrOnboarding) ∈ (cause74 cfg f u).2.2 := by
  constructor
  · rw [reject74_acc cfg f u h]
    simp [Reg.Reject.snpnTail, ho]
  · refine reject74_mem cfg f u ?_
    simp [Reg.Reject.cause74, Reg.Reject.snpnTail, h, ho]

/-- #74, integrity checked: the SNPN-specific attempt counters of both accesses are set to the maximum
value. -/
@[req "REQ-24501-5.6.1.5-169"]
theorem reject74_counters (hi : f.upd.base.integrityChecked = true) :
    .upd (.base (.setCounterMax .snpnSpecific [.threeGpp, .nonThreeGpp])) ∈
      (cause74 cfg f u).2.2 := by
  refine reject74_mem cfg f u ?_
  simp [Reg.Reject.cause74, h, hi]

end

section
variable (h : (f.upd.base.cellSnpn && snpnMode u && f.upd.base.snpnGloballyUnique) = true)
include h

theorem reject75_kind :
    (fromUpd (Upd.Reject.cause75 cfg.upd f.upd u)).2.1 = .handled := by
  have : (Reg.Reject.cause75 cfg.upd.base f.upd.base u).2.1 = .handled := by
    simp [Reg.Reject.cause75, h]
  simp [fromUpd, Upd.Reject.cause75, Upd.Reject.wrap, this, kindOf]

omit h in
theorem reject75_ue : (cause75 cfg f u).1 =
    (Reg.Reject.cause75 cfg.upd.base f.upd.base u).1 :=
  alsoInList_ue cfg f u _ _

omit h in
theorem reject75_mem {a : Reg.Reject.UeAction}
    (m : a ∈ (Reg.Reject.cause75 cfg.upd.base f.upd.base u).2.2)
    (ha : isEmmAction a = false := by rfl) :
    .upd (.base a) ∈ (cause75 cfg f u).2.2 :=
  mem_alsoInList cfg f u _ _ (mem_lift_base m ha)

theorem reject75_acc : (cause75 cfg f u).1.acc cfg.upd.base.access =
    { Reg.Reject.delAllIds (Reg.Reject.set5U3 (u.acc cfg.upd.base.access)) with
      state := adapt cfg.upd.base.access (Reg.Reject.snpnTail cfg.upd.base f.upd.base u).1 } := by
  have e : (cause75 cfg f u).1.acc cfg.upd.base.access = (Reg.Reject.onAccess cfg.upd.base u
      (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d))
      (Reg.Reject.snpnTail cfg.upd.base f.upd.base u).1
      (Reg.Reject.otherToo cfg.upd.base f.upd.base true)).acc cfg.upd.base.access := by
    rw [reject75_ue cfg f u]
    simp only [Reg.Reject.cause75, h]
    cases cfg.upd.base.access <;> rfl
  rw [e, onAccess_acc_self]

/-- #75: 5U3, the 5G-GUTI, last visited registered TAI, TAI list, ngKSI and the list of equivalent
SNPNs are deleted. -/
@[req "REQ-24501-5.6.1.5-171"]
theorem reject75_deletes :
    let r := cause75 cfg f u
    let d := r.1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = (u.acc cfg.upd.base.access).store.deleteKsi ∧
      r.1.eSnpns = [] := by
  intro r d
  have hd := reject75_acc cfg f u h
  have hp : r.1.eSnpns = [] := by
    simp [r, reject75_ue cfg f u, Reg.Reject.cause75, h, Reg.Reject.resetAttempts]
  exact ⟨by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl,
    by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl, by simp only [d, r, hd]; rfl, hp⟩

/-- #75: the SNPN is stored in the permanently forbidden list for the access of the message, with the
selected entry of the subscriber data; in the list for onboarding services if the UE is registered
for them. -/
@[req "REQ-24501-5.6.1.5-172"]
theorem reject75_store :
    .upd (.base (.storeForbidden
      (if onboarding u then .snpnPermanentOnboarding else .snpnPermanent) u.servingNet
      { accesses := [cfg.upd.base.access], subscriberEntry := true })) ∈ (cause75 cfg f u).2.2 := by
  cases ho : onboarding u
  · refine mem_alsoInList_main cfg f u _ _ (reject75_kind cfg f u h) ho (fun hl => ?_)
    refine mem_lift_base ?_
    simp [Reg.Reject.cause75, Reg.Reject.snpnForbid, h, ho, hl]
  · refine reject75_mem cfg f u ?_
    simp [Reg.Reject.cause75, Reg.Reject.snpnForbid, h, ho]

/-- #75, not registered for onboarding services: PLMN-SEARCH and an SNPN selection (see
`reject74_selects` for non-3GPP access). -/
@[req "REQ-24501-5.6.1.5-173"]
theorem reject75_selects (ho : onboarding u = false) :
    ((cause75 cfg f u).1.acc cfg.upd.base.access).state =
        adapt cfg.upd.base.access (.deregistered .plmnSearch) ∧
      (cfg.upd.base.access = .threeGpp → .upd (.base .snpnSelection) ∈ (cause75 cfg f u).2.2) := by
  constructor
  · rw [reject75_acc cfg f u h]
    cases ha : cfg.upd.base.access <;> simp [Reg.Reject.snpnTail, ho, ha, adapt] <;> rfl
  · intro ha
    refine reject75_mem cfg f u ?_
    simp [Reg.Reject.cause75, Reg.Reject.snpnTail, h, ho, ha]

/-- #75: with credentials holder support the SNPN is stored with the GINs in the permanently forbidden
list, and in the list for localized services when that access is enabled and the SNPN is selected for
it. -/
@[req "REQ-24501-5.6.1.5-174" "REQ-24501-5.6.1.5-175"]
theorem reject75_gins :
    (cfg.upd.base.supportsCredentialsHolder = true →
      .upd (.base (.storeForbidden .snpnPermanent u.servingNet
        { accesses := [cfg.upd.base.access], subscriberEntry := true, gins := f.upd.base.gins })) ∈
        (cause75 cfg f u).2.2) ∧
    (cfg.upd.base.supportsLocalizedServices = true → f.upd.base.localizedSnpn = true →
      .upd (.base (.storeForbidden .snpnPermanentLocalized u.servingNet
        { accesses := [cfg.upd.base.access], subscriberEntry := true, gins := f.upd.base.gins })) ∈
        (cause75 cfg f u).2.2) := by
  constructor
  · intro hc
    refine reject75_mem cfg f u ?_
    simp [Reg.Reject.cause75, Reg.Reject.snpnForbid, h, hc]
  · intro hs hl
    refine reject75_mem cfg f u ?_
    simp [Reg.Reject.cause75, Reg.Reject.snpnForbid, h, hs, hl]

/-- #75, registered for onboarding services: PLMN-SEARCH (as far as the access has it) and an SNPN
selection or an SNPN selection for onboarding services. -/
@[req "REQ-24501-5.6.1.5-176"]
theorem reject75_onboarding (ho : onboarding u = true) :
    ((cause75 cfg f u).1.acc cfg.upd.base.access).state =
        adapt cfg.upd.base.access (.deregistered .plmnSearch) ∧
      .upd (.base .snpnSelectionOrOnboarding) ∈ (cause75 cfg f u).2.2 := by
  constructor
  · rw [reject75_acc cfg f u h]
    simp [Reg.Reject.snpnTail, ho]
  · refine reject75_mem cfg f u ?_
    simp [Reg.Reject.cause75, Reg.Reject.snpnTail, h, ho]

/-- #75, integrity checked: the SNPN-specific attempt counters of both accesses are set to the maximum
value. -/
@[req "REQ-24501-5.6.1.5-177"]
theorem reject75_counters (hi : f.upd.base.integrityChecked = true) :
    .upd (.base (.setCounterMax .snpnSpecific [.threeGpp, .nonThreeGpp])) ∈
      (cause75 cfg f u).2.2 := by
  refine reject75_mem cfg f u ?_
  simp [Reg.Reject.cause75, h, hi]

end

end FiveGLean.TS24501.MM.Svc.Reject
