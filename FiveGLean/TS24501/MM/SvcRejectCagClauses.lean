import FiveGLean.TS24501.MM.SvcRejectIdClauses

/-!
# TS 24.501 clause 5.6.1.5: what a SERVICE REJECT with #76, #77 or #78 does

The sentences of the clause, stated on the result of `Svc.Reject.causeN`.
-/

namespace FiveGLean.TS24501.MM.Svc.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject (adapt onboarding snpnMode)

variable (cfg : Cfg) (f : RFacts) (u : UeMm)

/-! ## #76

#76 over non-3GPP access, or from an SNPN cell in SNPN access operation mode, is an abnormal
case. -/

section
variable (ha : cfg.upd.base.access = .threeGpp)
  (h : (f.upd.base.cellSnpn && snpnMode u) = false)
include ha h

theorem reject76_actions : (cause76 cfg f u).2.2 =
    lift (Upd.Reject.lift (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2) ++
      lift (Upd.Reject.emmU cfg.upd (.eps true false true)) := by
  simp [cause76, fromUpd, Upd.Reject.cause76, ha, h, lift]

theorem reject76_mem {a : Reg.Reject.UeAction}
    (m : a ∈ (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2)
    (hn : isEmmAction a = false := by rfl) :
    .upd (.base a) ∈ (cause76 cfg f u).2.2 := by
  rw [reject76_actions cfg f u ha h]
  exact List.mem_append_left _ (mem_lift_base m hn)

theorem reject76_acc : (cause76 cfg f u).1.acc .threeGpp =
    { Reg.Reject.set5U3 u.tg with
      state :=
        match (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).1 with
        | .deregistered .plmnSearch => .registered .plmnSearch
        | _ => .registered .limitedService } := by
  simp [cause76, fromUpd, Upd.Reject.cause76, ha, h, Reg.Reject.resetAttempts,
    Upd.Reject.onAcc, UeMm.modAcc, UeMm.setAcc, UeMm.acc]
  split <;> split <;> first | rfl | simp_all

/-- #76: the 5GS update status is 5U3. -/
@[req "REQ-24501-5.6.1.5-179"]
theorem reject76_status :
    ((cause76 cfg f u).1.acc .threeGpp).updateStatus = .roamingNotAllowed := by
  rw [reject76_acc cfg f u ha h]
  rfl

/-- #76 from a CAG cell with a CAG information list, received in the HPLMN or EHPLMN: the stored list
is replaced by the received one. -/
@[req "REQ-24501-5.6.1.5-180" "REQ-24501-5.6.1.5-181"]
theorem reject76_cag_replaces (hc : f.upd.base.cag.fromCagCell = true) (l : Bytes)
    (hr : f.upd.base.cag.received = some l) (hp : f.upd.base.cag.inHplmnOrEhplmn = true) :
    .upd (.base (.cagReplaceList l)) ∈ (cause76 cfg f u).2.2 := by
  refine reject76_mem cfg f u ha h ?_
  unfold Reg.Reject.cagUpdate
  cases hw : cfg.upd.base.cagInAdditionAlways <;> simp [hc, hr, hp]

/-- #76 from a CAG cell, the list received in another serving PLMN: the entry of the serving VPLMN
is replaced by that of the received list. (A list without such an entry removes the stored one,
the next sentence of the clause.) -/
@[req "REQ-24501-5.6.1.5-182"]
theorem reject76_cag_replaces_entry (hc : f.upd.base.cag.fromCagCell = true) (l : Bytes)
    (hr : f.upd.base.cag.received = some l) (hp : f.upd.base.cag.inHplmnOrEhplmn = false)
    (he : f.upd.base.cag.hasServingVplmnEntry = true) :
    .upd (.base (.cagReplaceVplmnEntry l)) ∈ (cause76 cfg f u).2.2 := by
  refine reject76_mem cfg f u ha h ?_
  unfold Reg.Reject.cagUpdate
  cases hw : cfg.upd.base.cagInAdditionAlways <;> simp [hc, hr, hp, he]

/-- #76 from a CAG cell without a CAG information list: the CAG-IDs of the cell are deleted from the
"allowed CAG list". -/
@[req "REQ-24501-5.6.1.5-183"]
theorem reject76_cag_deletes (hc : f.upd.base.cag.fromCagCell = true)
    (hr : f.upd.base.cag.received = none) :
    .upd (.base .cagDeleteCellIdsFromAllowed) ∈ (cause76 cfg f u).2.2 := by
  refine reject76_mem cfg f u ha h ?_
  unfold Reg.Reject.cagUpdate
  simp [hc, hr]

/-- #76 from a CAG cell, the current PLMN has an entry that does not restrict the UE to CAG cells, or
one that does with a CAG-ID authorized: 5GMM-REGISTERED.LIMITED-SERVICE and a search for a suitable
cell. With a received list this is the reading `cagInAdditionAlways` of the "In addition" items. -/
@[req "REQ-24501-5.6.1.5-184"]
theorem reject76_cag_limited (hc : f.upd.base.cag.fromCagCell = true)
    (hw : f.upd.base.cag.received = none ∨ cfg.upd.base.cagInAdditionAlways = true)
    (he : f.upd.base.cag.entryExists = true)
    (ho : f.upd.base.cag.entryOnlyViaCag = false ∨
      (f.upd.base.cag.entryOnlyViaCag = true ∧ f.upd.base.cag.authorizedCagId = true)) :
    ((cause76 cfg f u).1.acc .threeGpp).state = .registered .limitedService ∧
      .upd (.base .searchSuitableCell) ∈ (cause76 cfg f u).2.2 := by
  have ho' : (!f.upd.base.cag.entryOnlyViaCag || f.upd.base.cag.authorizedCagId) = true := by
    rcases ho with o | ⟨_, o⟩ <;> simp [o]
  have t : (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).1 = .deregistered .limitedService ∧
      Reg.Reject.UeAction.searchSuitableCell ∈
        (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2 := by
    unfold Reg.Reject.cagUpdate
    cases hr : f.upd.base.cag.received with
    | none => simp [hc, hr, he, ho']
    | some l =>
      rw [hr] at hw
      have hw' : cfg.upd.base.cagInAdditionAlways = true := hw.resolve_left (by simp)
      simp [hc, hr, he, ho', hw']
  refine ⟨?_, reject76_mem cfg f u ha h t.2⟩
  rw [reject76_acc cfg f u ha h]
  simp [t.1]

/-- #76 from a CAG cell, the entry of the current PLMN restricts the UE to CAG cells and no CAG-ID is
authorized: 5GMM-REGISTERED.PLMN-SEARCH and a PLMN selection (reading `cagInAdditionAlways` for a
received list). -/
@[req "REQ-24501-5.6.1.5-185"]
theorem reject76_cag_search (hc : f.upd.base.cag.fromCagCell = true)
    (hw : f.upd.base.cag.received = none ∨ cfg.upd.base.cagInAdditionAlways = true)
    (he : f.upd.base.cag.entryExists = true) (ho : f.upd.base.cag.entryOnlyViaCag = true)
    (hn : f.upd.base.cag.authorizedCagId = false) :
    ((cause76 cfg f u).1.acc .threeGpp).state = .registered .plmnSearch ∧
      .upd (.base .plmnSelection) ∈ (cause76 cfg f u).2.2 := by
  have t : (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).1 = .deregistered .plmnSearch ∧
      Reg.Reject.UeAction.plmnSelection ∈
        (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2 := by
    unfold Reg.Reject.cagUpdate
    cases hr : f.upd.base.cag.received with
    | none => simp [hc, hr, he, ho, hn]
    | some l =>
      rw [hr] at hw
      have hw' : cfg.upd.base.cagInAdditionAlways = true := hw.resolve_left (by simp)
      simp [hc, hr, he, ho, hn, hw']
  refine ⟨?_, reject76_mem cfg f u ha h t.2⟩
  rw [reject76_acc cfg f u ha h]
  simp [t.1]

/-- #76 from a CAG cell, no entry for the current PLMN: 5GMM-REGISTERED.LIMITED-SERVICE and a search
for a suitable cell (reading `cagInAdditionAlways` for a received list). -/
@[req "REQ-24501-5.6.1.5-186"]
theorem reject76_cag_no_entry (hc : f.upd.base.cag.fromCagCell = true)
    (hw : f.upd.base.cag.received = none ∨ cfg.upd.base.cagInAdditionAlways = true)
    (he : f.upd.base.cag.entryExists = false) :
    ((cause76 cfg f u).1.acc .threeGpp).state = .registered .limitedService ∧
      .upd (.base .searchSuitableCell) ∈ (cause76 cfg f u).2.2 := by
  have t : (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).1 = .deregistered .limitedService ∧
      Reg.Reject.UeAction.searchSuitableCell ∈
        (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2 := by
    unfold Reg.Reject.cagUpdate
    cases hr : f.upd.base.cag.received with
    | none => simp [hc, hr, he]
    | some l =>
      rw [hr] at hw
      have hw' : cfg.upd.base.cagInAdditionAlways = true := hw.resolve_left (by simp)
      simp [hc, hr, he, hw']
  refine ⟨?_, reject76_mem cfg f u ha h t.2⟩
  rw [reject76_acc cfg f u ha h]
  simp [t.1]

/-- #76 from a non-CAG cell with a CAG information list: the stored list is replaced in the HPLMN or
EHPLMN, else the entry of the serving VPLMN is. -/
@[req "REQ-24501-5.6.1.5-187" "REQ-24501-5.6.1.5-188" "REQ-24501-5.6.1.5-189"]
theorem reject76_noncag_replaces (hc : f.upd.base.cag.fromCagCell = false) (l : Bytes)
    (hr : f.upd.base.cag.received = some l) :
    (f.upd.base.cag.inHplmnOrEhplmn = true →
      .upd (.base (.cagReplaceList l)) ∈ (cause76 cfg f u).2.2) ∧
    (f.upd.base.cag.inHplmnOrEhplmn = false → f.upd.base.cag.hasServingVplmnEntry = true →
      .upd (.base (.cagReplaceVplmnEntry l)) ∈ (cause76 cfg f u).2.2) := by
  constructor
  · intro hp
    refine reject76_mem cfg f u ha h ?_
    unfold Reg.Reject.cagUpdate
    simp [hc, hr, hp]
  · intro hp he
    refine reject76_mem cfg f u ha h ?_
    unfold Reg.Reject.cagUpdate
    simp [hc, hr, hp, he]

/-- #76 from a non-CAG cell without a CAG information list: the indication that the UE is only
allowed to access 5GS via CAG cells is stored. -/
@[req "REQ-24501-5.6.1.5-190"]
theorem reject76_noncag_indication (hc : f.upd.base.cag.fromCagCell = false)
    (hr : f.upd.base.cag.received = none) :
    .upd (.base .cagStoreOnlyViaCagIndication) ∈ (cause76 cfg f u).2.2 := by
  refine reject76_mem cfg f u ha h ?_
  unfold Reg.Reject.cagUpdate
  simp [hc, hr]

/-- #76 from a non-CAG cell with a CAG-ID authorized: 5GMM-REGISTERED.LIMITED-SERVICE and a search
for a suitable cell. -/
@[req "REQ-24501-5.6.1.5-193"]
theorem reject76_noncag_limited (hc : f.upd.base.cag.fromCagCell = false)
    (hz : f.upd.base.cag.authorizedCagId = true) :
    ((cause76 cfg f u).1.acc .threeGpp).state = .registered .limitedService ∧
      .upd (.base .searchSuitableCell) ∈ (cause76 cfg f u).2.2 := by
  have t : (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).1 = .deregistered .limitedService ∧
      Reg.Reject.UeAction.searchSuitableCell ∈
        (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2 := by
    unfold Reg.Reject.cagUpdate
    cases hr : f.upd.base.cag.received <;> simp [hc, hr, hz]
  refine ⟨?_, reject76_mem cfg f u ha h t.2⟩
  rw [reject76_acc cfg f u ha h]
  simp [t.1]

/-- #76 from a non-CAG cell without an authorized CAG-ID: 5GMM-REGISTERED.PLMN-SEARCH and a PLMN
selection. -/
@[req "REQ-24501-5.6.1.5-194"]
theorem reject76_noncag_search (hc : f.upd.base.cag.fromCagCell = false)
    (hz : f.upd.base.cag.authorizedCagId = false) :
    ((cause76 cfg f u).1.acc .threeGpp).state = .registered .plmnSearch ∧
      .upd (.base .plmnSelection) ∈ (cause76 cfg f u).2.2 := by
  have t : (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).1 = .deregistered .plmnSearch ∧
      Reg.Reject.UeAction.plmnSelection ∈
        (Reg.Reject.cagUpdate cfg.upd.base f.upd.base).2 := by
    unfold Reg.Reject.cagUpdate
    cases hr : f.upd.base.cag.received <;> simp [hc, hr, hz]
  refine ⟨?_, reject76_mem cfg f u ha h t.2⟩
  rw [reject76_acc cfg f u ha h]
  simp [t.1]

end

/-! ## #77

#77 applies to the 5G-RG and to the W-AGF acting on behalf of an FN-CRG or an N5GC device over
wireline access; otherwise it is an abnormal case. -/

/-- #77: 5U3, the 5G-GUTI, last visited registered TAI, TAI list and ngKSI are deleted, the state is
5GMM-DEREGISTERED (the model takes the substate NORMAL-SERVICE), and the UE acts as in clause
5.3.23. -/
@[req "REQ-24501-5.6.1.5-196"]
theorem reject77_deletes
    (h : f.upd.base.wireline = .rgCrg ∨ f.upd.base.wireline = .wagfCrg) :
    let r := cause77 cfg f u
    let d := r.1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = (u.acc cfg.upd.base.access).store.deleteKsi ∧
      d.state = adapt cfg.upd.base.access (.deregistered .normalService) ∧
      .upd (.base .clause5_3_23) ∈ r.2.2 := by
  intro r d
  have hw : (f.upd.base.wireline == .rgCrg || f.upd.base.wireline == .wagfCrg) = true := by
    rcases h with e | e <;> simp [e]
  have hd : d = { Reg.Reject.delAllIds (Reg.Reject.set5U3 (u.acc cfg.upd.base.access)) with
      state := adapt cfg.upd.base.access (.deregistered .normalService) } := by
    have e : d = (Reg.Reject.onAccess cfg.upd.base u
        (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d)) (.deregistered .normalService)
        false).acc cfg.upd.base.access := by
      simp only [d, r, cause77, fromUpd, Upd.Reject.cause77, Upd.Reject.wrap, Reg.Reject.cause77,
        hw]
      cases cfg.upd.base.access <;> rfl
    rw [e, onAccess_acc_self]
  have m : Reg.Reject.UeAction.clause5_3_23 ∈
      (Reg.Reject.cause77 cfg.upd.base f.upd.base u).2.2 := by
    simp [Reg.Reject.cause77, hw]
  have ma : Action.upd (.base .clause5_3_23) ∈ r.2.2 := mem_lift_base m
  exact ⟨by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl, by rw [hd]; rfl,
    by rw [hd], ma⟩

/-! ## #78 -/

/-- #78 from a cell not deployed with specific satellite features: an abnormal case, nothing is
changed. -/
@[req "REQ-24501-5.6.1.5-197"]
theorem reject78_abnormal (h : f.upd.base.satelliteFeaturesCell = false) :
    cause78 cfg f u = (u, .abnormal, []) := by
  simp [cause78, fromUpd, Upd.Reject.cause78, Upd.Reject.abn, h, kindOf, lift]

section
variable (h : f.upd.base.satelliteFeaturesCell = true)
include h

theorem reject78_acc : (cause78 cfg f u).1.acc cfg.upd.base.access =
    { (if f.upd.base.samePlmnBothAccesses then
        Reg.Reject.delTai (Reg.Reject.set5U3 (u.acc cfg.upd.base.access))
        else Reg.Reject.delGutiKsi (Reg.Reject.delTai
          (Reg.Reject.set5U3 (u.acc cfg.upd.base.access)))) with
      state := adapt cfg.upd.base.access (.deregistered .plmnSearch) } := by
  have e : (cause78 cfg f u).1.acc cfg.upd.base.access = (Reg.Reject.onAccess cfg.upd.base u
      (fun d => if f.upd.base.samePlmnBothAccesses then Reg.Reject.delTai (Reg.Reject.set5U3 d)
        else Reg.Reject.delGutiKsi (Reg.Reject.delTai (Reg.Reject.set5U3 d)))
      (.deregistered .plmnSearch) false).acc cfg.upd.base.access := by
    simp only [cause78, fromUpd, Upd.Reject.cause78, h]
    cases f.upd.base.samePlmnBothAccesses <;> cases cfg.upd.base.access <;> rfl
  rw [e, onAccess_acc_self]

theorem reject78_mem {a : Reg.Reject.UeAction}
    (m : a ∈ [Reg.Reject.UeAction.storeForbidden
        (if f.upd.base.satelliteAccess then .plmnNotAllowedAtLocation
          else .lspPlmnNotAllowedAtLocation) u.servingNet
        { location := f.upd.base.location, withAccessTech := !f.upd.base.satelliteAccess },
      .startLocationTimer, .plmnSelection])
    (hn : isEmmAction a = false) :
    .upd (.base a) ∈ (cause78 cfg f u).2.2 := by
  have e : (cause78 cfg f u).2.2 = lift (Upd.Reject.lift
      [.storeForbidden (if f.upd.base.satelliteAccess then .plmnNotAllowedAtLocation
          else .lspPlmnNotAllowedAtLocation) u.servingNet
          { location := f.upd.base.location, withAccessTech := !f.upd.base.satelliteAccess },
        .startLocationTimer, .plmnSelection]) ++
      lift (Upd.Reject.emmU cfg.upd (.tauRejected 78)) := by
    simp [cause78, fromUpd, Upd.Reject.cause78, h, lift]
  rw [e]
  exact List.mem_append_left _ (mem_lift_base m hn)

/-- #78: 5U3, the last visited registered TAI and TAI list are deleted; unless registered to the same
PLMN over both accesses, so are the list of equivalent PLMNs, the 5G-GUTI and the ngKSI. -/
@[req "REQ-24501-5.6.1.5-198" "REQ-24501-5.6.1.5-199"]
theorem reject78_deletes :
    let r := cause78 cfg f u
    let d := r.1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.lastVisitedTai = none ∧ d.taiList = [] ∧
      (f.upd.base.samePlmnBothAccesses = false → r.1.ePlmns = [] ∧ d.guti = none ∧
        d.store = (u.acc cfg.upd.base.access).store.deleteKsi) := by
  intro r d
  have hd := reject78_acc cfg f u h
  have hp : f.upd.base.samePlmnBothAccesses = false → r.1.ePlmns = [] := by
    intro hs
    simp [r, cause78, fromUpd, Upd.Reject.cause78, h, hs, Reg.Reject.resetAttempts]
  simp only [d, r] at hd ⊢
  rw [hd]
  cases hs : f.upd.base.samePlmnBothAccesses
  · exact ⟨rfl, rfl, rfl, fun _ => ⟨hp hs, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, fun x => by cases x⟩

/-- #78: the PLMN identity (satellite NG-RAN) or the PLMN/access technology combination (NG-RAN) is
stored, with the location if known, in the matching list. -/
@[req "REQ-24501-5.6.1.5-201"]
theorem reject78_stores :
    (f.upd.base.satelliteAccess = true →
      .upd (.base (.storeForbidden .plmnNotAllowedAtLocation u.servingNet
        { location := f.upd.base.location, withAccessTech := false })) ∈
        (cause78 cfg f u).2.2) ∧
    (f.upd.base.satelliteAccess = false →
      .upd (.base (.storeForbidden .lspPlmnNotAllowedAtLocation u.servingNet
        { location := f.upd.base.location, withAccessTech := true })) ∈
        (cause78 cfg f u).2.2) := by
  constructor <;> intro hs <;>
    exact reject78_mem cfg f u h (by simp [hs]) rfl

/-- #78: a timer instance is started for the entry. -/
@[req "REQ-24501-5.6.1.5-202"]
theorem reject78_timer :
    .upd (.base .startLocationTimer) ∈ (cause78 cfg f u).2.2 :=
  reject78_mem cfg f u h (by simp) rfl

/-- #78: PLMN-SEARCH (as far as the access has it) and a PLMN selection. -/
@[req "REQ-24501-5.6.1.5-203"]
theorem reject78_selects :
    ((cause78 cfg f u).1.acc cfg.upd.base.access).state =
        adapt cfg.upd.base.access (.deregistered .plmnSearch) ∧
      .upd (.base .plmnSelection) ∈ (cause78 cfg f u).2.2 := by
  refine ⟨?_, reject78_mem cfg f u h (by simp) rfl⟩
  rw [reject78_acc cfg f u h]

/-- #78 over 3GPP access in single-registration mode: the EMM parameters are handled as for a
rejected service request. -/
@[req "REQ-24501-5.6.1.5-204"]
theorem reject78_emm (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) :
    .emmAsServiceRejected 78 ∈ (cause78 cfg f u).2.2 := by
  simp [cause78, fromUpd, Upd.Reject.cause78, h, Upd.Reject.emmU, hs, ha, lift, ofUpd]

end

end FiveGLean.TS24501.MM.Svc.Reject
