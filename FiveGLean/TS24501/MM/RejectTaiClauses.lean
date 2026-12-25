/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdReject
import FiveGLean.TS24501.MM.DeregNet

/-!
# Tracking area causes #12, #13 and #15 (clauses 5.5.1.2.5, 5.5.1.3.5 and 5.5.2.3.2)

For the causes #12, #13 and #15, the storage of the current TAI in a forbidden TAI
list, stated on the handling of each cause, with the conditions of the sentence as
hypotheses. The scope of the stored entry carries the access, the selected entry
of the list of subscriber data in an SNPN, the GINs for localized services, and
whether the UE memorizes that the message was not integrity protected.
-/

namespace FiveGLean.TS24501.MM.RejectTaiClauses

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject

/-! ## The 5GMM context of an access -/

theorem acc_modAcc (u : UeMm) (a : Access) (g : AccessData → AccessData) :
    (u.modAcc a g).acc a = g (u.acc a) := by
  simp [UeMm.modAcc, UeMm.acc_setAcc]

theorem acc_resetAttempts (u : UeMm) (a : Access) : (resetAttempts u).acc a = u.acc a := by
  cases a <;> rfl

theorem acc_dropEquivalent (u : UeMm) (a : Access) (b : Bool) :
    (if b then u else { u with ePlmns := [], eSnpns := [] }).acc a = u.acc a := by
  cases b <;> cases a <;> rfl

theorem adapt_limitedService (a : Access) :
    adapt a (.deregistered .limitedService) = .deregistered .limitedService := by
  cases a <;> rfl

theorem state12 (cfg : Config) (f : RejectFacts) (u : UeMm) :
    ((cause12 cfg f u).1.acc cfg.access).state = .deregistered .limitedService := by
  simp only [cause12, acc_resetAttempts, onAccess, Bool.false_eq_true, ite_false, acc_modAcc,
    adapt_limitedService]

theorem state13 (cfg : Config) (f : RejectFacts) (u : UeMm) :
    ((cause13 cfg f u).1.acc cfg.access).state = .deregistered .limitedService ∨
    ((cause13 cfg f u).1.acc cfg.access).state = .deregistered .plmnSearch := by
  simp only [cause13, acc_resetAttempts, acc_dropEquivalent, onAccess, Bool.false_eq_true,
    ite_false, acc_modAcc]
  cases cfg.plmnSearchOnCause13 <;> cases cfg.access <;> simp [adapt, UeState.applicableTo]

theorem state15 (cfg : Config) (f : RejectFacts) (u : UeMm) (ha : cfg.access = .threeGpp) :
    ((cause15 cfg f u).1.acc cfg.access).state = .deregistered .limitedService := by
  have hc : (cfg.access == .nonThreeGpp) = false := by rw [ha]; rfl
  simp only [cause15, hc, Bool.false_eq_true, ite_false, acc_resetAttempts, onAccess, acc_modAcc,
    adapt_limitedService]

/-! ## Initial registration -/

@[req "REQ-24501-5.5.1.2.5-071" "REQ-24501-5.5.1.2.5-072"]
theorem initial12_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = false)
    (hi : f.forbiddenRegional = none) :
    .storeForbidden .tai5gsRegional f.currentTai
        { accesses := [cfg.access], memorizeNonIntegrity := !f.integrityChecked }
      ∈ (cause12 cfg f u).2.2 ∧
    ((cause12 cfg f u).1.acc cfg.access).state = .deregistered .limitedService :=
  ⟨by simp [cause12, storeTai, h, hi, memo], state12 cfg f u⟩

@[req "REQ-24501-5.5.1.2.5-073" "REQ-24501-5.5.1.2.5-074" "REQ-24501-5.5.1.2.5-075"]
theorem initial12_snpn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = true) :
    .storeForbidden .tai5gsRegional f.currentTai
        { accesses := [cfg.access], subscriberEntry := true,
          memorizeNonIntegrity := !f.integrityChecked }
      ∈ (cause12 cfg f u).2.2 ∧
    (f.localizedSnpn = true →
      .storeForbidden .tai5gsRegional f.currentTai
          { accesses := [cfg.access], subscriberEntry := true, gins := f.gins }
        ∈ (cause12 cfg f u).2.2) ∧
    ((cause12 cfg f u).1.acc cfg.access).state = .deregistered .limitedService := by
  refine ⟨by simp [cause12, storeTai, h, memo], fun hl => ?_, state12 cfg f u⟩
  simp [cause12, storeTai, h, hl]

@[req "REQ-24501-5.5.1.2.5-080" "REQ-24501-5.5.1.2.5-081"]
theorem initial13_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = false)
    (hi : f.forbiddenRoaming = none) :
    .storeForbidden .tai5gsRoaming f.currentTai
        { accesses := [cfg.access], memorizeNonIntegrity := !f.integrityChecked }
      ∈ (cause13 cfg f u).2.2 ∧
    (((cause13 cfg f u).1.acc cfg.access).state = .deregistered .limitedService ∨
      ((cause13 cfg f u).1.acc cfg.access).state = .deregistered .plmnSearch) :=
  ⟨by simp [cause13, storeTai, h, hi, memo], state13 cfg f u⟩

@[req "REQ-24501-5.5.1.2.5-082" "REQ-24501-5.5.1.2.5-083" "REQ-24501-5.5.1.2.5-084"]
theorem initial13_snpn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = true) :
    .storeForbidden .tai5gsRoaming f.currentTai
        { accesses := [cfg.access], subscriberEntry := true,
          memorizeNonIntegrity := !f.integrityChecked }
      ∈ (cause13 cfg f u).2.2 ∧
    (f.localizedSnpn = true →
      .storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := true, gins := f.gins }
        ∈ (cause13 cfg f u).2.2) ∧
    (((cause13 cfg f u).1.acc cfg.access).state = .deregistered .limitedService ∨
      ((cause13 cfg f u).1.acc cfg.access).state = .deregistered .plmnSearch) := by
  refine ⟨by simp [cause13, storeTai, h, memo], fun hl => ?_, state13 cfg f u⟩
  simp [cause13, storeTai, h, hl]

@[req "REQ-24501-5.5.1.2.5-091" "REQ-24501-5.5.1.2.5-092"]
theorem initial15_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (ha : cfg.access = .threeGpp)
    (h : snpnMode u = false) (hi : f.forbiddenRoaming = none)
    (hs : f.extendedCauseSatelliteNotAllowed = false ∨ f.integrityChecked = false)
    (ht : f.accessTechControl = none ∨ f.integrityChecked = false) :
    .storeForbidden .tai5gsRoaming f.currentTai
        { accesses := [cfg.access], memorizeNonIntegrity := !f.integrityChecked }
      ∈ (cause15 cfg f u).2.2 ∧
    ((cause15 cfg f u).1.acc cfg.access).state = .deregistered .limitedService := by
  refine ⟨?_, state15 cfg f u ha⟩
  have hs' : (!f.extendedCauseSatelliteNotAllowed || !f.integrityChecked) = true := by
    rcases hs with hs | hs <;> simp [hs]
  have ht' : (f.accessTechControl.isNone || !f.integrityChecked) = true := by
    rcases ht with ht | ht <;> simp [ht]
  simp [cause15, storeTai, ha, h, hi, hs', ht', memo]

@[req "REQ-24501-5.5.1.2.5-093" "REQ-24501-5.5.1.2.5-094" "REQ-24501-5.5.1.2.5-095"]
theorem initial15_snpn (cfg : Config) (f : RejectFacts) (u : UeMm) (ha : cfg.access = .threeGpp)
    (h : snpnMode u = true) :
    .storeForbidden .tai5gsRoaming f.currentTai
        { accesses := [cfg.access], subscriberEntry := true,
          memorizeNonIntegrity := !f.integrityChecked }
      ∈ (cause15 cfg f u).2.2 ∧
    (f.localizedSnpn = true →
      .storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := true, gins := f.gins }
        ∈ (cause15 cfg f u).2.2) ∧
    ((cause15 cfg f u).1.acc cfg.access).state = .deregistered .limitedService := by
  refine ⟨by simp [cause15, storeTai, ha, h, memo], fun hl => ?_, state15 cfg f u ha⟩
  simp [cause15, storeTai, ha, h, hl]

@[req "REQ-24501-5.5.1.2.5-085"]
theorem initial13_selection (cfg : Config) (f : RejectFacts) (u : UeMm)
    (ha : cfg.access = .threeGpp) (hd : f.dualRegistrationS1 = false) :
    (snpnMode u = false → .plmnSelection ∈ (cause13 cfg f u).2.2) ∧
    (snpnMode u = true → .snpnSelection ∈ (cause13 cfg f u).2.2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [cause13, ha, hd, h]

/-! ## Registration for mobility and periodic update -/

@[req "REQ-24501-5.5.1.3.5-090" "REQ-24501-5.5.1.3.5-091" "REQ-24501-5.5.1.3.5-092"]
theorem update12_context (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm) :
    let r := (Upd.Reject.cause12 cfg f u).1
    let d := r.acc cfg.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.lastVisitedTai = none ∧ d.taiList = [] ∧
    (f.base.samePlmnBothAccesses = false →
      d.guti = none ∧ d.store = (u.acc cfg.base.access).store.deleteKsi) ∧
    r.registrationAttempts = 0 := by
  refine ⟨?_, ?_, ?_, fun h => ?_, rfl⟩ <;>
    simp only [Upd.Reject.cause12, Upd.Reject.wrap, cause12, acc_resetAttempts, onAccess,
      Bool.false_eq_true, ite_false, acc_modAcc] <;>
    cases hs : f.base.samePlmnBothAccesses <;>
    simp_all [delTai, delGutiKsi, set5U3]

@[req "REQ-24501-5.5.1.3.5-098"]
theorem update12_emm (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (ha : cfg.base.access = .threeGpp) (hs : cfg.base.singleRegistration = true) :
    .emm (.tauRejected 12) ∈ (Upd.Reject.cause12 cfg f u).2.2 := by
  simp [Upd.Reject.cause12, Upd.Reject.wrap, Upd.Reject.lift, Upd.Reject.liftEmm, cause12, emmFor,
    ha, hs]

@[req "REQ-24501-5.5.1.3.5-093" "REQ-24501-5.5.1.3.5-094"]
theorem update12_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h : snpnMode u = false) (hi : f.base.forbiddenRegional = none) :
    .base (.storeForbidden .tai5gsRegional f.base.currentTai
        { accesses := [cfg.base.access], memorizeNonIntegrity := !f.base.integrityChecked })
      ∈ (Upd.Reject.cause12 cfg f u).2.2 ∧
    ((Upd.Reject.cause12 cfg f u).1.acc cfg.base.access).state = .deregistered .limitedService :=
  ⟨List.mem_map_of_mem (initial12_plmn cfg.base f.base u h hi).1, state12 cfg.base f.base u⟩

@[req "REQ-24501-5.5.1.3.5-095" "REQ-24501-5.5.1.3.5-096" "REQ-24501-5.5.1.3.5-097"]
theorem update12_snpn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h : snpnMode u = true) :
    .base (.storeForbidden .tai5gsRegional f.base.currentTai
        { accesses := [cfg.base.access], subscriberEntry := true,
          memorizeNonIntegrity := !f.base.integrityChecked })
      ∈ (Upd.Reject.cause12 cfg f u).2.2 ∧
    (f.base.localizedSnpn = true →
      .base (.storeForbidden .tai5gsRegional f.base.currentTai
          { accesses := [cfg.base.access], subscriberEntry := true, gins := f.base.gins })
        ∈ (Upd.Reject.cause12 cfg f u).2.2) ∧
    ((Upd.Reject.cause12 cfg f u).1.acc cfg.base.access).state = .deregistered .limitedService :=
  ⟨List.mem_map_of_mem (initial12_snpn cfg.base f.base u h).1,
    fun hl => List.mem_map_of_mem ((initial12_snpn cfg.base f.base u h).2.1 hl),
    state12 cfg.base f.base u⟩

@[req "REQ-24501-5.5.1.3.5-103" "REQ-24501-5.5.1.3.5-104"]
theorem update13_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (hd : f.base.dualRegistrationS1 = false) (h : snpnMode u = false)
    (hi : f.base.forbiddenRoaming = none) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai
        { accesses := [cfg.base.access], memorizeNonIntegrity := !f.base.integrityChecked })
      ∈ (Upd.Reject.cause13 cfg f u).2.2 ∧
    f.base.currentTai ∉ ((Upd.Reject.cause13 cfg f u).1.acc cfg.base.access).taiList := by
  refine ⟨by simp [Upd.Reject.cause13, Upd.Reject.lift, storeTai, hd, h, hi, memo], ?_⟩
  simp [Upd.Reject.cause13, acc_resetAttempts, acc_dropEquivalent, Upd.Reject.onAcc, acc_modAcc,
    Upd.Reject.removeTai, hd, h, hi]

@[req "REQ-24501-5.5.1.3.5-105" "REQ-24501-5.5.1.3.5-106" "REQ-24501-5.5.1.3.5-107"]
theorem update13_snpn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (hd : f.base.dualRegistrationS1 = false) (h : snpnMode u = true) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai
        { accesses := [cfg.base.access], subscriberEntry := true,
          memorizeNonIntegrity := !f.base.integrityChecked })
      ∈ (Upd.Reject.cause13 cfg f u).2.2 ∧
    (f.base.localizedSnpn = true →
      .base (.storeForbidden .tai5gsRoaming f.base.currentTai
          { accesses := [cfg.base.access], subscriberEntry := true, gins := f.base.gins })
        ∈ (Upd.Reject.cause13 cfg f u).2.2) := by
  refine ⟨by simp [Upd.Reject.cause13, Upd.Reject.lift, storeTai, hd, h, memo], fun hl => ?_⟩
  simp [Upd.Reject.cause13, Upd.Reject.lift, storeTai, hd, h, hl]

@[req "REQ-24501-5.5.1.3.5-114" "REQ-24501-5.5.1.3.5-115"]
theorem update15_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (ha : cfg.base.access = .threeGpp) (h : snpnMode u = false)
    (hi : f.base.forbiddenRoaming = none)
    (hs : f.base.extendedCauseSatelliteNotAllowed = false ∨ f.base.integrityChecked = false)
    (ht : f.base.accessTechControl = none ∨ f.base.integrityChecked = false) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai
        { accesses := [cfg.base.access], memorizeNonIntegrity := !f.base.integrityChecked })
      ∈ (Upd.Reject.cause15 cfg f u).2.2 ∧
    f.base.currentTai ∉ ((Upd.Reject.cause15 cfg f u).1.acc cfg.base.access).taiList := by
  have hc : (cfg.base.access == .nonThreeGpp) = false := by rw [ha]; rfl
  have hs' : (!f.base.extendedCauseSatelliteNotAllowed || !f.base.integrityChecked) = true := by
    rcases hs with hs | hs <;> simp [hs]
  have ht' : (f.base.accessTechControl.isNone || !f.base.integrityChecked) = true := by
    rcases ht with ht | ht <;> simp [ht]
  refine ⟨by
    simp [Upd.Reject.cause15, Upd.Reject.lift, storeTai, ha, h, hi, hs', ht', memo], ?_⟩
  simp [Upd.Reject.cause15, hc, acc_resetAttempts, Upd.Reject.onAcc, acc_modAcc,
    Upd.Reject.removeTai, h, hi, hs', ht']

@[req "REQ-24501-5.5.1.3.5-116" "REQ-24501-5.5.1.3.5-117" "REQ-24501-5.5.1.3.5-118"]
theorem update15_snpn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (ha : cfg.base.access = .threeGpp) (h : snpnMode u = true) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai
        { accesses := [cfg.base.access], subscriberEntry := true,
          memorizeNonIntegrity := !f.base.integrityChecked })
      ∈ (Upd.Reject.cause15 cfg f u).2.2 ∧
    (f.base.localizedSnpn = true →
      .base (.storeForbidden .tai5gsRoaming f.base.currentTai
          { accesses := [cfg.base.access], subscriberEntry := true, gins := f.base.gins })
        ∈ (Upd.Reject.cause15 cfg f u).2.2) ∧
    f.base.currentTai ∉ ((Upd.Reject.cause15 cfg f u).1.acc cfg.base.access).taiList := by
  have hc : (cfg.base.access == .nonThreeGpp) = false := by rw [ha]; rfl
  refine ⟨by simp [Upd.Reject.cause15, Upd.Reject.lift, storeTai, ha, h, memo],
    fun hl => ?_, ?_⟩
  · simp [Upd.Reject.cause15, Upd.Reject.lift, storeTai, ha, h, hl]
  · simp [Upd.Reject.cause15, hc, acc_resetAttempts, Upd.Reject.onAcc, acc_modAcc,
      Upd.Reject.removeTai, h]

@[req "REQ-24501-5.5.1.3.5-124"]
theorem update15_esFallback (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (ha : cfg.base.access = .threeGpp) (he : f.esFallback = true) :
    .selectEutraForEsFallback ∈ (Upd.Reject.cause15 cfg f u).2.2 ∧
    (f.changedToS1 = true → cfg.base.singleRegistration = true →
      .base (.disableN1 .threeGpp) ∈ (Upd.Reject.cause15 cfg f u).2.2) := by
  have hc : (cfg.base.access == .nonThreeGpp) = false := by rw [ha]; rfl
  refine ⟨by simp [Upd.Reject.cause15, hc, he, Upd.Reject.esFallbackActions], fun h1 h2 => ?_⟩
  simp [Upd.Reject.cause15, hc, he, Upd.Reject.esFallbackActions, h1, h2]

/-! ## Network-initiated de-registration

The DEREGISTRATION REQUEST text has no integrity condition: nothing is
memorized. -/

@[req "REQ-24501-5.5.2.3.2-088" "REQ-24501-5.5.2.3.2-089"]
theorem dereg12_snpn (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h : snpnMode u = true) :
    ∃ r, Dereg.Net.cause12 cfg f u = some r ∧
      .ue (.storeForbidden .tai5gsRegional f.currentTai
          { accesses := [cfg.access], subscriberEntry := true,
            memorizeNonIntegrity := !(Dereg.Net.rf f).integrityChecked }
        ) ∈ r.2 ∧
      (f.localizedSnpn = true →
        .ue (.storeForbidden .tai5gsRegional f.currentTai
            { accesses := [cfg.access], subscriberEntry := true, gins := (Dereg.Net.rf f).gins }
          ) ∈ r.2) := by
  refine ⟨_, rfl, ?_, fun hl => ?_⟩
  · simp [Dereg.Net.lift, storeTai, h, Dereg.Net.rf, memo]
  · simp [Dereg.Net.lift, storeTai, h, hl, Dereg.Net.rf]

@[req "REQ-24501-5.5.2.3.2-096" "REQ-24501-5.5.2.3.2-097"]
theorem dereg13_snpn (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h : snpnMode u = true) :
    ∃ r, Dereg.Net.cause13 cfg f u = some r ∧
      .ue (.storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := true,
            memorizeNonIntegrity := !(Dereg.Net.rf f).integrityChecked }
        ) ∈ r.2 ∧
      (f.localizedSnpn = true →
        .ue (.storeForbidden .tai5gsRoaming f.currentTai
            { accesses := [cfg.access], subscriberEntry := true, gins := (Dereg.Net.rf f).gins }
          ) ∈ r.2) := by
  refine ⟨_, rfl, ?_, fun hl => ?_⟩
  · simp [Dereg.Net.lift, storeTai, h, Dereg.Net.rf, memo]
  · simp [Dereg.Net.lift, storeTai, h, hl, Dereg.Net.rf]

@[req "REQ-24501-5.5.2.3.2-105" "REQ-24501-5.5.2.3.2-106"]
theorem dereg15_snpn (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (ha : cfg.access = .threeGpp) (h : snpnMode u = true) :
    ∃ r, Dereg.Net.cause15 cfg f u = some r ∧
      .ue (.storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := true,
            memorizeNonIntegrity := !(Dereg.Net.rf f).integrityChecked }
        ) ∈ r.2 ∧
      (f.localizedSnpn = true →
        .ue (.storeForbidden .tai5gsRoaming f.currentTai
            { accesses := [cfg.access], subscriberEntry := true, gins := (Dereg.Net.rf f).gins }
          ) ∈ r.2) := by
  have hc : (cfg.access == .nonThreeGpp && f.target == .nonThreeGpp) = false := by rw [ha]; rfl
  unfold Dereg.Net.cause15
  rw [hc]
  refine ⟨_, rfl, ?_, fun hl => ?_⟩
  · simp [Dereg.Net.lift, storeTai, h, Dereg.Net.rf, memo]
  · simp [Dereg.Net.lift, storeTai, h, hl, Dereg.Net.rf]

end FiveGLean.TS24501.MM.RejectTaiClauses
