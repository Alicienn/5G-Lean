/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdReject
import FiveGLean.TS24501.MM.DeregNet

/-!
# Storing the current TAI after a 5GMM cause (clauses 5.5.1.2.5, 5.5.1.3.5 and 5.5.2.3.2)

For the causes #12, #13 and #15, the storage of the current TAI in a forbidden TAI
list, stated on the handling of each cause, with the conditions of the sentence as
hypotheses. The scope of the stored entry carries the access, the selected entry
of the list of subscriber data in an SNPN, the GINs for localized services, and
whether the UE memorizes that the message was not integrity protected.
-/

namespace FiveGLean.TS24501.MM.RejectTaiClauses

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject

/-- Scope of an entry outside SNPN access operation mode. -/
def plmnScope (a : Access) (f : RejectFacts) : Scope :=
  { accesses := [a], memorizeNonIntegrity := !f.integrityChecked }

/-- Scope of an entry for the current SNPN and the selected entry of the list of
subscriber data or the selected PLMN subscription. -/
def snpnScope (a : Access) (f : RejectFacts) : Scope :=
  { accesses := [a], subscriberEntry := true, memorizeNonIntegrity := !f.integrityChecked }

/-- As `snpnScope`, along with the GINs broadcast by an SNPN selected for localized
services. -/
def ginScope (a : Access) (f : RejectFacts) : Scope :=
  { accesses := [a], subscriberEntry := true, gins := f.gins }

/-! ## Initial registration -/

@[req "REQ-24501-5.5.1.2.5-072"]
theorem initial12_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = false)
    (hi : f.forbiddenRegional = none) :
    .storeForbidden .tai5gsRegional f.currentTai (plmnScope cfg.access f) ∈ (cause12 cfg f u).2.2 := by
  simp [cause12, storeTai, h, hi, plmnScope, memo]

@[req "REQ-24501-5.5.1.2.5-074" "REQ-24501-5.5.1.2.5-075"]
theorem initial12_snpn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = true) :
    .storeForbidden .tai5gsRegional f.currentTai (snpnScope cfg.access f) ∈ (cause12 cfg f u).2.2 ∧
    (f.localizedSnpn = true →
      .storeForbidden .tai5gsRegional f.currentTai (ginScope cfg.access f) ∈ (cause12 cfg f u).2.2) := by
  refine ⟨by simp [cause12, storeTai, h, snpnScope, memo], fun hl => ?_⟩
  simp [cause12, storeTai, h, hl, ginScope]

@[req "REQ-24501-5.5.1.2.5-081"]
theorem initial13_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = false)
    (hi : f.forbiddenRoaming = none) :
    .storeForbidden .tai5gsRoaming f.currentTai (plmnScope cfg.access f) ∈ (cause13 cfg f u).2.2 := by
  simp [cause13, storeTai, h, hi, plmnScope, memo]

@[req "REQ-24501-5.5.1.2.5-083" "REQ-24501-5.5.1.2.5-084"]
theorem initial13_snpn (cfg : Config) (f : RejectFacts) (u : UeMm) (h : snpnMode u = true) :
    .storeForbidden .tai5gsRoaming f.currentTai (snpnScope cfg.access f) ∈ (cause13 cfg f u).2.2 ∧
    (f.localizedSnpn = true →
      .storeForbidden .tai5gsRoaming f.currentTai (ginScope cfg.access f) ∈ (cause13 cfg f u).2.2) := by
  refine ⟨by simp [cause13, storeTai, h, snpnScope, memo], fun hl => ?_⟩
  simp [cause13, storeTai, h, hl, ginScope]

@[req "REQ-24501-5.5.1.2.5-092"]
theorem initial15_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (ha : cfg.access = .threeGpp)
    (h : snpnMode u = false) (hi : f.forbiddenRoaming = none)
    (hs : f.extendedCauseSatelliteNotAllowed = false ∨ f.integrityChecked = false)
    (ht : f.accessTechControl = none ∨ f.integrityChecked = false) :
    .storeForbidden .tai5gsRoaming f.currentTai (plmnScope cfg.access f) ∈ (cause15 cfg f u).2.2 := by
  have hs' : (!f.extendedCauseSatelliteNotAllowed || !f.integrityChecked) = true := by
    rcases hs with hs | hs <;> simp [hs]
  have ht' : (f.accessTechControl.isNone || !f.integrityChecked) = true := by
    rcases ht with ht | ht <;> simp [ht]
  simp [cause15, storeTai, ha, h, hi, hs', ht', plmnScope, memo]

@[req "REQ-24501-5.5.1.2.5-094" "REQ-24501-5.5.1.2.5-095"]
theorem initial15_snpn (cfg : Config) (f : RejectFacts) (u : UeMm) (ha : cfg.access = .threeGpp)
    (h : snpnMode u = true) :
    .storeForbidden .tai5gsRoaming f.currentTai (snpnScope cfg.access f) ∈ (cause15 cfg f u).2.2 ∧
    (f.localizedSnpn = true →
      .storeForbidden .tai5gsRoaming f.currentTai (ginScope cfg.access f) ∈ (cause15 cfg f u).2.2) := by
  refine ⟨by simp [cause15, storeTai, ha, h, snpnScope, memo], fun hl => ?_⟩
  simp [cause15, storeTai, ha, h, hl, ginScope]

/-! ## Registration for mobility and periodic update -/

@[req "REQ-24501-5.5.1.3.5-094"]
theorem update12_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h : snpnMode u = false) (hi : f.base.forbiddenRegional = none) :
    .base (.storeForbidden .tai5gsRegional f.base.currentTai (plmnScope cfg.base.access f.base))
      ∈ (Upd.Reject.cause12 cfg f u).2.2 :=
  List.mem_map_of_mem (initial12_plmn cfg.base f.base u h hi)

@[req "REQ-24501-5.5.1.3.5-096" "REQ-24501-5.5.1.3.5-097"]
theorem update12_snpn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h : snpnMode u = true) :
    .base (.storeForbidden .tai5gsRegional f.base.currentTai (snpnScope cfg.base.access f.base))
      ∈ (Upd.Reject.cause12 cfg f u).2.2 ∧
    (f.base.localizedSnpn = true →
      .base (.storeForbidden .tai5gsRegional f.base.currentTai (ginScope cfg.base.access f.base))
        ∈ (Upd.Reject.cause12 cfg f u).2.2) :=
  ⟨List.mem_map_of_mem (initial12_snpn cfg.base f.base u h).1,
    fun hl => List.mem_map_of_mem ((initial12_snpn cfg.base f.base u h).2 hl)⟩

@[req "REQ-24501-5.5.1.3.5-104"]
theorem update13_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (hd : f.base.dualRegistrationS1 = false) (h : snpnMode u = false)
    (hi : f.base.forbiddenRoaming = none) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai (plmnScope cfg.base.access f.base))
      ∈ (Upd.Reject.cause13 cfg f u).2.2 := by
  simp [Upd.Reject.cause13, Upd.Reject.lift, storeTai, hd, h, hi, plmnScope, memo]

@[req "REQ-24501-5.5.1.3.5-106" "REQ-24501-5.5.1.3.5-107"]
theorem update13_snpn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (hd : f.base.dualRegistrationS1 = false) (h : snpnMode u = true) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai (snpnScope cfg.base.access f.base))
      ∈ (Upd.Reject.cause13 cfg f u).2.2 ∧
    (f.base.localizedSnpn = true →
      .base (.storeForbidden .tai5gsRoaming f.base.currentTai (ginScope cfg.base.access f.base))
        ∈ (Upd.Reject.cause13 cfg f u).2.2) := by
  refine ⟨by simp [Upd.Reject.cause13, Upd.Reject.lift, storeTai, hd, h, snpnScope, memo], fun hl => ?_⟩
  simp [Upd.Reject.cause13, Upd.Reject.lift, storeTai, hd, h, hl, ginScope]

@[req "REQ-24501-5.5.1.3.5-115"]
theorem update15_plmn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (ha : cfg.base.access = .threeGpp) (h : snpnMode u = false) (hi : f.base.forbiddenRoaming = none)
    (hs : f.base.extendedCauseSatelliteNotAllowed = false ∨ f.base.integrityChecked = false)
    (ht : f.base.accessTechControl = none ∨ f.base.integrityChecked = false) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai (plmnScope cfg.base.access f.base))
      ∈ (Upd.Reject.cause15 cfg f u).2.2 := by
  have hs' : (!f.base.extendedCauseSatelliteNotAllowed || !f.base.integrityChecked) = true := by
    rcases hs with hs | hs <;> simp [hs]
  have ht' : (f.base.accessTechControl.isNone || !f.base.integrityChecked) = true := by
    rcases ht with ht | ht <;> simp [ht]
  simp [Upd.Reject.cause15, Upd.Reject.lift, storeTai, ha, h, hi, hs', ht', plmnScope, memo]

@[req "REQ-24501-5.5.1.3.5-117" "REQ-24501-5.5.1.3.5-118"]
theorem update15_snpn (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (ha : cfg.base.access = .threeGpp) (h : snpnMode u = true) :
    .base (.storeForbidden .tai5gsRoaming f.base.currentTai (snpnScope cfg.base.access f.base))
      ∈ (Upd.Reject.cause15 cfg f u).2.2 ∧
    (f.base.localizedSnpn = true →
      .base (.storeForbidden .tai5gsRoaming f.base.currentTai (ginScope cfg.base.access f.base))
        ∈ (Upd.Reject.cause15 cfg f u).2.2) := by
  refine ⟨by simp [Upd.Reject.cause15, Upd.Reject.lift, storeTai, ha, h, snpnScope, memo], fun hl => ?_⟩
  simp [Upd.Reject.cause15, Upd.Reject.lift, storeTai, ha, h, hl, ginScope]

/-! ## Network-initiated de-registration

The DEREGISTRATION REQUEST text has no integrity condition: nothing is
memorized. -/

@[req "REQ-24501-5.5.2.3.2-088" "REQ-24501-5.5.2.3.2-089"]
theorem dereg12_snpn (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h : snpnMode u = true) :
    ∃ r, Dereg.Net.cause12 cfg f u = some r ∧
      .ue (.storeForbidden .tai5gsRegional f.currentTai (snpnScope cfg.access (Dereg.Net.rf f))) ∈ r.2 ∧
      (f.localizedSnpn = true →
        .ue (.storeForbidden .tai5gsRegional f.currentTai (ginScope cfg.access (Dereg.Net.rf f))) ∈ r.2) := by
  refine ⟨_, rfl, ?_, fun hl => ?_⟩
  · simp [Dereg.Net.lift, storeTai, h, Dereg.Net.rf, snpnScope, memo]
  · simp [Dereg.Net.lift, storeTai, h, hl, Dereg.Net.rf, ginScope]

@[req "REQ-24501-5.5.2.3.2-096" "REQ-24501-5.5.2.3.2-097"]
theorem dereg13_snpn (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h : snpnMode u = true) :
    ∃ r, Dereg.Net.cause13 cfg f u = some r ∧
      .ue (.storeForbidden .tai5gsRoaming f.currentTai (snpnScope cfg.access (Dereg.Net.rf f))) ∈ r.2 ∧
      (f.localizedSnpn = true →
        .ue (.storeForbidden .tai5gsRoaming f.currentTai (ginScope cfg.access (Dereg.Net.rf f))) ∈ r.2) := by
  refine ⟨_, rfl, ?_, fun hl => ?_⟩
  · simp [Dereg.Net.lift, storeTai, h, Dereg.Net.rf, snpnScope, memo]
  · simp [Dereg.Net.lift, storeTai, h, hl, Dereg.Net.rf, ginScope]

@[req "REQ-24501-5.5.2.3.2-105" "REQ-24501-5.5.2.3.2-106"]
theorem dereg15_snpn (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (ha : cfg.access = .threeGpp) (h : snpnMode u = true) :
    ∃ r, Dereg.Net.cause15 cfg f u = some r ∧
      .ue (.storeForbidden .tai5gsRoaming f.currentTai (snpnScope cfg.access (Dereg.Net.rf f))) ∈ r.2 ∧
      (f.localizedSnpn = true →
        .ue (.storeForbidden .tai5gsRoaming f.currentTai (ginScope cfg.access (Dereg.Net.rf f))) ∈ r.2) := by
  have hc : (cfg.access == .nonThreeGpp && f.target == .nonThreeGpp) = false := by rw [ha]; rfl
  unfold Dereg.Net.cause15
  rw [hc]
  refine ⟨_, rfl, ?_, fun hl => ?_⟩
  · simp [Dereg.Net.lift, storeTai, h, Dereg.Net.rf, snpnScope, memo]
  · simp [Dereg.Net.lift, storeTai, h, hl, Dereg.Net.rf, ginScope]

end FiveGLean.TS24501.MM.RejectTaiClauses
