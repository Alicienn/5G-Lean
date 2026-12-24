/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregClauses

/-!
# TS 24.501 clauses 5.5.1.2.5 and 5.5.1.3.5: the NSSAI after a reject with cause #62

`Reg.Reject.nssaiDecision` receives the NSSAI situation as flags. Here the
situation is computed from the NSSAIs of the UE and the received rejected
NSSAI (`Dereg.Clauses.factsOf`), and each branch of the clause is stated over them.
-/

namespace FiveGLean.TS24501.MM.RegNssaiClauses

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject
open FiveGLean.TS24501.MM.Dereg.Clauses (Nssais factsOf rejectedIn barredInPlmn)

/-- The message facts of a #62 reject with the NSSAI situation computed. -/
def facts (f : RejectFacts) (n : Nssais) (r : List RejectedSnssai) (wantsStay : Bool) :
    RejectFacts :=
  { f with nssai := factsOf n r wantsStay }

variable (cfg : Config) (f : RejectFacts) (u : UeMm) (n : Nssais) (r : List RejectedSnssai)
  (w : Bool)

/-- The state after storing a forbidden tracking area. -/
def limited : UeMm :=
  u.modAcc cfg.access fun d =>
    { d with state := adapt cfg.access (.deregistered .limitedService) }

/-- With an allowed or configured NSSAI of which an S-NSSAI is not rejected, the
UE stays as it is and may start a registration; the S-NSSAIs that it may
request are the allowed or configured ones that are not rejected, and there is
at least one. -/
@[req "REQ-24501-5.5.1.2.5-146"]
theorem remaining_serving (h : n.serving ≠ []) (hs : ∃ s ∈ n.serving, rejectedIn r s = false)
    (hc : cfg.nssaiStayInCell = true) :
    (nssaiDecision cfg (facts f n r w) u).1 = u
      ∧ .mayStartInitialRegistrationWithRemainingNssai
          ∈ (nssaiDecision cfg (facts f n r w) u).2
      ∧ n.candidates r ≠ []
      ∧ ∀ s ∈ n.candidates r, s ∈ n.serving ∧ rejectedIn r s = false := by
  have h1 : (facts f n r w).nssai.hasAllowedOrConfigured = true := by
    simp [facts, factsOf, h]
  have h2 : (facts f n r w).nssai.someNotRejected = true := by
    simpa [facts, factsOf] using hs
  have hrel : n.relevant = n.serving := by simp [Nssais.relevant, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nssaiDecision, h1, h2]
  · simp [nssaiDecision, h1, h2, hc]
  · obtain ⟨s, hs1, hs2⟩ := hs
    exact List.ne_nil_of_mem ((Dereg.Clauses.mem_candidates n r s).2 ⟨hrel ▸ hs1, hs2⟩)
  · intro s hm
    have := (Dereg.Clauses.mem_candidates n r s).1 hm
    exact ⟨hrel ▸ this.1, this.2⟩

private theorem serving_regArea (h : n.serving ≠ [])
    (ha : ∀ s ∈ n.serving, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .notAvailableInRegistrationArea) :
    (facts f n r w).nssai.hasAllowedOrConfigured = true
      ∧ (facts f n r w).nssai.someNotRejected = false
      ∧ (facts f n r w).nssai.allRejectedSomeRegArea = true := by
  have hrel : n.relevant = n.serving := by simp [Nssais.relevant, h]
  refine ⟨by simp [facts, factsOf, h], ?_, ?_⟩
  · simp only [facts, factsOf, List.any_eq_false]
    intro s hs; simp [ha s hs]
  · simp only [facts, factsOf, hrel, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    obtain ⟨x, hx, hc⟩ := hr
    exact ⟨ha, x, hx, by simp [hc]⟩

/-- All the allowed and configured S-NSSAIs rejected, one for the registration
area, integrity protected, not in SNPN access operation mode and without the
Forbidden TAI IE: store the current TAI and memorize why, enter
LIMITED-SERVICE and search for another cell. -/
@[req "REQ-24501-5.5.1.2.5-147" "REQ-24501-5.5.1.2.5-148" "REQ-24501-5.5.1.3.5-177"]
theorem forbid_serving_plmn (h : n.serving ≠ []) (ha : ∀ s ∈ n.serving, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .notAvailableInRegistrationArea)
    (hi : f.integrityChecked = true) (hm : snpnMode u = false) (hie : f.forbiddenRoaming = none) :
    (nssaiDecision cfg (facts f n r w) u).1 = limited cfg u
      ∧ .storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := false, memorizeNssaiRegArea := true }
          ∈ (nssaiDecision cfg (facts f n r w) u).2
      ∧ .searchSuitableCell ∈ (nssaiDecision cfg (facts f n r w) u).2 := by
  obtain ⟨h1, h2, h3⟩ := serving_regArea f n r w h ha hr
  have hi' : (facts f n r w).integrityChecked = true := hi
  have hie' : (facts f n r w).forbiddenRoaming = none := hie
  have ht : (facts f n r w).currentTai = f.currentTai := rfl
  simp [nssaiDecision, limited, h1, h2, h3, hi', hie', ht, hm]

/-- The same in SNPN access operation mode: the TAI is stored for the current
SNPN and, for a UE using credentials from a credentials holder or equivalent
SNPNs, for the selected entry or subscription. -/
@[req "REQ-24501-5.5.1.2.5-149" "REQ-24501-5.5.1.2.5-150" "REQ-24501-5.5.1.3.5-180"]
theorem forbid_serving_snpn (h : n.serving ≠ []) (ha : ∀ s ∈ n.serving, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .notAvailableInRegistrationArea)
    (hi : f.integrityChecked = true) (hm : snpnMode u = true) :
    (nssaiDecision cfg (facts f n r w) u).1 = limited cfg u
      ∧ .storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := credHolderOrEquiv u,
            memorizeNssaiRegArea := true }
          ∈ (nssaiDecision cfg (facts f n r w) u).2
      ∧ .searchSuitableCell ∈ (nssaiDecision cfg (facts f n r w) u).2 := by
  obtain ⟨h1, h2, h3⟩ := serving_regArea f n r w h ha hr
  have hi' : (facts f n r w).integrityChecked = true := hi
  have ht : (facts f n r w).currentTai = f.currentTai := rfl
  simp [nssaiDecision, limited, h1, h2, h3, hi', ht, hm]

/-- All the allowed and configured S-NSSAIs rejected, none for the registration
area: the UE may select a PLMN or SNPN, and may disable N1 mode only without an
allowed NSSAI and with every configured S-NSSAI rejected for the PLMN or SNPN or
for failed or revoked authentication. -/
@[req "REQ-24501-5.5.1.2.5-151" "REQ-24501-5.5.1.3.5-181"]
theorem otherwise_serving (h : n.serving ≠ []) (ha : ∀ s ∈ n.serving, rejectedIn r s = true)
    (hr : ∀ x ∈ r, x.cause ≠ .notAvailableInRegistrationArea) :
    let d := nssaiDecision cfg (facts f n r w) u
    d.1 = u
      ∧ (cfg.nssaiPlmnSelection = true →
          (if snpnMode u then .snpnSelection else .plmnSelection) ∈ d.2)
      ∧ (.disableN1 cfg.access ∈ d.2 ↔
          cfg.nssaiDisableN1 = true ∧ n.allowed = []
            ∧ n.configured.all (barredInPlmn r) = true) := by
  have h1 : (facts f n r w).nssai.hasAllowedOrConfigured = true := by
    simp [facts, factsOf, h]
  have h2 : (facts f n r w).nssai.someNotRejected = false := by
    simp only [facts, factsOf, List.any_eq_false]
    intro s hs; simp [ha s hs]
  have h3 : (facts f n r w).nssai.allRejectedSomeRegArea = false := by
    have : (r.any fun x => x.cause == .notAvailableInRegistrationArea) = false := by
      simp only [List.any_eq_false]; intro x hx; simp [hr x hx]
    simp [facts, factsOf, this]
  have hN : (facts f n r w).nssai.n1DisableCondition
      = (n.allowed.isEmpty && n.configured.all (barredInPlmn r)) := by
    simp [facts, factsOf, h]
  intro d
  have hd : d = (u, ((if cfg.nssaiPlmnSelection then
        [if snpnMode u then UeAction.snpnSelection else UeAction.plmnSelection] else [])
      ++ (if cfg.nssaiDisableN1 && (n.allowed.isEmpty && n.configured.all (barredInPlmn r))
          then [.disableN1 cfg.access] else []))
      ++ (if (facts f n r w).nssai.maxUesWantsStay then [.mayStayAndUseMaxUesRejected] else [])) := by
    simp only [d, nssaiDecision, h1, h2, h3, hN, ite_true, Bool.false_eq_true, ite_false]
  rw [hd]
  refine ⟨rfl, fun hp => ?_, ?_⟩
  · simp [hp]
  · cases hs : snpnMode u <;> cases hp : cfg.nssaiPlmnSelection <;>
      cases hm : (facts f n r w).nssai.maxUesWantsStay <;>
      cases hc : cfg.nssaiDisableN1 <;> cases he : n.allowed <;>
      cases hb : n.configured.all (barredInPlmn r) <;> simp

/-- Without allowed and configured NSSAI and with a default configured S-NSSAI
that is not rejected, the UE may start a registration with it. -/
@[req "REQ-24501-5.5.1.2.5-152"]
theorem remaining_default (h : n.serving = [])
    (hs : ∃ s ∈ n.defaultConfigured, rejectedIn r s = false) (hc : cfg.nssaiStayInCell = true) :
    (nssaiDecision cfg (facts f n r w) u).1 = u
      ∧ .mayStartInitialRegistrationWithRemainingNssai
          ∈ (nssaiDecision cfg (facts f n r w) u).2
      ∧ n.candidates r ≠ []
      ∧ ∀ s ∈ n.candidates r, s ∈ n.defaultConfigured ∧ rejectedIn r s = false := by
  have h1 : (facts f n r w).nssai.hasAllowedOrConfigured = false := by
    simp [facts, factsOf, h]
  have h2 : (facts f n r w).nssai.someDefaultNotRejected = true := by
    simpa [facts, factsOf] using hs
  have hrel : n.relevant = n.defaultConfigured := by simp [Nssais.relevant, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nssaiDecision, h1, h2]
  · simp [nssaiDecision, h1, h2, hc]
  · obtain ⟨s, hs1, hs2⟩ := hs
    exact List.ne_nil_of_mem ((Dereg.Clauses.mem_candidates n r s).2 ⟨hrel ▸ hs1, hs2⟩)
  · intro s hm
    have := (Dereg.Clauses.mem_candidates n r s).1 hm
    exact ⟨hrel ▸ this.1, this.2⟩

private theorem default_regArea (h : n.serving = [])
    (ha : ∀ s ∈ n.defaultConfigured, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .notAvailableInRegistrationArea) :
    (facts f n r w).nssai.hasAllowedOrConfigured = false
      ∧ (facts f n r w).nssai.someDefaultNotRejected = false
      ∧ (facts f n r w).nssai.allRejectedSomeRegArea = true := by
  have hrel : n.relevant = n.defaultConfigured := by simp [Nssais.relevant, h]
  refine ⟨by simp [facts, factsOf, h], ?_, ?_⟩
  · simp only [facts, factsOf, List.any_eq_false]
    intro s hs; simp [ha s hs]
  · simp only [facts, factsOf, hrel, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    obtain ⟨x, hx, hc⟩ := hr
    exact ⟨ha, x, hx, by simp [hc]⟩

/-- All the default configured S-NSSAIs rejected, one for the registration area,
integrity protected and not in SNPN access operation mode: store the current TAI,
enter LIMITED-SERVICE and search for another cell. -/
@[req "REQ-24501-5.5.1.2.5-153" "REQ-24501-5.5.1.2.5-154" "REQ-24501-5.5.1.3.5-186"]
theorem forbid_default_plmn (h : n.serving = [])
    (ha : ∀ s ∈ n.defaultConfigured, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .notAvailableInRegistrationArea)
    (hi : f.integrityChecked = true) (hm : snpnMode u = false) :
    (nssaiDecision cfg (facts f n r w) u).1 = limited cfg u
      ∧ .storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := false, memorizeNssaiRegArea := false }
          ∈ (nssaiDecision cfg (facts f n r w) u).2
      ∧ .searchSuitableCell ∈ (nssaiDecision cfg (facts f n r w) u).2 := by
  obtain ⟨h1, h2, h3⟩ := default_regArea f n r w h ha hr
  have hi' : (facts f n r w).integrityChecked = true := hi
  have ht : (facts f n r w).currentTai = f.currentTai := rfl
  simp [nssaiDecision, limited, h1, h2, h3, hi', ht, hm]

/-- The same in SNPN access operation mode. -/
@[req "REQ-24501-5.5.1.2.5-155" "REQ-24501-5.5.1.2.5-156" "REQ-24501-5.5.1.3.5-190"]
theorem forbid_default_snpn (h : n.serving = [])
    (ha : ∀ s ∈ n.defaultConfigured, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .notAvailableInRegistrationArea)
    (hi : f.integrityChecked = true) (hm : snpnMode u = true) :
    (nssaiDecision cfg (facts f n r w) u).1 = limited cfg u
      ∧ .storeForbidden .tai5gsRoaming f.currentTai
          { accesses := [cfg.access], subscriberEntry := credHolderOrEquiv u,
            memorizeNssaiRegArea := false }
          ∈ (nssaiDecision cfg (facts f n r w) u).2
      ∧ .searchSuitableCell ∈ (nssaiDecision cfg (facts f n r w) u).2 := by
  obtain ⟨h1, h2, h3⟩ := default_regArea f n r w h ha hr
  have hi' : (facts f n r w).integrityChecked = true := hi
  have ht : (facts f n r w).currentTai = f.currentTai := rfl
  simp [nssaiDecision, limited, h1, h2, h3, hi', ht, hm]

/-- All the default configured S-NSSAIs rejected, none for the registration
area: the UE may select a PLMN or SNPN, and may disable N1 mode only if every
one was rejected for the PLMN or SNPN or for failed or revoked
authentication. -/
@[req "REQ-24501-5.5.1.2.5-157" "REQ-24501-5.5.1.3.5-191"]
theorem otherwise_default (h : n.serving = [])
    (ha : ∀ s ∈ n.defaultConfigured, rejectedIn r s = true)
    (hr : ∀ x ∈ r, x.cause ≠ .notAvailableInRegistrationArea) :
    let d := nssaiDecision cfg (facts f n r w) u
    d.1 = u
      ∧ (cfg.nssaiPlmnSelection = true →
          (if snpnMode u then .snpnSelection else .plmnSelection) ∈ d.2)
      ∧ (.disableN1 cfg.access ∈ d.2 ↔
          cfg.nssaiDisableN1 = true ∧ n.defaultConfigured.all (barredInPlmn r) = true) := by
  have h1 : (facts f n r w).nssai.hasAllowedOrConfigured = false := by
    simp [facts, factsOf, h]
  have h2 : (facts f n r w).nssai.someDefaultNotRejected = false := by
    simp only [facts, factsOf, List.any_eq_false]
    intro s hs; simp [ha s hs]
  have h3 : (facts f n r w).nssai.allRejectedSomeRegArea = false := by
    have : (r.any fun x => x.cause == .notAvailableInRegistrationArea) = false := by
      simp only [List.any_eq_false]; intro x hx; simp [hr x hx]
    simp [facts, factsOf, this]
  have hN : (facts f n r w).nssai.n1DisableCondition
      = n.defaultConfigured.all (barredInPlmn r) := by
    simp [facts, factsOf, h]
  intro d
  have hd : d = (u, ((if cfg.nssaiPlmnSelection then
        [if snpnMode u then UeAction.snpnSelection else UeAction.plmnSelection] else [])
      ++ (if cfg.nssaiDisableN1 && n.defaultConfigured.all (barredInPlmn r)
          then [.disableN1 cfg.access] else []))
      ++ (if (facts f n r w).nssai.maxUesWantsStay then [.mayStayAndUseMaxUesRejected] else [])) := by
    simp only [d, nssaiDecision, h1, h2, h3, hN, Bool.false_eq_true, ite_false]
  rw [hd]
  refine ⟨rfl, fun hp => ?_, ?_⟩
  · simp [hp]
  · cases hs : snpnMode u <;> cases hp : cfg.nssaiPlmnSelection <;>
      cases hm : (facts f n r w).nssai.maxUesWantsStay <;>
      cases hc : cfg.nssaiDisableN1 <;>
      cases hb : n.defaultConfigured.all (barredInPlmn r) <;> simp

/-- The relevant S-NSSAIs all rejected, one for the maximum number of UEs, and a
UE that wants service in the cell without a PLMN or SNPN selection: it may stay
and use those S-NSSAIs once they are removed from the rejected NSSAI. -/
@[req "REQ-24501-5.5.1.2.5-158" "REQ-24501-5.5.1.3.5-192"]
theorem stay_maxUes (ha : ∀ s ∈ n.relevant, rejectedIn r s = true)
    (hr : ∃ x ∈ r, x.cause = .maxUesReached) (hw : w = true) :
    .mayStayAndUseMaxUesRejected ∈ (nssaiDecision cfg (facts f n r w) u).2 := by
  have hs : (facts f n r w).nssai.maxUesWantsStay = true := by
    simp only [facts, factsOf, hw, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      List.any_eq_true]
    obtain ⟨x, hx, hc⟩ := hr
    exact ⟨ha, x, hx, by simp [hc]⟩
  have hsv : (facts f n r w).nssai.hasAllowedOrConfigured = true →
      (facts f n r w).nssai.someNotRejected = false := by
    intro h
    have hne : n.serving ≠ [] := by
      intro e; simp [facts, factsOf, e] at h
    have hrel : n.relevant = n.serving := by simp [Nssais.relevant, hne]
    simp only [facts, factsOf, List.any_eq_false]
    intro s hm; simp [ha s (hrel ▸ hm)]
  have hdf : (facts f n r w).nssai.hasAllowedOrConfigured = false →
      (facts f n r w).nssai.someDefaultNotRejected = false := by
    intro h
    have he : n.serving = [] := by simpa [facts, factsOf] using h
    have hrel : n.relevant = n.defaultConfigured := by simp [Nssais.relevant, he]
    simp only [facts, factsOf, List.any_eq_false]
    intro s hm; simp [ha s (hrel ▸ hm)]
  cases h : (facts f n r w).nssai.hasAllowedOrConfigured
  · simp only [nssaiDecision, h, hdf h, hs, ite_true, Bool.false_eq_true, ite_false]
    split <;> exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · simp only [nssaiDecision, h, hsv h, hs, ite_true, Bool.false_eq_true, ite_false]
    split <;> exact List.mem_append_right _ (List.mem_singleton.2 rfl)

end FiveGLean.TS24501.MM.RegNssaiClauses
