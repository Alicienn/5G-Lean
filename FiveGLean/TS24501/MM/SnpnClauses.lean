import FiveGLean.TS24501.MM.UpdReject
import FiveGLean.TS24501.MM.DeregNet

/-!
# Storing a rejected SNPN

Causes #36, #74 and #75 in SNPN access operation mode, for the registration and the
network-initiated de-registration procedures: which forbidden SNPN list the UE uses
depends on the cause, so the sentences are stated here per cause.
-/

namespace FiveGLean.TS24501.MM.SnpnClauses

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject

/-- The SNPN identity is stored, along with the GIN(s), for the selected entry of
the "list of subscriber data" (or the selected PLMN subscription): in the
forbidden SNPN list if the UE supports access to an SNPN using credentials from a
credentials holder, and in the list for localized services if the UE supports them
and the SNPN is one selected for localized services. `perm` chooses the
permanently forbidden lists instead of the temporarily forbidden ones. -/
def Stored (cfg : Reg.Reject.Config) (f : RejectFacts) (u : UeMm) (perm : Bool)
    (accs : List Access) (has : UeAction → Prop) : Prop :=
  (cfg.supportsCredentialsHolder = true →
    has (.storeForbidden (if perm then .snpnPermanent else .snpnTemporary) u.servingNet
      { accesses := accs, subscriberEntry := true, gins := f.gins })) ∧
  (cfg.supportsLocalizedServices = true → f.localizedSnpn = true →
    has (.storeForbidden (if perm then .snpnPermanentLocalized else .snpnTemporaryLocalized)
      u.servingNet { accesses := accs, subscriberEntry := true, gins := f.gins }))

theorem stored_snpnForbid (cfg : Reg.Reject.Config) (f : RejectFacts) (u : UeMm)
    (perm : Bool) (accs : List Access) (entryAlways : Bool) (has : UeAction → Prop)
    (h : ∀ a ∈ snpnForbid cfg f u perm accs entryAlways, has a) :
    Stored cfg f u perm accs has := by
  constructor
  · intro h1
    apply h
    simp [snpnForbid, h1]
  · intro h1 h2
    apply h
    simp [snpnForbid, h1, h2]

theorem mem_lift_base {a : UeAction} {l : List UeAction} (h : a ∈ l) (he : ∀ e, a ≠ .emm e) :
    Upd.Reject.Action.base a ∈ Upd.Reject.lift l := by
  refine List.mem_map.2 ⟨a, h, ?_⟩
  cases a <;> first | rfl | exact absurd rfl (he _)

theorem snpnForbid_not_emm (cfg : Reg.Reject.Config) (f : RejectFacts) (u : UeMm)
    (perm : Bool) (accs : List Access) (entryAlways : Bool) :
    ∀ a ∈ snpnForbid cfg f u perm accs entryAlways, ∀ e, a ≠ .emm e := by
  intro a ha e he
  subst he
  simp [snpnForbid] at ha

/-- Cause #36 in SNPN access operation mode: the temporarily forbidden lists. -/
@[req "REQ-24501-5.5.1.2.5-131" "REQ-24501-5.5.1.2.5-132" "REQ-24501-5.5.1.3.5-158"
  "REQ-24501-5.5.1.3.5-159"]
theorem reject36_stores (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h1 : cfg.base.access = .threeGpp) (h2 : cfg.base.iabNode = true)
    (h3 : snpnMode u = true) :
    Stored cfg.base f.base u false [.threeGpp]
      (fun a => a ∈ (Reg.Reject.cause36 cfg.base f.base u).2.2) ∧
    Stored cfg.base f.base u false [.threeGpp]
      (fun a => .base a ∈ (Upd.Reject.cause36 cfg f u).2.2) := by
  have hm : ∀ a ∈ snpnForbid cfg.base f.base u false [.threeGpp],
      a ∈ (Reg.Reject.cause36 cfg.base f.base u).2.2 := by
    intro a ha
    simp [Reg.Reject.cause36, h1, h2, h3, ha]
  refine ⟨stored_snpnForbid _ _ _ _ _ false _ hm, stored_snpnForbid _ _ _ _ _ false _ ?_⟩
  intro a ha
  exact mem_lift_base (hm a ha) (snpnForbid_not_emm _ _ _ _ _ _ a ha)

/-- Cause #74: the temporarily forbidden lists. -/
@[req "REQ-24501-5.5.1.2.5-177" "REQ-24501-5.5.1.2.5-178" "REQ-24501-5.5.1.3.5-211"
  "REQ-24501-5.5.1.3.5-212"]
theorem reject74_stores (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h1 : f.base.cellSnpn = true) (h2 : snpnMode u = true) :
    Stored cfg.base f.base u false [cfg.base.access]
      (fun a => a ∈ (Reg.Reject.cause74 cfg.base f.base u).2.2) ∧
    Stored cfg.base f.base u false [cfg.base.access]
      (fun a => .base a ∈ (Upd.Reject.cause74 cfg f u).2.2) := by
  have hm : ∀ a ∈ snpnForbid cfg.base f.base u false [cfg.base.access] true,
      a ∈ (Reg.Reject.cause74 cfg.base f.base u).2.2 := by
    intro a ha
    simp [Reg.Reject.cause74, h1, h2, ha]
  refine ⟨stored_snpnForbid _ _ _ _ _ true _ hm, stored_snpnForbid _ _ _ _ _ true _ ?_⟩
  intro a ha
  exact mem_lift_base (hm a ha) (snpnForbid_not_emm _ _ _ _ _ _ a ha)

/-- Cause #75: the permanently forbidden lists. -/
@[req "REQ-24501-5.5.1.2.5-185" "REQ-24501-5.5.1.2.5-186" "REQ-24501-5.5.1.3.5-219"
  "REQ-24501-5.5.1.3.5-220"]
theorem reject75_stores (cfg : Upd.Reject.Config) (f : Upd.Reject.Facts) (u : UeMm)
    (h1 : f.base.cellSnpn = true) (h2 : snpnMode u = true)
    (h3 : f.base.snpnGloballyUnique = true) :
    Stored cfg.base f.base u true [cfg.base.access]
      (fun a => a ∈ (Reg.Reject.cause75 cfg.base f.base u).2.2) ∧
    Stored cfg.base f.base u true [cfg.base.access]
      (fun a => .base a ∈ (Upd.Reject.cause75 cfg f u).2.2) := by
  have hm : ∀ a ∈ snpnForbid cfg.base f.base u true [cfg.base.access] true,
      a ∈ (Reg.Reject.cause75 cfg.base f.base u).2.2 := by
    intro a ha
    simp [Reg.Reject.cause75, h1, h2, h3, ha]
  refine ⟨stored_snpnForbid _ _ _ _ _ true _ hm, stored_snpnForbid _ _ _ _ _ true _ ?_⟩
  intro a ha
  exact mem_lift_base (hm a ha) (snpnForbid_not_emm _ _ _ _ _ _ a ha)

/-- Cause #36 in a network-initiated de-registration, SNPN access operation mode. -/
@[req "REQ-24501-5.5.2.3.2-125" "REQ-24501-5.5.2.3.2-126"]
theorem dereg36_stores (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h1 : cfg.access = .threeGpp) (h2 : cfg.iabNode = true) (h3 : snpnMode u = true) :
    ∃ r, Dereg.Net.cause36 cfg f u = some r ∧
      Stored cfg.toConfig (Dereg.Net.rf f) u false [.threeGpp] (fun a => .ue a ∈ r.2) := by
  refine ⟨(resetAttempts (Dereg.Net.onT f u (fun d => delAllIds (set5U3 d))
      (.deregistered .plmnSearch) false),
    Dereg.Net.lift (snpnForbid cfg.toConfig (Dereg.Net.rf f) u false [.threeGpp]
      ++ [UeAction.snpnSelection])), ?_,
    stored_snpnForbid _ _ _ _ _ false _ (fun a ha => by simp [Dereg.Net.lift, ha])⟩
  simp [Dereg.Net.cause36, h1, h2, h3]

/-- Cause #74 in a network-initiated de-registration. -/
@[req "REQ-24501-5.5.2.3.2-156" "REQ-24501-5.5.2.3.2-157"]
theorem dereg74_stores (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h1 : f.cellSnpn = true) (h2 : snpnMode u = true) :
    ∃ r, Dereg.Net.cause74 cfg f u = some r ∧
      Stored cfg.toConfig (Dereg.Net.rf f) u false [cfg.access] (fun a => .ue a ∈ r.2) := by
  refine ⟨(resetAttempts { Dereg.Net.onT f u (fun d => delAllIds (set5U3 d))
      (Dereg.Net.snpnTailD cfg u).1 false with eSnpns := [] },
    Dereg.Net.lift (snpnForbid cfg.toConfig (Dereg.Net.rf f) u false [cfg.access] true
      ++ [(Dereg.Net.snpnTailD cfg u).2])), ?_,
    stored_snpnForbid _ _ _ _ _ true _ (fun a ha => by simp [Dereg.Net.lift, ha])⟩
  simp [Dereg.Net.cause74, h1, h2]

/-- Cause #75 in a network-initiated de-registration. -/
@[req "REQ-24501-5.5.2.3.2-162" "REQ-24501-5.5.2.3.2-163"]
theorem dereg75_stores (cfg : Dereg.Net.DConfig) (f : Dereg.Net.DFacts) (u : UeMm)
    (h1 : f.cellSnpn = true) (h2 : snpnMode u = true) (h3 : f.snpnGloballyUnique = true) :
    ∃ r, Dereg.Net.cause75 cfg f u = some r ∧
      Stored cfg.toConfig (Dereg.Net.rf f) u true [cfg.access] (fun a => .ue a ∈ r.2) := by
  refine ⟨(resetAttempts { Dereg.Net.onT f u (fun d => delAllIds (set5U3 d))
      (Dereg.Net.snpnTailD cfg u).1 false with eSnpns := [] },
    Dereg.Net.lift (snpnForbid cfg.toConfig (Dereg.Net.rf f) u true [cfg.access] true
      ++ [(Dereg.Net.snpnTailD cfg u).2])), ?_,
    stored_snpnForbid _ _ _ _ _ true _ (fun a ha => by simp [Dereg.Net.lift, ha])⟩
  simp [Dereg.Net.cause75, h1, h2, h3]

end FiveGLean.TS24501.MM.SnpnClauses
