import FiveGLean.TS24501.MM.SvcReject

/-!
# TS 24.501 clause 5.6.1.5: what a SERVICE REJECT with #3, #6 or #7 does

The handler of the service request is that of the registration procedure, reached through
`Upd.Reject`. The sentences of the clause are stated here on the result of
`Svc.Reject.cause367`, including the conversion of the EMM handling to the one of a
rejected service request.
-/

namespace FiveGLean.TS24501.MM.Svc.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject (adapt otherOf onboarding)

variable (cfg : Cfg) (f : RFacts) (u : UeMm) (illegal : Bool) (c : Nat)

/-- The UE context is that of the registration reject. -/
theorem reject367_ue : (cause367 cfg f u illegal c).1 =
    (Reg.Reject.cause367 cfg.upd.base f.upd.base u illegal c).1 := rfl

/-- The actions are those of the registration reject, converted for the service request. -/
theorem reject367_actions : (cause367 cfg f u illegal c).2.2 =
    lift (Upd.Reject.lift (Reg.Reject.cause367 cfg.upd.base f.upd.base u illegal c).2.2) := rfl

/-- Only the step on the accesses changes the data of an access. -/
theorem reject367_acc (a : Access) : (cause367 cfg f u illegal c).1.acc a =
    (Reg.Reject.onAccess cfg.upd.base u (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d))
      (if onboarding u then .deregistered .plmnSearch else .deregistered .noSupi)
      (Reg.Reject.otherToo cfg.upd.base f.upd.base false)).acc a := by
  have h : (cause367 cfg f u illegal c).1.tg =
        (Reg.Reject.onAccess cfg.upd.base u (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d))
          (if onboarding u then .deregistered .plmnSearch else .deregistered .noSupi)
          (Reg.Reject.otherToo cfg.upd.base f.upd.base false)).tg ∧
      (cause367 cfg f u illegal c).1.ntg =
        (Reg.Reject.onAccess cfg.upd.base u (fun d => Reg.Reject.delAllIds (Reg.Reject.set5U3 d))
          (if onboarding u then .deregistered .plmnSearch else .deregistered .noSupi)
          (Reg.Reject.otherToo cfg.upd.base f.upd.base false)).ntg := by
    rw [reject367_ue]
    unfold Reg.Reject.cause367 onboarding
    cases u.net with
    | plmn => constructor <;> simp [apply_ite UeMm.tg, apply_ite UeMm.ntg]
    | snpn o cred =>
      cases o <;> cases cred <;> constructor <;> simp [apply_ite UeMm.tg, apply_ite UeMm.ntg]
  cases a
  · exact h.1
  · exact h.2

theorem onAccess_acc_self (rc : Reg.Reject.Config) (g : AccessData → AccessData) (s : UeState)
    (other : Bool) : (Reg.Reject.onAccess rc u g s other).acc rc.access =
      { g (u.acc rc.access) with state := adapt rc.access s } := by
  unfold Reg.Reject.onAccess
  cases other <;> cases h : rc.access <;> rfl

theorem onAccess_acc_other (rc : Reg.Reject.Config) (g : AccessData → AccessData) (s : UeState) :
    (Reg.Reject.onAccess rc u g s true).acc (otherOf rc.access) =
      { g (u.acc (otherOf rc.access)) with state := adapt (otherOf rc.access) s } := by
  unfold Reg.Reject.onAccess
  cases h : rc.access <;> rfl

/-- 5U3 on the access of the message, and the 5G-GUTI, the last visited registered TAI, the
TAI list and the ngKSI are deleted. -/
@[req "REQ-24501-5.6.1.5-033" "REQ-24501-5.6.1.5-048"]
theorem reject367_deletes :
    let d := (cause367 cfg f u illegal c).1.acc cfg.upd.base.access
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧ d.store = (u.acc cfg.upd.base.access).store.deleteKsi := by
  intro d
  simp only [d, reject367_acc, onAccess_acc_self]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- #3 and #6, not registered for onboarding services: the lists of equivalent PLMNs or SNPNs
are deleted and the state is 5GMM-DEREGISTERED.NO-SUPI. -/
@[req "REQ-24501-5.6.1.5-038"]
theorem reject36_no_supi (ho : onboarding u = false) :
    let r := (cause367 cfg f u true c).1
    r.ePlmns = [] ∧ r.eSnpns = [] ∧
      (r.acc cfg.upd.base.access).state = .deregistered .noSupi := by
  intro r
  have hr : r.ePlmns = [] ∧ r.eSnpns = [] := by
    simp only [r, reject367_ue]
    unfold Reg.Reject.cause367 onboarding
    unfold onboarding at ho
    cases hn : u.net with
    | plmn => constructor <;> simp [apply_ite UeMm.ePlmns, apply_ite UeMm.eSnpns]
    | snpn o cred =>
      rw [hn] at ho
      cases o with
      | true => cases ho
      | false => cases cred <;> constructor <;> simp [apply_ite UeMm.ePlmns, apply_ite UeMm.eSnpns]
  refine ⟨hr.1, hr.2, ?_⟩
  simp only [r, reject367_acc, onAccess_acc_self, ho]
  cases cfg.upd.base.access <;> rfl

/-- #7 (as #3 and #6), not registered for onboarding services: the state is
5GMM-DEREGISTERED.NO-SUPI. -/
@[req "REQ-24501-5.6.1.5-053"]
theorem reject7_no_supi (ho : onboarding u = false) :
    ((cause367 cfg f u illegal c).1.acc cfg.upd.base.access).state =
      adapt cfg.upd.base.access (.deregistered .noSupi) := by
  simp [reject367_acc, onAccess_acc_self, ho]

/-- An integrity checked message, a PLMN, counters maintained: the counter of "SIM/USIM
considered invalid for GPRS services" and that of the USIM over non-3GPP access are set to
the maximum value. -/
@[req "REQ-24501-5.6.1.5-039" "REQ-24501-5.6.1.5-040" "REQ-24501-5.6.1.5-054"
  "REQ-24501-5.6.1.5-055"]
theorem reject367_counters_plmn (hi : f.upd.base.integrityChecked = true)
    (hm : cfg.upd.base.maintainsEventCounters = true) (h : u.net = .plmn) :
    let r := (cause367 cfg f u illegal c).1
    r.counters.gprs = u.counterMax ∧ r.counters.nonThreeGpp = u.counterMax := by
  intro r
  simp only [r, reject367_ue]
  unfold Reg.Reject.cause367 onboarding
  simp only [h]
  constructor <;> simp [hi, hm, apply_ite UeMm.counters, apply_ite Counters.gprs,
    apply_ite Counters.nonThreeGpp]

/-- The same for an SNPN (not for onboarding): the two counters of the entry for the current
SNPN. -/
@[req "REQ-24501-5.6.1.5-041" "REQ-24501-5.6.1.5-056"]
theorem reject367_counters_snpn (hi : f.upd.base.integrityChecked = true)
    (hm : cfg.upd.base.maintainsEventCounters = true) (cred : Bool) (h : u.net = .snpn false cred) :
    let r := (cause367 cfg f u illegal c).1
    r.counters.snpnThreeGpp = u.counterMax ∧ r.counters.snpnNonThreeGpp = u.counterMax := by
  intro r
  simp only [r, reject367_ue]
  unfold Reg.Reject.cause367 onboarding
  simp only [h]
  cases cred <;>
    (constructor <;> simp [hi, hm, apply_ite UeMm.counters, apply_ite Counters.snpnThreeGpp,
      apply_ite Counters.snpnNonThreeGpp])

/-- Single-registration mode over 3GPP access: the EMM parameters are handled as for a service
request rejected with the EMM cause of the same value. -/
@[req "REQ-24501-5.6.1.5-042" "REQ-24501-5.6.1.5-057"]
theorem reject367_emm (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) :
    .emmAsServiceRejected c ∈ (cause367 cfg f u illegal c).2.2 := by
  have h : Reg.Reject.UeAction.emm (.attachRejectedSameCause c) ∈
      (Reg.Reject.cause367 cfg.upd.base f.upd.base u illegal c).2.2 := by
    simp [Reg.Reject.cause367, Reg.Reject.emmFor, hs, ha]
  rw [reject367_actions]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩

/-- #3 and #6 over 3GPP access in single-registration mode, integrity checked, the counter of
"SIM/USIM considered invalid for non-GPRS services" maintained: it is set to the maximum. -/
@[req "REQ-24501-5.6.1.5-044"]
theorem reject36_non_gprs (hs : cfg.upd.base.singleRegistration = true)
    (ha : cfg.upd.base.access = .threeGpp) (hi : f.upd.base.integrityChecked = true)
    (hm : cfg.upd.base.maintainsNonGprsCounter = true) (ho : ∀ cred, u.net ≠ .snpn true cred) :
    (cause367 cfg f u true c).1.counters.nonGprs = u.counterMax := by
  have hb : onboarding u = false := by
    unfold onboarding
    split
    next cred h => exact absurd h (ho cred)
    next => rfl
  simp [reject367_ue, Reg.Reject.cause367, hb, hs, ha, hi, hm]

/-- Registered for onboarding services: the SNPN is stored in the "permanently forbidden SNPNs
for onboarding services" list, the state is PLMN-SEARCH (as far as the access has it) and an SNPN
selection or an SNPN selection for onboarding services follows. -/
@[req "REQ-24501-5.6.1.5-045" "REQ-24501-5.6.1.5-058"]
theorem reject367_onboarding (ho : onboarding u = true) :
    let r := cause367 cfg f u illegal c
    u.servingNet ∈ r.1.forbiddenOnboarding ∧
      (r.1.acc cfg.upd.base.access).state =
        adapt cfg.upd.base.access (.deregistered .plmnSearch) ∧
      .upd (.base .snpnSelectionOrOnboarding) ∈ r.2.2 := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · simp only [r, reject367_ue]
    unfold onboarding at ho
    unfold Reg.Reject.cause367 onboarding
    cases hn : u.net with
    | plmn => rw [hn] at ho; cases ho
    | snpn o cred =>
      rw [hn] at ho
      cases o with
      | false => cases ho
      | true => cases cred <;> simp
  · simp only [r, reject367_acc, onAccess_acc_self, ho, ite_true]
  · have h : Reg.Reject.UeAction.snpnSelectionOrOnboarding ∈
        (Reg.Reject.cause367 cfg.upd.base f.upd.base u illegal c).2.2 := by
      simp [Reg.Reject.cause367, ho]
    simp only [r, reject367_actions]
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩

/-- Registered for onboarding services, integrity checked: the SNPN-specific attempt counter is
set to the maximum value. -/
@[req "REQ-24501-5.6.1.5-046" "REQ-24501-5.6.1.5-059"]
theorem reject367_onboarding_counter (ho : onboarding u = true)
    (hi : f.upd.base.integrityChecked = true) :
    .upd (.base (.setCounterMax .snpnSpecific [cfg.upd.base.access])) ∈
      (cause367 cfg f u illegal c).2.2 := by
  have h : Reg.Reject.UeAction.setCounterMax .snpnSpecific [cfg.upd.base.access] ∈
      (Reg.Reject.cause367 cfg.upd.base f.upd.base u illegal c).2.2 := by
    simp [Reg.Reject.cause367, ho, hi]
  rw [reject367_actions]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩

/-- Integrity checked and the registration procedure supported over the other access: the 5GMM
parameters and state of that access are handled as for the cause. -/
@[req "REQ-24501-5.6.1.5-047" "REQ-24501-5.6.1.5-060"]
theorem reject367_other_access (hi : f.upd.base.integrityChecked = true)
    (hs : cfg.upd.base.supportsOtherAccess = true) :
    let d := (cause367 cfg f u illegal c).1.acc (otherOf cfg.upd.base.access)
    d.updateStatus = .roamingNotAllowed ∧ d.guti = none ∧ d.lastVisitedTai = none ∧
      d.taiList = [] ∧
      d.state = adapt (otherOf cfg.upd.base.access)
        (if onboarding u then .deregistered .plmnSearch else .deregistered .noSupi) := by
  have ht : Reg.Reject.otherToo cfg.upd.base f.upd.base false = true := by
    simp [Reg.Reject.otherToo, hi, hs]
  intro d
  simp [d, reject367_acc, ht, onAccess_acc_other, Reg.Reject.delAllIds, Reg.Reject.delGutiKsi,
    Reg.Reject.delTai, Reg.Reject.set5U3]

end FiveGLean.TS24501.MM.Svc.Reject
