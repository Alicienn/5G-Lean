/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdReject

/-!
# Properties of the handling of a rejected mobility or periodic registration update (clause 5.5.1.3.5)

* `dispatch_unlisted`, `handle_unlisted`: every 5GMM cause that clause 5.5.1.3.5 does not
  list is an abnormal case and changes nothing; the registration attempt counter is set
  to 5 only for #95, #96, #97, #99 and #111 (`handle_cause95`, `handle_cause41`).
* `handle_discarded`: #76, #78, #81 and #82 without integrity protection are discarded
  and change nothing.
* `cause9_*`: #9 sets 5U2 and deletes the 5G-GUTI, TAI, TAI list and ngKSI.
* `cause13_keeps_guti`, `cause15_keeps_guti`, `cause27_keeps_guti`: unlike the initial
  registration, #13, #15 and #27 keep the 5G-GUTI of the registered UE.
* `cause13_state`, `cause15_state`, `cause27_state`, `cause22_state`: the states are
  5GMM-REGISTERED substates.
* `cause22_t3346`: #22 with a usable T3346 value starts T3346 with it (integrity
  protected) and resets the counter.
* `afterFailure_other_plmn`, `abnormalPdu_b`: the emergency PDU session cases.
* `decide_*`: the AMF side.
-/

namespace FiveGLean.TS24501.MM.Upd.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg (RejectOutcome)
open FiveGLean.TS24501.MM.Reg.Reject
  (RejectFacts UeAction onAccess set5U3 set5U2 resetAttempts discards clause5_3_20_2Applies
   semanticCause satelliteForbidden TimerValue)

set_option linter.unusedSimpArgs false

theorem onAcc_acc (cfg : Config) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) :
    (onAcc cfg u upd s).acc cfg.base.access = { upd (u.acc cfg.base.access) with state := s } := by
  unfold onAcc UeMm.modAcc
  exact UeMm.acc_setAcc _ _ _

theorem resetAttempts_acc (u : UeMm) (a : Access) : (resetAttempts u).acc a = u.acc a := by
  cases a <;> rfl

theorem removeTai_guti (t : Bytes) (d : AccessData) : (removeTai t d).guti = d.guti := rfl

/-! ## Unlisted causes -/

theorem dispatch_unlisted (cfg : Config) (u : UeMm) (c : Nat) (f : Facts) (h : c ∉ explicitCauses) :
    dispatch cfg u c f = abn u (semanticCause c && cfg.base.counterToFive) := by
  simp [explicitCauses] at h
  unfold dispatch
  split <;> first | rfl | (exfalso; omega)

theorem handle_unlisted (cfg : Config) (u : UeMm) (c : Nat) (f : Facts) (h : c ∉ explicitCauses) :
    (handle cfg u c f).1 = u ∧
      (handle cfg u c f).2.1 = .abnormal (semanticCause c && cfg.base.counterToFive) := by
  have h' := h
  simp [explicitCauses] at h'
  have hd : discards f.base c = false := by
    simp [discards]
    intro _; omega
  have hn : clause5_3_20_2Applies f.base c = false := by
    simp [clause5_3_20_2Applies]
    intro _; omega
  unfold handle
  rw [hd, hn]
  simp only [Bool.false_eq_true, ite_false]
  rw [dispatch_unlisted _ _ _ _ h]
  cases hs : f.shared <;> simp [adjust, hs, abn]

/-- A message with #95, #96, #97, #99 or #111 sets the counter to 5 (if configured). -/
theorem handle_cause95 (cfg : Config) (u : UeMm) (f : Facts) (h : cfg.base.counterToFive = true) :
    (handle cfg u 95 f).2.1 = .abnormal true := by
  have := (handle_unlisted cfg u 95 f (by decide)).2
  rw [this]; simp [semanticCause, h]

/-- Other unlisted causes (here #41) do not. -/
theorem handle_cause41 (cfg : Config) (u : UeMm) (f : Facts) :
    (handle cfg u 41 f).2.1 = .abnormal false := by
  have := (handle_unlisted cfg u 41 f (by decide)).2
  rw [this]; simp [semanticCause]

/-! ## Discarded messages -/

theorem handle_discarded (cfg : Config) (u : UeMm) (c : Nat) (f : Facts)
    (hc : c = 76 ∨ c = 78 ∨ c = 81 ∨ c = 82) (hi : f.base.integrityChecked = false) :
    handle cfg u c f = (u, .discarded, [.base .discardMessage]) := by
  have hd : discards f.base c = true := by
    rcases hc with h | h | h | h <;> simp [discards, h, hi]
  simp [handle, hd]

theorem hook_discarded (cfg : Config) (dec : Bytes → Facts) (u : UeMm) (c : Nat) (ies : Bytes)
    (hc : c = 76 ∨ c = 78 ∨ c = 81 ∨ c = 82) (hi : (dec ies).base.integrityChecked = false) :
    hook cfg dec u c ies = (u, .discarded) := by
  simp [hook, handle_discarded cfg u c (dec ies) hc hi]

theorem hook_handle (cfg : Config) (dec : Bytes → Facts) (u : UeMm) (c : Nat) (ies : Bytes) :
    hook cfg dec u c ies = ((handle cfg u c (dec ies)).1, (handle cfg u c (dec ies)).2.1) := rfl

/-! ## Cause #9 -/

theorem cause9_status (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause9 cfg f u).1.acc cfg.base.access).updateStatus = .notUpdated := by
  simp [cause9, onAcc_acc, set5U2, Reg.Reject.delAllIds, Reg.Reject.delTai, Reg.Reject.delGutiKsi]

theorem cause9_ids (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause9 cfg f u).1.acc cfg.base.access).guti = none ∧
    ((cause9 cfg f u).1.acc cfg.base.access).taiList = [] ∧
    ((cause9 cfg f u).1.acc cfg.base.access).lastVisitedTai = none ∧
    ((cause9 cfg f u).1.acc cfg.base.access).store.current = none := by
  simp [cause9, onAcc_acc, set5U2, Reg.Reject.delAllIds, Reg.Reject.delTai, Reg.Reject.delGutiKsi,
    Store.deleteKsi]

theorem cause9_state (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause9 cfg f u).1.acc cfg.base.access).state = .deregistered .normalService := by
  simp [cause9, onAcc_acc]

/-- An update that was neither for an emergency PDU session nor for an emergency
services fallback is followed by an initial registration. -/
theorem cause9_reregisters (cfg : Config) (f : Facts) (u : UeMm)
    (h1 : f.emergencyPdu = false) (h2 : f.esFallback = false) :
    Action.initiateInitialRegistration ∈ (cause9 cfg f u).2.2 := by
  simp [cause9, reRegister, esFallbackActions, h1, h2]

theorem emmU_not_reregister (cfg : Config) (a : Emm) :
    Action.initiateInitialRegistration ∉ emmU cfg a := by
  unfold emmU
  split <;> simp

theorem cause9_emergency_no_reregister (cfg : Config) (f : Facts) (u : UeMm) (h : f.emergencyPdu = true) :
    Action.initiateInitialRegistration ∉ (cause9 cfg f u).2.2 := by
  have h1 := emmU_not_reregister cfg (.tauRejected 9)
  have h2 : Action.initiateInitialRegistration ∉ esFallbackActions cfg f := by
    unfold esFallbackActions
    split <;> simp
  have h3 : Action.initiateInitialRegistration ∉ reRegister f := by simp [reRegister, h]
  simp only [cause9, List.mem_append, not_or]
  exact ⟨⟨h2, h3⟩, h1⟩

/-! ## States and identities of the registered UE -/

theorem acc_ePlmns (u : UeMm) (p q : List Bytes) (a : Access) :
    ({ u with ePlmns := p, eSnpns := q } : UeMm).acc a = u.acc a := by
  cases a <;> rfl

theorem acc_ePlmns' (u : UeMm) (p : List Bytes) (a : Access) :
    ({ u with ePlmns := p } : UeMm).acc a = u.acc a := by
  cases a <;> rfl

theorem cause13_state (cfg : Config) (f : Facts) (u : UeMm) (h : cfg.base.access = .threeGpp) :
    ((cause13 cfg f u).1.acc cfg.base.access).state = .registered .plmnSearch := by
  unfold cause13
  simp only [resetAttempts_acc]
  split <;> (simp only [acc_ePlmns, onAcc_acc]; simp [h])

theorem cause13_state_non3gpp (cfg : Config) (f : Facts) (u : UeMm) (h : cfg.base.access = .nonThreeGpp) :
    ((cause13 cfg f u).1.acc cfg.base.access).state = .registered .limitedService := by
  unfold cause13
  simp only [resetAttempts_acc]
  split <;> (simp only [acc_ePlmns, onAcc_acc]; simp [h])

theorem cause13_keeps_guti (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause13 cfg f u).1.acc cfg.base.access).guti = (u.acc cfg.base.access).guti := by
  unfold cause13
  simp only [resetAttempts_acc]
  split <;> simp [acc_ePlmns, onAcc_acc, set5U3]
  all_goals split <;> simp [removeTai, set5U3]

theorem cause13_5U3 (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause13 cfg f u).1.acc cfg.base.access).updateStatus = .roamingNotAllowed := by
  unfold cause13
  simp only [resetAttempts_acc]
  split <;> simp [acc_ePlmns, onAcc_acc, set5U3]
  all_goals split <;> simp [removeTai, set5U3]

theorem cause15_state (cfg : Config) (f : Facts) (u : UeMm) (h : cfg.base.access = .threeGpp) :
    (cause15 cfg f u).2.1 = .handled ∧
    ((cause15 cfg f u).1.acc cfg.base.access).state = .registered .limitedService := by
  have h' : (cfg.base.access == Access.nonThreeGpp) = false := by simp [h]
  simp [cause15, h', resetAttempts_acc, onAcc_acc]

theorem cause15_keeps_guti (cfg : Config) (f : Facts) (u : UeMm) (h : cfg.base.access = .threeGpp) :
    ((cause15 cfg f u).1.acc cfg.base.access).guti = (u.acc cfg.base.access).guti := by
  have h' : (cfg.base.access == Access.nonThreeGpp) = false := by simp [h]
  simp [cause15, h', resetAttempts_acc, onAcc_acc]
  split <;> simp [removeTai, set5U3]

theorem cause15_non3gpp (cfg : Config) (f : Facts) (u : UeMm) (h : cfg.base.access = .nonThreeGpp) :
    cause15 cfg f u = abn u := by
  simp [cause15, h]

theorem cause27_state (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause27 cfg f u).1.acc cfg.base.access).state = .registered .limitedService ∧
    ((cause27 cfg f u).1.acc cfg.base.access).updateStatus = .roamingNotAllowed ∧
    ((cause27 cfg f u).1.acc cfg.base.access).guti = (u.acc cfg.base.access).guti := by
  simp [cause27, resetAttempts_acc, onAcc_acc, set5U3]

theorem cause27_resets (cfg : Config) (f : Facts) (u : UeMm) :
    (cause27 cfg f u).1.registrationAttempts = 0 := rfl

theorem cause27_disables_n1 (cfg : Config) (f : Facts) (u : UeMm) :
    Action.base (.disableN1 cfg.base.access) ∈ (cause27 cfg f u).2.2 := by
  simp [cause27, lift]

theorem cause31_state (cfg : Config) (f : Facts) (u : UeMm)
    (h1 : (cfg.base.indicatedCiot && cfg.base.indicatedS1) = true) (h2 : cfg.base.access ≠ .nonThreeGpp)
    (h3 : ¬ (f.base.cellSnpn = true ∧ Reg.Reject.snpnMode u = true)) :
    (cause31 cfg f u).2.1 = .handled ∧
    ((cause31 cfg f u).1.acc cfg.base.access).state = .registered .limitedService := by
  simp at h1
  simp [cause31, h1.1, h1.2, h2, h3, resetAttempts_acc, onAcc_acc]

/-! ## Cause #22 -/

theorem cause22_state (cfg : Config) (f : Facts) (u : UeMm) (n : Nat) (hn : n ≠ 0)
    (ht : f.base.t3346 = some (.ticks n)) (he : f.emergencyPdu = false)
    (hob : (Reg.Reject.onboarding u && cfg.base.plmnSearchOnCause22Onboarding) = false) :
    (cause22 cfg f u).2.1 = .handled ∧
    (cause22 cfg f u).1.registrationAttempts = 0 ∧
    ((cause22 cfg f u).1.acc cfg.base.access).state = .registered .attemptingRegistrationUpdate ∧
    ((cause22 cfg f u).1.acc cfg.base.access).updateStatus = .notUpdated := by
  have hn' : (n == 0) = false := by simpa using hn
  simp [cause22, ht, hn', he, hob, resetAttempts_acc, onAcc_acc, set5U2]
  rfl

theorem cause22_t3346 (cfg : Config) (f : Facts) (u : UeMm) (n : Nat) (hn : n ≠ 0)
    (ht : f.base.t3346 = some (.ticks n)) (hi : f.base.integrityChecked = true) :
    Action.base (.startT3346 (some n)) ∈ (cause22 cfg f u).2.2 := by
  have hn' : (n == 0) = false := by simpa using hn
  simp [cause22, ht, hn', hi]

theorem cause22_abnormal_zero (cfg : Config) (f : Facts) (u : UeMm) (h : f.base.t3346 = some (.ticks 0)) :
    cause22 cfg f u = abn u := by
  simp [cause22, h]

theorem cause22_abnormal_none (cfg : Config) (f : Facts) (u : UeMm) (h : f.base.t3346 = none) :
    cause22 cfg f u = abn u := by
  simp [cause22, h]

/-- Access categories 4, 5 and 9 are notified to the upper layers. -/
theorem cause22_notifies (cfg : Config) (f : Facts) (u : UeMm) (n : Nat) (hn : n ≠ 0)
    (ht : f.base.t3346 = some (.ticks n)) (hc : f.accessCategory = 4) :
    Action.notifyCongestion ∈ (cause22 cfg f u).2.2 := by
  have hn' : (n == 0) = false := by simpa using hn
  simp [cause22, ht, hn', hc]

/-! ## Cause #11, #62, #76: the other causes keep their meaning -/

theorem cause76_nonThreeGpp (cfg : Config) (f : Facts) (u : UeMm) (h : cfg.base.access = .nonThreeGpp) :
    cause76 cfg f u = abn u := by
  simp [cause76, h]

theorem cause10_state (cfg : Config) (f : Facts) (u : UeMm) :
    ((cause10 cfg f u).1.acc cfg.base.access).state = .deregistered .normalService := by
  simp [cause10, onAcc_acc]

theorem cause10_no_mapped (cfg : Config) (f : Facts) (u : UeMm) (c : SecCtx) :
    (c ∈ ((cause10 cfg f u).1.acc cfg.base.access).store.current → c.isMapped = false) := by
  intro h
  simp [cause10, onAcc_acc, dropMappedAndPartial] at h
  simp [h.2.1]

/-! ## Emergency PDU session and emergency services fallback -/

theorem afterFailure_other_plmn (p : PduCtx) (h : p.sameSelectedPlmn = false) : afterFailure p = [] := by
  simp [afterFailure, h]

theorem afterFailure_inform (p : PduCtx) (h : p.sameSelectedPlmn = true) (hc : p.choice = .informUpperLayers) :
    afterFailure p = [.informUpperLayers false] := by
  simp [afterFailure, h, hc]

theorem afterFailure_retry (p : PduCtx) (h : p.sameSelectedPlmn = true) (hc : p.choice = .tryAgain) :
    afterFailure p = [.deregisterLocally, .initiateEmergencyRegistration] := by
  simp [afterFailure, h, hc]

theorem abnormalPdu_b (p : PduCtx) : abnormalPdu p .b = [.actionsOf5_5_1_3_7, .informUpperLayers true] := rfl

theorem notAcceptedPdu_head (p : PduCtx) :
    (notAcceptedPdu p false).head? = some .actionsOf5_5_1_3_5 ∧
    (notAcceptedPdu p true).head? = some .actionsOfAuthenticationReject := by
  simp [notAcceptedPdu]

theorem esFallbackFails_b (c : EsCtx) :
    esFallbackFails c (.abnormal .b) = [.actionsOf5_5_1_3_7, .informUpperLayers true] := rfl

theorem esFallbackFails_inform (c : EsCtx) (h1 : c.attemptsSelectEutra = false) (h2 : c.campedSamePlmn = true) :
    esFallbackFails c .notAccepted = [.actionsOf5_5_1_3_5, .informUpperLayers false] := by
  simp [esFallbackFails, h1, h2]

theorem abort_needs_all (c : EsCtx) : abortForPendingEsFallback false true true true c = [] := by
  simp [abortForPendingEsFallback]

theorem abort_stops_t3510 (c : EsCtx) : EmAct.stopT3510 ∈ abortForPendingEsFallback true true true true c := by
  simp [abortForPendingEsFallback]

/-! ## AMF side -/

theorem decide_proceed (i : NetCtx) (h1 : i.s1ToN1IntegrityFailure = true) (h2 : i.contextRetrievable = true)
    (h3 : i.needsReject = false) : decide i = some .proceedAsAccept := by
  simp [Reject.decide, h1, h2, h3]

theorem decide_needs_reject (i : NetCtx) (h1 : i.s1ToN1IntegrityFailure = true) (h2 : i.contextRetrievable = false)
    (h3 : i.needsReject = true) : decide i = some (.reject { cause := 9 } false) := by
  simp [Reject.decide, h1, h2, h3]

theorem decide_disaster (i : NetCtx) (h1 : i.s1ToN1IntegrityFailure = false) (h2 : i.mintDisasterEnded = true) :
    decide i = some (.reject { cause := if i.plmnForbiddenForUe then 11 else 13 } i.includeDisasterReturnWait) := by
  simp [Reject.decide, h1, h2]


theorem decide_reject_overrides (i : NetCtx) (h1 : i.s1ToN1IntegrityFailure = true) (h2 : i.needsReject = true)
    (h3 : i.rejectOverridesContext = true) : decide i = some (.reject { cause := 9 } false) := by
  simp [Reject.decide, h1, h2, h3]

/-- A REGISTRATION REJECT of a mobility or periodic registration update with #76,
#78, #81 or #82 without integrity protection is discarded: nothing else changes. -/
@[req "REQ-24501-5.5.1.3.5-008"]
theorem handle_discards_unprotected (cfg : Config) (u : UeMm) (c : Nat) (f : Facts)
    (hi : f.base.integrityChecked = false) (hc : c = 76 ∨ c = 78 ∨ c = 81 ∨ c = 82) :
    handle cfg u c f = (u, .discarded, [.base .discardMessage]) := by
  have hd : FiveGLean.TS24501.MM.Reg.Reject.discards f.base c = true := by
    rcases hc with h | h | h | h <;> simp [FiveGLean.TS24501.MM.Reg.Reject.discards, hi, h]
  simp [handle, hd]

end FiveGLean.TS24501.MM.Upd.Reject
