/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegReject
import FiveGLean.TS24501.MM.RegAbnormal
import FiveGLean.TS24501.MM.RegProofs

/-!
# Properties of the REGISTRATION REJECT handling (clauses 5.5.1.2.5 and 5.5.1.2.7)

* `handle_unlisted`: every 5GMM cause that clause 5.5.1.2.5 does not list is an
  abnormal case d of clause 5.5.1.2.7, and changes nothing before it.
* `handle_abnormal_unchanged`: an abnormal outcome leaves the UE context
  untouched (the counter and state are then handled by `Reg.fail`).
* `cause367_plmn`: #3, #6 and #7 in a PLMN make the USIM invalid for 5GS
  services, set 5U3 and enter 5GMM-DEREGISTERED.NO-SUPI.
* `handle_attempts_le`, `handle_attempts_le_five`: a reject never increases the
  registration attempt counter; so it stays at most 5.
* `discards_unchanged`: a discarded reject changes nothing.
* `cause22_t3346`: #22 with an integrity protected T3346 value starts T3346 with
  that value.
* `plan_congestion`: the AMF rejects general congestion with #22 and a T3346.
-/

namespace FiveGLean.TS24501.MM.Reg.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

theorem onAccess_attempts (cfg : Config) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) (o : Bool) :
    (onAccess cfg u upd s o).registrationAttempts = u.registrationAttempts := by
  unfold onAccess
  cases cfg.access <;> cases o <;> simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc, otherOf]

theorem onAccessRaw_attempts (cfg : Config) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) :
    (onAccessRaw cfg u upd s).registrationAttempts = u.registrationAttempts := by
  unfold onAccessRaw
  cases cfg.access <;> simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc]

theorem resetAttempts_attempts (u : UeMm) : (resetAttempts u).registrationAttempts = 0 := rfl

/-- Every cause handler leaves the registration attempt counter unchanged or
resets it. -/
macro "attempts_tac" : tactic =>
  `(tactic| (repeat' split <;> simp_all [onAccess_attempts, resetAttempts, abnormal, nssaiDecision, cagUpdate, Res]))

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem cause367_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) (b : Bool) :
    (cause367 cfg f u b).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause367, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts]

theorem cause10_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause10 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause10, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause11_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause11 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause11, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause12_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause12 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause12, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause13_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause13 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause13, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause15_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause15 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause15, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause22_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause22 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause22, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause27_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause27 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause27, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause31_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause31 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause31, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause36_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause36 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause36, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem modAcc_attempts (u : UeMm) (a : Access) (g : AccessData → AccessData) :
    (u.modAcc a g).registrationAttempts = u.registrationAttempts := by
  cases a <;> simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc]

theorem nssaiDecision_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (nssaiDecision cfg f u).1.registrationAttempts = u.registrationAttempts := by
  simp only [nssaiDecision, modAcc_attempts]
  repeat' split
  all_goals simp [modAcc_attempts]

theorem cause62_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause62 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp [cause62, resetAttempts, nssaiDecision_attempts, onAccess_attempts]

theorem cause72_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause72 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause72, abnormal, onAccess_attempts, onAccessRaw_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause73_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause73 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause73, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause74_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause74 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause74, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause75_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause75 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause75, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause76_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause76 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause76, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause77_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause77 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause77, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause78_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause78 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause78, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause79_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause79 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause79, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause80_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause80 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause80, abnormal, onAccess_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause81_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause81 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause81, abnormal, onAccess_attempts, onAccessRaw_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem cause82_attempts (cfg : Config) (f : RejectFacts) (u : UeMm) :
    (cause82 cfg f u).1.registrationAttempts ≤ u.registrationAttempts := by
  simp only [cause82, abnormal, onAccess_attempts, onAccessRaw_attempts]
  repeat' split
  all_goals simp [resetAttempts, nssaiDecision, cagUpdate]

theorem handle_attempts_le (cfg : Config) (u : UeMm) (c : Nat) (f : RejectFacts) :
    (handle cfg u c f).1.registrationAttempts ≤ u.registrationAttempts := by
  unfold handle
  split
  · simp [discarded]
  · split
    · simp
    · simp only []
      split <;> first
        | exact cause367_attempts _ _ _ _
        | (simp [abnormal]; done)
        | exact cause10_attempts _ _ _
        | exact cause11_attempts _ _ _
        | exact cause12_attempts _ _ _
        | exact cause13_attempts _ _ _
        | exact cause15_attempts _ _ _
        | exact cause22_attempts _ _ _
        | exact cause27_attempts _ _ _
        | exact cause31_attempts _ _ _
        | exact cause36_attempts _ _ _
        | exact cause62_attempts _ _ _
        | exact cause72_attempts _ _ _
        | exact cause73_attempts _ _ _
        | exact cause74_attempts _ _ _
        | exact cause75_attempts _ _ _
        | exact cause76_attempts _ _ _
        | exact cause77_attempts _ _ _
        | exact cause78_attempts _ _ _
        | exact cause79_attempts _ _ _
        | exact cause80_attempts _ _ _
        | exact cause81_attempts _ _ _
        | exact cause82_attempts _ _ _

/-- A reject never increases the registration attempt counter beyond 5. -/
theorem handle_attempts_le_five (cfg : Config) (u : UeMm) (c : Nat) (f : RejectFacts)
    (h : u.registrationAttempts ≤ 5) : (handle cfg u c f).1.registrationAttempts ≤ 5 :=
  Nat.le_trans (handle_attempts_le cfg u c f) h

/-- Every 5GMM cause that clause 5.5.1.2.5 does not list ("other values") is an
abnormal case d of clause 5.5.1.2.7: the UE context is unchanged, the only
actions are the storing of the forbidden TAIs of a satellite reject (stored
regardless of the cause), and the registration attempt counter is set to 5 only for the semantic
causes (#95, #96, #97, #99, #111) when configured and the request is not for
emergency services. -/
theorem handle_unlisted (cfg : Config) (u : UeMm) (c : Nat) (f : RejectFacts) (hc : c ∉ explicitCauses) :
    handle cfg u c f = (u, .abnormal (semanticCause c && cfg.counterToFive && !f.emergencyRequest), satelliteForbidden f) := by
  simp only [explicitCauses, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  obtain ⟨h3, h6, h7, h10, h11, h12, h13, h15, h22, h27, h31, h36, h62, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82⟩ := hc
  simp [handle, discards, clause5_3_20_2Applies, abnormal, satelliteForbidden, h3, h6, h7, h10, h11, h12, h13, h15, h22, h27, h31, h36, h62, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82]

/-- The outcome of an unlisted cause is `abnormal`. -/
theorem handle_unlisted_abnormal (cfg : Config) (u : UeMm) (c : Nat) (f : RejectFacts) (hc : c ∉ explicitCauses) :
    ∃ b, (handle cfg u c f).2.1 = .abnormal b := by
  rw [handle_unlisted cfg u c f hc]; exact ⟨_, rfl⟩

/-- Causes #3, #6 and #7 in a PLMN (not onboarding) with an integrity checked
message make the USIM invalid for 5GS services over both accesses, set the 5GS
update status to 5U3, delete the 5G-GUTI, and enter 5GMM-DEREGISTERED.NO-SUPI. -/
theorem cause367_plmn (cfg : Config) (f : RejectFacts) (u : UeMm) (b : Bool) (hn : u.net = .plmn)
    (hs : cfg.supportsOtherAccess = false) :
    let r := (cause367 cfg f u b).1
    r.usimValid3gpp = false ∧ r.usimValidNon3gpp = false
      ∧ (r.acc cfg.access).updateStatus = .roamingNotAllowed
      ∧ (r.acc cfg.access).guti = none
      ∧ (r.acc cfg.access).state = .deregistered .noSupi := by
  intro r
  have ho : onboarding u = false := by simp [onboarding, hn]
  have hr : r = (cause367 cfg f u b).1 := rfl
  have ha : cfg.access = .threeGpp ∨ cfg.access = .nonThreeGpp := by cases cfg.access <;> simp
  rcases ha with ha | ha <;>
  simp [hr, cause367, hn, ho, hs, otherToo, onAccess, UeMm.modAcc, UeMm.setAcc, UeMm.acc, ha, otherOf, set5U3, delAllIds, delGutiKsi, delTai, adapt, UeState.applicableTo] <;>
  repeat' split
  all_goals simp_all

/-- A discarded reject changes nothing. -/
theorem discards_unchanged (cfg : Config) (u : UeMm) (c : Nat) (f : RejectFacts) (h : discards f c = true) :
    handle cfg u c f = (u, .handled, [.discardMessage]) := by
  simp [handle, h, discarded]

/-- #22 with an integrity protected, usable T3346 value stops T3346, starts it
with that value, resets the registration attempt counter and enters
5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION on the access of the message. -/
theorem cause22_t3346 (cfg : Config) (f : RejectFacts) (u : UeMm) (n : Nat) (hn : n ≠ 0)
    (ht : f.t3346 = some (.ticks n)) (hi : f.integrityChecked = true) (hob : cfg.plmnSearchOnCause22Onboarding = false) :
    (cause22 cfg f u).2.1 = .handled ∧ UeAction.startT3346 (some n) ∈ (cause22 cfg f u).2.2
      ∧ (cause22 cfg f u).1.registrationAttempts = 0 := by
  simp [cause22, ht, hn, hi, hob, resetAttempts, onAccess_attempts]

/-- Without a usable T3346 value, #22 is abnormal. -/
theorem cause22_abnormal (cfg : Config) (f : RejectFacts) (u : UeMm) (ht : f.t3346 = none) :
    cause22 cfg f u = (u, .abnormal false, []) := by
  simp [cause22, ht, abnormal]

/-- The AMF rejects general congestion control with #22 and assigns T3346. -/
theorem plan_congestion (i : NetInput) (h : i.generalCongestion = true) (hl : i.localizedSnpn = false) :
    ∃ p, plan i = some p ∧ p.cause = 22 ∧ p.assignT3346 = true := by
  simp [plan, h, hl]

/-- Access technology utilization control is always sent integrity protected with
cause #15. -/
theorem plan_atc_integrity (i : NetInput) (hc : i.generalCongestion = false) (hn : i.nbN1OperatorBarring = false)
    (hr : i.ciotRedirect = false) (hs : i.noNetworkSlices = false) (ha : i.authenticatedIndicationNon3gpp = false)
    (hg : i.cagRestriction = false) (hl : i.locationNotAllowed = false) (hu : i.uavNotAllowed = false)
    (hd : i.disasterRoamingNotSupported = false) (h1 : i.n3iwfIncompatible = false)
    (h2 : i.tngfIncompatible = false) (hat : i.accessTechControl = true) :
    ∃ p, plan i = some p ∧ p.cause = 15 ∧ p.integrityProtected = true := by
  simp [plan, hc, hn, hr, hs, ha, hg, hl, hu, hd, h1, h2, hat]

/-- A #62 reject to a UE that set the ER-NSSAI bit carries the rejected S-NSSAIs,
all those of the requested NSSAI, in the Extended rejected NSSAI IE. -/
@[req "REQ-24501-5.5.1.2.5-009"]
theorem plan_rejected_nssai_extended (i : NetInput) (h : i.noNetworkSlices = true)
    (hc : i.generalCongestion = false) (hn : i.nbN1OperatorBarring = false) (hr : i.ciotRedirect = false)
    (hs : i.ueSupportsExtendedRejectedNssai = true) :
    ∃ p, plan i = some p ∧ p.cause = 62 ∧ p.allRequestedRejected = true ∧
      p.rejectedNssaiIe = some .extendedRejectedNssai := by
  simp [plan, nssaiIe, h, hc, hn, hr, hs]

/-- Otherwise they go in the Rejected NSSAI IE. -/
@[req "REQ-24501-5.5.1.2.5-010"]
theorem plan_rejected_nssai_plain (i : NetInput) (h : i.noNetworkSlices = true)
    (hc : i.generalCongestion = false) (hn : i.nbN1OperatorBarring = false) (hr : i.ciotRedirect = false)
    (hs : i.ueSupportsExtendedRejectedNssai = false) :
    ∃ p, plan i = some p ∧ p.cause = 62 ∧ p.allRequestedRejected = true ∧
      p.rejectedNssaiIe = some .rejectedNssai := by
  simp [plan, nssaiIe, h, hc, hn, hr, hs]

/-- No reject to a UE without extended CAG information list support uses the
Extended CAG information list IE. -/
@[req "REQ-24501-5.5.1.2.5-016"]
theorem plan_no_extended_cag_list (i : NetInput) (p : NetPlan) (hp : plan i = some p)
    (h : i.ueSupportsExtendedCag = false) : p.cagIe ≠ some .extendedCagInformationList := by
  have hc : ∀ inc prefer, cagIeFor inc false prefer ≠ some .extendedCagInformationList := by
    intro inc prefer
    cases inc <;> simp [cagIeFor]
  have key : (plan i).all (fun q => decide (q.cagIe ≠ some .extendedCagInformationList)) = true := by
    simp only [plan, h, apply_ite (Option.all _), Option.all_some]
    cases i.otherCause <;> simp [hc]
  rw [hp] at key
  simpa using key

end FiveGLean.TS24501.MM.Reg.Reject
