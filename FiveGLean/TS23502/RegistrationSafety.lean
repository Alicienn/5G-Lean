/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Registration

/-!
# TS 23.502 clause 4.2.2.2.2: safety properties of a registration run

Properties of `runGeneralRegistration` that hold for every configuration, subscription and
request:

* the UE and the AMF agree on the RM state of the access after any number of registrations,
  accepted or rejected, if they agreed before;
* a registration never changes the RM state of the other access;
* every S-NSSAI of the Allowed NSSAI is subscribed, available in the Tracking Area and, when
  subject to NSSAA, already authorised;
* an Emergency Registration of an unauthenticated UE is not refused for lack of
  subscription or because of location restrictions, and does not reach the UDM.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## The AMF outcome -/

theorem regAmfStep_accept {cfg : RegAmfConfig} {s s' : RegAmfState} {n2 : RegN2Params}
    {req : RegRequest} {sub : RegSubscriptionData} {acc : RegAccept}
    (h : regAmfStep cfg s n2 req sub = (s', .accept acc)) :
    amfRejectReason cfg s n2 req sub = none ∧ (amfBuildAccept cfg s n2 req sub) = (s', acc) := by
  unfold regAmfStep at h
  cases hpre : amfRejectReason cfg s n2 req sub with
  | some r => simp [hpre] at h
  | none =>
    simp only [hpre, Prod.mk.injEq, RegOutcome.accept.injEq] at h
    exact ⟨rfl, Prod.ext h.1 h.2⟩

theorem regAmfStep_reject_rm {cfg : RegAmfConfig} {s s' : RegAmfState} {n2 : RegN2Params}
    {req : RegRequest} {sub : RegSubscriptionData} {rej : RegReject}
    (h : regAmfStep cfg s n2 req sub = (s', .reject rej)) :
    s'.rm = amfRmStep s.rm .registrationReject := by
  unfold regAmfStep at h
  cases hpre : amfRejectReason cfg s n2 req sub with
  | none => simp [hpre] at h
  | some r =>
    simp only [hpre, Prod.mk.injEq] at h
    rw [← h.1]

theorem amfRmStep_accept_state (s : AmfRmState) :
    (amfRmStep s .registrationAccept).state = .registered := by
  cases s with
  | mk st valid retained periodic mobile implicit => cases st <;> rfl

theorem amfRmStep_reject_state (s : AmfRmState) :
    (amfRmStep s .registrationReject).state = .deregistered := by
  cases s with
  | mk st valid retained periodic mobile implicit => cases st <;> rfl

/-! ## The UE outcome -/

theorem DualRmState.get_set_same (s : DualRmState) (a : Access) (v : RmState) :
    (s.set a v).get a = v := by
  cases a <;> rfl

theorem DualRmState.get_set_other (s : DualRmState) (a b : Access) (v : RmState)
    (h : a ≠ b) : (s.set a v).get b = s.get b := by
  cases a <;> cases b <;> simp_all [DualRmState.set, DualRmState.get]

theorem ueApplyRegAccept_rm_eq (s : RegUeState) (acc : RegAccept) :
    (ueApplyRegAccept s acc).rm =
      if s.rm.get acc.access == .deregistered then s.rm.set acc.access .registered else s.rm := by
  unfold ueApplyRegAccept
  cases h : s.rm.get acc.access <;> simp [ueRmStep]

theorem ueApplyRegAccept_get (s : RegUeState) (acc : RegAccept) :
    (ueApplyRegAccept s acc).rm.get acc.access = .registered := by
  rw [ueApplyRegAccept_rm_eq]
  cases h : s.rm.get acc.access <;> simp [h, DualRmState.get_set_same]

theorem ueApplyRegReject_get (s : RegUeState) (a : Access) (rej : RegReject) :
    (ueApplyRegReject s a rej).rm.get a = .deregistered := by
  unfold ueApplyRegReject
  cases h : s.rm.get a <;> simp [DualRmState.get_set_same, ueRmStep]

/-! ## One run -/

/-- After a registration run, accepted or rejected, the UE and the AMF have the same RM
state for the access, provided they had it before. -/
@[req "REQ-23502-4.2.2.2.2-058"]
theorem runGeneralRegistration_rm_consistent (cfg : RegAmfConfig) (inp : RegUeBuildInput)
    (tais : List TrackingArea) (cell : Nat) (sub : RegSubscriptionData) (sys : RegSystemState) :
    (runGeneralRegistration cfg inp tais cell sub sys).1.ue.rm.get cfg.access =
      (runGeneralRegistration cfg inp tais cell sub sys).1.amf.rm.state := by
  unfold runGeneralRegistration
  generalize hb : ueBuildRegRequest sys.ue inp = b
  obtain ⟨an, req⟩ := b
  dsimp only
  generalize hr : regAmfStep cfg sys.amf (ranBuildN2Params an tais cell) req sub = r
  obtain ⟨amf', out⟩ := r
  cases out with
  | accept acc =>
    obtain ⟨_, hbuild⟩ := regAmfStep_accept hr
    have hacc : acc.access = cfg.access := by
      rw [← (Prod.mk.inj hbuild).2]
    have hrm : amf'.rm = amfRmStep sys.amf.rm .registrationAccept := by
      rw [← (Prod.mk.inj hbuild).1]
    dsimp only
    rw [hrm, amfRmStep_accept_state, ← hacc, ueApplyRegAccept_get]
  | reject rej =>
    dsimp only
    rw [regAmfStep_reject_rm hr, amfRmStep_reject_state, ueApplyRegReject_get]

/-- A registration run never changes the UE RM state of the other access type. -/
@[req "REQ-23501-5.3.2.4-011"]
theorem runGeneralRegistration_other_access (cfg : RegAmfConfig) (inp : RegUeBuildInput)
    (tais : List TrackingArea) (cell : Nat) (sub : RegSubscriptionData) (sys : RegSystemState)
    (a : Access) (ha : cfg.access ≠ a) :
    (runGeneralRegistration cfg inp tais cell sub sys).1.ue.rm.get a = sys.ue.rm.get a := by
  unfold runGeneralRegistration
  generalize hb : ueBuildRegRequest sys.ue inp = b
  obtain ⟨an, req⟩ := b
  dsimp only
  generalize hr : regAmfStep cfg sys.amf (ranBuildN2Params an tais cell) req sub = r
  obtain ⟨amf', out⟩ := r
  cases out with
  | accept acc =>
    obtain ⟨_, hbuild⟩ := regAmfStep_accept hr
    have hacc : acc.access = cfg.access := by
      rw [← (Prod.mk.inj hbuild).2]
    dsimp only
    rw [ueApplyRegAccept_rm_eq, hacc]
    split
    · exact DualRmState.get_set_other _ _ _ _ ha
    · rfl
  | reject rej =>
    dsimp only
    unfold ueApplyRegReject
    exact DualRmState.get_set_other _ _ _ _ ha

/-! ## Any number of runs -/

/-- Inputs of one registration attempt over the access of the AMF. -/
structure RegAttempt where
  inp : RegUeBuildInput
  tais : List TrackingArea
  cell : Nat
  sub : RegSubscriptionData

/-- Run a sequence of registration attempts, carrying the system state along. -/
def runAttempts (cfg : RegAmfConfig) (sys : RegSystemState) : List RegAttempt → RegSystemState
  | [] => sys
  | a :: rest =>
    runAttempts cfg (runGeneralRegistration cfg a.inp a.tais a.cell a.sub sys).1 rest

/-- No sequence of accepted and rejected registrations can make the UE and the AMF disagree
on the RM state. -/
theorem runAttempts_rm_consistent (cfg : RegAmfConfig) (attempts : List RegAttempt)
    (sys : RegSystemState) (h : sys.ue.rm.get cfg.access = sys.amf.rm.state) :
    (runAttempts cfg sys attempts).ue.rm.get cfg.access =
      (runAttempts cfg sys attempts).amf.rm.state := by
  induction attempts generalizing sys with
  | nil => exact h
  | cons a rest ih =>
    exact ih _ (runGeneralRegistration_rm_consistent cfg a.inp a.tais a.cell a.sub sys)

/-! ## Network slice admission -/

theorem amfPartitionNssai_allowed {cfg : RegAmfConfig} {req : RegRequest}
    {sub : RegSubscriptionData} {l : List RegSnssai} {s : RegSnssai}
    (h : s ∈ (amfPartitionNssai cfg req sub l).1) :
    amfSliceVerdict cfg req sub s = .allowed :=
  eq_of_beq (List.mem_filter.mp h).2

theorem amfSliceVerdict_allowed {cfg : RegAmfConfig} {req : RegRequest}
    {sub : RegSubscriptionData} {s : RegSnssai}
    (h : amfSliceVerdict cfg req sub s = .allowed) :
    s ∈ sub.subscribedSnssais ∧ s ∈ cfg.availableSnssaisInTa ∧
      (s ∈ sub.nssaaRequiredSnssais → s ∈ cfg.nssaaSucceededSnssais) := by
  unfold amfSliceVerdict at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · split at h <;> cases h
      · rename_i h3
        refine ⟨by simpa using h1, by simpa using h2, fun hr => ?_⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true',
          not_and, Bool.not_eq_false] at h3
        exact h3 hr

/-- Every S-NSSAI of the Allowed NSSAI is subscribed, available in the Tracking Area and, if
it is subject to NSSAA, already authorised. -/
@[req "REQ-23502-4.2.2.2.2-098"]
theorem amfEvaluateNssai_allowed_sound (cfg : RegAmfConfig) (req : RegRequest)
    (sub : RegSubscriptionData) (s : RegSnssai) (h : s ∈ (amfEvaluateNssai cfg req sub).1) :
    s ∈ sub.subscribedSnssais ∧ s ∈ cfg.availableSnssaisInTa ∧
      (s ∈ sub.nssaaRequiredSnssais → s ∈ cfg.nssaaSucceededSnssais) := by
  apply amfSliceVerdict_allowed (req := req)
  unfold amfEvaluateNssai at h
  dsimp only at h
  split at h
  · exact amfPartitionNssai_allowed h
  · exact amfPartitionNssai_allowed h

/-- An S-NSSAI is never both Allowed and Pending. -/
theorem amfEvaluateNssai_allowed_not_pending (cfg : RegAmfConfig) (req : RegRequest)
    (sub : RegSubscriptionData) (s : RegSnssai) (h : s ∈ (amfEvaluateNssai cfg req sub).1) :
    s ∉ (amfEvaluateNssai cfg req sub).2.1 := by
  intro hp
  unfold amfEvaluateNssai at h hp
  dsimp only at h hp
  split at h <;> rename_i hc <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at hp <;>
  · have h1 := amfPartitionNssai_allowed h
    have h2 := eq_of_beq (List.mem_filter.mp hp).2
    rw [h1] at h2
    cases h2

/-! ## Emergency Registration -/

/-- An Emergency Registration of a UE that the network accepts unauthenticated is not
rejected, whatever its subscription, its location restrictions and the result of
authentication, unless the network behaviour is incompatible or it is steered to EPS. -/
@[req "REQ-23502-4.2.2.2.2-052" "REQ-23502-4.2.2.2.2-081"]
theorem emergency_registration_accepted (cfg : RegAmfConfig) (s : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData)
    (hem : req.regType = .emergency) (hsup : cfg.supportEmergencyUnauth = true)
    (hb : req.preferredNetworkBehaviour = none) (hst : cfg.steerToEps = false) :
    amfRejectReason cfg s n2 req sub = none := by
  unfold amfRejectReason
  simp [hb, hem, amfCheckSteerToEps, hst, RegType.isDisaster, amfAuthDecision,
    amfEmergencyAuthBypass, hsup]

/-- The AMF does not register with the UDM a UE that it accepted for emergency services
without authenticating it. -/
@[req "REQ-23502-4.2.2.2.2-080"]
theorem emergency_unauth_accept_no_udm (cfg : RegAmfConfig) (s s' : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData) (acc : RegAccept)
    (hem : req.regType = .emergency) (hsup : cfg.supportEmergencyUnauth = true)
    (h : regAmfStep cfg s n2 req sub = (s', .accept acc)) :
    s'.udmRegistered = false := by
  obtain ⟨_, hbuild⟩ := regAmfStep_accept h
  rw [← (Prod.mk.inj hbuild).1]
  change amfShouldRegisterWithUdm req (amfUeAuthenticated cfg req _) cfg.amfChanged = false
  have hu : ∀ e, amfUeAuthenticated cfg req e = false := by
    intro e
    simp [amfUeAuthenticated, amfEmergencyAuthBypass, hem, hsup]
  rw [hu]
  exact emergency_unauth_no_udm req cfg.amfChanged hem

end FiveGLean.TS23502
