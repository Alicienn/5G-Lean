/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.StateBehaviour

/-!
# Key "shall not" guards of the 5GMM state behaviour

* No user data in ATTEMPTING-REGISTRATION-UPDATE and UPDATE-NEEDED.
* The periodic registration update is never initiated over non-3GPP access in
  NORMAL-SERVICE.
* In ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access, de-registration
  signalling needs T3346 to run.
* An initial registration on entering a new network is not started while T3346
  runs for an equivalent network.
* In UPDATE-NEEDED only registration update, de-registration and a service
  request answering paging are initiated.
* eCALL-INACTIVE is left only on the listed events.
-/

namespace FiveGLean.TS24501.MM.Behaviour

open FiveGLean.TS24501.MM

theorem noData_attempting : userDataAllowed (.registered .attemptingRegistrationUpdate) = false :=
  rfl

theorem noData_updateNeeded : userDataAllowed (.registered .updateNeeded) = false := rfl

theorem periodic_not_non3gpp (e : Env) :
    regNormalService .nonThreeGpp e (.mobilityOrPeriodicUpdateDue true) = [] := rfl

theorem periodic_3gpp (e : Env) :
    regNormalService .threeGpp e (.mobilityOrPeriodicUpdateDue true) = [Reaction.shall .mobilityRegistration] :=
  rfl

theorem dereg_non3gpp_needs_t3346 (e : Env) (n : Bool) (h : e.t3346Running = false) :
    regAttemptingNon3gpp e (.upperLayerDeregistration n) = [] := by
  simp [regAttemptingNon3gpp, h, whenDo]

theorem newNetwork_blocked_t3346 (a : Access) (e : Env) (h1 : e.t3346Running = true)
    (h2 : e.equivalentToT3346Net = true) :
    deregAttempting a e .enterNewNetwork = [] := by
  simp [deregAttempting, Env.newNetworkBlocked, h1, h2, whenDo]

theorem updateNeeded_no_initial (a : Access) (m p : Bool) :
    (UeState.registered .updateNeeded).mayInitiateRefined a m p .initialRegistration = false := rfl

theorem updateNeeded_service_iff (a : Access) (m p : Bool) :
    (UeState.registered .updateNeeded).mayInitiateRefined a m p .serviceRequest = p := rfl

theorem eCallExit_only (x : EcallExit) (h : eCallInactiveExit x = none) : x = .other := by
  cases x <;> simp_all [eCallInactiveExit]

theorem tai_change_needs_idle_t3346 (e : Env) (h : e.taiChangeAllowed = true) :
    e.t3346Running = false := by
  simp only [Env.taiChangeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1

theorem notUpdated_registers (a : Access) (e : Env) (h : e.notUpdatedIdle = true) :
    regAttempting a e .updateStatusCheck ≠ [] ∧
      deregAttempting a e .updateStatusCheck ≠ [] := by
  cases a <;> simp [regAttempting, regAttempting3gpp, regAttemptingNon3gpp, deregAttempting, h,
    whenDo, sh]

theorem afterN1Registration_resets (b : Bool) :
    (afterN1Registration b).resetRegistrationAttempts = true ∧
      (afterN1Registration b).resetEpsAttempts = true := ⟨rfl, rfl⟩

theorem iscN1ToS1_attach_only_without_pdu (d : DeregSub) :
    (iscN1ToS1 false false d).next = some .epsAttach := rfl

theorem iscN1ToS1_tau (b : Bool) (d : DeregSub) : (iscN1ToS1 true b d).next = some .trackingAreaUpdating := rfl

theorem eCall_only_wins (s : Selection) (h : s.cellSelected = true) (h2 : s.eCallOnly = true) :
    afterPlmnSearchSubstate s = .eCallInactive := by
  simp [afterPlmnSearchSubstate, h, h2]

theorem afterN1Registration_common (b : Bool) :
    commonRegistrationHolds true true true (afterN1Registration b).ue (afterN1Registration b).emm = true := by
  cases b <;> rfl

theorem afterS1Success_common :
    commonRegistrationHolds true true true afterS1Success.ue afterS1Success.emm = true := rfl

theorem iscN1ToS1_common (a b : Bool) (d : DeregSub) :
    commonRegistrationHolds true true true (iscN1ToS1 a b d).ue (iscN1ToS1 a b d).emm = true := by
  cases a <;> cases b <;> rfl

end FiveGLean.TS24501.MM.Behaviour
