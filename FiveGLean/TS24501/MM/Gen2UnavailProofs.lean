/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2Unavail

/-!
# Properties of the unavailability period (clause 5.3.26)

* `amfStart_default`: without any start, the AMF takes the reception time.
* `sendTime_le`: the registration request is sent at most the stored offset before the
  time at which the UE loses coverage (when it does not underflow).
* `onReturn_timer_le`: the timer started on return is at most the stored offset.
* `onEvent_signal`: every listed event stops the timer, so signalling is allowed.
* `returnAction_noReport`: with EUPR "does not need to report" no registration.
* `activate_attempts`: activation resets both attempt counters.
* `activate_subset`: only the listed timers keep running.
* `onRegistrationDone_noStart`: the registered NO-CELL-AVAILABLE state without a start.
* `onRegistrationDone_start`: with a start the state is not changed yet.
* `onDeregistrationDone_state`: the AS layer is deactivated.
* `comeOut_as`: the AS layer is active again and a registration follows.
-/

namespace FiveGLean.TS24501.MM.Gen2.Unavail

open FiveGLean.Core FiveGLean.TS24501.MM

theorem amfStart_default (c : Bool) (r : Nat) : amfStart c none none r = r := by
  cases c <;> rfl

theorem amfStart_ue (o : Option Nat) (r s : Nat) : amfStart true (some s) o r = s := rfl

theorem sendTime_le (a s r : Nat) (t : Nat) (h : sendTime a (some s) r = some t) : t ≤ a := by
  simp [sendTime] at h
  omega

theorem sendTime_none (a r : Nat) : sendTime a none r = none := rfl

theorem onReturn_timer_le (s r : Nat) (u : UeDc) :
    ∃ t, (UeDc.onReturn (some s) r u).timer = some t ∧ t ≤ s := by
  refine ⟨r % (s + 1), rfl, ?_⟩
  have : r % (s + 1) < s + 1 := Nat.mod_lt r (Nat.succ_pos s)
  omega

theorem onReturn_state (s r : Nat) (u : UeDc) :
    (UeDc.onReturn (some s) r u).state = .registered .attemptingRegistrationUpdate := rfl

theorem onEvent_signal (e : StopEvent) (u : UeDc) : (u.onEvent e).maySignal = true := rfl

theorem returnAction_noReport (p t : Bool) :
    returnAction (some false) p t = some .chooseRegisteredSubstate := rfl

theorem returnAction_report (p : Bool) :
    returnAction none p true = if p then some .mobilityRegistrationUpdate else none := by
  cases p <;> rfl

theorem onExpiry_report (u : UeDc) : u.onExpiry (some true) = some .mobilityRegistrationUpdate := rfl

theorem activate_attempts (v : Bool) (s : Un) :
    (activate v s).ue.registrationAttempts = 0 ∧ (activate v s).ue.serviceRequestAttempts = 0 :=
  ⟨rfl, rfl⟩

theorem activate_subset (v : Bool) (s : Un) (t : String) (h : t ∈ (activate v s).running) :
    t ∈ s.running := by
  simp [activate] at h
  exact h.1

theorem activate_slice (s : Un) (t : String) (h : t ∈ (activate false s).running) : t ∈ keptTimers := by
  simp [activate] at h
  exact h.2

theorem onRegistrationDone_noStart (cfg : Config) (s : Un) :
    ((onRegistrationDone cfg false s).ue.tg.state = .registered .noCellAvailable) := by
  simp [onRegistrationDone, activate, setState, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

theorem onRegistrationDone_start (cfg : Config) (s : Un) :
    onRegistrationDone cfg true s = { s with phase := .startPending } := by
  simp [onRegistrationDone]

theorem onDeregistrationDone_as (s : Un) : (onDeregistrationDone s).asActive = false := rfl

theorem onDeregistrationDone_state (s : Un) :
    (onDeregistrationDone s).ue.tg.state = .deregistered .noCellAvailable := by
  simp [onDeregistrationDone, activate, setState, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

theorem comeOut_as (s : Un) : (comeOut s).1.asActive = true ∧ (comeOut s).2 = true := ⟨rfl, rfl⟩

theorem onLocalDereg_inactive (cfg : Config) (s : Un) (h : s.phase = .inactive) : onLocalDereg cfg s = s := by
  simp [onLocalDereg, h]

theorem mayStoreContext_dc : mayStoreContext true true true = false := rfl

theorem mobileReachable_ge (u n s d : Nat) : u ≤ mobileReachable u n s (some d) := by
  simp only [mobileReachable]
  exact Nat.le_max_left _ _

end FiveGLean.TS24501.MM.Gen2.Unavail
