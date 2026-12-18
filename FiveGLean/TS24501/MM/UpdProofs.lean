/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdCore
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Termination of the registration procedure for mobility and periodic registration update

* `attempts_le_five`, `attempts_run`: the registration attempt counter never
  exceeds 5, in every reachable state.
* `send_spec`: a REGISTRATION REQUEST is always sent with T3510 started and the
  UE in 5GMM-REGISTERED-INITIATED.
* `fail_t3511`: T3511 is started only while the counter is below 5.
* `t3510_ends_attempt`: the expiry of T3510 ends the attempt (or restarts it
  with T3510 when T3502 is zero).
-/

namespace FiveGLean.TS24501.MM.Upd

open FiveGLean.Core FiveGLean.TS24501.Security

theorem send_attempts (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) :
    (send cfg u r q).1.2.attempts = r.attempts := rfl

theorem fail_attempts (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) (b : Bool)
    (t1 t2 : Option Nat) (h : r.attempts ≤ 5) : (fail cfg u r q b t1 t2).1.2.attempts ≤ 5 := by
  unfold fail
  dsimp only
  split <;> (repeat' split) <;> simp_all [send] <;> omega

/-- The registration attempt counter never exceeds 5. -/
theorem attempts_le_five (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × UpdUe)
    (e : TEvent (Dl ⊕ UeIn) UeTimer) (hs : s.2.attempts ≤ 5) :
    (ueHandle cfg tc s e).1.2.attempts ≤ 5 := by
  unfold ueHandle
  split <;> (repeat' split) <;> (try dsimp only) <;>
    first
    | exact hs
    | exact fail_attempts _ _ _ _ _ _ _ hs
    | (split <;> simp [send, hs])
    | exact fail_attempts _ _ _ _ _ _ _ (by simp_all)
    | exact fail_attempts _ _ _ _ _ _ _ (by split <;> simp_all)
    | simp [send]
    | simp [resend, send]
    | simp_all [send, resend]
    | (have := fail_attempts cfg s.1 s.2 (by assumption) true none none hs; simp_all)

theorem attempts_run (cfg : Config) (u0 : UeMm) (ord : ExpiryOrder UeTimer)
    (is : List (TInput (Dl ⊕ UeIn))) :
    (((ue cfg u0).toMachine ord).run ((ue cfg u0).toMachine ord).init is).1.st.2.attempts ≤ 5 :=
  TimedMachine.invariant_of_handle (P := fun s => s.2.attempts ≤ 5)
    (fun tc s e hs => attempts_le_five cfg tc s e hs) (by simp [ue]) ord is

/-- A REGISTRATION REQUEST is sent with T3510 started, in
5GMM-REGISTERED-INITIATED. -/
theorem send_spec (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) :
    let x := send cfg u r q
    state cfg x.1.1 = .registeredInitiated ∧ x.1.2.ongoing = some q ∧
      TimerCmd.start .t3510 (cfg.timers .t3510) ∈ x.2.1 := by
  simp [send, state, setState, UeMm.modAcc, UeMm.acc_setAcc]

/-- T3511 is started only with the counter below 5. -/
theorem fail_t3511 (cfg : Config) (u : UeMm) (r : UpdUe) (q : Req) (b : Bool) (t1 t2 : Option Nat)
    (v : Nat) (h : TimerCmd.start .t3511 v ∈ (fail cfg u r q b t1 t2).2.1) :
    (fail cfg u r q b t1 t2).1.2.attempts < 5 := by
  unfold fail at h ⊢
  dsimp only at h ⊢
  generalize (if (b && q.counted && decide (r.attempts < 5)) = true then r.attempts + 1 else r.attempts) = n at h ⊢
  by_cases h5 : n < 5
  · simp only [h5, ite_true]
    split <;> exact h5
  · simp only [h5, ite_false] at h ⊢
    (repeat' split) <;> first
      | (dsimp only; rw [send_attempts]; decide)
      | (simp only [send_attempts]; decide)
      | simp_all
      | simp [send]

/-- The expiry of T3510 during an attempt ends it, or restarts it at once with
T3510 started (T3502 value zero). -/
theorem t3510_ends_attempt (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × UpdUe) (q : Req)
    (h : s.2.ongoing = some q) :
    let x := ueHandle cfg tc s (.expiry .t3510)
    x.1.2.ongoing = none ∨ (x.1.2.ongoing = some q ∧ TimerCmd.start .t3510 (cfg.timers .t3510) ∈ x.2.1) := by
  simp only [ueHandle, h]
  split
  · simp
  · unfold fail
    dsimp only
    split <;> (repeat' split) <;> simp_all [send]

end FiveGLean.TS24501.MM.Upd
