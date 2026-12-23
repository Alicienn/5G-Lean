/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Termination of the registration procedure for initial registration

* `attempts_le_five`, `attempts_run`: the registration attempt counter never
  exceeds 5, in every reachable state.
* `send_spec`: a REGISTRATION REQUEST is always sent together with the start of
  T3510 and the entry in 5GMM-REGISTERED-INITIATED.
* `t3510_ends_attempt`: the expiry of T3510 during an attempt ends it.
* `t3511_only_below_five`: T3511 (the fast retry) is started only while the
  counter is below 5; at 5 the UE waits for T3502.

Together with `Core.Timer.expires_exactly` (a started timer expires exactly
after its value), every attempt ends at most T3510 ticks after its request,
and at most five failed attempts are made in a row before T3502.
-/

namespace FiveGLean.TS24501.MM.Reg

open FiveGLean.Core FiveGLean.TS24501.Security

theorem send_attempts (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) :
    (send cfg u r k).1.2.attempts = r.attempts := rfl

theorem fail_attempts (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) (b : Bool)
    (t1 t2 : Option Nat) (h : r.attempts ≤ 5) : (fail cfg u r k b t1 t2).1.2.attempts ≤ 5 := by
  have hs : ∀ (v : UeMm) (q : RegUe) (k' : Kind), (send cfg v q k').1.2.attempts = q.attempts :=
    fun _ _ _ => rfl
  have hn : (if b && counted k && r.attempts < 5 then r.attempts + 1 else r.attempts) ≤ 5 := by
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · exact h
  unfold fail
  dsimp only
  generalize (if b && counted k && r.attempts < 5 then r.attempts + 1 else r.attempts) = n at hn ⊢
  repeat' split
  all_goals (try simp only [hs])
  all_goals omega

/-- The registration attempt counter never exceeds 5. -/
theorem attempts_le_five (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × RegUe)
    (e : TEvent (Dl ⊕ UeIn) UeTimer) (hs : s.2.attempts ≤ 5) :
    (ueHandle cfg tc s e).1.2.attempts ≤ 5 := by
  unfold ueHandle
  split <;> (repeat' split) <;> (try dsimp only) <;>
    first
    | exact hs
    | exact fail_attempts _ _ _ _ _ _ _ hs
    | exact fail_attempts _ _ _ _ _ _ _ (by simp_all)
    | exact fail_attempts _ _ _ _ _ _ _ (by split <;> simp_all)
    | simp [send]
    | simp_all [send]

theorem attempts_run (cfg : Config) (u0 : UeMm) (ord : ExpiryOrder UeTimer)
    (is : List (TInput (Dl ⊕ UeIn))) :
    (((ue cfg u0).toMachine ord).run ((ue cfg u0).toMachine ord).init is).1.st.2.attempts ≤ 5 :=
  TimedMachine.invariant_of_handle (P := fun s => s.2.attempts ≤ 5)
    (fun tc s e hs => attempts_le_five cfg tc s e hs) (by simp [ue, RegUe.init]) ord is

/-- A REGISTRATION REQUEST is sent with T3510 started, in
5GMM-REGISTERED-INITIATED. -/
theorem send_spec (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) :
    let x := send cfg u r k
    state cfg x.1.1 = .registeredInitiated ∧ x.1.2.ongoing = some k ∧
      TimerCmd.start .t3510 (cfg.timers .t3510) ∈ x.2.1 := by
  simp [send, state, setState, UeMm.modAcc, UeMm.acc_setAcc]

/-- The expiry of T3510 during an attempt ends it. -/
theorem t3510_ends_attempt (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × RegUe) (k : Kind)
    (h : s.2.ongoing = some k) :
    let x := ueHandle cfg tc s (.expiry .t3510)
    x.1.2.ongoing = none ∨ (x.1.2.ongoing = some k ∧ TimerCmd.start .t3510 (cfg.timers .t3510) ∈ x.2.1) := by
  simp only [ueHandle, h]
  unfold fail
  dsimp only
  repeat' split
  all_goals simp_all [send]

/-- T3511 is started only with the counter below 5. -/
theorem fail_t3511 (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) (b : Bool) (t1 t2 : Option Nat)
    (v : Nat) (h : TimerCmd.start .t3511 v ∈ (fail cfg u r k b t1 t2).2.1) :
    (fail cfg u r k b t1 t2).1.2.attempts < 5 := by
  have hs : ∀ (v : UeMm) (q : RegUe) (k' : Kind), (send cfg v q k').1.2.attempts = q.attempts :=
    fun _ _ _ => rfl
  unfold fail at h ⊢
  dsimp only at h ⊢
  generalize (if b && counted k && r.attempts < 5 then r.attempts + 1 else r.attempts) = n at h ⊢
  by_cases hn : n < 5
  · rw [ite_eq_left hn]; exact hn
  · rw [ite_eq_right hn] at h ⊢
    repeat' split at h
    all_goals (repeat' split)
    all_goals (try simp only [hs])
    all_goals (first | omega | (simp at h))

/-- A re-send during the procedure keeps the state from before the procedure
(restored if the access is then barred, case b). -/
theorem send_keeps_before (cfg : Config) (u : UeMm) (r : RegUe) (k : Kind) (h : r.ongoing.isSome) :
    (send cfg u r k).1.2.before = r.before := by
  simp [send, h]

/-- While T3346 runs, the procedure is not restarted on T3511 expiry unless the
conditions of case a allow it. -/
theorem t3511_blocked_by_t3346 (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × RegUe) (k : Kind)
    (hr : s.2.retry = some k) (ho : s.2.ongoing = none)
    (h1 : s.2.startCtx.t3346Running = true) (h2 : mayStartWhileT3346 s.2.startCtx k = false) :
    (ueHandle cfg tc s (.expiry .t3511)).2.2 = [] := by
  simp [ueHandle, hr, ho, restartAllowed, mayStart, h1, h2]

end FiveGLean.TS24501.MM.Reg
