/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer

/-!
# Invariants relating a protocol state to its running timers

"A procedure is in progress if and only if its guard timer runs" is the kind of
property that `TimedMachine.stable_of` cannot prove: during a tick, the timers
that reach zero are already stopped while the state does not know yet that they
expired. `TimedMachine.stable_of_running` handles this: the invariant speaks of
a set of running timers, and an expiry that is still pending counts as running.

The two obligations are stated on the handler alone:

* an input preserves the invariant, the running timers being updated by the
  timer commands of the reaction (`runsAfter`);
* the expiry of a timer that counts as running preserves it, that timer no
  longer counting as running before the commands are applied. The handler sees
  only the timers that really run, which are a subset of those that count.
-/

namespace FiveGLean.Core

variable {τ : Type}

/-- Does the command leave its timer running? -/
def TimerCmd.starts : TimerCmd τ → Bool
  | .start _ _ => true
  | .stop _ => false

section
variable [DecidableEq τ]

/-- The running timers after applying timer commands to the running set `V`. -/
def runsAfter (V : τ → Bool) (cs : List (TimerCmd τ)) : τ → Bool :=
  cs.foldl (fun W c u => if u = c.timer then c.starts else W u) V

@[simp] theorem runsAfter_nil (V : τ → Bool) : runsAfter V [] = V := rfl

@[simp] theorem runsAfter_cons (V : τ → Bool) (c : TimerCmd τ) (cs : List (TimerCmd τ)) :
    runsAfter V (c :: cs) = runsAfter (fun u => if u = c.timer then c.starts else V u) cs := rfl

theorem runsAfter_append (V : τ → Bool) (as bs : List (TimerCmd τ)) :
    runsAfter V (as ++ bs) = runsAfter (runsAfter V as) bs :=
  List.foldl_append ..

theorem runsAfter_of_not_mem (V : τ → Bool) (cs : List (TimerCmd τ)) (u : τ)
    (h : u ∉ cs.map TimerCmd.timer) : runsAfter V cs u = V u := by
  induction cs generalizing V with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [runsAfter_cons, ih _ h.2]
    simp [h.1]

theorem runsAfter_congr_of_mem (V W : τ → Bool) (cs : List (TimerCmd τ)) (u : τ)
    (h : u ∈ cs.map TimerCmd.timer) : runsAfter V cs u = runsAfter W cs u := by
  induction cs generalizing V W with
  | nil => simp at h
  | cons c cs ih =>
    rw [runsAfter_cons, runsAfter_cons]
    by_cases hu : u ∈ cs.map TimerCmd.timer
    · exact ih _ _ hu
    · rw [runsAfter_of_not_mem _ _ _ hu, runsAfter_of_not_mem _ _ _ hu]
      simp only [List.map_cons, List.mem_cons, hu, or_false] at h
      simp [h]

namespace Timers

theorem isRunning_apply (ts : Timers τ) (c : TimerCmd τ) :
    (ts.apply c).isRunning = fun u => if u = c.timer then c.starts else ts.isRunning u := by
  funext u
  cases c with
  | start t v =>
    show (if u = t then some v else ts.remaining u).isSome = if u = t then true else _
    split <;> rfl
  | stop t =>
    show (if u = t then none else ts.remaining u).isSome = if u = t then false else _
    split <;> rfl

theorem isRunning_applyAll (ts : Timers τ) (cs : List (TimerCmd τ)) :
    (ts.applyAll cs).isRunning = runsAfter ts.isRunning cs := by
  induction cs generalizing ts with
  | nil => rfl
  | cons c cs ih => rw [applyAll_cons, ih, runsAfter_cons, isRunning_apply]

theorem remaining_applyAll_of_not_mem (ts : Timers τ) (cs : List (TimerCmd τ)) (u : τ)
    (h : u ∉ cs.map TimerCmd.timer) : (ts.applyAll cs).remaining u = ts.remaining u := by
  induction cs generalizing ts with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [applyAll_cons, ih _ h.2]
    cases c <;> simp_all [TimerCmd.timer]

/-- A tick keeps a timer running or reports its expiry. -/
theorem isRunning_eq_tick [Enum τ] (ord : ExpiryOrder τ) (now : Nat) (ts : Timers τ) (u : τ) :
    ts.isRunning u =
      ((ts.tick ord now).1.isRunning u || decide (u ∈ (ts.tick ord now).2)) := by
  have hmem := mem_tick_fired ord now ts u
  simp only [isRunning, tick_remaining]
  cases h : ts.remaining u with
  | none => simp [h, firesNext] at hmem; simp [decr, hmem]
  | some r =>
    by_cases hr : r ≤ 1
    · simp [h, firesNext, hr] at hmem; simp [decr, hr, hmem]
    · simp [decr, hr]

end Timers

namespace TimedMachine

variable {σ ι ο : Type} [Enum τ] {m : TimedMachine σ ι ο τ} {I : σ → (τ → Bool) → Prop}

omit [Enum τ] in
/-- Handling pending expiries preserves the invariant, a pending expiry that is
not cancelled counting as a running timer. -/
theorem handleExpiriesAux_running
    (hex : ∀ (ctx : TCtx τ) s t (V : τ → Bool), I s V → V t = true →
      (∀ u, ctx.timers.isRunning u = true → V u = true) → ctx.timers.isRunning t = false →
      I (m.handle ctx s (.expiry t)).1
        (runsAfter (fun u => if u = t then false else V u) (m.handle ctx s (.expiry t)).2.1))
    (pending : List τ) :
    ∀ (cancelled : List τ) (s : TState σ τ), pending.Nodup →
      (∀ u ∈ pending, u ∉ cancelled → s.timers.remaining u = none) →
      I s.st (fun u => s.timers.isRunning u || decide (u ∈ pending ∧ u ∉ cancelled)) →
      I (m.handleExpiriesAux s cancelled pending).1.st
        (m.handleExpiriesAux s cancelled pending).1.timers.isRunning := by
  induction pending with
  | nil =>
    intro c s _ _ h
    simpa [handleExpiriesAux] using h
  | cons t ts ih =>
    intro c s hnd hstop h
    obtain ⟨htts, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [handleExpiriesAux]
    split
    · next htc =>
      refine ih c s hnd' (fun u hu hc => hstop u (List.mem_cons_of_mem _ hu) hc) ?_
      have : (fun u => s.timers.isRunning u || decide (u ∈ t :: ts ∧ u ∉ c)) =
          fun u => s.timers.isRunning u || decide (u ∈ ts ∧ u ∉ c) := by
        funext u
        by_cases hu : u = t
        · subst hu; simp [htc, htts]
        · simp [hu]
      rwa [this] at h
    · next htc =>
      have htnone : s.timers.remaining t = none := hstop t List.mem_cons_self htc
      have htrun : s.timers.isRunning t = false := by simp [Timers.isRunning, htnone]
      have step := hex ⟨s.timers, s.now⟩ s.st t _ h (by simp [htc])
        (fun u hu => by simp only at hu ⊢; simp [hu]) htrun
      refine ih _ _ hnd' ?_ ?_
      · intro u hu hc
        simp only [List.mem_append, not_or] at hc
        show (s.timers.applyAll (m.react s (.expiry t)).2.1).remaining u = none
        rw [Timers.remaining_applyAll_of_not_mem _ _ _ hc.2]
        exact hstop u (List.mem_cons_of_mem _ hu) hc.1
      · show I (m.react s (.expiry t)).1 _
        have key : (fun u => (m.handleEvent s (.expiry t)).1.timers.isRunning u ||
              decide (u ∈ ts ∧ u ∉ c ++ (m.react s (.expiry t)).2.1.map TimerCmd.timer)) =
            runsAfter (fun u => if u = t then false else
                (s.timers.isRunning u || decide (u ∈ t :: ts ∧ u ∉ c)))
              (m.react s (.expiry t)).2.1 := by
          funext u
          show ((s.timers.applyAll (m.react s (.expiry t)).2.1).isRunning u || _) = _
          rw [Timers.isRunning_applyAll]
          by_cases hu : u ∈ (m.react s (.expiry t)).2.1.map TimerCmd.timer
          · have hf : decide (u ∈ ts ∧ u ∉ c ++ (m.react s (.expiry t)).2.1.map TimerCmd.timer)
                = false := decide_eq_false fun h => h.2 (List.mem_append_right _ hu)
            rw [hf, Bool.or_false]
            exact runsAfter_congr_of_mem _ _ _ _ hu
          · rw [runsAfter_of_not_mem _ _ _ hu, runsAfter_of_not_mem _ _ _ hu]
            by_cases hut : u = t
            · subst hut; simp [htrun, htts]
            · simp [hut, hu]
        exact key ▸ step

/-- A relation between the protocol state and the running timers that every
input and every expiry preserves holds in every reachable state. -/
theorem stable_of_running (ord : ExpiryOrder τ)
    (hin : ∀ (ctx : TCtx τ) s i, I s ctx.timers.isRunning →
      I (m.handle ctx s (.input i)).1
        (runsAfter ctx.timers.isRunning (m.handle ctx s (.input i)).2.1))
    (hex : ∀ (ctx : TCtx τ) s t (V : τ → Bool), I s V → V t = true →
      (∀ u, ctx.timers.isRunning u = true → V u = true) → ctx.timers.isRunning t = false →
      I (m.handle ctx s (.expiry t)).1
        (runsAfter (fun u => if u = t then false else V u) (m.handle ctx s (.expiry t)).2.1)) :
    (m.toMachine ord).Stable (fun s => I s.st s.timers.isRunning) := by
  intro s i hs
  cases i with
  | input x =>
    show I _ (s.timers.applyAll _).isRunning
    rw [Timers.isRunning_applyAll]
    exact hin ⟨s.timers, s.now⟩ s.st x hs
  | tick =>
    refine handleExpiriesAux_running hex _ [] _ (Timers.tick_fired_nodup _ _ _)
      (fun u hu _ => Timers.tick_fired_stopped _ _ _ _ hu) ?_
    have : (fun u => (s.timers.tick ord s.now).1.isRunning u ||
        decide (u ∈ (s.timers.tick ord s.now).2 ∧ u ∉ ([] : List τ))) = s.timers.isRunning := by
      funext u
      rw [Timers.isRunning_eq_tick ord s.now s.timers u]
      simp
    exact this.symm ▸ hs

end TimedMachine

end

end FiveGLean.Core
