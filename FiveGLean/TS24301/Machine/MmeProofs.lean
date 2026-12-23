/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Machine.Mme

/-!
# Invariants of the MME machine

For every timer configuration, order of simultaneous expiries and sequence of inputs:

* `mme_timers_exact`: the running timers are exactly those of `mmeTimers`, so every procedure in
  progress has its retransmission timer armed and no timer outlives its procedure;
* `mme_inv`: the bearer contexts are well formed, there is no bearer context or ESM procedure in
  EMM-DEREGISTERED, and the retransmission counters never exceed four.
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Core

namespace Mme

variable (cfg : TimerConfig MmeT)

def Consistent (s : MmeState) (r : MmeRes) : Prop :=
  runsAfter (mmeTimers s) r.2.1 = mmeTimers r.1

theorem cons_noChange (s : MmeState) : Consistent s (noChange s) := rfl

/-- Close a consistency goal by evaluating the commands on each timer. -/
macro "timers" h:term : tactic =>
  `(tactic| (unfold Consistent; funext u; cases u <;>
    simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, stopEmm, stopEsm, $h:term]))

theorem cons_deregister (s s₀ : MmeState) (o) : Consistent s₀ (deregister s o) := by
  unfold Consistent deregister
  funext u
  cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, stopEmm, stopEsm]

theorem cons_backToRegistered {s s₀ : MmeState} (o) (h : s₀.esm = s.esm) :
    Consistent s₀ (backToRegistered s o) := by
  unfold Consistent backToRegistered
  funext u
  cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, stopEmm, h]

theorem cons_startAuth {s s₀ : MmeState} (info : Nat) (k : Bool) (h : s₀.esm = s.esm) :
    Consistent s₀ (startAuth cfg s info k) := by
  unfold Consistent startAuth
  funext u
  cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, stopEmm, h]

theorem cons_restartAttach (s s₀ : MmeState) (info : Nat) :
    Consistent s₀ (restartAttach cfg s info) := by
  unfold Consistent restartAttach startAuth
  funext u
  cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, stopEmm, stopEsm]

theorem cons_abortAttach (s : MmeState) : Consistent s (abortAttach s) := by
  unfold abortAttach
  split
  · exact cons_backToRegistered _ rfl
  · exact cons_deregister _ _ _

theorem cons_sendAttachAccept (s s₀ : MmeState) (e : Nat) :
    Consistent s₀ (sendAttachAccept cfg s e) := by
  unfold Consistent sendAttachAccept
  funext u
  cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, stopEmm, stopEsm]

theorem cons_onAttachRequest (s : MmeState) (i : Nat) :
    Consistent s (onAttachRequest cfg s i) := by
  unfold onAttachRequest
  split
  · exact cons_startAuth cfg _ _ rfl
  all_goals
    first
      | unfold attachRequestWhileDeciding
      | unfold attachRequestWhileWaiting
      | unfold attachRequestWhileDetaching
      | skip
  all_goals (repeat' split)
  all_goals first
    | exact cons_noChange _
    | exact cons_startAuth cfg _ _ rfl
    | exact cons_restartAttach cfg _ _ _
    | (next h _ => timers h)
    | (next h => timers h)

theorem cons_onTauRequest (s : MmeState) (i : Nat) :
    Consistent s (onTauRequest cfg s i) := by
  unfold onTauRequest tauWhileAttachWaiting tauWhileSecuring tauWhileTauDeciding
    tauWhileTauWaiting tauWhileDetaching
  split <;> (repeat' split)
  all_goals first
    | exact cons_noChange _
    | exact cons_deregister _ _ _
    | rfl
    | (next h _ => timers h)
    | (next h => timers h)

theorem cons_onDetachNoSwitchOff (s : MmeState) : Consistent s (onDetachNoSwitchOff s) := by
  unfold onDetachNoSwitchOff
  split
  all_goals first
    | exact cons_deregister _ _ _
    | rfl

theorem cons_onServiceRequest (s : MmeState) : Consistent s (onServiceRequest s) := by
  unfold onServiceRequest
  split <;> (repeat' split) <;> rfl

theorem cons_onUl (s : MmeState) (m : Ul) : Consistent s (onUl cfg s m) := by
  cases m with
  | attachRequest i => exact cons_onAttachRequest cfg s i
  | attachComplete e =>
    simp only [onUl, onAttachComplete]
    split
    · exact cons_backToRegistered _ rfl
    · exact cons_noChange s
  | tauRequest i => exact cons_onTauRequest cfg s i
  | tauComplete =>
    simp only [onUl, onTauComplete]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_backToRegistered _ rfl
  | serviceRequest => exact cons_onServiceRequest s
  | detachRequest b =>
    cases b
    · exact cons_onDetachNoSwitchOff s
    · exact cons_deregister _ _ _
  | detachAccept =>
    simp only [onUl, onDetachAccept]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_backToRegistered _ rfl
  | authResponse =>
    simp only [onUl, onAuthResponse]
    split
    · next h => timers h
    · exact cons_noChange s
  | authFailure c =>
    simp only [onUl, onAuthFailure]
    split
    · next h => timers h
    · exact cons_noChange s
  | securityModeComplete =>
    simp only [onUl, onSecurityModeComplete]
    split
    · next h =>
      split
      all_goals timers h
    · exact cons_noChange s
  | activateAccept e =>
    simp only [onUl, onActivateAccept]
    split
    · next b h =>
      split
      · split
        all_goals timers h
      · exact cons_noChange s
    · exact cons_noChange s
  | activateReject e c =>
    simp only [onUl, onActivateReject]
    split
    · next b h =>
      split
      · timers h
      · exact cons_noChange s
    · exact cons_noChange s
  | deactivateAccept e =>
    simp only [onUl, onDeactivateAccept]
    split
    · next b h =>
      split
      · timers h
      · exact cons_noChange s
    · exact cons_noChange s

theorem cons_onCmd (s : MmeState) (c : MmeCmd) : Consistent s (onCmd cfg s c) := by
  cases c with
  | acceptAttach e =>
    simp only [onCmd]
    split
    · exact cons_sendAttachAccept cfg _ _ _
    · exact cons_noChange s
  | rejectAttach c =>
    simp only [onCmd]
    split
    · exact cons_deregister _ _ _
    · exact cons_noChange s
  | rejectAuth =>
    simp only [onCmd]
    split
    · exact cons_abortAttach s
    · exact cons_noChange s
  | acceptTau =>
    simp only [onCmd, sendTauAccept]
    split
    · next h => timers h
    · exact cons_noChange s
  | rejectTau c =>
    simp only [onCmd]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_backToRegistered _ rfl
  | detach k =>
    simp only [onCmd]
    split
    · next h => timers h
    · exact cons_noChange s
  | activateDefault e =>
    simp only [onCmd]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      timers h.2
    · exact cons_noChange s
  | activateDedicated e l =>
    simp only [onCmd]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      timers h.1.1.2
    · exact cons_noChange s
  | deactivate e =>
    simp only [onCmd]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      timers h.1.1.2
    · exact cons_noChange s
  | lowerLayerFailure =>
    simp only [onCmd, onLowerLayerFailure]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_abortAttach _
      | exact cons_backToRegistered _ rfl

theorem cons_onExpiry (s : MmeState) (t : MmeT) (h : mmeTimers s t = true) :
    Consistent s (onExpiry cfg s t) ∧ t ∈ (onExpiry cfg s t).2.1.map TimerCmd.timer := by
  have hdereg : ∀ (s' : MmeState) o (u : MmeT), u ∈ (deregister s' o).2.1.map TimerCmd.timer := by
    intro s' o u; cases u <;> simp [deregister, stopEmm, stopEsm, TimerCmd.timer]
  cases t with
  | t3460 =>
    have he : s.emm = .authenticating ∨ s.emm = .securing := by simpa [mmeTimers] using h
    have hc : (s.emm = .authenticating || s.emm = .securing) = true := by simpa using he
    simp only [onExpiry, onT3460, hc, ↓reduceIte]
    split
    · refine ⟨?_, by simp [TimerCmd.timer]⟩
      unfold Consistent
      funext u
      rcases he with he | he <;> cases u <;>
        simp [runsAfter, TimerCmd.timer, TimerCmd.starts, mmeTimers, he]
    · refine ⟨cons_abortAttach s, ?_⟩
      unfold abortAttach
      split
      · simp [backToRegistered, stopEmm, TimerCmd.timer]
      · exact hdereg _ _ _
  | t3450 =>
    have he : s.emm = .attachWait ∨ s.emm = .tauWait := by simpa [mmeTimers] using h
    rcases he with he | he
    · simp only [onExpiry, onT3450Attach, he, ↓reduceIte]
      split
      · refine ⟨?_, by simp [TimerCmd.timer]⟩
        timers he
      · exact ⟨cons_deregister _ _ _, hdereg _ _ _⟩
    · simp only [onExpiry, onT3450Tau, he, reduceCtorEq, ↓reduceIte]
      split
      · refine ⟨?_, by simp [TimerCmd.timer]⟩
        timers he
      · exact ⟨cons_backToRegistered _ rfl, by simp [backToRegistered, stopEmm, TimerCmd.timer]⟩
  | t3422 =>
    have he : s.emm = .detaching := by simpa [mmeTimers] using h
    simp only [onExpiry, onT3422, he, ↓reduceIte]
    (repeat' split)
    · refine ⟨?_, by simp [TimerCmd.timer]⟩
      timers he
    · exact ⟨cons_backToRegistered _ rfl, by simp [backToRegistered, stopEmm, TimerCmd.timer]⟩
    · exact ⟨cons_deregister _ _ _, hdereg _ _ _⟩
  | t3485 =>
    simp only [onExpiry, onT3485]
    split
    · next b he =>
      split
      all_goals
        refine ⟨?_, by simp [TimerCmd.timer]⟩
        timers he
    · next hne =>
      simp [mmeTimers] at h
  | t3495 =>
    simp only [onExpiry, onT3495]
    split
    · next e he =>
      split
      all_goals
        refine ⟨?_, by simp [TimerCmd.timer]⟩
        timers he
    · next hne =>
      simp [mmeTimers] at h

theorem runsAfter_update_of_mem (V : MmeT → Bool) (cs : List (TimerCmd MmeT)) (t : MmeT)
    (h : t ∈ cs.map TimerCmd.timer) :
    runsAfter (fun u => if u = t then false else V u) cs = runsAfter V cs := by
  funext u
  by_cases hu : u ∈ cs.map TimerCmd.timer
  · exact runsAfter_congr_of_mem _ _ _ _ hu
  · rw [runsAfter_of_not_mem _ _ _ hu, runsAfter_of_not_mem _ _ _ hu]
    have hne : u ≠ t := fun e => hu (e ▸ h)
    simp [hne]

/-! ## State invariant -/

/-- What holds in every reachable state of the MME. -/
structure Inv (s : MmeState) : Prop where
  /-- No dedicated bearer without its default bearer, and no duplicate bearer identity. -/
  wf : Bearer.WF s.bearers
  /-- No bearer context and no ESM procedure in EMM-DEREGISTERED. -/
  deregistered : s.emm = .deregistered → s.bearers = [] ∧ s.esm = none
  retx_le : s.retx ≤ 4
  esmRetx_le : s.esmRetx ≤ 4

theorem inv_init : Inv {} := by
  constructor <;> simp [Bearer.wf_nil]

/-- A state outside EMM-DEREGISTERED only needs well formed bearers and bounded counters. -/
theorem inv_of_ne {s : MmeState} (hwf : Bearer.WF s.bearers) (he : s.emm ≠ .deregistered)
    (hr : s.retx ≤ 4) (hs : s.esmRetx ≤ 4) : Inv s :=
  ⟨hwf, fun h => absurd h he, hr, hs⟩

theorem ne_of_esm {s : MmeState} (h : Inv s) {e : Esm} (he : s.esm = some e) :
    s.emm ≠ .deregistered := by
  intro hd
  have := (h.deregistered hd).2
  rw [he] at this
  cases this

theorem inv_deregister {s : MmeState} (h : Inv s) (o) : Inv (deregister s o).1 :=
  ⟨Bearer.wf_nil, fun _ => ⟨rfl, rfl⟩, h.retx_le, h.esmRetx_le⟩

theorem inv_backToRegistered {s : MmeState} (h : Inv s) (o) : Inv (backToRegistered s o).1 :=
  inv_of_ne h.wf (by simp [backToRegistered]) h.retx_le h.esmRetx_le

theorem inv_startAuth {s : MmeState} (h : Inv s) (i : Nat) (k : Bool) :
    Inv (startAuth cfg s i k).1 :=
  inv_of_ne h.wf (by simp [startAuth]) (Nat.zero_le _) h.esmRetx_le

theorem inv_restartAttach {s : MmeState} (h : Inv s) (i : Nat) :
    Inv (restartAttach cfg s i).1 :=
  inv_of_ne Bearer.wf_nil (by simp [restartAttach, startAuth]) (Nat.zero_le _) h.esmRetx_le

theorem inv_abortAttach {s : MmeState} (h : Inv s) : Inv (abortAttach s).1 := by
  unfold abortAttach
  split
  · exact inv_backToRegistered h _
  · exact inv_deregister h _

theorem inv_onAttachRequest {s : MmeState} (h : Inv s) (i : Nat) :
    Inv (onAttachRequest cfg s i).1 := by
  unfold onAttachRequest attachRequestWhileDeciding attachRequestWhileWaiting
    attachRequestWhileDetaching
  split <;> (repeat' split) <;> first
    | exact h
    | exact inv_startAuth cfg h _ _
    | exact inv_restartAttach cfg h _

theorem inv_onTauRequest {s : MmeState} (h : Inv s) (i : Nat) :
    Inv (onTauRequest cfg s i).1 := by
  unfold onTauRequest tauWhileAttachWaiting tauWhileSecuring tauWhileTauDeciding
    tauWhileTauWaiting tauWhileDetaching
  split <;> (repeat' split) <;> first
    | exact h
    | exact inv_deregister h _
    | exact inv_of_ne h.wf (by simp_all) h.retx_le h.esmRetx_le

theorem inv_onDetachNoSwitchOff {s : MmeState} (h : Inv s) : Inv (onDetachNoSwitchOff s).1 := by
  unfold onDetachNoSwitchOff
  split <;> first
    | exact h
    | exact inv_deregister h _
    | exact inv_of_ne h.wf (by simp_all) h.retx_le h.esmRetx_le

theorem inv_onServiceRequest {s : MmeState} (h : Inv s) : Inv (onServiceRequest s).1 := by
  unfold onServiceRequest
  split <;> (repeat' split) <;> exact h

theorem inv_onUl {s : MmeState} (h : Inv s) (m : Ul) : Inv (onUl cfg s m).1 := by
  cases m with
  | attachRequest i => exact inv_onAttachRequest cfg h i
  | attachComplete e =>
    simp only [onUl, onAttachComplete]
    split
    · exact inv_backToRegistered h _
    · exact h
  | tauRequest i => exact inv_onTauRequest cfg h i
  | tauComplete =>
    simp only [onUl, onTauComplete]
    (repeat' split) <;> first
      | exact h
      | exact inv_deregister h _
      | exact inv_backToRegistered h _
  | serviceRequest => exact inv_onServiceRequest h
  | detachRequest b =>
    cases b
    · exact inv_onDetachNoSwitchOff h
    · exact inv_deregister h _
  | detachAccept =>
    simp only [onUl, onDetachAccept]
    (repeat' split) <;> first
      | exact h
      | exact inv_deregister h _
      | exact inv_backToRegistered h _
  | authResponse =>
    simp only [onUl, onAuthResponse]
    split
    · exact inv_of_ne h.wf (by simp) (Nat.zero_le _) h.esmRetx_le
    · exact h
  | authFailure c =>
    simp only [onUl, onAuthFailure]
    split <;> exact h
  | securityModeComplete =>
    simp only [onUl, onSecurityModeComplete]
    split
    · split
      · exact inv_of_ne Bearer.wf_nil (by simp) h.retx_le h.esmRetx_le
      · exact inv_of_ne h.wf (by simp) h.retx_le h.esmRetx_le
    · exact h
  | activateAccept e =>
    simp only [onUl, onActivateAccept]
    split
    · next b hb =>
      have hne := ne_of_esm h hb
      split
      · split
        · exact inv_of_ne (Bearer.wf_addDefault h.wf e) hne h.retx_le h.esmRetx_le
        · next l _ =>
          refine inv_of_ne ?_ hne h.retx_le h.esmRetx_le
          show Bearer.WF ((Bearer.addDedicated s.bearers e l).getD s.bearers)
          cases ha : Bearer.addDedicated s.bearers e l with
          | none => exact h.wf
          | some bs => exact Bearer.wf_addDedicated h.wf ha
      · exact h
    · exact h
  | activateReject e c =>
    simp only [onUl, onActivateReject]
    split
    · next b hb =>
      split
      · exact inv_of_ne h.wf (ne_of_esm h hb :) h.retx_le h.esmRetx_le
      · exact h
    · exact h
  | deactivateAccept e =>
    simp only [onUl, onDeactivateAccept]
    split
    · next b hb =>
      split
      · exact inv_of_ne (Bearer.wf_remove h.wf e) (ne_of_esm h hb :) h.retx_le h.esmRetx_le
      · exact h
    · exact h

theorem inv_onCmd {s : MmeState} (h : Inv s) (c : MmeCmd) : Inv (onCmd cfg s c).1 := by
  cases c with
  | acceptAttach e =>
    simp only [onCmd]
    split
    · exact inv_of_ne (Bearer.wf_addDefault Bearer.wf_nil e) (by simp [sendAttachAccept])
        (Nat.zero_le _) h.esmRetx_le
    · exact h
  | rejectAttach c =>
    simp only [onCmd]
    split
    · exact inv_deregister h _
    · exact h
  | rejectAuth =>
    simp only [onCmd]
    split
    · exact inv_abortAttach h
    · exact h
  | acceptTau =>
    simp only [onCmd]
    split
    · exact inv_of_ne h.wf (by simp [sendTauAccept]) (Nat.zero_le _) h.esmRetx_le
    · exact h
  | rejectTau c =>
    simp only [onCmd]
    (repeat' split) <;> first
      | exact h
      | exact inv_deregister h _
      | exact inv_backToRegistered h _
  | detach k =>
    simp only [onCmd]
    split
    · exact inv_of_ne h.wf (by simp) (Nat.zero_le _) h.esmRetx_le
    · exact h
  | activateDefault e =>
    simp only [onCmd]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact inv_of_ne h.wf (by simp [hc.1]) h.retx_le (Nat.zero_le _)
    · exact h
  | activateDedicated e l =>
    simp only [onCmd]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact inv_of_ne h.wf (by simp [hc.1.1.1]) h.retx_le (Nat.zero_le _)
    · exact h
  | deactivate e =>
    simp only [onCmd]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact inv_of_ne h.wf (by simp [hc.1.1.1]) h.retx_le (Nat.zero_le _)
    · exact h
  | lowerLayerFailure =>
    simp only [onCmd, onLowerLayerFailure]
    (repeat' split) <;> first
      | exact h
      | exact inv_deregister h _
      | exact inv_abortAttach h
      | exact inv_backToRegistered h _

theorem inv_onExpiry {s : MmeState} (h : Inv s) (t : MmeT) : Inv (onExpiry cfg s t).1 := by
  cases t with
  | t3460 =>
    simp only [onExpiry, onT3460]
    split
    · next he =>
      split
      · refine inv_of_ne h.wf ?_ (by simp only; omega) h.esmRetx_le
        simp only [Bool.or_eq_true, decide_eq_true_eq] at he
        rcases he with he | he <;> simp [he]
      · exact inv_abortAttach h
    · exact h
  | t3450 =>
    simp only [onExpiry, onT3450Attach, onT3450Tau]
    split
    · next he =>
      split
      · exact inv_of_ne h.wf (by simp [he]) (by simp only; omega) h.esmRetx_le
      · exact inv_deregister h _
    · split
      · next he =>
        split
        · exact inv_of_ne h.wf (by simp [he]) (by simp only; omega) h.esmRetx_le
        · exact inv_backToRegistered h _
      · exact h
  | t3422 =>
    simp only [onExpiry, onT3422]
    split
    · next he =>
      split
      · exact inv_of_ne h.wf (by simp [he]) (by simp only; omega) h.esmRetx_le
      · split
        · exact inv_backToRegistered h _
        · exact inv_deregister h _
    · exact h
  | t3485 =>
    simp only [onExpiry, onT3485]
    split
    · next b hb =>
      have hne := ne_of_esm h hb
      split
      · exact inv_of_ne h.wf hne h.retx_le (by simp only; omega)
      · exact inv_of_ne h.wf hne h.retx_le h.esmRetx_le
    · exact h
  | t3495 =>
    simp only [onExpiry, onT3495]
    split
    · next e hb =>
      have hne := ne_of_esm h hb
      split
      · exact inv_of_ne h.wf hne h.retx_le (by simp only; omega)
      · exact inv_of_ne (Bearer.wf_remove h.wf e) hne h.retx_le h.esmRetx_le
    · exact h

end Mme

open Mme

/-- The exactness of the running timers is preserved by every input and every tick. -/
theorem mme_timers_stable (cfg : TimerConfig MmeT) (ord : ExpiryOrder MmeT) :
    ((mmeTimed cfg).toMachine ord).Stable
      (fun s => s.timers.isRunning = mmeTimers s.st) := by
  refine TimedMachine.stable_of_running (I := fun s V => V = mmeTimers s) ord ?_ ?_
  · intro ctx s i h
    rw [h]
    cases i with
    | inl m => exact cons_onUl cfg s m
    | inr c => exact cons_onCmd cfg s c
  · intro ctx s t V hV ht _ _
    subst hV
    obtain ⟨hc, hm⟩ := cons_onExpiry cfg s t ht
    show runsAfter _ (onExpiry cfg s t).2.1 = mmeTimers (onExpiry cfg s t).1
    rw [runsAfter_update_of_mem _ _ _ hm]
    exact hc

/-- The state of the MME after a sequence of inputs and ticks. -/
def mmeRun (cfg : TimerConfig MmeT) (ord : ExpiryOrder MmeT) (is : List (TInput (Ul ⊕ MmeCmd))) :
    TState MmeState MmeT :=
  (((mmeTimed cfg).toMachine ord).run ((mmeTimed cfg).toMachine ord).init is).1

/-- In every reachable state the running timers are exactly those of `mmeTimers`. -/
theorem mme_timers_exact (cfg : TimerConfig MmeT) (ord : ExpiryOrder MmeT)
    (is : List (TInput (Ul ⊕ MmeCmd))) :
    (mmeRun cfg ord is).timers.isRunning = mmeTimers (mmeRun cfg ord is).st := by
  refine Machine.invariant (P := fun s : TState MmeState MmeT => s.timers.isRunning = mmeTimers s.st)
    ?_ (mme_timers_stable cfg ord) is
  funext u; cases u <;> rfl

/-- Every reachable state of the MME satisfies `Mme.Inv`, for every timer configuration and every
sequence of messages (lost, duplicated or reordered ones included). -/
theorem mme_inv (cfg : TimerConfig MmeT) (ord : ExpiryOrder MmeT)
    (is : List (TInput (Ul ⊕ MmeCmd))) : Inv (mmeRun cfg ord is).st := by
  refine Machine.invariant (P := fun s : TState MmeState MmeT => Inv s.st) inv_init ?_ is
  intro s i h
  cases i with
  | input x =>
    cases x with
    | inl m => exact inv_onUl cfg h m
    | inr c => exact inv_onCmd cfg h c
  | tick =>
    exact TimedMachine.handleExpiries_preserve (m := mmeTimed cfg)
      (P := fun s => Inv s.st) (fun _ t h => inv_onExpiry cfg h t) _ _ h

end FiveGLean.TS24301.Machine
