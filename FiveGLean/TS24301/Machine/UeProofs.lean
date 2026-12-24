/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Machine.Ue

/-!
# Invariants of the UE machine

For every timer configuration, every order of simultaneous expiries and every sequence of inputs
(which includes lost, duplicated and reordered messages, since any message may arrive at any
time):

* `ue_timers_exact`: the running timers are exactly those the state calls for. In particular each
  procedure in progress has its guard timer armed, or the UE waits for a new authentication
  challenge with T3418 or T3420 armed (`ue_procedure_guarded`);
* `ue_inv`: the bearer contexts are well formed (no dedicated bearer without its default bearer,
  no duplicate identity), there is no bearer context outside an accepted registration, and the
  attempt counters stay within their bounds.
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Core

namespace Ue

variable (cfg : TimerConfig UeT)

/-! ## Timers -/

/-- The commands of the transition take the timers of the old state to those of the new one. -/
def Consistent (s : UeState) (r : UeRes) : Prop := runsAfter (ueTimers s) r.2.1 = ueTimers r.1

theorem runsAfter_stopAll (V : UeT → Bool) : runsAfter V stopAll = fun _ => false := by
  funext u
  cases u <;> simp [stopAll, stopProc, stopRetry, runsAfter, TimerCmd.timer, TimerCmd.starts]

theorem runsAfter_stopAll_start (V : UeT → Bool) (t : UeT) (v : Nat) :
    runsAfter V (stopAll ++ [.start t v]) = fun u => decide (u = t) := by
  rw [runsAfter_append, runsAfter_stopAll]
  funext u
  by_cases h : u = t <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, h]

/-- Commands that act on `t` erase whether `t` was running before them. -/
theorem runsAfter_update_of_mem (V : UeT → Bool) (cs : List (TimerCmd UeT)) (t : UeT)
    (h : t ∈ cs.map TimerCmd.timer) :
    runsAfter (fun u => if u = t then false else V u) cs = runsAfter V cs := by
  funext u
  by_cases hu : u ∈ cs.map TimerCmd.timer
  · exact runsAfter_congr_of_mem _ _ _ _ hu
  · rw [runsAfter_of_not_mem _ _ _ hu, runsAfter_of_not_mem _ _ _ hu]
    have hne : u ≠ t := fun e => hu (e ▸ h)
    simp [hne]

theorem cons_noChange (s : UeState) : Consistent s (noChange s) := rfl

theorem cons_same {s s' : UeState} {o : List UeOut} (h : ueTimers s = ueTimers s') :
    Consistent s (s', [], o) := h

theorem cons_startAttach (s o) (s₀ : UeState) : Consistent s₀ (startAttach cfg s o) := by
  unfold Consistent startAttach
  rw [runsAfter_stopAll_start]
  funext u; cases u <;> simp [ueTimers]

theorem cons_startTau (s s₀ : UeState) : Consistent s₀ (startTau cfg s) := by
  unfold Consistent startTau
  rw [runsAfter_stopAll_start]
  funext u; cases u <;> simp [ueTimers]

theorem cons_startDetach (s o) (s₀ : UeState) : Consistent s₀ (startDetach cfg s o) := by
  unfold Consistent startDetach
  rw [runsAfter_stopAll_start]
  funext u; cases u <;> simp [ueTimers]

theorem cons_deregister (s o) (s₀ : UeState) : Consistent s₀ (deregister s o) := by
  unfold Consistent deregister
  rw [runsAfter_stopAll]
  funext u; cases u <;> simp [ueTimers]

theorem cons_backToRegistered (s o) (s₀ : UeState) : Consistent s₀ (backToRegistered s o) := by
  unfold Consistent backToRegistered
  rw [runsAfter_stopAll]
  funext u; cases u <;> simp [ueTimers]

theorem cons_attachFailed (s s₀ : UeState) : Consistent s₀ (attachFailed cfg s) := by
  unfold Consistent attachFailed
  by_cases h : min 5 (s.attachCount + 1) < 5 <;> simp only [h, ↓reduceIte] <;>
    rw [runsAfter_stopAll_start] <;> funext u <;> cases u <;> simp [ueTimers]

theorem cons_tauFailed (s s₀ : UeState) : Consistent s₀ (tauFailed cfg s) := by
  unfold Consistent tauFailed
  by_cases h : min 5 (s.tauCount + 1) < 5 <;> simp only [h, ↓reduceIte] <;>
    rw [runsAfter_stopAll_start] <;> funext u <;> cases u <;> simp [ueTimers]

theorem cons_onValidChallenge (s : UeState) : Consistent s (onValidChallenge cfg s) := by
  unfold Consistent onValidChallenge
  cases ha : s.auth with
  | none => funext u; cases u <;> simp [ueTimers, ha]
  | some w =>
    funext u
    cases he : s.emm <;> cases u <;>
      simp [restartGuard, UeEmm.guardTimer, he, runsAfter, TimerCmd.timer, TimerCmd.starts,
        ueTimers]

theorem cons_networkFailed (s : UeState) : Consistent s (networkFailed cfg s) := by
  unfold Consistent networkFailed
  funext u
  cases he : s.emm <;> cases u <;>
    simp [restartGuard, UeEmm.guardTimer, he, runsAfter, TimerCmd.timer, TimerCmd.starts,
      ueTimers]

theorem cons_onFailedChallenge (s : UeState) (w : AuthWait) (c : Nat) :
    Consistent s (onFailedChallenge cfg s w c) := by
  unfold onFailedChallenge
  split
  · exact cons_networkFailed cfg s
  · unfold Consistent
    funext u
    cases w <;> cases u <;>
      simp [stopProc, runsAfter, TimerCmd.timer, TimerCmd.starts, ueTimers]

theorem cons_onCmd (s : UeState) (c : UeCmd) : Consistent s (onCmd cfg s c) := by
  cases c with
  | attach =>
    simp only [onCmd, onAttachCmd]
    split
    · exact cons_startAttach cfg _ _ _
    · exact cons_noChange s
  | detach off =>
    simp only [onCmd, onDetachCmd]
    split <;> split
    all_goals first
      | exact cons_deregister _ _ _
      | exact cons_noChange _
      | exact cons_startDetach cfg _ _ _
  | dataPending =>
    simp only [onCmd, onDataPending]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      unfold Consistent
      rw [runsAfter_stopAll_start]
      funext u; cases u <;> simp [ueTimers, h.1.2, h.2]
    · exact cons_noChange s
  | newTrackingArea =>
    simp only [onCmd, onNewTrackingArea]
    split
    · exact cons_startAttach cfg _ _ _
    · exact cons_startTau cfg _ _
    · exact cons_startTau cfg _ _
    · exact cons_startTau cfg _ _
    · split
      · exact cons_startTau cfg _ _
      · exact cons_deregister _ _ _
    · exact cons_noChange s
  | lowerLayerFailure =>
    simp only [onCmd, onLowerLayerFailure]
    split
    · exact cons_attachFailed cfg _ _
    · exact cons_tauFailed cfg _ _
    · exact cons_backToRegistered _ _ _
    · exact cons_deregister _ _ _
    · next he =>
      unfold Consistent
      funext u; cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, ueTimers, he]
    · exact cons_noChange s
  | transmissionFailure =>
    simp only [onCmd, onTransmissionFailure]
    split
    · exact cons_startAttach cfg _ _ _
    · exact cons_startTau cfg _ _
    · exact cons_startDetach cfg _ _ _
    · exact cons_noChange s

theorem cons_onDetachRequest (s : UeState) (k : NetDetach) :
    Consistent s (onDetachRequest cfg s k) := by
  unfold onDetachRequest detachWhileAttaching detachWhileUpdating detachWhileRegistered
    detachWhileDetaching
  split <;> (repeat' split) <;> first
    | exact cons_noChange _
    | exact cons_startAttach cfg _ _ _
    | exact cons_deregister _ _ _
    | exact cons_same rfl

theorem cons_onDl (s : UeState) (m : Dl) : Consistent s (onDl cfg s m) := by
  cases m with
  | authRequest o =>
    cases o <;> simp only [onDl] <;> split
    · exact cons_noChange s
    · exact cons_onValidChallenge cfg s
    · exact cons_noChange s
    · exact cons_onFailedChallenge cfg _ _ _
    · exact cons_noChange s
    · exact cons_onFailedChallenge cfg _ _ _
  | authReject =>
    simp only [onDl]
    split
    · exact cons_noChange s
    · exact cons_deregister _ _ _
  | securityModeCommand =>
    simp only [onDl]
    split
    · exact cons_noChange s
    · exact cons_same rfl
  | attachAccept e =>
    simp only [onDl, onAttachAccept]
    split
    · unfold Consistent
      rw [runsAfter_stopAll]
      funext u; cases u <;> simp [ueTimers]
    · exact cons_noChange s
  | attachReject c =>
    simp only [onDl, onAttachReject]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_attachFailed cfg _ _
  | tauAccept =>
    simp only [onDl, onTauAccept]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_startDetach cfg _ _ _
      | exact cons_backToRegistered _ _ _
  | tauReject c =>
    simp only [onDl, onTauReject]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_startAttach cfg _ _ _
      | exact cons_tauFailed cfg _ _
  | serviceAccept =>
    simp only [onDl, onServiceAccept]
    split
    · exact cons_backToRegistered _ _ _
    · exact cons_noChange s
  | serviceReject c =>
    simp only [onDl, onServiceReject]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_deregister _ _ _
      | exact cons_startAttach cfg _ _ _
      | exact cons_backToRegistered _ _ _
  | detachRequest k => exact cons_onDetachRequest cfg s k
  | detachAccept =>
    simp only [onDl, onDetachAccept]
    split
    · exact cons_deregister _ _ _
    · exact cons_noChange s
  | activateDefault e =>
    simp only [onDl, onActivateDefault]
    split
    · exact cons_same rfl
    · exact cons_noChange s
  | activateDedicated e l =>
    simp only [onDl, onActivateDedicated]
    (repeat' split) <;> first
      | exact cons_noChange _
      | exact cons_same rfl
  | deactivate e =>
    simp only [onDl, onDeactivate]
    split
    · exact cons_same rfl
    · exact cons_noChange s

/-- A timer that runs according to the state is restarted or stopped by the handling of its
expiry, and the result again matches the state. -/
theorem cons_onExpiry (s : UeState) (t : UeT) (h : ueTimers s t = true) :
    Consistent s (onExpiry cfg s t) ∧ t ∈ (onExpiry cfg s t).2.1.map TimerCmd.timer := by
  have hstop : ∀ (l : List (TimerCmd UeT)) (u : UeT),
      u ∈ (stopAll ++ l).map TimerCmd.timer := by
    intro l u; cases u <;> simp [stopAll, stopProc, stopRetry, TimerCmd.timer]
  have hstop₀ : ∀ u : UeT, u ∈ stopAll.map TimerCmd.timer := by
    intro u; simpa using hstop [] u
  cases t with
  | t3410 =>
    have he : s.emm = .attaching := by
      simp [ueTimers] at h; exact h.1
    simp only [onExpiry, onT3410, he, ↓reduceIte]
    refine ⟨cons_attachFailed cfg _ _, ?_⟩
    exact hstop _ _
  | t3430 =>
    have he : s.emm = .updating := by
      simp [ueTimers] at h; exact h.1
    simp only [onExpiry, he, ↓reduceIte]
    exact ⟨cons_tauFailed cfg _ _, hstop _ _⟩
  | t3417 =>
    have he : s.emm = .serviceRequest := by
      simp [ueTimers] at h; exact h.1
    simp only [onExpiry, he, ↓reduceIte]
    exact ⟨cons_backToRegistered _ _ _, hstop₀ _⟩
  | t3421 =>
    have he : s.emm = .detaching ∧ s.auth = none := by simpa [ueTimers] using h
    simp only [onExpiry, onT3421, he.1, ↓reduceIte]
    split
    · refine ⟨?_, by simp [TimerCmd.timer]⟩
      unfold Consistent
      funext u; cases u <;> simp [runsAfter, TimerCmd.timer, TimerCmd.starts, ueTimers, he.1, he.2]
    · exact ⟨cons_deregister _ _ _, hstop₀ _⟩
  | t3411 =>
    simp only [onExpiry, onRetry]
    split
    · split
      · exact ⟨cons_startAttach cfg _ _ _, hstop _ _⟩
      · next he _ =>
        refine ⟨?_, by simp [stopRetry, TimerCmd.timer]⟩
        unfold Consistent
        funext u
        cases u <;> simp [runsAfter, stopRetry, TimerCmd.timer, TimerCmd.starts, ueTimers, he]
    · exact ⟨cons_startTau cfg _ _, hstop _ _⟩
    · refine ⟨?_, by simp [stopRetry, TimerCmd.timer]⟩
      unfold Consistent
      funext u
      cases u <;> simp [runsAfter, stopRetry, TimerCmd.timer, TimerCmd.starts, ueTimers]
  | t3402 =>
    simp only [onExpiry, onRetry]
    split
    · split
      · exact ⟨cons_startAttach cfg _ _ _, hstop _ _⟩
      · next he _ =>
        refine ⟨?_, by simp [stopRetry, TimerCmd.timer]⟩
        unfold Consistent
        funext u
        cases u <;> simp [runsAfter, stopRetry, TimerCmd.timer, TimerCmd.starts, ueTimers, he]
    · exact ⟨cons_startTau cfg _ _, hstop _ _⟩
    · refine ⟨?_, by simp [stopRetry, TimerCmd.timer]⟩
      unfold Consistent
      funext u
      cases u <;> simp [runsAfter, stopRetry, TimerCmd.timer, TimerCmd.starts, ueTimers]
  | t3418 =>
    simp only [onExpiry, onAuthExpiry]
    exact ⟨cons_networkFailed cfg s, by simp [networkFailed, TimerCmd.timer]⟩
  | t3420 =>
    simp only [onExpiry, onAuthExpiry]
    exact ⟨cons_networkFailed cfg s, by simp [networkFailed, TimerCmd.timer]⟩

/-! ## State invariant -/

/-- What holds in every reachable state of the UE. -/
structure Inv (s : UeState) : Prop where
  /-- No dedicated bearer without its default bearer, and no duplicate bearer identity. -/
  wf : Bearer.WF s.bearers
  /-- No bearer context outside an accepted registration. -/
  bearers_registered : s.bearers ≠ [] → s.registeredBefore = true
  registered_of_emm : s.emm = .registered ∨ s.emm = .updating ∨ s.emm = .serviceRequest →
    s.registeredBefore = true
  emm_of_registered : s.registeredBefore = true →
    s.emm = .registered ∨ s.emm = .updating ∨ s.emm = .serviceRequest ∨ s.emm = .detaching
  attachCount_le : s.attachCount ≤ 5
  tauCount_le : s.tauCount ≤ 5
  detachCount_le : s.detachCount ≤ 4
  authFails_le : s.authFails ≤ 2
  /-- T3411 and T3402 only run when no procedure is in progress. -/
  retry_idle : s.retry ≠ none → s.emm = .deregistered ∨ s.emm = .registered

theorem inv_init : Inv {} := by
  constructor <;> simp [Bearer.wf_nil]

theorem inv_startAttach {s : UeState} (h : Inv s) (o) : Inv (startAttach cfg s o).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [startAttach, Bearer.wf_nil]

theorem inv_startTau {s : UeState} (h : Inv s) (hr : s.registeredBefore = true) :
    Inv (startTau cfg s).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [startTau]

theorem inv_startDetach {s : UeState} (h : Inv s) (o) : Inv (startDetach cfg s o).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [startDetach]

theorem inv_deregister {s : UeState} (h : Inv s) (o) : Inv (deregister s o).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [deregister, Bearer.wf_nil]

theorem inv_backToRegistered {s : UeState} (h : Inv s) (hr : s.registeredBefore = true) (o) :
    Inv (backToRegistered s o).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [backToRegistered]

theorem inv_attachFailed {s : UeState} (h : Inv s) : Inv (attachFailed cfg s).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [attachFailed, Bearer.wf_nil] <;> omega

theorem inv_tauFailed {s : UeState} (h : Inv s) (hr : s.registeredBefore = true) :
    Inv (tauFailed cfg s).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> simp_all [tauFailed] <;> omega

/-- Changes that leave every field of the invariant but the authentication ones. -/
theorem inv_auth {s : UeState} (h : Inv s) (a : Option AuthWait) (n : Nat) (hn : n ≤ 2) :
    Inv { s with auth := a, authFails := n } := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> assumption

theorem inv_bearers {s : UeState} (h : Inv s) (hr : s.registeredBefore = true)
    (bs : List Bearer) (hbs : Bearer.WF bs) : Inv { s with bearers := bs } := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> first | assumption | exact fun _ => hr

theorem inv_onValidChallenge {s : UeState} (h : Inv s) : Inv (onValidChallenge cfg s).1 := by
  unfold onValidChallenge
  split
  · exact inv_auth h s.auth 0 (by omega)
  · exact inv_auth h none 0 (by omega)

theorem inv_networkFailed {s : UeState} (h : Inv s) : Inv (networkFailed cfg s).1 :=
  inv_auth h none 0 (by omega)

theorem inv_onFailedChallenge {s : UeState} (h : Inv s) (w : AuthWait) (c : Nat) :
    Inv (onFailedChallenge cfg s w c).1 := by
  unfold onFailedChallenge
  split
  · exact inv_networkFailed cfg h
  · exact inv_auth h (some w) _ (by omega)

theorem inv_onDetachRequest {s : UeState} (h : Inv s) (k : NetDetach) :
    Inv (onDetachRequest cfg s k).1 := by
  unfold onDetachRequest detachWhileAttaching detachWhileUpdating detachWhileRegistered
    detachWhileDetaching
  split <;> (repeat' split) <;> first
    | exact h
    | exact inv_startAttach cfg h _
    | exact inv_deregister h _

theorem registered_of_esmState {s : UeState} (h : Inv s) (he : esmState s = true) :
    s.registeredBefore = true :=
  h.registered_of_emm (by
    simpa only [esmState, Bool.or_eq_true, decide_eq_true_eq, or_assoc] using he)

theorem inv_onDl {s : UeState} (h : Inv s) (m : Dl) : Inv (onDl cfg s m).1 := by
  cases m with
  | authRequest o =>
    cases o <;> simp only [onDl] <;> split
    · exact h
    · exact inv_onValidChallenge cfg h
    · exact h
    · exact inv_onFailedChallenge cfg h _ _
    · exact h
    · exact inv_onFailedChallenge cfg h _ _
  | authReject =>
    simp only [onDl]
    split
    · exact h
    · refine inv_deregister ?_ _
      obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
      constructor <;> assumption
  | securityModeCommand =>
    simp only [onDl]
    split <;> exact h
  | attachAccept e =>
    simp only [onDl, onAttachAccept]
    split
    · obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
      constructor <;> simp_all [Bearer.wf_addDefault Bearer.wf_nil]
    · exact h
  | attachReject c =>
    simp only [onDl, onAttachReject]
    (repeat' split)
    · refine inv_deregister ?_ _
      obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
      constructor <;> first | assumption | exact Nat.zero_le _
    · refine inv_attachFailed cfg ?_
      obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
      constructor <;> first | assumption | exact (by omega : 4 ≤ 5)
    · exact inv_attachFailed cfg h
    · exact h
  | tauAccept =>
    simp only [onDl, onTauAccept]
    split
    · next he =>
      have hr := h.registered_of_emm (.inr (.inl he))
      have h' : Inv { s with tauCount := 0 } := by
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> first | assumption | exact Nat.zero_le _
      split
      · exact inv_startDetach cfg h' _
      · exact inv_backToRegistered h' hr _
    · exact h
  | tauReject c =>
    simp only [onDl, onTauReject]
    split
    · next he =>
      have hr := h.registered_of_emm (.inr (.inl he))
      (repeat' split)
      · refine inv_deregister ?_ _
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> first | assumption | exact Nat.zero_le _
      · exact inv_startAttach cfg h _
      · refine inv_tauFailed cfg ?_ hr
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> first | assumption | exact (by omega : 4 ≤ 5)
      · exact inv_tauFailed cfg h hr
    · exact h
  | serviceAccept =>
    simp only [onDl, onServiceAccept]
    split
    · next he => exact inv_backToRegistered h (h.registered_of_emm (.inr (.inr he))) _
    · exact h
  | serviceReject c =>
    simp only [onDl, onServiceReject]
    split
    · next he =>
      (repeat' split)
      · refine inv_deregister ?_ _
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> assumption
      · exact inv_startAttach cfg h _
      · exact inv_backToRegistered h (h.registered_of_emm (.inr (.inr he))) _
    · exact h
  | detachRequest k => exact inv_onDetachRequest cfg h k
  | detachAccept =>
    simp only [onDl, onDetachAccept]
    split
    · exact inv_deregister h _
    · exact h
  | activateDefault e =>
    simp only [onDl, onActivateDefault]
    split
    · next he =>
      exact inv_bearers h (registered_of_esmState h he) _ (Bearer.wf_addDefault h.wf e)
    · exact h
  | activateDedicated e l =>
    simp only [onDl, onActivateDedicated]
    split
    · next he =>
      split
      · next bs hb =>
        exact inv_bearers h (registered_of_esmState h he) _ (Bearer.wf_addDedicated h.wf hb)
      · exact h
    · exact h
  | deactivate e =>
    simp only [onDl, onDeactivate]
    split
    · next he =>
      exact inv_bearers h (registered_of_esmState h he) _ (Bearer.wf_remove h.wf e)
    · exact h

theorem inv_onCmd {s : UeState} (h : Inv s) (c : UeCmd) : Inv (onCmd cfg s c).1 := by
  cases c with
  | attach =>
    simp only [onCmd, onAttachCmd]
    split
    · exact inv_startAttach cfg h _
    · exact h
  | detach off =>
    simp only [onCmd, onDetachCmd]
    split <;> split
    all_goals first
      | exact inv_deregister h _
      | exact h
      | exact inv_startDetach cfg h _
      | exact ⟨h.wf, h.bearers_registered, h.registered_of_emm, h.emm_of_registered,
          h.attachCount_le, h.tauCount_le, h.detachCount_le, h.authFails_le, h.retry_idle⟩
  | dataPending =>
    simp only [onCmd, onDataPending]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hr := h.registered_of_emm (.inl hc.1.1)
      obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
      constructor <;> simp_all
    · exact h
  | newTrackingArea =>
    simp only [onCmd, onNewTrackingArea]
    split
    · exact inv_startAttach cfg h _
    · next he => exact inv_startTau cfg h (h.registered_of_emm (.inl he))
    · next he => exact inv_startTau cfg h (h.registered_of_emm (.inr (.inl he)))
    · next he => exact inv_startTau cfg h (h.registered_of_emm (.inr (.inr he)))
    · split
      · next hr =>
        refine inv_startTau cfg ?_ hr
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> assumption
      · exact inv_deregister h _
    · exact h
  | lowerLayerFailure =>
    simp only [onCmd, onLowerLayerFailure]
    split
    · exact inv_attachFailed cfg h
    · next he => exact inv_tauFailed cfg h (h.registered_of_emm (.inr (.inl he)))
    · next he => exact inv_backToRegistered h (h.registered_of_emm (.inr (.inr he))) _
    · exact inv_deregister h _
    · exact inv_auth h none 0 (by omega)
    · exact h
  | transmissionFailure =>
    simp only [onCmd, onTransmissionFailure]
    split
    · exact inv_startAttach cfg h _
    · next he => exact inv_startTau cfg h (h.registered_of_emm (.inr (.inl he)))
    · exact inv_startDetach cfg h _
    · exact h

theorem inv_onExpiry {s : UeState} (h : Inv s) (t : UeT) : Inv (onExpiry cfg s t).1 := by
  have hretry : ∀ long, Inv (onRetry cfg s long).1 := by
    intro long
    unfold onRetry
    split
    · split
      · refine inv_startAttach cfg ?_ _
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        cases long <;> constructor <;> first | assumption | exact Nat.zero_le _
      · obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> simp_all
    · next he =>
      have hr := h.registered_of_emm (.inl he)
      cases long
      · exact inv_startTau cfg h hr
      · refine inv_startTau cfg ?_ hr
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> first | assumption | exact Nat.zero_le _
    · obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
      constructor <;> simp_all
  cases t with
  | t3410 =>
    simp only [onExpiry, onT3410]
    split
    · exact inv_attachFailed cfg h
    · exact h
  | t3430 =>
    simp only [onExpiry]
    split
    · next he => exact inv_tauFailed cfg h (h.registered_of_emm (.inr (.inl he)))
    · exact h
  | t3417 =>
    simp only [onExpiry]
    split
    · next he => exact inv_backToRegistered h (h.registered_of_emm (.inr (.inr he))) _
    · exact h
  | t3421 =>
    simp only [onExpiry, onT3421]
    split
    · split
      · next hlt =>
        obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
        constructor <;> first | assumption | exact (by omega : s.detachCount + 1 ≤ 4)
      · exact inv_deregister h _
    · exact h
  | t3411 => exact hretry false
  | t3402 => exact hretry true
  | t3418 => exact inv_networkFailed cfg h
  | t3420 => exact inv_networkFailed cfg h

end Ue

open Ue

/-- The exactness of the running timers is preserved by every input and every tick. -/
theorem ue_timers_stable (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT) :
    ((ueTimed cfg).toMachine ord).Stable
      (fun s => s.timers.isRunning = ueTimers s.st) := by
  refine TimedMachine.stable_of_running (I := fun s V => V = ueTimers s) ord ?_ ?_
  · intro ctx s i h
    rw [h]
    cases i with
    | inl m => exact cons_onDl cfg s m
    | inr c => exact cons_onCmd cfg s c
  · intro ctx s t V hV ht _ _
    subst hV
    obtain ⟨hc, hm⟩ := cons_onExpiry cfg s t ht
    show runsAfter _ (onExpiry cfg s t).2.1 = ueTimers (onExpiry cfg s t).1
    rw [runsAfter_update_of_mem _ _ _ hm]
    exact hc

/-- The state of the UE after a sequence of inputs and ticks. -/
def ueRun (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT) (is : List (TInput (Dl ⊕ UeCmd))) :
    TState UeState UeT :=
  (((ueTimed cfg).toMachine ord).run ((ueTimed cfg).toMachine ord).init is).1

/-- In every reachable state the running timers are exactly those of `ueTimers`. -/
theorem ue_timers_exact (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT)
    (is : List (TInput (Dl ⊕ UeCmd))) :
    (ueRun cfg ord is).timers.isRunning = ueTimers (ueRun cfg ord is).st := by
  refine Machine.invariant (P := fun s : TState UeState UeT => s.timers.isRunning = ueTimers s.st)
    ?_ (ue_timers_stable cfg ord) is
  funext u; cases u <;> rfl

/-- Every reachable state of the UE satisfies `Ue.Inv`, for every timer configuration and every
sequence of messages (lost, duplicated or reordered ones included). -/
theorem ue_inv (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT)
    (is : List (TInput (Dl ⊕ UeCmd))) : Inv (ueRun cfg ord is).st := by
  refine Machine.invariant (P := fun s : TState UeState UeT => Inv s.st) inv_init ?_ is
  intro s i h
  cases i with
  | input x =>
    cases x with
    | inl m => exact inv_onDl cfg h m
    | inr c => exact inv_onCmd cfg h c
  | tick =>
    exact TimedMachine.handleExpiries_preserve (m := ueTimed cfg)
      (P := fun s => Inv s.st) (fun _ t h => inv_onExpiry cfg h t) _ _ h

/-- A procedure in progress is never left without a timer: its guard timer runs, or the UE waits
for a new authentication challenge with T3418 or T3420 running. -/
theorem ue_procedure_guarded (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT)
    (is : List (TInput (Dl ⊕ UeCmd))) (t : UeT)
    (ht : (ueRun cfg ord is).st.emm.guardTimer = some t) :
    (ueRun cfg ord is).timers.isRunning t = true ∨
      (ueRun cfg ord is).timers.isRunning .t3418 = true ∨
      (ueRun cfg ord is).timers.isRunning .t3420 = true := by
  rw [ue_timers_exact cfg ord is]
  generalize (ueRun cfg ord is).st = s at ht ⊢
  cases ha : s.auth with
  | none =>
    refine .inl ?_
    cases he : s.emm <;> simp [he, UeEmm.guardTimer] at ht <;> subst ht <;> simp [ueTimers, he, ha]
  | some w =>
    refine .inr ?_
    cases w <;> simp [ueTimers, ha]

end FiveGLean.TS24301.Machine
