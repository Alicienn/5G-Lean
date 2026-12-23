/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstUe

/-!
# TS 24.501 clauses 6.4.1.2 and 6.4.1.3: properties of the UE machine

* `Coh`: T3580 runs exactly while the procedure transaction is pending, which is exactly the state
  PDU SESSION ACTIVE PENDING (`init_coh`, `coh_input`, `coh_expiry`): the timer discipline.
* `start_*`: a request is sent only when no restriction of clauses 6.4.1.1 and 6.4.1.2 applies,
  with an unused PTI, and starts T3580 with its configured value.
* `accept_*`: the ACCEPT of the transaction stops T3580, releases the PTI and makes the PDU session
  PDU SESSION ACTIVE.
* The machine is a function: for every state and event the result is unique (determinism).
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core

theorem ue_handleEvent (cfg : Config) (s : TState UeSt UeTimer) (e : TEvent In UeTimer) :
    (ue cfg).handleEvent s e =
      ({ s with st := (handleEvent cfg s.st e).1,
                timers := s.timers.applyAll (handleEvent cfg s.st e).2.1 },
       (handleEvent cfg s.st e).2.2) := rfl

theorem init_coh : Coh ⟨({} : UeSt), Timers.empty, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Timers.isRunning]

/-- A result that stops T3580 and ends the transaction, or restarts it, gives a coherent state. -/
theorem coh_of_wf (s : TState UeSt UeTimer) (r : HookResult) (h : r.Wf) :
    Coh { s with st := r.1, timers := s.timers.applyAll r.2.1 } := by
  obtain ⟨h1, h2⟩ := h
  unfold Coh
  cases ht : r.1.txn with
  | none =>
    obtain ⟨hc, hp, hs⟩ := h1 ht
    simp only [hc, Timers.applyAll_cons, Timers.applyAll_nil, Timers.apply_stop, hp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Timers.stop_not_running]
    · simp
    · simp
    · intro _; exact hs
  | some t =>
    obtain ⟨⟨n, hc⟩, hp, hs⟩ := h2 t ht
    simp only [hc, Timers.applyAll_cons, Timers.applyAll_nil, Timers.apply_start, hp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Timers.start_running]
    · simp
    · intro t' h'; simp at h'; subst h'; exact hs
    · simp

theorem coh_same (s : TState UeSt UeTimer) (r : HookResult) (hc : Coh s) (h : UnchangedTxn s.st r) :
    Coh { s with st := r.1, timers := s.timers.applyAll r.2.1 } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := hc
  simp only [h4, Timers.applyAll_nil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact c1
  · rw [h1, h2]; exact c2
  · intro t ht; rw [h1] at ht; rw [h3]; exact c3 t ht
  · intro ht; rw [h1] at ht; rw [h3]; exact c4 ht

theorem onStart_wf_or_same (cfg : Config) (s : UeSt) (e : Env) (i : Intent) (p : Params)
    (hn : s.txn = none) :
    (onStart cfg s e i p).Wf ∨ UnchangedTxn s (onStart cfg s e i p) := by
  unfold onStart
  rw [hn]
  simp only
  cases hr : refusal e i with
  | some r => right; simp [UnchangedTxn]
  | none =>
    simp only
    cases hb : buildRequest e i p with
    | none => right; simp [UnchangedTxn]
    | some r =>
      left
      refine ⟨?_, ?_⟩
      · intro h; simp at h
      · intro t ht; simp at ht; subst ht; exact ⟨⟨_, rfl⟩, rfl, rfl⟩

theorem onAccept_wf (cfg : Config) (s : UeSt) (t : Txn) (m : AcceptMsg) : (onAccept cfg s t m).Wf := by
  refine ⟨?_, ?_⟩
  · intro _; simp [onAccept]
  · intro t' h; simp [onAccept] at h

theorem handleEvent_input_coh (cfg : Config) (hw : cfg.hooks.Wf) (s : TState UeSt UeTimer)
    (hc : Coh s) (i : In) :
    Coh ((ue cfg).handleEvent s (.input i)).1 := by
  rw [ue_handleEvent]
  cases i with
  | start e i p =>
    change Coh { s with st := (onStart cfg s.st e i p).1,
                        timers := s.timers.applyAll (onStart cfg s.st e i p).2.1 }
    cases ht : s.st.txn with
    | some t =>
      have : onStart cfg s.st e i p = (s.st, [], []) := by simp [onStart, ht]
      rw [this]; simpa [Timers.applyAll] using hc
    | none =>
      rcases onStart_wf_or_same cfg s.st e i p ht with h | h
      · exact coh_of_wf s _ h
      · exact coh_same s _ hc h
  | accept pti m =>
    cases ht : s.st.txn with
    | none =>
      have e1 : handleEvent cfg s.st (.input (.accept pti m)) = cfg.hooks.unexpectedAccept s.st pti m := by
        simp [handleEvent, ht]
      rw [e1]
      exact coh_same s _ hc (hw.unexpectedAccept s.st pti m)
    | some t =>
      by_cases hp : t.req.pti = pti
      · have e1 : handleEvent cfg s.st (.input (.accept pti m)) = onAccept cfg s.st t m := by
          simp [handleEvent, ht, hp]
        rw [e1]
        exact coh_of_wf s _ (onAccept_wf cfg s.st t m)
      · have e1 : handleEvent cfg s.st (.input (.accept pti m)) = cfg.hooks.unexpectedAccept s.st pti m := by
          simp [handleEvent, ht, hp]
        rw [e1]
        exact coh_same s _ hc (hw.unexpectedAccept s.st pti m)
  | reject pti c =>
    cases ht : s.st.txn with
    | none =>
      have e1 : handleEvent cfg s.st (.input (.reject pti c)) = cfg.hooks.unexpectedReject s.st pti c := by
        simp [handleEvent, ht]
      rw [e1]
      exact coh_same s _ hc (hw.unexpectedReject s.st pti c)
    | some t =>
      by_cases hp : t.req.pti = pti
      · have e1 : handleEvent cfg s.st (.input (.reject pti c)) = cfg.hooks.reject s.st t c := by
          simp [handleEvent, ht, hp]
        rw [e1]
        exact coh_of_wf s _ (hw.reject s.st t c)
      · have e1 : handleEvent cfg s.st (.input (.reject pti c)) = cfg.hooks.unexpectedReject s.st pti c := by
          simp [handleEvent, ht, hp]
        rw [e1]
        exact coh_same s _ hc (hw.unexpectedReject s.st pti c)
  | reset e =>
    exact coh_same s ({ s.st with lockout := s.st.lockout.reset e }, [], []) hc
      ⟨rfl, rfl, rfl, rfl⟩
  | otherSessions l =>
    exact coh_same s ({ s.st with otherEbis := l }, [], []) hc ⟨rfl, rfl, rfl, rfl⟩

/-- When T3580 expires while the transaction is pending (the timer has just stopped), the hook of
clause 6.4.1.7 restores the coherence: either the transaction ends or T3580 is restarted. -/
theorem coh_expiry (cfg : Config) (hw : cfg.hooks.Wf) (s : TState UeSt UeTimer) (t : Txn)
    (ht : s.st.txn = some t) :
    Coh { s with st := (handleEvent cfg s.st (.expiry .t3580)).1,
                 timers := s.timers.applyAll (handleEvent cfg s.st (.expiry .t3580)).2.1 } := by
  simp only [handleEvent, ht]
  exact coh_of_wf s _ (hw.expiry s.st t)

/-! ## Start of the procedure -/

theorem start_refused (cfg : Config) (s : UeSt) (e : Env) (i : Intent) (p : Params) (r : Refusal)
    (hn : s.txn = none) (h : refusal e i = some r) :
    onStart cfg s e i p = (s, [], [.refused r]) := by simp [onStart, hn, h]

/-- A request is sent only if no case of "the UE shall not request" applies. -/
theorem start_sent_mayRequest (cfg : Config) (s : UeSt) (e : Env) (i : Intent) (p : Params)
    (r : Request) (hn : s.txn = none) (h : Out.send r ∈ (onStart cfg s e i p).2.2) :
    mayRequest e i = true := by
  unfold onStart at h
  rw [hn] at h
  simp only at h
  split at h
  · simp at h
  · rename_i hr
    split at h
    · simp at h
    · rename_i r' hb
      exact buildRequest_mayRequest hb

/-- The PTI of a sent request is not used. -/
theorem start_sent_pti (cfg : Config) (s : UeSt) (e : Env) (i : Intent) (p : Params)
    (r : Request) (hn : s.txn = none) (h : Out.send r ∈ (onStart cfg s e i p).2.2) :
    r.pti ∉ e.usedPtis := by
  unfold onStart at h
  rw [hn] at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i r' hb
      simp only [List.mem_singleton, Out.send.injEq] at h
      subst h
      exact buildRequest_pti_unused hb

/-- Sending starts T3580 with its configured value and the PDU session is PDU SESSION ACTIVE
PENDING. -/
theorem start_sent_timer (cfg : Config) (s : UeSt) (e : Env) (i : Intent) (p : Params)
    (r : Request) (hn : s.txn = none) (h : Out.send r ∈ (onStart cfg s e i p).2.2) :
    (onStart cfg s e i p).2.1 = [.start .t3580 (cfg.timers .t3580)] ∧
    (onStart cfg s e i p).1.state = .pduSessionActivePending ∧
    (onStart cfg s e i p).1.pt = .procedureTransactionPending := by
  unfold onStart at h ⊢
  rw [hn] at h ⊢
  simp only at h ⊢
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp

/-! ## The ACCEPT -/

theorem accept_stops_t3580 (cfg : Config) (s : UeSt) (t : Txn) (m : AcceptMsg) :
    (onAccept cfg s t m).2.1 = [.stop .t3580] ∧ (onAccept cfg s t m).1.state = .pduSessionActive ∧
    (onAccept cfg s t m).1.pt = .procedureTransactionInactive ∧ (onAccept cfg s t m).1.txn = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem accept_established (cfg : Config) (s : UeSt) (t : Txn) (m : AcceptMsg) :
    Out.established ∈ (onAccept cfg s t m).2.2 := by simp [onAccept]

/-- The ACCEPT of the transaction with its PTI is handled by `onAccept`. -/
theorem accept_matching (cfg : Config) (s : UeSt) (t : Txn) (m : AcceptMsg) (h : s.txn = some t) :
    handleEvent cfg s (.input (.accept t.req.pti m)) = onAccept cfg s t m := by
  simp [handleEvent, h]

/-- The machine is deterministic: the handler is a function (every event has exactly one result). -/
theorem deterministic (cfg : Config) (s : TState UeSt UeTimer) (e : TEvent In UeTimer) :
    ∀ r₁ r₂, r₁ = (ue cfg).handleEvent s e → r₂ = (ue cfg).handleEvent s e → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂; rw [h₁, h₂]

theorem reset_lockout (cfg : Config) (s : UeSt) (e : ResetEvent) :
    (handleEvent cfg s (.input (.reset e))).1.lockout = .none := rfl

end FiveGLean.TS24501.SM.Est
