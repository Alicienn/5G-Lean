/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregUe
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Properties of the UE-initiated de-registration

* `retx_le_four`, `retx_run`: the DEREGISTRATION REQUEST is retransmitted at most
  four times, in every reachable state.
* `onT3521_progress`: every expiry of T3521 either retransmits (one more
  retransmission, T3521 restarted) or ends the procedure with a local
  de-registration; `onT3521_fifth` the fifth expiry ends it.
* `send_switchOff_no_t3521`: a de-registration with "switch off" starts no T3521.
* `usimRemoval_switchOff`: the USIM removal is sent with "switch off".
* `finish_state`, `onAccept_state`, `onT3521_state`: after completion the UE is in
  5GMM-DEREGISTERED or 5GMM-NULL (for every access of the access type).
* `Amf.switchOff_no_accept`, `Amf.accept_of_normal`: the AMF answers with a
  DEREGISTRATION ACCEPT iff the type is not "switch off" (in a normal cell).
-/

namespace FiveGLean.TS24501.MM.Dereg.Ue

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## The retransmission counter -/

theorem send_retx (cfg : Config) (u : UeMm) (s : St) (t : Bool) (r : Req) :
    (send cfg u s t r).1.2.retx = 0 := rfl

theorem idle_retx (s : St) : (idle s).retx = 0 := rfl

theorem finish_retx (cfg : Config) (u : UeMm) (s : St) (r : Req) (e : List Out) :
    (finish cfg u s r e).1.2.retx = 0 := rfl

/-- Every handler keeps the counter at most 4. The proof splits every
conditional and unfolds the helpers. -/
macro "retx_tac" : tactic =>
  `(tactic| (repeat' split) <;> simp_all [finish, finishAs, idle, send, onLowerLayerFailure, abortTaiOut, revert, apply_ite St.retx, apply_ite Prod.snd, apply_ite Prod.fst] <;> omega)

theorem onTime_retx (cfg : Config) (u : UeMm) (s : St) (t : Bool) (h : s.retx ≤ 4) :
    (onTime cfg u s t).1.2.retx ≤ 4 := by
  unfold onTime; retx_tac

theorem onT3521_retx (cfg : Config) (u : UeMm) (s : St) (h : s.retx ≤ 4) :
    (onT3521 cfg u s).1.2.retx ≤ 4 := by
  unfold onT3521; retx_tac

theorem onBarred_retx (cfg : Config) (u : UeMm) (s : St) (b : _) (c : Nat) (x : Bool) (h : s.retx ≤ 4) :
    (onBarred cfg u s b c x).1.2.retx ≤ 4 := by
  unfold onBarred; retx_tac

theorem onTransmissionFailure_retx (cfg : Config) (u : UeMm) (s : St) (t c i : Bool) (h : s.retx ≤ 4) :
    (onTransmissionFailure cfg u s t c i).1.2.retx ≤ 4 := by
  unfold onTransmissionFailure; retx_tac

/-- The retransmission counter never exceeds 4. -/
theorem retx_le_four (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × St)
    (e : TEvent In UeTimer) (hs : s.2.retx ≤ 4) : (ueHandle cfg tc s e).1.2.retx ≤ 4 := by
  cases e with
  | expiry t => cases t <;> simp [ueHandle] <;> first | exact onT3521_retx cfg _ _ hs | exact hs
  | input i =>
    cases i <;> simp only [ueHandle] <;> (try split) <;>
      first
      | exact hs
      | exact onT3521_retx cfg _ _ hs
      | exact onBarred_retx cfg _ _ _ _ _ hs
      | exact onTransmissionFailure_retx cfg _ _ _ _ _ hs
      | exact onTime_retx cfg _ _ _ hs
      | (unfold onSent; retx_tac)
      | (unfold onWindow; retx_tac)
      | (unfold onAccept; retx_tac)
      | (unfold onNetworkRequest; retx_tac)
      | (unfold onEmergency; retx_tac)
      | (unfold onSuspended; retx_tac)
      | (unfold onTaiChanged; retx_tac)
      | (unfold onAlleviated; retx_tac)
      | (unfold onRegistered; retx_tac)
      | (unfold onLowerLayerFailure; retx_tac)
      | (simp [send])

/-- In every reachable state the counter is at most 4. -/
theorem retx_run (cfg : Config) (u0 : UeMm) (ord : ExpiryOrder UeTimer)
    (is : List (TInput In)) :
    (((ue cfg u0).toMachine ord).run ((ue cfg u0).toMachine ord).init is).1.st.2.retx ≤ 4 :=
  TimedMachine.invariant_of_handle (P := fun s => s.2.retx ≤ 4)
    (fun tc s e hs => retx_le_four cfg tc s e hs) (by simp [ue]) ord is

/-! ## T3521 -/

/-- Each expiry of T3521 (not "switch off", not annex C) either retransmits the
request once more and restarts T3521, with fewer than 4 retransmissions made, or
ends the procedure with a local de-registration. -/
theorem onT3521_progress (cfg : Config) (u : UeMm) (s : St) (r : Req) (m : ReqMsg)
    (ho : s.ongoing = some r) (hm : s.msg = some m) (hsw : r.switchOff = false)
    (ha : r.annexC = false) :
    let x := onT3521 cfg u s
    (s.retx < 4 ∧ x.1.2.retx = s.retx + 1 ∧ x.1.2.ongoing = s.ongoing
        ∧ TimerCmd.start .t3521 (cfg.timers .t3521) ∈ x.2.1 ∧ Out.request m ∈ x.2.2)
      ∨ (x.1.2.ongoing = none ∧ Out.localDeregistration ∈ x.2.2) := by
  simp only [onT3521, ho, hm, hsw, ha]
  by_cases h : s.retx < 4
  · simp [h]
  · simp [h, finishAs, idle]

/-- The fifth expiry of T3521 ends the procedure: the UE de-registers locally and
enters the final state for every access of the request. -/
theorem onT3521_fifth (cfg : Config) (u : UeMm) (s : St) (r : Req) (m : ReqMsg)
    (ho : s.ongoing = some r) (hm : s.msg = some m) (hsw : r.switchOff = false)
    (ha : r.annexC = false) (h4 : s.retx = 4) :
    let x := onT3521 cfg u s
    x.1.2.ongoing = none ∧ Out.localDeregistration ∈ x.2.2 ∧ x.1.1 = setScope u r.scope (abortState cfg r)
      ∧ Out.request m ∉ x.2.2 := by
  simp [onT3521, ho, hm, hsw, ha, h4, finishAs, idle]

/-- With the conditions of annex C there is no retransmission. -/
theorem onT3521_annexC (cfg : Config) (u : UeMm) (s : St) (r : Req) (m : ReqMsg)
    (ho : s.ongoing = some r) (hm : s.msg = some m) (hsw : r.switchOff = false)
    (ha : r.annexC = true) :
    let x := onT3521 cfg u s
    x.1.2.ongoing = none ∧ Out.releaseN1 ∈ x.2.2 ∧ (∀ v, TimerCmd.start UeTimer.t3521 v ∉ x.2.1) := by
  simp [onT3521, ho, hm, hsw, ha, idle]

/-- One round of the procedure takes at most five expiries: the measure
`4 - retx` decreases at each expiry that does not end the procedure. -/
theorem onT3521_measure (cfg : Config) (u : UeMm) (s : St) (r : Req) (m : ReqMsg)
    (ho : s.ongoing = some r) (hm : s.msg = some m) (hsw : r.switchOff = false)
    (ha : r.annexC = false) (h : (onT3521 cfg u s).1.2.ongoing ≠ none) :
    4 - (onT3521 cfg u s).1.2.retx < 4 - s.retx ∧ s.retx < 4 := by
  rcases onT3521_progress cfg u s r m ho hm hsw ha with ⟨h1, h2, _⟩ | ⟨h1, _⟩
  · omega
  · exact absurd h1 h

/-! ## Switch off -/

theorem selectIdentity_cmds (cfg : Config) (u : UeMm) (r : Req) (t : Bool) :
    ∀ c ∈ (selectIdentity cfg u r t).2.2, ∃ v, c = TimerCmd.start UeTimer.t3519 v := by
  intro c hc
  unfold selectIdentity at hc
  generalize (if r.scope == Scope.nonThreeGpp then Access.nonThreeGpp else Access.threeGpp) = a at hc
  cases hg : (u.acc a).guti with
  | some g => simp [hg] at hc
  | none =>
    simp only [hg] at hc
    repeat' split at hc
    all_goals simp_all

/-- A de-registration with "switch off" starts no T3521. -/
theorem send_switchOff_no_t3521 (cfg : Config) (u : UeMm) (s : St) (t : Bool) (r : Req)
    (h : (norm cfg r).switchOff = true) :
    ∀ v, TimerCmd.start UeTimer.t3521 v ∉ (send cfg u s t r).2.1 := by
  intro v hv
  simp only [send, h, ite_true, List.nil_append] at hv
  obtain ⟨w, hw⟩ := selectIdentity_cmds cfg u (norm cfg r) t _ (by simpa [message] using hv)
  cases hw

/-- Through the handler: a start with "switch off" (or USIM removal) starts no
T3521, and the request is sent with the 5 seconds window. -/
theorem start_switchOff (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × St) (r : Req)
    (h : (norm cfg r).switchOff = true) :
    let x := ueHandle cfg tc s (.input (.start r))
    ∀ v, TimerCmd.start UeTimer.t3521 v ∉ x.2.1 := by
  intro x v hv
  simp only [x, ueHandle] at hv
  split at hv
  · exact send_switchOff_no_t3521 cfg _ _ _ r h v hv
  · simp at hv

/-- The USIM removal is sent with "switch off" in the De-registration type IE. -/
theorem usimRemoval_switchOff (cfg : Config) (r : Req) (hr : r.usimRemoval = true) :
    (norm cfg r).switchOff = true := by
  simp [norm, hr]

theorem norm_scope (cfg : Config) (r : Req) : (norm cfg r).scope = r.scope := by
  unfold norm; split <;> rfl

/-- A "normal" de-registration (not switch off, not USIM removal) starts T3521. -/
theorem send_normal_t3521 (cfg : Config) (u : UeMm) (s : St) (t : Bool) (r : Req)
    (h : (norm cfg r).switchOff = false) :
    TimerCmd.start UeTimer.t3521 (cfg.timers .t3521) ∈ (send cfg u s t r).2.1 := by
  simp [send, h]

/-! ## The state after completion -/

theorem finalState_cases (cfg : Config) (r : Req) :
    finalState cfg r = .null ∨ ∃ sub, finalState cfg r = .deregistered sub := by
  unfold finalState; split <;> simp

theorem abortState_cases (cfg : Config) (r : Req) :
    abortState cfg r = .null ∨ ∃ sub, abortState cfg r = .deregistered sub := by
  unfold abortState; split <;> simp

theorem setScope_state (u : UeMm) (sc : Scope) (st : UeState) (a : Access)
    (h : sc.covers a = true) : ((setScope u sc st).acc a).state = st := by
  cases a <;> cases sc <;> simp_all [setScope, Scope.covers, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

/-- Sending the request enters 5GMM-DEREGISTERED-INITIATED for the accesses. -/
theorem send_state (cfg : Config) (u : UeMm) (s : St) (t : Bool) (r0 : Req) :
    ∀ a, r0.scope.covers a = true → (((send cfg u s t r0).1.1).acc a).state = .deregisteredInitiated := by
  intro a ha
  have h2 := norm_scope cfg r0
  exact setScope_state _ _ _ _ (by rw [h2]; exact ha)

/-- After a local de-registration or the completion, every access of the access
type is in 5GMM-NULL or 5GMM-DEREGISTERED. -/
theorem finish_state (cfg : Config) (u : UeMm) (s : St) (r : Req) (e : List Out) (a : Access)
    (h : r.scope.covers a = true) :
    ((finish cfg u s r e).1.1.acc a).state = .null ∨
      ∃ sub, ((finish cfg u s r e).1.1.acc a).state = .deregistered sub := by
  simp only [finish, finishAs, setScope_state _ _ _ _ h]
  exact finalState_cases cfg r

theorem finish_idle (cfg : Config) (u : UeMm) (s : St) (r : Req) (e : List Out) :
    (finish cfg u s r e).1.2.ongoing = none := rfl

theorem enterFinal_state (u : UeMm) (sc : Scope) (st : UeState) (a : Access)
    (h : sc.covers a = true) :
    ((enterFinal u sc st).acc a).state = keepSubstate (u.acc a).state st := by
  have h3 : Scope.threeGpp.accesses = [Access.threeGpp] := by decide
  have hn : Scope.nonThreeGpp.accesses = [Access.nonThreeGpp] := by decide
  have hb : Scope.both.accesses = [Access.threeGpp, Access.nonThreeGpp] := by decide
  unfold enterFinal
  cases sc <;> cases a <;> first
    | (simp [Scope.covers] at h; done)
    | (rw [h3]; rfl)
    | (rw [hn]; rfl)
    | (rw [hb]; rfl)

/-- `keepSubstate` gives the final state, or a 5GMM-DEREGISTERED substate. -/
theorem keepSubstate_cases (cur st : UeState) :
    keepSubstate cur st = st ∨
      ((∃ sub, keepSubstate cur st = .deregistered sub) ∧ (∃ sub, cur = .deregistered sub)) := by
  unfold keepSubstate; split
  · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · exact Or.inl rfl

theorem enterFinal_suci (u : UeMm) (sc : Scope) (st : UeState) :
    (enterFinal u sc st).suci = u.suci := by
  have h3 : Scope.threeGpp.accesses = [Access.threeGpp] := by decide
  have hn : Scope.nonThreeGpp.accesses = [Access.nonThreeGpp] := by decide
  have hb : Scope.both.accesses = [Access.threeGpp, Access.nonThreeGpp] := by decide
  unfold enterFinal
  cases sc
  · rw [h3]; rfl
  · rw [hn]; rfl
  · rw [hb]; rfl

/-- The DEREGISTRATION ACCEPT completes the procedure: T3521 and T3519 are
stopped, the stored SUCI is deleted, the PDU sessions of each access are
released and each access that waited for the accept is in 5GMM-NULL (disabling of
5GS services) or 5GMM-DEREGISTERED. -/
theorem onAccept_complete (cfg : Config) (u : UeMm) (s : St) (r : Req) (ho : s.ongoing = some r)
    (hsw : r.switchOff = false) :
    let x := onAccept cfg u s
    x.1.2.ongoing = none ∧ x.1.1.suci = none ∧ TimerCmd.stop UeTimer.t3521 ∈ x.2.1
      ∧ TimerCmd.stop UeTimer.t3519 ∈ x.2.1
      ∧ (∀ a, r.scope.covers a = true → Out.releaseSessions a ∈ x.2.2)
      ∧ (∀ a, r.scope.covers a = true → (u.acc a).state = .deregisteredInitiated →
          (x.1.1.acc a).state = finalState cfg r) := by
  simp only [onAccept, ho, hsw, Bool.false_eq_true, ite_false]
  refine ⟨by simp [idle], by simp [enterFinal_suci], by simp, by simp, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append, releases, releasesScope, List.mem_flatMap]
    left
    exact ⟨a, by simp [Scope.accesses, List.mem_filter]; cases a <;> simp [ha], by simp⟩
  · intro a ha hw
    have hu : ({ u with suci := none } : UeMm).acc a = u.acc a := by cases a <;> rfl
    rw [enterFinal_state _ _ _ _ ha, hu, hw]
    rfl

/-- After the accept, every access of the request is in 5GMM-NULL or
5GMM-DEREGISTERED. -/
theorem onAccept_state (cfg : Config) (u : UeMm) (s : St) (r : Req) (ho : s.ongoing = some r)
    (hsw : r.switchOff = false) (a : Access) (h : r.scope.covers a = true) :
    ((onAccept cfg u s).1.1.acc a).state = .null ∨
      ∃ sub, ((onAccept cfg u s).1.1.acc a).state = .deregistered sub := by
  simp only [onAccept, ho, hsw, Bool.false_eq_true, ite_false]
  rw [enterFinal_state _ _ _ _ h]
  rcases keepSubstate_cases (({ u with suci := none } : UeMm).acc a).state (finalState cfg r) with hs | ⟨hs, _⟩
  · rw [hs]
    exact finalState_cases cfg r
  · exact Or.inr hs

/-- A switch-off de-registration ends in 5GMM-DEREGISTERED when the request has
been sent or the window has elapsed. -/
theorem onSent_state (cfg : Config) (u : UeMm) (s : St) (r : Req) (ho : s.ongoing = some r)
    (hsw : r.switchOff = true) (a : Access) (h : r.scope.covers a = true) :
    ((onSent cfg u s).1.1.acc a).state = .deregistered cfg.deregSub := by
  simp only [onSent, ho, hsw, ite_true, finish, finishAs]
  rw [setScope_state _ _ _ _ h]
  simp [finalState, hsw]

theorem onWindow_state (cfg : Config) (u : UeMm) (s : St) (r : Req) (ho : s.ongoing = some r)
    (hsw : r.switchOff = true) (a : Access) (h : r.scope.covers a = true) :
    ((onWindow cfg u s).1.1.acc a).state = .deregistered cfg.deregSub := by
  simp only [onWindow, ho, hsw, ite_true, finish, finishAs]
  rw [setScope_state _ _ _ _ h]
  simp [finalState, hsw]

/-- The lower layer failure ends the procedure in the final state. -/
theorem onLowerLayerFailure_state (cfg : Config) (u : UeMm) (s : St) (r : Req)
    (ho : s.ongoing = some r) (a : Access) (h : r.scope.covers a = true) :
    ((onLowerLayerFailure cfg u s).1.1.acc a).state = abortState cfg r := by
  simp only [onLowerLayerFailure, ho, finishAs, abortState]
  exact setScope_state _ _ _ _ h

/-- After the fifth expiry the UE is in 5GMM-NULL or 5GMM-DEREGISTERED. -/
theorem onT3521_state (cfg : Config) (u : UeMm) (s : St) (r : Req) (m : ReqMsg)
    (ho : s.ongoing = some r) (hm : s.msg = some m) (hsw : r.switchOff = false)
    (ha : r.annexC = false) (h4 : s.retx = 4) (a : Access) (h : r.scope.covers a = true) :
    ((onT3521 cfg u s).1.1.acc a).state = .null ∨
      ∃ sub, ((onT3521 cfg u s).1.1.acc a).state = .deregistered sub := by
  have := (onT3521_fifth cfg u s r m ho hm hsw ha h4).2.2.1
  rw [this, setScope_state _ _ _ _ h]
  exact abortState_cases cfg r

/-- Barring before the request is sent: no signalling is started (the request is
not sent, T3521 is stopped) unless the UE de-registers locally at once. -/
theorem onBarred_not_started (cfg : Config) (u : UeMm) (s : St) (r : Req) (b : _root_.FiveGLean.TS24501.MM.Reg.Barring) (cat : Nat)
    (ho : s.ongoing = some r) (hn : cfg.localDeregImmediate = false)
    (hb : _root_.FiveGLean.TS24501.MM.Reg.barringReaction b cat false = .asCaseB) :
    let x := onBarred cfg u s b cat false
    x.1.2.ongoing = none ∧ x.1.2.waitingBarring = some r ∧ TimerCmd.stop UeTimer.t3521 ∈ x.2.1
      ∧ x.2.2 = [] := by
  simp [onBarred, ho, hb, hn]

/-! ## The AMF -/

namespace Amf

theorem completeAll_no_accept (l : List Access) (s : St) (o : List Out) (h : Out.accept ∉ o) :
    Out.accept ∉ (completeAll l s o).2 := by
  induction l generalizing s o with
  | nil => exact h
  | cons a l ih =>
    apply ih
    simp [enterDeregistered, h]

theorem enterDeregistered_state (s : St) (a b : Access) :
    ((enterDeregistered s a).1.state b = .deregistered) ∨ (b ≠ a ∧ (enterDeregistered s a).1.state b = s.state b) := by
  cases a <;> cases b <;> simp [enterDeregistered, St.state, St.setState]

theorem completeAll_keep (l : List Access) (s : St) (o : List Out) (b : Access)
    (h : s.state b = .deregistered) : (completeAll l s o).1.state b = .deregistered := by
  induction l generalizing s o with
  | nil => exact h
  | cons a l ih =>
    apply ih
    rcases enterDeregistered_state s a b with h1 | ⟨_, h1⟩
    · exact h1
    · rw [h1]; exact h

/-- Every access of the list is in 5GMM-DEREGISTERED afterwards. -/
theorem completeAll_state (l : List Access) (s : St) (o : List Out) (b : Access) (hb : b ∈ l) :
    (completeAll l s o).1.state b = .deregistered := by
  induction l generalizing s o with
  | nil => cases hb
  | cons a l ih =>
    cases List.mem_cons.mp hb with
    | inl hab =>
      subst hab
      rcases enterDeregistered_state s b b with h1 | ⟨h, _⟩
      · exact completeAll_keep l _ _ _ h1
      · exact absurd rfl h
    | inr hl => exact ih _ _ hl

/-- With "switch off" the AMF sends no DEREGISTRATION ACCEPT. -/
theorem switchOff_no_accept (c : Cell) (b : Bool) (s : St) (m : ReqMsg) (h : m.switchOff = true) :
    Out.accept ∉ (onRequest c b s m).2 := by
  simp only [onRequest, onRequestWith, h, ite_true, List.append_nil]
  exact completeAll_no_accept _ _ _ (by simp)

/-- In a normal cell, a request that is not "switch off" is answered with a
DEREGISTRATION ACCEPT, and every access of the access type is
5GMM-DEREGISTERED in the AMF. -/
theorem accept_of_normal (b : Bool) (s : St) (m : ReqMsg) (h : m.switchOff = false) :
    Out.accept ∈ (onRequest .normal b s m).2 ∧
      ∀ a, m.scope.covers a = true → (onRequest .normal b s m).1.state a = .deregistered := by
  simp only [onRequest, onRequestWith, h, abnormal, Bool.false_eq_true, ite_false]
  refine ⟨by simp, ?_⟩
  intro a ha
  exact completeAll_state _ _ _ a (by simp [Scope.accesses, List.mem_filter]; cases a <;> simp [ha])

end Amf

end FiveGLean.TS24501.MM.Dereg.Ue
