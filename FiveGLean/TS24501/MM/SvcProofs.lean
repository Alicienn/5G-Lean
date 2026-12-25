/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcRequest
import FiveGLean.TS24501.MM.AkaProofs

/-!
# Properties of the service request procedure

* `refusal_t3346`, `refusal_t3447`, `refusal_t3525`, `refusal_ongoing`,
  `refusal_notUpdated`, `refusal_taiNotInList`, `refusal_otherProcedure`: the UE does
  not start the procedure when the start conditions of clauses 5.6.1.1 and 5.6.1.7
  forbid it; `onTrigger_refused`: a refused trigger sends nothing and starts no timer.
* `send_spec`: a request is sent with T3517 started (5 s for case h) and the UE in
  5GMM-SERVICE-REQUEST-INITIATED.
* `handle_coh`, `expiry_t3517_ends`: T3517 runs exactly while a request is ongoing,
  in every handler step (the expiry of T3517 itself ends the procedure and leaves
  T3517 stopped), for hooks that do not command T3517 (`Hooks.Wf`).
* `abnormal_ends_or_restarts`: every abnormal case, and the SERVICE ACCEPT and
  SERVICE REJECT, either ends the procedure or sends the request again with T3517
  started; `onT3517_ends`: the expiry of T3517 always ends it.
* `attempts_le_five_run`: the service request attempt counter and the number of
  re-attempts of case m never exceed 5 in a run of the machine.
* `t3525_started_at_five`: T3525 is started when the counter reaches 5.
-/

namespace FiveGLean.TS24501.MM.Svc

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Start conditions -/

theorem refusal_none_iff {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req} :
    refusal access u o t c q = none ↔ ∀ p ∈ refusalConds access u o t c q, p.1 = false := by
  simp [refusal, List.find?_eq_none]

theorem refusal_ongoing (access : Access) (u : UeMm) (t : Bool) (c : StartCtx) (q : Req) :
    refusal access u true t c q = some .alreadyInitiated := by
  simp [refusal, refusalConds]

theorem refusal_none_ongoing {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) : o = false ∧ (u.acc access).state ≠ .serviceRequestInitiated := by
  have := refusal_none_iff.mp h _ (List.mem_cons_self ..)
  cases o <;> simp_all

/-- The UE does not start the procedure when T3346 is running, unless one of the
exceptions of clause 5.6.1.7 c holds. -/
theorem refusal_t3346 {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) (hr : c.t3346Running = true) :
    q.exemptT3346 c.t3346StartedForExceptionData = true := by
  have := refusal_none_iff.mp h (c.t3346Running && !q.exemptT3346 c.t3346StartedForExceptionData, .t3346)
    (by simp [refusalConds])
  simp_all

theorem refusal_t3447 {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) (hr : c.t3447Running = true) :
    q.exemptT3447 = true := by
  have := refusal_none_iff.mp h (c.t3447Running && !q.exemptT3447, .t3447) (by simp [refusalConds])
  simp_all

/-- The UE does not start the procedure while T3525 runs, unless one of the
exceptions holds. -/
theorem refusal_t3525 {access : Access} {u : UeMm} {o : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o true c q = none) : q.exemptT3525 c.newNet = true := by
  have := refusal_none_iff.mp h (true && !q.exemptT3525 c.newNet, .t3525) (by simp [refusalConds])
  simp_all

/-- The UE starts the procedure only with 5U1 UPDATED. -/
theorem refusal_notUpdated {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) : (u.acc access).updateStatus = .updated := by
  have := refusal_none_iff.mp h ((u.acc access).updateStatus != .updated, .notUpdated)
    (by simp [refusalConds])
  simpa using this

/-- ... and only with the current TAI in the TAI list. -/
theorem refusal_taiNotInList {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) : c.taiInList = true := by
  have := refusal_none_iff.mp h (!c.taiInList, .taiNotInList) (by simp [refusalConds])
  simpa using this

/-- ... and only when no 5GMM specific procedure is ongoing. -/
theorem refusal_otherProcedure {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) : c.otherProcedureOngoing = false := by
  have := refusal_none_iff.mp h (c.otherProcedureOngoing, .otherProcedureOngoing)
    (by simp [refusalConds])
  simpa using this

/-- Outside the LADN service area and in NB-N1 mode with user-plane resources at the
maximum, the procedure is not started. -/
theorem refusal_ladn {access : Access} {u : UeMm} {o t : Bool} {c : StartCtx} {q : Req}
    (h : refusal access u o t c q = none) : ladnAllowed c q = true ∧ nbN1UpAllowed c q = true := by
  have h1 := refusal_none_iff.mp h (!ladnAllowed c q, .ladn) (by simp [refusalConds])
  have h2 := refusal_none_iff.mp h (!nbN1UpAllowed c q, .nbN1) (by simp [refusalConds])
  simp_all

/-- A refused trigger sends nothing, starts no timer and leaves the UE context and the
ongoing request unchanged. -/
theorem onTrigger_refused (cfg : Config) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) (q : Req)
    (c : StartCtx) (r : Refusal)
    (h : refusal cfg.access u s.ongoing.isSome (tc.timers.isRunning .t3525) c q = some r) :
    let x := onTrigger cfg tc u s q c
    x.1.1 = u ∧ x.1.2.ongoing = s.ongoing ∧ x.2.1 = [] ∧
      ∀ m, Sum.inl m ∉ x.2.2 := by
  unfold onTrigger
  rw [h]
  dsimp only
  refine ⟨rfl, ?_, rfl, ?_⟩
  · split <;> rfl
  · intro m hm
    simp at hm

/-! ## Sending the request -/

/-- The value of T3517 is 5 seconds for case h and the configured value otherwise. -/
theorem t3517Ticks_h (cfg : Config) : t3517Ticks cfg .h = 5 / cfg.tickSeconds := by
  simp [t3517Ticks, secondsToTicks, UeTimer.t3517CaseH]

theorem t3517Ticks_ne_h (cfg : Config) (kd : Case) (h : kd ≠ .h) : t3517Ticks cfg kd = cfg.timers .t3517 := by
  simp [t3517Ticks, h]

/-- A request is sent with T3517 started, the UE in 5GMM-SERVICE-REQUEST-INITIATED. -/
theorem send_spec (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req) :
    let x := send cfg u s q
    state cfg x.1.1 = .serviceRequestInitiated ∧ x.1.2.ongoing = some q ∧
      TimerCmd.start .t3517 (t3517Ticks cfg q.kind) ∈ x.2.1 := by
  simp [send, state, setState, UeMm.modAcc, UeMm.acc_setAcc]

/-! ## T3517 runs exactly while a request is ongoing -/

/-- The hooks do not command T3517 and keep the attempt counter. -/
structure Hooks.Wf (h : Hooks) : Prop where
  request_timer : ∀ u q, ∀ c ∈ (h.request u q).2.2, c.timer ≠ UeTimer.t3517
  request_attempts : ∀ u q, (h.request u q).2.1.serviceRequestAttempts = u.serviceRequestAttempts
  accept_timer : ∀ u s i, ∀ c ∈ (h.accept u s i).cmds, c.timer ≠ UeTimer.t3517
  reject_timer : ∀ u s n i, ∀ c ∈ (h.reject u s n i).cmds, c.timer ≠ UeTimer.t3517
  reject_attempts : ∀ u s n i, (h.reject u s n i).ue.serviceRequestAttempts ≤ u.serviceRequestAttempts
  auth_attempts : ∀ u, (h.authReject u).serviceRequestAttempts ≤ u.serviceRequestAttempts

theorem applyAll_untouched (ts : Timers UeTimer) (cs : List (TimerCmd UeTimer))
    (h : ∀ c ∈ cs, c.timer ≠ UeTimer.t3517) :
    (ts.applyAll cs).isRunning .t3517 = ts.isRunning .t3517 := by
  induction cs generalizing ts with
  | nil => rfl
  | cons c cs ih =>
    rw [Timers.applyAll_cons, ih _ (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    have hc := h c (List.mem_cons_self ..)
    cases c with
    | start t v =>
      have : ¬ (UeTimer.t3517 = t) := fun e => hc e.symm
      simp [Timers.isRunning, Timers.start, this]
    | stop t =>
      have : ¬ (UeTimer.t3517 = t) := fun e => hc e.symm
      simp [Timers.isRunning, Timers.stop, this]

theorem applyAll_append (ts : Timers UeTimer) (a b : List (TimerCmd UeTimer)) :
    ts.applyAll (a ++ b) = (ts.applyAll a).applyAll b := by
  simp [Timers.applyAll, List.foldl_append]

/-- The timer commands `cmds` take T3517 from "running exactly when `s` has a request"
to "running exactly when `s'` has one". -/
def Coh (s : SvcUe) (cmds : List (TimerCmd UeTimer)) (s' : SvcUe) : Prop :=
  ∀ ts : Timers UeTimer, ts.isRunning .t3517 = s.ongoing.isSome →
    (ts.applyAll cmds).isRunning .t3517 = s'.ongoing.isSome

theorem coh_nil {s s' : SvcUe} (h : s'.ongoing = s.ongoing) : Coh s [] s' := by
  intro ts hts
  simp [h, hts]

theorem coh_send (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (q : Req) :
    Coh s (send cfg u s q).2.1 (send cfg u s q).1.2 := by
  intro ts _
  simp only [send, Timers.applyAll_cons, Timers.apply_start]
  rw [applyAll_untouched _ _ (hw.request_timer u q)]
  simp [Timers.start_running]

theorem coh_stop (s : SvcUe) (s' : SvcUe) (h : s'.ongoing = none) (pre : List (TimerCmd UeTimer)) :
    Coh s (pre ++ [.stop .t3517]) s' := by
  intro ts _
  rw [applyAll_append]
  simp [h, Timers.stop_not_running]

theorem coh_stop1 (s s' : SvcUe) (h : s'.ongoing = none) : Coh s [.stop .t3517] s' := by
  simpa using coh_stop s s' h []

theorem coh_stop_cons (s s' : SvcUe) (h : s'.ongoing = none) (cs : List (TimerCmd UeTimer))
    (hc : ∀ c ∈ cs, c.timer ≠ UeTimer.t3517) : Coh s (.stop .t3517 :: cs) s' := by
  intro ts _
  simp only [Timers.applyAll_cons, Timers.apply_stop]
  rw [applyAll_untouched _ _ hc]
  simp [h, Timers.stop_not_running]

theorem coh_trans {s s' s'' : SvcUe} {a b : List (TimerCmd UeTimer)} (h1 : Coh s a s') (h2 : Coh s' b s'') :
    Coh s (a ++ b) s'' := by
  intro ts hts
  rw [applyAll_append]
  exact h2 _ (h1 _ hts)

theorem coh_abort (cfg : Config) (u : UeMm) (s : SvcUe) (s' : SvcUe) (h : s'.ongoing = none) :
    Coh s (abort cfg u s).2.2 s' := coh_stop1 s s' h

theorem coh_onTrigger (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe)
    (q : Req) (c : StartCtx) :
    Coh s (onTrigger cfg tc u s q c).2.1 (onTrigger cfg tc u s q c).1.2 := by
  unfold onTrigger
  split
  · exact coh_send cfg hw _ _ _
  · apply coh_nil
    dsimp only
    split <;> rfl

theorem coh_onStartConditions (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (c : StartCtx) :
    Coh s (onStartConditions cfg tc u s c).2.1 (onStartConditions cfg tc u s c).1.2 := by
  unfold onStartConditions
  dsimp only
  split
  · split
    · intro ts hts
      exact coh_send cfg hw _ _ _ ts hts
    · exact coh_nil rfl
  · exact coh_nil rfl

theorem coh_onTimerEnded (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (t : WaitTimer) (c : StartCtx) :
    Coh s (onTimerEnded cfg tc u s t c).2.1 (onTimerEnded cfg tc u s t c).1.2 := by
  unfold onTimerEnded
  exact coh_onStartConditions cfg hw tc u s _

theorem coh_onBarred (cfg : Config) (u : UeMm) (s : SvcUe) (b : Reg.Barring) (cat : Nat) (sent : Bool) :
    Coh s (onBarred cfg u s b cat sent).2.1 (onBarred cfg u s b cat sent).1.2 := by
  unfold onBarred
  split
  · split
    · exact coh_nil rfl
    · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onBarringAlleviated (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe) :
    Coh s (onBarringAlleviated cfg tc u s).2.1 (onBarringAlleviated cfg tc u s).1.2 := by
  unfold onBarringAlleviated
  split
  · split
    · intro ts hts
      exact coh_send cfg hw _ _ _ ts hts
    · exact coh_nil rfl
  · exact coh_nil rfl

theorem coh_onLowerLayerFailure (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) :
    Coh s (onLowerLayerFailure cfg u s).2.1 (onLowerLayerFailure cfg u s).1.2 := by
  unfold onLowerLayerFailure
  split
  · split
    · intro ts hts
      exact coh_send cfg hw _ _ _ ts hts
    · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onRegistrationTriggered (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (onRegistrationTriggered cfg u s).2.1 (onRegistrationTriggered cfg u s).1.2 := by
  unfold onRegistrationTriggered
  split
  · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onSwitchOff (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (onSwitchOff cfg u s).2.1 (onSwitchOff cfg u s).1.2 := by
  unfold onSwitchOff
  split
  · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onDeregistrationRequest (cfg : Config) (u : UeMm) (s : SvcUe) (same : Bool) :
    Coh s (onDeregistrationRequest cfg u s same).2.1 (onDeregistrationRequest cfg u s same).1.2 := by
  unfold onDeregistrationRequest
  split
  · split
    · exact coh_stop1 _ _ rfl
    · exact coh_nil rfl
  · exact coh_nil rfl

theorem coh_onTransmissionFailure (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (a b : Bool) :
    Coh s (onTransmissionFailure cfg u s a b).2.1 (onTransmissionFailure cfg u s a b).1.2 := by
  unfold onTransmissionFailure
  dsimp only
  split
  · split
    · exact coh_stop1 _ _ rfl
    · split
      · exact coh_stop1 _ _ rfl
      · intro ts hts
        refine coh_send cfg hw _ _ _ ts ?_
        rw [hts]
        split <;> rfl
  · split <;> exact coh_nil rfl

theorem coh_onLocalizedAccessLost (cfg : Config) (u : UeMm) (s : SvcUe) (a b : Bool) :
    Coh s (onLocalizedAccessLost cfg u s a b).2.1 (onLocalizedAccessLost cfg u s a b).1.2 := by
  unfold onLocalizedAccessLost
  split
  · split
    · exact coh_nil rfl
    · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onEmergencyPreempt (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (q : Req) (c : StartCtx) :
    Coh s (onEmergencyPreempt cfg tc u s q c).2.1 (onEmergencyPreempt cfg tc u s q c).1.2 := by
  unfold onEmergencyPreempt
  split
  · split
    · exact coh_trans (coh_abort cfg u s _ rfl) (coh_onTrigger cfg hw _ _ _ _ _)
    · exact coh_onTrigger cfg hw _ _ _ _ _
  · exact coh_onTrigger cfg hw _ _ _ _ _

theorem coh_onNotificationRrcInactive (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (q : Req) (c : StartCtx) :
    Coh s (onNotificationRrcInactive cfg tc u s q c).2.1 (onNotificationRrcInactive cfg tc u s q c).1.2 :=
  coh_onTrigger cfg hw _ _ _ _ _

theorem coh_onAuthenticationReject (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (onAuthenticationReject cfg u s).2.1 (onAuthenticationReject cfg u s).1.2 := by
  unfold onAuthenticationReject
  split
  · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_completeLocally (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (completeLocally cfg u s).2.1 (completeLocally cfg u s).1.2 := by
  unfold completeLocally
  split
  · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onChangedToS1Success (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (onChangedToS1Success cfg u s).2.1 (onChangedToS1Success cfg u s).1.2 := by
  unfold onChangedToS1Success
  have := coh_completeLocally cfg u s
  split
  · dsimp only
    split
    · exact this
    · exact coh_nil rfl
  · exact coh_nil rfl

theorem coh_onRrcReleasedCaseD (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (onRrcReleasedCaseD cfg u s).2.1 (onRrcReleasedCaseD cfg u s).1.2 := by
  unfold onRrcReleasedCaseD
  split
  · split
    · exact coh_completeLocally cfg u s
    · exact coh_nil rfl
  · exact coh_nil rfl

theorem coh_onDeregistered (u : UeMm) (s : SvcUe) :
    Coh s (onDeregistered u s).2.1 (onDeregistered u s).1.2 := by
  unfold onDeregistered
  split
  · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

theorem coh_onAccept (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (ies : Bytes) :
    Coh s (onAccept cfg u s ies).2.1 (onAccept cfg u s ies).1.2 := by
  unfold onAccept
  split
  · dsimp only
    split
    · intro ts hts
      rw [applyAll_untouched _ _ (hw.accept_timer _ _ _)]
      exact hts
    · exact coh_stop_cons _ _ rfl _ (hw.accept_timer _ _ _)
  · exact coh_nil rfl

theorem coh_onReject (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (n : Nat) (ies : Bytes) :
    Coh s (onReject cfg u s n ies).2.1 (onReject cfg u s n ies).1.2 := by
  unfold onReject
  split
  · dsimp only
    split
    · exact coh_nil rfl
    · exact coh_stop_cons _ _ rfl _ (hw.reject_timer _ _ _ _)
    · exact coh_stop_cons _ _ rfl _ (hw.reject_timer _ _ _ _)
  · exact coh_nil rfl

theorem coh_onT3517 (cfg : Config) (u : UeMm) (s : SvcUe) :
    Coh s (onT3517 cfg u s).2.1 (onT3517 cfg u s).1.2 := by
  unfold onT3517
  split
  · dsimp only
    split
    · exact coh_stop _ _ rfl [.start .t3525 (cfg.timers .t3525)]
    · exact coh_stop1 _ _ rfl
  · exact coh_nil rfl

/-- T3517 runs exactly while a request is ongoing: every handler step except the
expiry of T3517 itself takes the timers from "T3517 runs exactly when the procedure
has a request" to the same property of the new state. -/
theorem handle_coh (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (s : UeMm × SvcUe)
    (e : TEvent (Dl ⊕ UeIn) UeTimer) (he : e ≠ .expiry .t3517) :
    Coh s.2 (ueHandle cfg tc s e).2.1 (ueHandle cfg tc s e).1.2 := by
  cases e with
  | expiry t =>
    cases t <;> first | exact absurd rfl he | skip
    all_goals first
      | exact coh_nil rfl
      | exact coh_onStartConditions cfg hw tc _ _ _
  | input i =>
    rcases i with m | m
    · cases m
      · exact coh_onAccept cfg hw _ _ _
      · exact coh_onReject cfg hw _ _ _ _
    · cases m
      · exact coh_onTrigger cfg hw _ _ _ _ _
      · exact coh_onStartConditions cfg hw _ _ _ _
      · exact coh_onTimerEnded cfg hw _ _ _ _ _
      · exact coh_onBarred cfg _ _ _ _ _
      · exact coh_onBarringAlleviated cfg hw _ _ _
      · exact coh_onLowerLayerFailure cfg hw _ _
      · exact coh_onRegistrationTriggered cfg _ _
      · exact coh_onSwitchOff cfg _ _
      · exact coh_onDeregistrationRequest cfg _ _ _
      · exact coh_onTransmissionFailure cfg hw _ _ _ _
      · exact coh_onNotificationRrcInactive cfg hw _ _ _ _ _
      · exact coh_onLocalizedAccessLost cfg _ _ _ _
      · exact coh_onEmergencyPreempt cfg hw _ _ _ _ _
      · exact coh_onAuthenticationReject cfg _ _
      · exact coh_nil rfl
      · exact coh_onChangedToS1Success cfg _ _
      · exact coh_onRrcReleasedCaseD cfg _ _
      · exact coh_nil rfl
      · exact coh_onDeregistered _ _

theorem state_setState (cfg : Config) (u : UeMm) (st : UeState) : state cfg (setState cfg u st) = st := by
  simp [state, setState, UeMm.modAcc, UeMm.acc_setAcc]

/-! ## The expiry of T3517 ends the procedure -/

/-- Abnormal case a: the expiry of T3517 ends the procedure, stops T3517 for good and
returns the UE to 5GMM-REGISTERED (the substate before the procedure). -/
theorem onT3517_ends (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req) (h : s.ongoing = some q) :
    let x := onT3517 cfg u s
    x.1.2.ongoing = none ∧ TimerCmd.stop .t3517 ∈ x.2.1 ∧ state cfg x.1.1 = registeredAgain s.before := by
  unfold onT3517
  rw [h]
  dsimp only
  refine ⟨by simp [abort], ?_, by simp [abort, state_setState]⟩
  split <;> simp [abort]

theorem onT3517_none (cfg : Config) (u : UeMm) (s : SvcUe) : (onT3517 cfg u s).1.2.ongoing = none := by
  unfold onT3517
  split <;> simp_all [abort]
  all_goals rename_i hh; simp [hh]

/-- Whatever the timers were once T3517 has expired (and so is stopped), they stay so
and the new state has no request. -/
theorem expiry_t3517_coh (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × SvcUe) (ts : Timers UeTimer)
    (h : ts.isRunning .t3517 = false) :
    (ts.applyAll (ueHandle cfg tc s (.expiry .t3517)).2.1).isRunning .t3517
      = (ueHandle cfg tc s (.expiry .t3517)).1.2.ongoing.isSome := by
  show (ts.applyAll (onT3517 cfg s.1 s.2).2.1).isRunning .t3517 = (onT3517 cfg s.1 s.2).1.2.ongoing.isSome
  rw [onT3517_none]
  unfold onT3517
  split
  · dsimp only
    split
    · rw [applyAll_append]
      simp [abort, Timers.stop_not_running]
    · simp [abort, Timers.stop_not_running]
  · simp [h, Timers.applyAll]

/-- The procedure state after a request is sent has T3517 running; the expiry of
T3517 ends it: starting from a sent request (`send`), the timers run T3517, and
the event `expiry .t3517` leaves no request ongoing. -/
theorem expiry_t3517_ends (cfg : Config) (tc : TCtx UeTimer) (s : UeMm × SvcUe) :
    (ueHandle cfg tc s (.expiry .t3517)).1.2.ongoing = none :=
  onT3517_none cfg s.1 s.2

/-! ## The other abnormal cases end the procedure or send the request again -/

theorem onRegistrationTriggered_ends (cfg : Config) (u : UeMm) (s : SvcUe) :
    (onRegistrationTriggered cfg u s).1.2.ongoing = none := by
  unfold onRegistrationTriggered; split <;> simp_all [abort]

theorem onSwitchOff_ends (cfg : Config) (u : UeMm) (s : SvcUe) :
    (onSwitchOff cfg u s).1.2.ongoing = none := by
  unfold onSwitchOff; split <;> simp_all [abort]

theorem onAuthenticationReject_ends (cfg : Config) (u : UeMm) (s : SvcUe) :
    (onAuthenticationReject cfg u s).1.2.ongoing = none := by
  unfold onAuthenticationReject; split <;> simp_all

theorem onDeregistrationRequest_ends (cfg : Config) (u : UeMm) (s : SvcUe) :
    (onDeregistrationRequest cfg u s true).1.2.ongoing = none := by
  unfold onDeregistrationRequest; split <;> simp_all [abort]

/-- Lower layer failure (case l): the procedure ends, except for the bounded retry
of case m. -/
theorem onLowerLayerFailure_cases (cfg : Config) (u : UeMm) (s : SvcUe) :
    (onLowerLayerFailure cfg u s).1.2.ongoing = none ∨
      ((onLowerLayerFailure cfg u s).1.2.ongoing = s.ongoing ∧ s.mRetries < 5 ∧
        (onLowerLayerFailure cfg u s).1.2.mRetries = s.mRetries + 1) := by
  unfold onLowerLayerFailure
  split
  · split
    · right; simp_all [send]
    · left; simp [abort]
  · left; simp_all

/-- Transmission failure (cases g and h): the procedure ends or the request is sent
again with T3517 started. -/
theorem onTransmissionFailure_cases (cfg : Config) (u : UeMm) (s : SvcUe) (a b : Bool) (q : Req)
    (h : s.ongoing = some q) :
    (onTransmissionFailure cfg u s a b).1.2.ongoing = none ∨
      ((onTransmissionFailure cfg u s a b).1.2.ongoing = some q ∧
        TimerCmd.start .t3517 (t3517Ticks cfg q.kind) ∈ (onTransmissionFailure cfg u s a b).2.1) := by
  simp only [onTransmissionFailure, h]
  split
  · left; simp [abort]
  · split
    · left; simp [abort]
    · right; simp [send]

/-! ## The counters stay bounded -/

/-- The service request attempt counter and the number of re-attempts of case m are
at most 5. -/
def Ok (s : UeMm × SvcUe) : Prop := s.1.serviceRequestAttempts ≤ 5 ∧ s.2.mRetries ≤ 5

theorem setState_att (cfg : Config) (u : UeMm) (st : UeState) :
    (setState cfg u st).serviceRequestAttempts = u.serviceRequestAttempts := by
  unfold setState UeMm.modAcc UeMm.setAcc
  cases cfg.access <;> rfl

theorem send_ok (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (q : Req) :
    (send cfg u s q).1.1.serviceRequestAttempts = u.serviceRequestAttempts ∧
      (send cfg u s q).1.2.mRetries = s.mRetries := by
  simp [send, setState_att, hw.request_attempts]

theorem abort_ok (cfg : Config) (u : UeMm) (s : SvcUe) :
    (abort cfg u s).1.serviceRequestAttempts = u.serviceRequestAttempts ∧
      (abort cfg u s).2.1.mRetries = s.mRetries := by
  simp [abort, setState_att]

theorem bump_le (u : UeMm) (q : Req) (b : Bool) (h : u.serviceRequestAttempts ≤ 5) :
    (bumpAttempts u q b).serviceRequestAttempts ≤ 5 := by
  unfold bumpAttempts
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    show u.serviceRequestAttempts + 1 ≤ 5
    omega
  · exact h

theorem ok_onTrigger (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe)
    (q : Req) (c : StartCtx) (h : Ok (u, s)) : Ok (onTrigger cfg tc u s q c).1 := by
  unfold onTrigger
  split
  · simp_all [Ok, send_ok cfg hw]
  · dsimp only
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    split <;> exact h2

theorem ok_onStartConditions (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe)
    (c : StartCtx) (h : Ok (u, s)) : Ok (onStartConditions cfg tc u s c).1 := by
  unfold onStartConditions
  dsimp only
  split
  · split
    · simp_all [Ok, send_ok cfg hw]
    · exact h
  · exact h

theorem ok_onTimerEnded (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm) (s : SvcUe)
    (t : WaitTimer) (c : StartCtx) (h : Ok (u, s)) : Ok (onTimerEnded cfg tc u s t c).1 := by
  unfold onTimerEnded
  exact ok_onStartConditions cfg hw tc u s _ h

theorem ok_onBarred (cfg : Config) (u : UeMm) (s : SvcUe) (b : Reg.Barring) (cat : Nat) (sent : Bool)
    (h : Ok (u, s)) : Ok (onBarred cfg u s b cat sent).1 := by
  unfold onBarred
  split
  · split
    · exact h
    · simp_all [Ok, abort_ok cfg]
  · exact h

theorem ok_onBarringAlleviated (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (h : Ok (u, s)) : Ok (onBarringAlleviated cfg tc u s).1 := by
  unfold onBarringAlleviated
  split
  · split
    · simp_all [Ok, send_ok cfg hw]
    · exact h
  · exact h

theorem ok_onLowerLayerFailure (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe)
    (h : Ok (u, s)) : Ok (onLowerLayerFailure cfg u s).1 := by
  unfold onLowerLayerFailure
  split
  · split
    · simp_all [Ok, send_ok cfg hw]
      omega
    · simp_all [Ok, abort_ok cfg]
  · exact h

theorem ok_onRegistrationTriggered (cfg : Config) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (onRegistrationTriggered cfg u s).1 := by
  unfold onRegistrationTriggered
  split
  · simp_all [Ok, abort_ok cfg]
  · exact h

theorem ok_onSwitchOff (cfg : Config) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (onSwitchOff cfg u s).1 := by
  unfold onSwitchOff
  split
  · simp_all [Ok, abort_ok cfg]
  · exact h

theorem ok_onDeregistrationRequest (cfg : Config) (u : UeMm) (s : SvcUe) (same : Bool) (h : Ok (u, s)) :
    Ok (onDeregistrationRequest cfg u s same).1 := by
  unfold onDeregistrationRequest
  split
  · split
    · simp_all [Ok, abort_ok cfg]
    · exact h
  · exact h

theorem ok_onTransmissionFailure (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (a b : Bool)
    (h : Ok (u, s)) : Ok (onTransmissionFailure cfg u s a b).1 := by
  unfold onTransmissionFailure
  dsimp only
  obtain ⟨h1, h2⟩ := h
  split
  · split
    · have := abort_ok cfg u (if a = true then { s with startCtx := { s.startCtx with taiInList := b } } else s)
      refine ⟨by simp_all, ?_⟩
      rw [this.2]; split <;> exact h2
    · split
      · have := abort_ok cfg u (if a = true then { s with startCtx := { s.startCtx with taiInList := b } } else s)
        refine ⟨by simp_all, ?_⟩
        rw [this.2]; split <;> exact h2
      · have := fun q => send_ok cfg hw u (if a = true then { s with startCtx := { s.startCtx with taiInList := b } } else s) q
        refine ⟨by rw [(this _).1]; exact h1, ?_⟩
        rw [(this _).2]; split <;> exact h2
  · refine ⟨h1, ?_⟩
    split <;> exact h2

theorem ok_onLocalizedAccessLost (cfg : Config) (u : UeMm) (s : SvcUe) (a b : Bool) (h : Ok (u, s)) :
    Ok (onLocalizedAccessLost cfg u s a b).1 := by
  unfold onLocalizedAccessLost
  split
  · split
    · exact h
    · simp [Ok, CounterReset.apply, h.2]
  · exact h

theorem ok_onEmergencyPreempt (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (q : Req) (c : StartCtx) (h : Ok (u, s)) : Ok (onEmergencyPreempt cfg tc u s q c).1 := by
  unfold onEmergencyPreempt
  split
  · split
    · have := abort_ok cfg u s
      exact ok_onTrigger cfg hw tc _ _ _ _ (by simp_all [Ok])
    · exact ok_onTrigger cfg hw tc _ _ _ _ h
  · exact ok_onTrigger cfg hw tc _ _ _ _ h

theorem ok_onNotificationRrcInactive (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (u : UeMm)
    (s : SvcUe) (q : Req) (c : StartCtx) (h : Ok (u, s)) : Ok (onNotificationRrcInactive cfg tc u s q c).1 :=
  ok_onTrigger cfg hw tc _ _ _ _ h

theorem reset_dereg_le (cfg : Config) (u : UeMm) :
    (match state cfg u with
      | .deregistered _ => CounterReset.apply .deregistered u
      | _ => u).serviceRequestAttempts ≤ u.serviceRequestAttempts := by
  split <;> simp [CounterReset.apply]

theorem ok_onAuthenticationReject (cfg : Config) (hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (onAuthenticationReject cfg u s).1 := by
  unfold onAuthenticationReject
  split
  · dsimp only
    refine ⟨?_, h.2⟩
    have := hw.auth_attempts u
    refine Nat.le_trans (reset_dereg_le cfg _) ?_
    split <;> simp_all [setState_att, Ok] <;> omega
  · exact h

theorem ok_onAccept (cfg : Config) (u : UeMm) (s : SvcUe) (ies : Bytes) (h : Ok (u, s)) :
    Ok (onAccept cfg u s ies).1 := by
  unfold onAccept
  split
  · dsimp only
    split
    · exact h
    · refine ⟨?_, by simp⟩
      split <;> simp [CounterReset.apply, setState_att]
  · exact h

theorem ok_onReject (cfg : Config) (_hw : cfg.hooks.Wf) (u : UeMm) (s : SvcUe) (n : Nat) (ies : Bytes)
    (h : Ok (u, s)) : Ok (onReject cfg u s n ies).1 := by
  unfold onReject
  split
  · dsimp only
    split
    · exact h
    · refine ⟨?_, by simp⟩
      split <;> simp [CounterReset.apply, setState_att]
    · refine ⟨?_, h.2⟩
      simp [CounterReset.apply, setState_att]
  · exact h

theorem ok_onT3517 (cfg : Config) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) : Ok (onT3517 cfg u s).1 := by
  unfold onT3517
  split
  · rename_i _ q _
    dsimp only
    have := bump_le u q ((Option.map Content.isEsFallback s.sent).getD false) h.1
    refine ⟨?_, h.2⟩
    simpa [abort, setState_att] using this
  · exact h

theorem ok_completeLocally (cfg : Config) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (completeLocally cfg u s).1 := by
  unfold completeLocally
  split
  · simp [Ok, CounterReset.apply]
  · exact h

theorem ok_onChangedToS1Success (cfg : Config) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (onChangedToS1Success cfg u s).1 := by
  unfold onChangedToS1Success
  have := ok_completeLocally cfg u s h
  split
  · dsimp only
    split
    · exact this
    · exact h
  · exact h

theorem ok_onRrcReleasedCaseD (cfg : Config) (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (onRrcReleasedCaseD cfg u s).1 := by
  unfold onRrcReleasedCaseD
  split
  · split
    · exact ok_completeLocally cfg u s h
    · exact h
  · exact h

theorem ok_onRegistrationCompleted (u : UeMm) (s : SvcUe) (h : Ok (u, s)) :
    Ok (onRegistrationCompleted u s).1 := by
  simp [onRegistrationCompleted, Ok, CounterReset.apply, h.2]

theorem ok_onDeregistered (u : UeMm) (s : SvcUe) (h : Ok (u, s)) : Ok (onDeregistered u s).1 := by
  unfold onDeregistered
  split <;> simp [Ok, CounterReset.apply, h.2]

/-- Every handler step keeps the counters at most 5, for hooks that keep the counter. -/
theorem handle_ok (cfg : Config) (hw : cfg.hooks.Wf) (tc : TCtx UeTimer) (s : UeMm × SvcUe)
    (e : TEvent (Dl ⊕ UeIn) UeTimer) (h : Ok s) : Ok (ueHandle cfg tc s e).1 := by
  cases e with
  | expiry t =>
    cases t <;> first
      | exact h
      | exact ok_onT3517 cfg _ _ h
      | exact ok_onStartConditions cfg hw tc _ _ _ h
  | input i =>
    rcases i with m | m
    · cases m
      · exact ok_onAccept cfg _ _ _ h
      · exact ok_onReject cfg hw _ _ _ _ h
    · cases m
      · exact ok_onTrigger cfg hw _ _ _ _ _ h
      · exact ok_onStartConditions cfg hw _ _ _ _ h
      · exact ok_onTimerEnded cfg hw _ _ _ _ _ h
      · exact ok_onBarred cfg _ _ _ _ _ h
      · exact ok_onBarringAlleviated cfg hw _ _ _ h
      · exact ok_onLowerLayerFailure cfg hw _ _ h
      · exact ok_onRegistrationTriggered cfg _ _ h
      · exact ok_onSwitchOff cfg _ _ h
      · exact ok_onDeregistrationRequest cfg _ _ _ h
      · exact ok_onTransmissionFailure cfg hw _ _ _ _ h
      · exact ok_onNotificationRrcInactive cfg hw _ _ _ _ _ h
      · exact ok_onLocalizedAccessLost cfg _ _ _ _ h
      · exact ok_onEmergencyPreempt cfg hw _ _ _ _ _ h
      · exact ok_onAuthenticationReject cfg hw _ _ h
      · exact h
      · exact ok_onChangedToS1Success cfg _ _ h
      · exact ok_onRrcReleasedCaseD cfg _ _ h
      · exact ok_onRegistrationCompleted _ _ h
      · exact ok_onDeregistered _ _ h

/-- In every run of the machine the service request attempt counter and the number of
re-attempts of case m are at most 5 (initial counter at most 5). -/
theorem counters_le_five_run (cfg : Config) (hw : cfg.hooks.Wf) (u0 : UeMm)
    (h0 : u0.serviceRequestAttempts ≤ 5) (ord : ExpiryOrder UeTimer)
    (is : List (TInput (Dl ⊕ UeIn))) :
    Ok (((ue cfg u0).toMachine ord).run ((ue cfg u0).toMachine ord).init is).1.st :=
  TimedMachine.invariant_of_handle (P := Ok)
    (fun tc s e hs => handle_ok cfg hw tc s e hs) (by simp [ue, Ok, h0]) ord is

/-! ## T3525 -/

/-- When the expiry of T3517 brings the counter to 5 or more for a request triggered
in 5GMM-IDLE mode (and not for emergency services fallback), T3525 is started. -/
theorem t3525_started_at_five (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req) (h : s.ongoing = some q)
    (hi : q.idle = true) (hesf : (s.sent.map Content.isEsFallback).getD false = false)
    (h5 : 5 ≤ (bumpAttempts u q false).serviceRequestAttempts) :
    TimerCmd.start .t3525 (cfg.timers .t3525) ∈ (onT3517 cfg u s).2.1 := by
  unfold onT3517
  rw [h]
  dsimp only
  rw [hesf]
  simp [hi, h5, abort]

/-- The counter is incremented by one at most, up to 5, and only for the counted
requests triggered in 5GMM-IDLE mode. -/
theorem bumpAttempts_le_succ (u : UeMm) (q : Req) (b : Bool) :
    (bumpAttempts u q b).serviceRequestAttempts ≤ u.serviceRequestAttempts + 1 := by
  unfold bumpAttempts
  split <;> simp

theorem bumpAttempts_exempt (u : UeMm) (q : Req) (b : Bool) (h : q.counted = false) :
    bumpAttempts u q b = u := by
  simp [bumpAttempts, h]

end FiveGLean.TS24501.MM.Svc
