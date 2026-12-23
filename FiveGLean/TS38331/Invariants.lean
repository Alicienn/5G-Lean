/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.UE

/-!
# Invariants of the UE RRC state machine

Proved for every configuration (`UE-TimersAndConstants`), every order of
simultaneous expiries and every input sequence (messages, lower-layer
indications, integrity check outcomes, barring draws):

* `stInv_invariant`: the state invariant of clause 4.2.1 and 5.3. In
  `RRC_IDLE` the UE has no AS security, no radio bearer besides SRB0 and no UE
  Inactive AS context; in `RRC_INACTIVE` it has a stored UE Inactive AS context
  and no active radio bearer or AS security; in `RRC_CONNECTED` SRB1 is
  established and no inactive context is stored. Procedures run in the right
  state, and re-establishment only happens with AS security activated.
  Corollaries: SRB2 and DRBs exist only in `RRC_CONNECTED`
  (`srb2_drb_only_connected`), AS security is only active in `RRC_CONNECTED`
  (`security_only_connected`).
* `timersBounded_invariant`: every running timer has at most the largest
  value its ASN.1 table allows (`maxMs`), at all times.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core

/-! ## A generic invariance principle for timed machines -/

section Generic

variable {σ ι ο τ : Type} [DecidableEq τ] [Enum τ]

/-- A predicate on timed states preserved by handling any event and by the
countdown of a tick is stable for the executable machine. -/
theorem TimedMachine.stable_of {m : TimedMachine σ ι ο τ} (ord : ExpiryOrder τ)
    {Q : TState σ τ → Prop}
    (hev : ∀ s e, Q s → Q (m.handleEvent s e).1)
    (htick : ∀ s, Q s → Q { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }) :
    (m.toMachine ord).Stable Q := by
  intro s i hs
  cases i with
  | input x => exact hev s (.input x) hs
  | tick =>
    exact TimedMachine.handleExpiries_preserve (fun s t h => hev s (.expiry t) h) _ _ (htick s hs)

end Generic

/-! ## State invariant -/

/-- Procedures in progress in each state. -/
def ProcOk : RrcState → Proc → Bool
  | .idle, .none | .idle, .establishing => true
  | .inactive, .none | .inactive, .resuming => true
  | .connected, .none | .connected, .reestSelecting _ | .connected, .reestWaiting => true
  | _, _ => false

/-- The state invariant of the UE RRC entity. -/
def StInv (s : UE) : Prop :=
  ProcOk s.rrc s.proc = true ∧
  match s.rrc with
  | .idle => s.security = false ∧ s.bearers = {} ∧ s.inactive = none
  | .inactive => s.security = false ∧ s.bearers = {} ∧ s.inactive.isSome
  | .connected => s.bearers.srb1 = true ∧ s.inactive = none ∧
      (s.proc ≠ .none → s.security = true)

theorem stInv_default : StInv {} := by
  simp [StInv, ProcOk]

theorem goIdle_stInv (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16)) :
    StInv (goIdle ctx c w).1 := by
  unfold goIdle; split
  · exact stInv_default
  · split <;> exact stInv_default

theorem apply_srb1 (b : Bearers) (c : RadioBearerConfig) : (b.apply c).srb1 = b.srb1 := rfl

theorem initiateReestablishment_stInv (cfg : Config) (s : UE) (c : ReestablishmentCause)
    (h : StInv s) (hc : s.rrc = .connected) (hs : s.security = true) :
    StInv (initiateReestablishment cfg s c).1 := by
  obtain ⟨_, h⟩ := h
  rw [hc] at h
  simp_all [StInv, initiateReestablishment, ProcOk]

theorem mcgFailure_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause)
    (h : StInv s) (hc : s.rrc = .connected) : StInv (mcgFailure cfg ctx s c).1 := by
  unfold mcgFailure
  split
  · exact goIdle_stInv ..
  · split
    · exact goIdle_stInv ..
    · next h₁ _ =>
      exact initiateReestablishment_stInv cfg s c h hc (by simpa using h₁)

theorem radioLinkFailure_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (h : StInv s)
    (hc : s.rrc = .connected) : StInv (radioLinkFailure cfg ctx s).1 := by
  unfold radioLinkFailure
  split
  · exact h
  · split
    · split
      · exact h
      · exact mcgFailure_stInv cfg ctx s _ h hc
    · exact mcgFailure_stInv cfg ctx s _ h hc

theorem initiateResume_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64)
    (cause : Fin 16) (u : Bool) (tr : ResumeTrigger) (sdt : Option (Fin 9)) (h : StInv s)
    (hc : s.rrc = .inactive) : StInv (initiateResume cfg ctx s cat cause u tr sdt).1 := by
  unfold initiateResume
  obtain ⟨_, h'⟩ := h
  rw [hc] at h'
  split
  · split
    all_goals simp_all [StInv, ProcOk]
  · simp_all [StInv, ProcOk]

theorem onIntegrityFailure_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (h : StInv s) :
    StInv (onIntegrityFailure cfg ctx s).1 := by
  unfold onIntegrityFailure
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact mcgFailure_stInv cfg ctx s _ h hc.1.1
  · split
    · exact goIdle_stInv ..
    · exact h

theorem withProtection_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (sec prot : Bool)
    (k : Reaction) (h : StInv s) (hk : StInv k.1) :
    StInv (withProtection cfg ctx s sec prot k).1 := by
  unfold withProtection
  split
  · exact h
  · split
    · exact onIntegrityFailure_stInv cfg ctx s h
    · exact hk

/-- While re-establishing, the UE is in `RRC_CONNECTED`. -/
theorem StInv.connected_of_reestWaiting {s : UE} (h : StInv s) (hp : s.proc = .reestWaiting) :
    s.rrc = .connected := by
  obtain ⟨hok, _⟩ := h
  rw [hp] at hok
  cases hr : s.rrc <;> simp [hr, ProcOk] at hok ⊢

theorem onInput_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (i : Input) (h : StInv s) :
    StInv (onInput cfg ctx s i).1 := by
  have h' := h
  obtain ⟨hok, hr⟩ := h'
  cases i with
  | upper r =>
    cases r with
    | establish cat cause u =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        split
        · exact h
        · rw [hc.1] at hr; simp_all [StInv, ProcOk]
      · exact h
    | resume cat cause u =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact initiateResume_stInv cfg ctx s cat cause u _ _ h hc.1
      · exact h
    | resumeSdt cat cause u v =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact initiateResume_stInv cfg ctx s cat cause u _ _ h hc.1
      · exact h
    | release =>
      simp only [onInput]
      split
      · exact h
      · exact goIdle_stInv ..
    | abortEstablishment =>
      simp only [onInput]
      split
      · next hc =>
        cases hrr : s.rrc <;> simp_all [StInv, ProcOk]
      · exact h
  | lower l =>
    cases l with
    | outOfSync =>
      simp only [onInput]
      split
      · split <;> exact h
      · exact h
    | inSync =>
      simp only [onInput]
      split
      · split <;> exact h
      · exact h
    | randomAccessProblem =>
      simp only [onInput]
      split
      · exact goIdle_stInv ..
      · split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact radioLinkFailure_stInv cfg ctx s h hc.1.1
        · exact h
    | rlcMaxRetx =>
      simp only [onInput]
      split
      · exact goIdle_stInv ..
      · split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact radioLinkFailure_stInv cfg ctx s h hc.1
        · split
          · next hp => exact mcgFailure_stInv cfg ctx s _ h (h.connected_of_reestWaiting hp)
          · exact h
    | integrityFailure => exact onIntegrityFailure_stInv cfg ctx s h
    | randomAccessSuccess =>
      simp only [onInput]
      split <;> exact h
    | cellSelected suitable =>
      simp only [onInput]
      split
      · next c hpr =>
        split
        · cases hrr : s.rrc <;> simp_all [StInv, ProcOk]
        · exact h
      · next hpr =>
        split
        · exact h
        · exact goIdle_stInv ..
      · exact h
    | cellReselected =>
      simp only [onInput]
      split
      · exact goIdle_stInv ..
      · split
        · exact goIdle_stInv ..
        · exact h
    | interRatCell =>
      simp only [onInput]
      split
      · exact goIdle_stInv ..
      · split
        · exact goIdle_stInv ..
        · exact h
    | acceptableCellOnly | dataInactivityExpiry | leaveWaitExpiry =>
      simp only [onInput]
      split
      · exact goIdle_stInv ..
      · exact h
    | paging ownRnti ownCnId =>
      simp only [onInput]
      split
      · exact h
      · split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          split
          · exact initiateResume_stInv cfg ctx s _ _ _ _ _ h hc.1
          · exact h
        · split
          · exact goIdle_stInv ..
          · exact h
    | rnaUpdateTrigger =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact initiateResume_stInv cfg ctx s _ _ _ _ _ h hc.1
      · exact h
    | t312Report v =>
      simp only [onInput]
      split <;> exact h
    | mcgRecovery v =>
      simp only [onInput]
      split <;> exact h
    | scgFailure =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact mcgFailure_stInv cfg ctx s _ h hc.1
      · exact h
  | dl p ok =>
    obtain ⟨msg, prot⟩ := p
    cases msg with
    | rrcSetup rb =>
      simp only [onInput]
      split
      · simp [onRrcSetup, StInv, ProcOk, apply_srb1]
      · exact h
    | rrcReject w =>
      simp only [onInput]
      split
      · next hc =>
        simp only [onRrcReject]
        cases hrr : s.rrc <;> simp_all [StInv, ProcOk]
      · exact h
    | securityModeCommand =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [onSecurityModeCommand]
        split
        · rw [hc.1.1] at hr; simp_all [StInv, ProcOk]
        · exact h
      · exact h
    | rrcReconfiguration rb sync =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine withProtection_stInv cfg ctx s _ _ _ h ?_
        simp only [onRrcReconfiguration]
        split
        · exact mcgFailure_stInv cfg ctx s _ h hc.1
        · rw [hc.1] at hr
          split <;> simp_all [StInv, ProcOk, apply_srb1]
      · exact h
    | rrcRelease sc w =>
      simp only [onInput]
      split
      · refine withProtection_stInv cfg ctx s _ _ _ h ?_
        simp only [onRrcRelease]
        split
        · exact goIdle_stInv ..
        · split
          · exact goIdle_stInv ..
          · simp only [StInv, ProcOk]; simp
      · exact h
    | rrcResume rb =>
      simp only [onInput]
      split
      · refine withProtection_stInv cfg ctx s _ _ _ h ?_
        split
        · simp only [onRrcResume]; simp [StInv, ProcOk, apply_srb1]
        · exact onIntegrityFailure_stInv cfg ctx s h
      · exact h
    | rrcReestablishment ncc =>
      simp only [onInput]
      split
      · next hc =>
        simp only [onRrcReestablishment]
        split
        · exact goIdle_stInv ..
        · cases hrr : s.rrc <;> simp_all [StInv, ProcOk]
      · exact h

theorem onExpiry_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (t : T) (h : StInv s) :
    StInv (onExpiry cfg ctx s t).1 := by
  have h' := h
  obtain ⟨_, hr⟩ := h'
  cases t with
  | t300 =>
    simp only [onExpiry]; split
    · cases hrr : s.rrc <;> simp_all [StInv, ProcOk]
    · exact h
  | t301 | t311 | t319 | t319a =>
    simp only [onExpiry]; split
    all_goals first | exact goIdle_stInv .. | exact h
  | t302 =>
    simp only [onExpiry]; split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact initiateResume_stInv cfg ctx s _ _ _ _ _ h hc.1.1
    · exact h
  | t304 =>
    simp only [onExpiry]; split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine mcgFailure_stInv cfg ctx _ _ ?_ hc.1
      rw [hc.1] at hr
      refine ⟨by assumption, ?_⟩
      simp only [hc.1]
      refine ⟨?_, hr.2⟩
      cases s.sourceBearers
      · exact hr.1
      · rfl
    · exact h
  | t310 | t312 =>
    simp only [onExpiry]; split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact radioLinkFailure_stInv cfg ctx s h hc.1
    · exact h
  | t316 =>
    simp only [onExpiry]; split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact mcgFailure_stInv cfg ctx s _ h hc.1
    · exact h
  | t380 =>
    simp only [onExpiry]; split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact initiateResume_stInv cfg ctx s _ _ _ _ _ h hc.1
    · exact h

theorem handle_stInv (cfg : Config) (ctx : TCtx T) (s : UE) (e : TEvent Input T)
    (h : StInv s) : StInv (handle cfg ctx s e).1 := by
  cases e with
  | input i => exact onInput_stInv cfg ctx s i h
  | expiry t => exact onExpiry_stInv cfg ctx s t h

/-- The state invariant is stable for the executable UE. -/
theorem stInv_stable (cfg : Config) (ord : ExpiryOrder T) :
    (ueM cfg ord).Stable (fun s => StInv s.st) :=
  TimedMachine.stable_of ord (fun s e h => handle_stInv cfg _ s.st e h) (fun _ h => h)

/-- The state invariant holds after every run from power-on. -/
theorem stInv_invariant (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input)) :
    StInv ((ueM cfg ord).run (ueM cfg ord).init is).1.st :=
  Machine.invariant stInv_default (stInv_stable cfg ord) is

/-- SRB2 and DRBs exist only in `RRC_CONNECTED`. -/
theorem srb2_drb_only_connected (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input))
    (h : let s := ((ueM cfg ord).run (ueM cfg ord).init is).1.st
      s.bearers.srb2 = true ∨ s.bearers.drbs ≠ []) :
    ((ueM cfg ord).run (ueM cfg ord).init is).1.st.rrc = .connected := by
  have hi := (stInv_invariant cfg ord is).2
  revert h hi
  generalize ((ueM cfg ord).run (ueM cfg ord).init is).1.st = s
  intro h hi
  cases hr : s.rrc <;> simp_all

/-- AS security is only active in `RRC_CONNECTED`. -/
theorem security_only_connected (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input))
    (h : ((ueM cfg ord).run (ueM cfg ord).init is).1.st.security = true) :
    ((ueM cfg ord).run (ueM cfg ord).init is).1.st.rrc = .connected := by
  have hi := (stInv_invariant cfg ord is).2
  revert h hi
  generalize ((ueM cfg ord).run (ueM cfg ord).init is).1.st = s
  intro h hi
  cases hr : s.rrc <;> simp_all

/-! ## Timers are bounded -/

/-- Every running timer has at most its largest configurable value. -/
def TimersBounded (ts : Timers T) : Prop :=
  ∀ t r, ts.remaining t = some r → r ≤ maxMs t

theorem applyAll_bounded (ts : Timers T) (cs : List (TimerCmd T))
    (hc : ∀ c ∈ cs, cmdBounded c) (h : TimersBounded ts) : TimersBounded (ts.applyAll cs) := by
  induction cs generalizing ts with
  | nil => exact h
  | cons c cs ih =>
    apply ih _ (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
    have hc0 := hc c List.mem_cons_self
    intro t r hr
    cases c with
    | start t' v =>
      simp only [Timers.apply, Timers.start_remaining] at hr
      split at hr
      · next he => subst he; cases hr; exact hc0
      · exact h t r hr
    | stop t' =>
      simp only [Timers.apply, Timers.stop_remaining] at hr
      split at hr
      · cases hr
      · exact h t r hr

theorem tick_bounded (ord : ExpiryOrder T) (now : Nat) (ts : Timers T) (h : TimersBounded ts) :
    TimersBounded (ts.tick ord now).1 := by
  intro t r hr
  rw [Timers.tick_remaining] at hr
  cases hrem : ts.remaining t with
  | none => simp [hrem, Timers.decr] at hr
  | some r₀ =>
    have := h t r₀ hrem
    simp only [hrem, Timers.decr] at hr
    split at hr
    · cases hr
    · cases hr; omega

/-- Membership in a list literal, for the command lists of the handler. -/
theorem forall_mem_cons {α : Type} {P : α → Prop} {a : α} {l : List α} :
    (∀ x ∈ a :: l, P x) ↔ P a ∧ ∀ x ∈ l, P x := List.forall_mem_cons

theorem goIdle_bounded (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16)) :
    ∀ x ∈ (goIdle ctx c w).2.1, cmdBounded x := by
  unfold goIdle
  split
  · next w' =>
    simp [stopAllExceptT302, cmdBounded, maxMs, msOfWaitTime_le]
  · split <;> simp [stopAllExceptT302, cmdBounded]

theorem initiateReestablishment_bounded (cfg : Config) (s : UE) (c : ReestablishmentCause) :
    ∀ x ∈ (initiateReestablishment cfg s c).2.1, cmdBounded x := by
  simp [initiateReestablishment, cmdBounded, maxMs, msOfT311_le]

theorem mcgFailure_bounded (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause) :
    ∀ x ∈ (mcgFailure cfg ctx s c).2.1, cmdBounded x := by
  unfold mcgFailure
  split
  · exact goIdle_bounded _ _ _
  · split
    · exact goIdle_bounded _ _ _
    · exact initiateReestablishment_bounded _ _ _

theorem radioLinkFailure_bounded (cfg : Config) (ctx : TCtx T) (s : UE) :
    ∀ x ∈ (radioLinkFailure cfg ctx s).2.1, cmdBounded x := by
  unfold radioLinkFailure
  split
  · simp
  · split
    · split
      · simp [cmdBounded, maxMs, msOfT316_le]
      · exact mcgFailure_bounded _ _ _ _
    · exact mcgFailure_bounded _ _ _ _

theorem initiateResume_bounded (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64)
    (cause : Fin 16) (u : Bool) (tr : ResumeTrigger) (sdt : Option (Fin 9)) :
    ∀ x ∈ (initiateResume cfg ctx s cat cause u tr sdt).2.1, cmdBounded x := by
  unfold initiateResume
  split
  · split <;> simp
  · cases sdt <;> simp [cmdBounded, maxMs, msOfT300_le, msOfT319a_le]

theorem stopT302_bounded (ctx : TCtx T) : ∀ x ∈ (stopT302 ctx).1, cmdBounded x := by
  unfold stopT302; split <;> simp [cmdBounded]

theorem onIntegrityFailure_bounded (cfg : Config) (ctx : TCtx T) (s : UE) :
    ∀ x ∈ (onIntegrityFailure cfg ctx s).2.1, cmdBounded x := by
  unfold onIntegrityFailure
  split
  · exact mcgFailure_bounded _ _ _ _
  · split
    · exact goIdle_bounded _ _ _
    · simp

theorem withProtection_bounded (cfg : Config) (ctx : TCtx T) (s : UE) (sec prot : Bool)
    (k : Reaction) (hk : ∀ x ∈ k.2.1, cmdBounded x) :
    ∀ x ∈ (withProtection cfg ctx s sec prot k).2.1, cmdBounded x := by
  unfold withProtection
  split
  · simp
  · split
    · exact onIntegrityFailure_bounded cfg ctx s
    · exact hk

/-- A radio link failure with one more timer stop issued first. -/
theorem stop_cons_bounded (t : T) (cs : List (TimerCmd T)) (h : ∀ x ∈ cs, cmdBounded x) :
    ∀ x ∈ TimerCmd.stop t :: cs, cmdBounded x := by
  simpa [cmdBounded] using h

theorem onExpiry_bounded (cfg : Config) (ctx : TCtx T) (s : UE) (t : T) :
    ∀ x ∈ (onExpiry cfg ctx s t).2.1, cmdBounded x := by
  cases t <;> simp only [onExpiry] <;> (repeat' split) <;>
    first
      | exact goIdle_bounded _ _ _
      | exact mcgFailure_bounded _ _ _ _
      | exact radioLinkFailure_bounded _ _ _
      | exact stop_cons_bounded _ _ (radioLinkFailure_bounded _ _ _)
      | exact initiateResume_bounded _ _ _ _ _ _ _ _
      | simp

theorem onRrcSetup_bounded (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) :
    ∀ x ∈ (onRrcSetup ctx s rb).2.1, cmdBounded x := by
  intro x hx
  simp only [onRrcSetup, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · simp at hx
    rcases hx with rfl | rfl | rfl | rfl <;> trivial
  · split at hx <;> simp at hx
    subst hx
    trivial
  · exact stopT302_bounded ctx x hx

theorem onRrcResume_bounded (ctx : TCtx T) (c : InactiveCtx) (rb : RadioBearerConfig) :
    ∀ x ∈ (onRrcResume ctx c rb).2.1, cmdBounded x := by
  intro x hx
  simp only [onRrcResume, List.mem_append] at hx
  rcases hx with hx | hx
  · simp at hx
    rcases hx with rfl | rfl | rfl <;> trivial
  · exact stopT302_bounded ctx x hx

theorem onInput_bounded (cfg : Config) (ctx : TCtx T) (s : UE) (i : Input) :
    ∀ x ∈ (onInput cfg ctx s i).2.1, cmdBounded x := by
  cases i with
  | upper r =>
    cases r <;> simp only [onInput] <;> (repeat' split) <;>
      first
        | exact initiateResume_bounded _ _ _ _ _ _ _ _
        | exact goIdle_bounded _ _ _
        | simp [cmdBounded, maxMs, msOfT300_le]
  | lower l =>
    cases l <;> simp only [onInput] <;> (repeat' split) <;>
      first
        | exact goIdle_bounded _ _ _
        | exact mcgFailure_bounded _ _ _ _
        | exact radioLinkFailure_bounded _ _ _
        | exact initiateResume_bounded _ _ _ _ _ _ _ _
        | exact onIntegrityFailure_bounded _ _ _
        | simp [cmdBounded, maxMs, msOfT300_le, msOfT310_le, msOfT312_le]
  | dl p ok =>
    obtain ⟨msg, prot⟩ := p
    cases msg with
    | rrcSetup rb =>
      simp only [onInput]
      split
      · exact onRrcSetup_bounded _ _ _
      · simp
    | rrcReject w =>
      simp only [onInput]
      split
      · cases w <;> simp [onRrcReject, cmdBounded, maxMs, msOfWaitTime_le]
      · simp
    | securityModeCommand =>
      simp only [onInput]
      split
      · simp only [onSecurityModeCommand]; split <;> simp
      · simp
    | rrcReconfiguration rb sync =>
      simp only [onInput]
      split
      · refine withProtection_bounded _ _ _ _ _ _ ?_
        simp only [onRrcReconfiguration]
        split
        · exact mcgFailure_bounded _ _ _ _
        · cases sync <;> simp [cmdBounded, maxMs, msOfT304_le]
      · simp
    | rrcRelease sc w =>
      simp only [onInput]
      split
      · refine withProtection_bounded _ _ _ _ _ _ ?_
        simp only [onRrcRelease]
        split
        · exact goIdle_bounded _ _ _
        · cases sc with
          | none => exact goIdle_bounded _ _ _
          | some c =>
            cases h₁ : c.t380 <;> cases w <;>
              simp [h₁, cmdBounded, maxMs, msOfT380_le, msOfWaitTime_le]
      · simp
    | rrcResume rb =>
      simp only [onInput]
      split
      · refine withProtection_bounded _ _ _ _ _ _ ?_
        split
        · exact onRrcResume_bounded _ _ _
        · exact onIntegrityFailure_bounded _ _ _
      · simp
    | rrcReestablishment ncc =>
      simp only [onInput]
      split
      · simp only [onRrcReestablishment]
        split
        · exact goIdle_bounded _ _ _
        · simp [cmdBounded]
      · simp

theorem handle_bounded (cfg : Config) (ctx : TCtx T) (s : UE) (e : TEvent Input T) :
    ∀ x ∈ (handle cfg ctx s e).2.1, cmdBounded x := by
  cases e with
  | input i => exact onInput_bounded cfg ctx s i
  | expiry t => exact onExpiry_bounded cfg ctx s t

/-- Timer boundedness is stable for the executable UE. -/
theorem timersBounded_stable (cfg : Config) (ord : ExpiryOrder T) :
    (ueM cfg ord).Stable (fun s => TimersBounded s.timers) :=
  TimedMachine.stable_of ord
    (fun s e h => applyAll_bounded _ _ (handle_bounded cfg _ s.st e) h)
    (fun s h => tick_bounded ord s.now s.timers h)

/-- At every time of every run, every running timer has at most the largest
value of its ASN.1 table: T300, T301, T319 at most 2 s, T302 16 s, T304 10 s,
T310 2 s, T311 30 s, T312 1 s, T316 2 s, T319a 4 s, T380 720 min. -/
theorem timersBounded_invariant (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input)) :
    TimersBounded ((ueM cfg ord).run (ueM cfg ord).init is).1.timers :=
  Machine.invariant (P := fun s : TState UE T => TimersBounded s.timers)
    (by intro t r h; simp [ueM, ueMachine, TimedMachine.toMachine, Timers.applyAll] at h)
    (timersBounded_stable cfg ord) is

end FiveGLean.TS38331
