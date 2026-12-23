/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.TimerInvariant
import FiveGLean.TS38331.Invariants

/-!
# Running timers and the state of the UE

For every configuration, every order of simultaneous expiries and every input
sequence (`guarded_invariant`):

* a procedure is in progress exactly when its guard timer runs: T300 for an
  establishment, T319 or T319a for a resume, T311 while a cell is selected for
  re-establishment, T301 while `RRCReestablishment` is awaited;
* no timer is stale: T302 never runs in `RRC_CONNECTED`, T380 only in
  `RRC_INACTIVE`, the radio link timers T304, T310, T312 and T316 only in
  `RRC_CONNECTED` with no procedure, and T312 only while T310 runs.

Consequences: a pending procedure always has a deadline
(`procedure_has_deadline`), so the UE cannot stay in it for ever; in
`RRC_IDLE` only T300 and T302 can run (`idle_timers`), in `RRC_INACTIVE` only
T302, T319, T319a and T380 (`inactive_timers`).

The clauses that give the start and stop conditions are linked to the handler
declarations of `FiveGLean.TS38331.UE`.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core

/-- The relation between the state and the running timers `r`. -/
structure Guarded (s : UE) (r : T → Bool) : Prop where
  t300 : r .t300 = true ↔ s.proc = .establishing
  resume : (r .t319 = true ∨ r .t319a = true) ↔ s.proc = .resuming
  t311 : r .t311 = true ↔ ∃ c, s.proc = .reestSelecting c
  t301 : r .t301 = true ↔ s.proc = .reestWaiting
  t302 : r .t302 = true → s.rrc ≠ .connected
  t380 : r .t380 = true → s.rrc = .inactive
  t304 : r .t304 = true → s.rrc = .connected ∧ s.proc = .none
  t310 : r .t310 = true → s.rrc = .connected ∧ s.proc = .none
  t312 : r .t312 = true → r .t310 = true
  t316 : r .t316 = true → s.rrc = .connected ∧ s.proc = .none

/-- The invariant proved: the state invariant and the timer relation. -/
def Inv (s : UE) (r : T → Bool) : Prop := StInv s ∧ Guarded s r

/-- In `RRC_IDLE` with no procedure, no timer but possibly T302 runs. -/
theorem guarded_default (r : T → Bool) (h : ∀ t, t ≠ .t302 → r t = false) : Guarded {} r := by
  constructor <;> simp [h]

theorem guarded_goIdle (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16))
    (V : T → Bool) : Guarded (goIdle ctx c w).1 (runsAfter V (goIdle ctx c w).2.1) := by
  unfold goIdle
  split
  · apply guarded_default
    intro t ht
    cases t <;> simp [stopAllExceptT302, TimerCmd.starts, TimerCmd.timer] at ht ⊢
  · split <;> (apply guarded_default; intro t ht) <;>
      cases t <;> simp [stopAllExceptT302, TimerCmd.starts, TimerCmd.timer] at ht ⊢

/-- What does not run while the UE is in `RRC_CONNECTED` with no establishment
or resume pending. -/
theorem Guarded.connected_quiet {s : UE} {V : T → Bool} (h : Guarded s V)
    (hc : s.rrc = .connected) (h1 : s.proc ≠ .establishing) (h2 : s.proc ≠ .resuming) :
    V .t300 = false ∧ V .t319 = false ∧ V .t319a = false ∧ V .t302 = false ∧
      V .t380 = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr fun hv => h1 (h.t300.mp hv)
  · exact Bool.eq_false_iff.mpr fun hv => h2 (h.resume.mp (.inl hv))
  · exact Bool.eq_false_iff.mpr fun hv => h2 (h.resume.mp (.inr hv))
  · exact Bool.eq_false_iff.mpr fun hv => h.t302 hv hc
  · exact Bool.eq_false_iff.mpr fun hv => by
      have := h.t380 hv
      rw [hc] at this
      cases this

theorem guarded_mcgFailure (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause)
    (V : T → Bool) (hc : s.rrc = .connected)
    (hq : V .t300 = false ∧ V .t319 = false ∧ V .t319a = false ∧ V .t302 = false ∧
      V .t380 = false) :
    Guarded (mcgFailure cfg ctx s c).1 (runsAfter V (mcgFailure cfg ctx s c).2.1) := by
  unfold mcgFailure
  split
  · exact guarded_goIdle ..
  · split
    · exact guarded_goIdle ..
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hq
      constructor <;>
        simp [initiateReestablishment, TimerCmd.starts, TimerCmd.timer, hc, h1, h2, h3, h4, h5]

/-- With no procedure pending in `RRC_CONNECTED`, stopping radio link timers
keeps the relation. -/
theorem guarded_radioLinkFailure (cfg : Config) (ctx : TCtx T) (s : UE) (V : T → Bool)
    (hc : s.rrc = .connected) (hp : s.proc = .none) (h : Guarded s V) :
    Guarded (radioLinkFailure cfg ctx s).1 (runsAfter V (radioLinkFailure cfg ctx s).2.1) := by
  have hq := h.connected_quiet hc (by simp [hp]) (by simp [hp])
  unfold radioLinkFailure
  split
  · exact h
  · split
    · split
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hq
        have h6 : V .t311 = false :=
          Bool.eq_false_iff.mpr fun hv => by
            obtain ⟨c, hcc⟩ := h.t311.mp hv
            simp [hp] at hcc
        have h7 : V .t301 = false :=
          Bool.eq_false_iff.mpr fun hv => by simpa [hp] using h.t301.mp hv
        constructor <;>
          simp [TimerCmd.starts, TimerCmd.timer, hc, hp, h1, h2, h3, h4, h5, h6, h7]
      · exact guarded_mcgFailure cfg ctx s _ V hc hq
    · exact guarded_mcgFailure cfg ctx s _ V hc hq

theorem guarded_initiateResume (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64)
    (cause : Fin 16) (u : Bool) (tr : ResumeTrigger) (sdt : Option (Fin 9)) (V : T → Bool)
    (hc : s.rrc = .inactive) (hp : s.proc = .none) (h : Guarded s V) :
    Guarded (initiateResume cfg ctx s cat cause u tr sdt).1
      (runsAfter V (initiateResume cfg ctx s cat cause u tr sdt).2.1) := by
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
  simp only [hp, hc] at h300 hres h311 h301 h302 h380 h304 h310 h312 h316
  unfold initiateResume
  split
  · split <;> constructor <;> simp_all
  · cases sdt <;> constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]

/-! ## Preservation by every event -/

theorem Guarded.of_same {s s' : UE} {V : T → Bool} (h : Guarded s V) (hr : s'.rrc = s.rrc)
    (hp : s'.proc = s.proc) : Guarded s' V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  constructor <;> simp_all

theorem guarded_onIntegrityFailure (cfg : Config) (ctx : TCtx T) (s : UE) (V : T → Bool)
    (h : Guarded s V) :
    Guarded (onIntegrityFailure cfg ctx s).1
      (runsAfter V (onIntegrityFailure cfg ctx s).2.1) := by
  unfold onIntegrityFailure
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact guarded_mcgFailure cfg ctx s _ V hc.1.1
      (h.connected_quiet hc.1.1 (by simp [hc.1.2]) (by simp [hc.1.2]))
  · split
    · exact guarded_goIdle ..
    · exact h

theorem guarded_withProtection (cfg : Config) (ctx : TCtx T) (s : UE) (sec prot : Bool)
    (k : Reaction) (V : T → Bool) (h : Guarded s V)
    (hk : Guarded k.1 (runsAfter V k.2.1)) :
    Guarded (withProtection cfg ctx s sec prot k).1
      (runsAfter V (withProtection cfg ctx s sec prot k).2.1) := by
  unfold withProtection
  split
  · exact h
  · split
    · exact guarded_onIntegrityFailure cfg ctx s V h
    · exact hk

theorem guarded_establish (cfg : Config) (ctx : TCtx T) (s : UE)
    (hc : s.rrc = .idle) (hp : s.proc = .none) (h : Guarded s ctx.timers.isRunning) :
    Guarded { s with proc := .establishing }
      (runsAfter ctx.timers.isRunning
        ([.start .t300 (msOfT300 cfg.tc.t300)] : List (TimerCmd T))) := by
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
  simp only [hp, hc] at h300 hres h311 h301 h302 h380 h304 h310 h312 h316
  constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]

theorem guarded_onRrcSetup (ctx : TCtx T) (s : UE) (rb : RadioBearerConfig) (h : StInv s)
    (hg : Guarded s ctx.timers.isRunning)
    (hp : s.proc = .establishing ∨ s.proc = .resuming ∨ s.proc = .reestWaiting) :
    Guarded (onRrcSetup ctx s rb).1
      (runsAfter ctx.timers.isRunning (onRrcSetup ctx s rb).2.1) := by
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := hg
  have h11 : ctx.timers.isRunning .t311 = false :=
    Bool.eq_false_iff.mpr fun hv => by
      obtain ⟨c, hc⟩ := h311.mp hv
      rcases hp with hp | hp | hp <;> simp [hp] at hc
  -- T380 only runs in `RRC_INACTIVE`, and the fallback stops it.
  have h80 : s.proc = .establishing → ctx.timers.isRunning .t380 = false := fun he =>
    Bool.eq_false_iff.mpr fun hv => by
      obtain ⟨hok, _⟩ := h
      rw [he, h380 hv] at hok
      simp [ProcOk] at hok
  unfold onRrcSetup stopT302
  cases he : decide (s.proc = .establishing) <;>
    cases h2 : ctx.timers.isRunning .t302 <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at he <;>
    constructor <;>
    simp_all [TimerCmd.starts, TimerCmd.timer]

theorem guarded_onRrcReject (ctx : TCtx T) (s : UE) (w : Option (Fin 16)) (V : T → Bool)
    (h : StInv s) (hg : Guarded s V) (hp : s.proc = .establishing ∨ s.proc = .resuming) :
    Guarded (onRrcReject ctx s w).1 (runsAfter V (onRrcReject ctx s w).2.1) := by
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := hg
  have hc : s.rrc ≠ .connected := fun hc => by
    obtain ⟨hok, _⟩ := h
    rcases hp with hp | hp <;> simp [hc, hp, ProcOk] at hok
  have h11 : V .t311 = false := Bool.eq_false_iff.mpr fun hv => by
    obtain ⟨c, hc⟩ := h311.mp hv
    rcases hp with hp | hp <;> simp [hp] at hc
  have h01 : V .t301 = false := Bool.eq_false_iff.mpr fun hv => by
    have := h301.mp hv
    rcases hp with hp | hp <;> simp [hp] at this
  unfold onRrcReject
  cases w <;> constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]

theorem guarded_onRrcReconfiguration (cfg : Config) (ctx : TCtx T) (s : UE)
    (rb : RadioBearerConfig) (sync : Option (Fin 8)) (ok : Bool) (V : T → Bool)
    (hc : s.rrc = .connected) (hp : s.proc = .none) (h : Guarded s V) :
    Guarded (onRrcReconfiguration cfg ctx s rb sync ok).1
      (runsAfter V (onRrcReconfiguration cfg ctx s rb sync ok).2.1) := by
  have hq := h.connected_quiet hc (by simp [hp]) (by simp [hp])
  unfold onRrcReconfiguration
  split
  · exact guarded_mcgFailure cfg ctx s _ V hc hq
  · cases sync with
    | none => exact h.of_same rfl rfl
    | some v =>
      obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
      constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]

theorem guarded_onRrcRelease (ctx : TCtx T) (s : UE) (sc : Option SuspendConfig)
    (w : Option (Fin 16)) (V : T → Bool) (h : Guarded s V)
    (hs : (s.rrc = .connected ∧ s.proc = .none) ∨ s.proc = .resuming) :
    Guarded (onRrcRelease ctx s sc w).1 (runsAfter V (onRrcRelease ctx s sc w).2.1) := by
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
  have h00 : V .t300 = false := Bool.eq_false_iff.mpr fun hv => by
    have := h300.mp hv
    rcases hs with ⟨_, hp⟩ | hp <;> simp [hp] at this
  have h11 : V .t311 = false := Bool.eq_false_iff.mpr fun hv => by
    obtain ⟨c, hc⟩ := h311.mp hv
    rcases hs with ⟨_, hp⟩ | hp <;> simp [hp] at hc
  have h01 : V .t301 = false := Bool.eq_false_iff.mpr fun hv => by
    have := h301.mp hv
    rcases hs with ⟨_, hp⟩ | hp <;> simp [hp] at this
  unfold onRrcRelease
  split
  · exact guarded_goIdle ..
  · split
    · exact guarded_goIdle ..
    · next c =>
      cases hc : c.t380 <;> cases w <;> constructor <;>
        simp_all [TimerCmd.starts, TimerCmd.timer]

theorem guarded_onRrcResume (ctx : TCtx T) (s : UE) (c : InactiveCtx) (rb : RadioBearerConfig)
    (hg : Guarded s ctx.timers.isRunning) (hp : s.proc = .resuming) :
    Guarded (onRrcResume ctx c rb).1
      (runsAfter ctx.timers.isRunning (onRrcResume ctx c rb).2.1) := by
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := hg
  simp only [hp] at h300 h311 h301 h304 h310 h316
  unfold onRrcResume stopT302
  cases h2 : ctx.timers.isRunning .t302 <;> constructor <;>
    simp_all [TimerCmd.starts, TimerCmd.timer]

theorem guarded_onInput (cfg : Config) (ctx : TCtx T) (s : UE) (i : Input) (hs : StInv s)
    (h : Guarded s ctx.timers.isRunning) :
    Guarded (onInput cfg ctx s i).1
      (runsAfter ctx.timers.isRunning (onInput cfg ctx s i).2.1) := by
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
        · exact guarded_establish cfg ctx s hc.1 hc.2 h
      · exact h
    | resume cat cause u =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact guarded_initiateResume cfg ctx s cat cause u _ _ _ hc.1 hc.2 h
      · exact h
    | resumeSdt cat cause u v =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact guarded_initiateResume cfg ctx s cat cause u _ _ _ hc.1 hc.2 h
      · exact h
    | release =>
      simp only [onInput]
      split
      · exact h
      · exact guarded_goIdle ..
    | abortEstablishment =>
      simp only [onInput]
      split
      · next hp =>
        obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
        simp only [hp] at h300 hres h311 h301 h304 h310 h316
        constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
      · exact h
  | dl p ok =>
    obtain ⟨m, prot⟩ := p
    cases m with
    | rrcSetup rb =>
      simp only [onInput]
      split
      · next hp =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
        exact guarded_onRrcSetup ctx s rb hs h (by
          rcases hp with (hp | hp) | hp <;> simp [hp])
      · exact h
    | rrcReject w =>
      simp only [onInput]
      split
      · next hp =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
        exact guarded_onRrcReject ctx s w _ hs h hp
      · exact h
    | securityModeCommand =>
      simp only [onInput]
      split
      · unfold onSecurityModeCommand
        split
        · exact h.of_same rfl rfl
        · exact h
      · exact h
    | rrcReconfiguration rb sync =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact guarded_withProtection cfg ctx s _ _ _ _ h
          (guarded_onRrcReconfiguration cfg ctx s rb sync ok _ hc.1 hc.2 h)
      · exact h
    | rrcRelease sc w =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact guarded_withProtection cfg ctx s _ _ _ _ h
          (guarded_onRrcRelease ctx s sc w _ h hc)
      · exact h
    | rrcResume rb =>
      simp only [onInput]
      split
      · next c hp _ =>
        refine guarded_withProtection cfg ctx s _ _ _ _ h ?_
        cases ok
        · exact guarded_onIntegrityFailure cfg ctx s _ h
        · exact guarded_onRrcResume ctx s c rb h hp
      · exact h
    | rrcReestablishment ncc =>
      simp only [onInput]
      split
      · next hp =>
        unfold onRrcReestablishment
        split
        · exact guarded_goIdle ..
        · have hc := StInv.connected_of_reestWaiting hs hp
          have hq := h.connected_quiet hc (by simp [hp]) (by simp [hp])
          obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
          simp only [hp] at h311 h304 h310 h316
          constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
      · exact h
  | lower l =>
    cases l with
    | outOfSync =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        split
        · obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
          constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
        · exact h.of_same rfl rfl
      · exact h.of_same rfl rfl
    | inSync =>
      simp only [onInput]
      split
      · split
        · obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
          constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
        · exact h.of_same rfl rfl
      · exact h.of_same rfl rfl
    | randomAccessProblem =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact guarded_radioLinkFailure cfg ctx s _ hc.1.1 hc.1.2 h
        · exact h
    | rlcMaxRetx =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact guarded_radioLinkFailure cfg ctx s _ hc.1 hc.2 h
        · split
          · next hp =>
            have hc := StInv.connected_of_reestWaiting hs hp
            exact guarded_mcgFailure cfg ctx s _ _ hc
              (h.connected_quiet hc (by simp [hp]) (by simp [hp]))
          · exact h
    | integrityFailure => exact guarded_onIntegrityFailure cfg ctx s _ h
    | randomAccessSuccess =>
      simp only [onInput]
      split
      · obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
        constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
      · exact h
    | cellSelected suitable =>
      simp only [onInput]
      split
      · next c hp =>
        split
        · have hc : s.rrc = .connected := by
            obtain ⟨hok, _⟩ := hs
            rw [hp] at hok
            cases hr : s.rrc <;> simp [hr, ProcOk] at hok ⊢
          have hq := h.connected_quiet hc (by simp [hp]) (by simp [hp])
          obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
          simp only [hp] at h304 h310 h316
          constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
        · exact h
      · split
        · exact h
        · exact guarded_goIdle ..
      · exact h
    | cellReselected =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · split
        · exact guarded_goIdle ..
        · exact h
    | interRatCell =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · split
        · exact guarded_goIdle ..
        · exact h
    | acceptableCellOnly =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · exact h
    | paging rnti cn =>
      simp only [onInput]
      split
      · exact h
      · split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          split
          · next hp => exact guarded_initiateResume cfg ctx s _ _ _ _ _ _ hc.1 hp h
          · exact h
        · split
          · exact guarded_goIdle ..
          · exact h
    | rnaUpdateTrigger =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact guarded_initiateResume cfg ctx s _ _ _ _ _ _ hc.1 hc.2 h
      · exact h
    | dataInactivityExpiry =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · exact h
    | leaveWaitExpiry =>
      simp only [onInput]
      split
      · exact guarded_goIdle ..
      · exact h
    | t312Report v =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
        constructor <;> simp_all [TimerCmd.starts, TimerCmd.timer]
      · exact h
    | mcgRecovery v =>
      simp only [onInput]
      split
      · exact h.of_same rfl rfl
      · exact h
    | scgFailure =>
      simp only [onInput]
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hp := (h.t316 hc.2).2
        exact guarded_mcgFailure cfg ctx s _ _ hc.1
          (h.connected_quiet hc.1 (by simp [hp]) (by simp [hp]))
      · exact h

/-- Stopping a timer that only restricts the state keeps the relation. -/
theorem Guarded.stop_oneway {s : UE} {V : T → Bool} (h : Guarded s V) (t : T)
    (ht : t = .t302 ∨ t = .t380 ∨ t = .t304 ∨ t = .t312 ∨ t = .t316) :
    Guarded s (fun u => if u = t then false else V u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> constructor <;> simp_all

/-- T310 and T312 can be stopped together. -/
theorem Guarded.stop_t310_t312 {s : UE} {V : T → Bool} (h : Guarded s V) :
    Guarded s (fun u => if u = .t310 then false else if u = .t312 then false else V u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  constructor <;> simp_all

/-- The two forms of stopping the radio link timers at an expiry. -/
theorem Guarded.stop_t310_t312_after {s : UE} {V : T → Bool} (h : Guarded s V) :
    Guarded s (fun u => if u = .t312 then false else if u = .t310 then false else V u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  constructor <;> simp_all

theorem Guarded.stop_t312_t310_after {s : UE} {V : T → Bool} (h : Guarded s V) :
    Guarded s (fun u => if u = .t310 then false else if u = .t312 then false else V u) :=
  h.stop_t310_t312

/-- The expiry of a timer that counts as running preserves the relation; the
handler reads only the timers that really run, a subset of `V`. -/
theorem guarded_onExpiry (cfg : Config) (ctx : TCtx T) (s : UE) (t : T) (V : T → Bool)
    (h : Guarded s V) (hv : V t = true) :
    Guarded (onExpiry cfg ctx s t).1
      (runsAfter (fun u => if u = t then false else V u) (onExpiry cfg ctx s t).2.1) := by
  cases t with
  | t300 =>
    have hp := h.t300.mp hv
    obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := h
    simp only [hp] at h300 hres h311 h301 h304 h310 h316
    simp only [onExpiry, ite_eq_left hp]
    constructor <;> simp_all
  | t301 =>
    have hp := h.t301.mp hv
    simp only [onExpiry, ite_eq_left hp]
    exact guarded_goIdle ..
  | t302 =>
    have h' := h.stop_oneway .t302 (.inl rfl)
    simp only [onExpiry]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact guarded_initiateResume cfg ctx s _ _ _ _ _ _ hc.1.1 hc.1.2 h'
    · exact h'
  | t304 =>
    obtain ⟨hc, hp⟩ := h.t304 hv
    have h' := h.stop_oneway .t304 (.inr (.inr (.inl rfl)))
    have hq := h'.connected_quiet hc (by simp [hp]) (by simp [hp])
    simp only [onExpiry, hc, hp, decide_true, Bool.and_self, ite_true]
    exact guarded_mcgFailure cfg ctx _ _ _ rfl hq
  | t310 =>
    obtain ⟨hc, hp⟩ := h.t310 hv
    simp only [onExpiry, hc, hp, decide_true, Bool.and_self, ite_true, runsAfter_cons]
    exact guarded_radioLinkFailure cfg ctx s _ hc hp h.stop_t310_t312_after
  | t312 =>
    obtain ⟨hc, hp⟩ := h.t310 (h.t312 hv)
    simp only [onExpiry, hc, hp, decide_true, Bool.and_self, ite_true, runsAfter_cons]
    exact guarded_radioLinkFailure cfg ctx s _ hc hp h.stop_t312_t310_after
  | t316 =>
    obtain ⟨hc, hp⟩ := h.t316 hv
    have h' := h.stop_oneway .t316 (.inr (.inr (.inr (.inr rfl))))
    have hq := h'.connected_quiet hc (by simp [hp]) (by simp [hp])
    simp only [onExpiry, hc, hp, decide_true, Bool.and_self, ite_true]
    exact guarded_mcgFailure cfg ctx s _ _ hc hq
  | t319a =>
    have hp := h.resume.mp (.inr hv)
    simp only [onExpiry, ite_eq_left hp]
    exact guarded_goIdle ..
  | t311 =>
    obtain ⟨c, hp⟩ := h.t311.mp hv
    simp only [onExpiry, hp]
    exact guarded_goIdle ..
  | t319 =>
    have hp := h.resume.mp (.inl hv)
    simp only [onExpiry, ite_eq_left hp]
    exact guarded_goIdle ..
  | t380 =>
    have h' := h.stop_oneway .t380 (.inr (.inl rfl))
    simp only [onExpiry]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact guarded_initiateResume cfg ctx s _ _ _ _ _ _ hc.1 hc.2 h'
    · exact h'

/-! ## The invariant of every run -/

/-- The state invariant and the timer relation are stable for the executable
UE. -/
theorem inv_stable (cfg : Config) (ord : ExpiryOrder T) :
    (ueM cfg ord).Stable (fun s => Inv s.st s.timers.isRunning) :=
  TimedMachine.stable_of_running (I := Inv) ord
    (fun ctx s i h => ⟨onInput_stInv cfg ctx s i h.1, guarded_onInput cfg ctx s i h.1 h.2⟩)
    (fun ctx s t V h hv _ _ =>
      ⟨onExpiry_stInv cfg ctx s t h.1, guarded_onExpiry cfg ctx s t V h.2 hv⟩)

/-- After every run from power-on, for every order of simultaneous expiries, the
running timers are exactly those that the state calls for (see `Guarded`). -/
theorem guarded_invariant (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input)) :
    Guarded ((ueM cfg ord).run (ueM cfg ord).init is).1.st
      ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.isRunning :=
  (Machine.invariant (P := fun s : TState UE T => Inv s.st s.timers.isRunning)
    ⟨stInv_default, guarded_default _ fun _ _ => rfl⟩ (inv_stable cfg ord) is).2

/-- A procedure in progress always has a running guard timer, with at most the
largest value of its ASN.1 table left: the UE cannot stay in it for ever. -/
theorem procedure_has_deadline (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input))
    (hp : ((ueM cfg ord).run (ueM cfg ord).init is).1.st.proc ≠ .none) :
    ∃ t r, ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.remaining t = some r ∧
      r ≤ maxMs t := by
  have hg := guarded_invariant cfg ord is
  have hb := timersBounded_invariant cfg ord is
  have run : ∀ t, ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.isRunning t = true →
      ∃ t r, ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.remaining t = some r ∧
        r ≤ maxMs t := by
    intro t ht
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨t, r, hr, hb t r hr⟩
  cases h : ((ueM cfg ord).run (ueM cfg ord).init is).1.st.proc with
  | none => exact absurd h hp
  | establishing => exact run .t300 (hg.t300.mpr h)
  | resuming => exact (hg.resume.mpr h).elim (run .t319) (run .t319a)
  | reestSelecting c => exact run .t311 (hg.t311.mpr ⟨c, h⟩)
  | reestWaiting => exact run .t301 (hg.t301.mpr h)

/-- In `RRC_IDLE` only T300 and T302 can run. -/
theorem idle_timers (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input)) (t : T)
    (hc : ((ueM cfg ord).run (ueM cfg ord).init is).1.st.rrc = .idle)
    (ht : ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.isRunning t = true) :
    t = .t300 ∨ t = .t302 := by
  have hg := guarded_invariant cfg ord is
  have hs := (stInv_invariant cfg ord is).1
  revert hc ht hg hs
  generalize ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.isRunning = V
  generalize ((ueM cfg ord).run (ueM cfg ord).init is).1.st = s
  intro hc ht hg hs
  rw [hc] at hs
  have hp : s.proc = .none ∨ s.proc = .establishing := by
    cases h : s.proc <;> simp [h, ProcOk] at hs ⊢
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := hg
  cases t <;> rcases hp with hp | hp <;> simp_all

/-- In `RRC_INACTIVE` only T302, T319, T319a and T380 can run. -/
theorem inactive_timers (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input)) (t : T)
    (hc : ((ueM cfg ord).run (ueM cfg ord).init is).1.st.rrc = .inactive)
    (ht : ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.isRunning t = true) :
    t = .t302 ∨ t = .t319 ∨ t = .t319a ∨ t = .t380 := by
  have hg := guarded_invariant cfg ord is
  have hs := (stInv_invariant cfg ord is).1
  revert hc ht hg hs
  generalize ((ueM cfg ord).run (ueM cfg ord).init is).1.timers.isRunning = V
  generalize ((ueM cfg ord).run (ueM cfg ord).init is).1.st = s
  intro hc ht hg hs
  rw [hc] at hs
  have hp : s.proc = .none ∨ s.proc = .resuming := by
    cases h : s.proc <;> simp [h, ProcOk] at hs ⊢
  obtain ⟨h300, hres, h311, h301, h302, h380, h304, h310, h312, h316⟩ := hg
  cases t <;> rcases hp with hp | hp <;> simp_all

end FiveGLean.TS38331
