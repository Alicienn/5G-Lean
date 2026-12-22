/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelSmfProofs
import Mathlib.Tactic.SplitIfs

/-!
# TS 24.501 clause 6.3.3: theorems about the SMF machine

* `Inv`: the release in progress and the state PDU SESSION INACTIVE PENDING coincide, the
  counter of retransmissions is at most four (`maxRetransmissions`);
* `Tim`: T3592 runs exactly while a release is in progress (after an input), a running T3592
  implies a release in progress (after an expiry);
* both are preserved by every input and every tick, for every order of simultaneous expiries;
* the behaviour of the clauses 6.3.3.3 to 6.3.3.5 as lemmas on the handlers.
-/

namespace FiveGLean.TS24501.SM.NetRel.Smf

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.SM.NetRel
  FiveGLean.Spec

/-- State invariant of the SMF machine. -/
structure Inv (st : SmfSt) : Prop where
  pending : st.pend.isSome = true ↔ st.state = .pduSessionInactivePending
  bound : ∀ p, st.pend = some p → p.retx ≤ maxRetransmissions

/-- Timer discipline after an input: T3592 runs exactly while a release is in progress. -/
def Tim (st : SmfSt) (ts : Timers SmfTimer) : Prop := st.pend.isSome = ts.isRunning .t3592

/-- Timer discipline after an expiry: a running T3592 implies a release in progress. -/
def TimWeak (st : SmfSt) (ts : Timers SmfTimer) : Prop :=
  ts.isRunning .t3592 = true → st.pend.isSome = true

theorem running_start (ts : Timers SmfTimer) (t t' : SmfTimer) (v : Nat) :
    (ts.start t v).isRunning t' = (if t' = t then true else ts.isRunning t') := by
  unfold Timers.isRunning Timers.start
  by_cases h : t' = t <;> simp [h]

theorem running_stop (ts : Timers SmfTimer) (t t' : SmfTimer) :
    (ts.stop t).isRunning t' = (if t' = t then false else ts.isRunning t') := by
  unfold Timers.isRunning Timers.stop
  by_cases h : t' = t <;> simp [h]

theorem finish_pend (st : SmfSt) (c : Cmd) (l : Bool) : (finish st c l).1.pend = none := by
  unfold finish; (repeat' split) <;> rfl

theorem finish_state (st : SmfSt) (c : Cmd) (l : Bool) :
    (finish st c l).1.state ≠ .pduSessionInactivePending := by
  unfold finish; (repeat' split) <;> simp

def PresStrong (f : SmfSt → Step) : Prop :=
  ∀ st ts, Inv st → Tim st ts → Inv (f st).1 ∧ Tim (f st).1 (ts.applyAll (f st).2.1)

def PresWeak (f : SmfSt → Step) : Prop :=
  ∀ st ts, Inv st → TimWeak st ts → Inv (f st).1 ∧ TimWeak (f st).1 (ts.applyAll (f st).2.1)

section
variable (cfg : SmfConfig)

theorem startRel_pres (f : RelFacts) : PresStrong (fun st => startRel cfg st f) := by
  intro st ts hi ht
  obtain ⟨h1, h2⟩ := hi
  unfold Tim at ht
  dsimp only
  unfold startRel
  split
  · exact ⟨⟨h1, h2⟩, ht⟩
  · next hc =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_true] at hc
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp
    · intro p hp; simp at hp; subst hp; simp [maxRetransmissions]
    · simp [Tim, Timers.applyAll, running_start]

theorem rxComplete_pres (psi : Nat) : PresStrong (fun st => rxComplete st psi) := by
  intro st ts hi ht
  obtain ⟨h1, h2⟩ := hi
  unfold Tim at ht
  dsimp only
  unfold rxComplete
  split
  · next p hp =>
    split
    · have hp' := finish_pend st p.cmd false
      have hs := finish_state st p.cmd false
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [hp', hs]
      · intro q hq; rw [hp'] at hq; simp at hq
      · simp [Tim, Timers.applyAll, running_stop, hp']
    · exact ⟨⟨h1, h2⟩, ht⟩
  · exact ⟨⟨h1, h2⟩, ht⟩

theorem n1Skipped_pres (psi : Nat) : PresStrong (fun st => n1Skipped st psi) := by
  intro st ts hi ht
  obtain ⟨h1, h2⟩ := hi
  unfold Tim at ht
  dsimp only
  unfold n1Skipped
  split
  · next p hp =>
    split
    · have hp' := finish_pend st p.cmd false
      have hs := finish_state st p.cmd false
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [hp', hs]
      · intro q hq; rw [hp'] at hq; simp at hq
      · simp [Tim, Timers.applyAll, running_stop, hp']
    · exact ⟨⟨h1, h2⟩, ht⟩
  · exact ⟨⟨h1, h2⟩, ht⟩

theorem expiry_pres : PresWeak (fun st => expiry cfg st) := by
  intro st ts hi ht
  obtain ⟨h1, h2⟩ := hi
  unfold TimWeak at ht
  dsimp only
  unfold expiry
  split
  · exact ⟨⟨h1, h2⟩, ht⟩
  · next p hp =>
    split
    · next hr =>
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [h1.mp (by simp [hp])]
      · intro q hq; simp at hq; subst hq; simp [maxRetransmissions] at hr ⊢; omega
      · intro _; simp
    · have hp' := finish_pend st p.cmd true
      have hs := finish_state st p.cmd true
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [hp', hs]
      · intro q hq; rw [hp'] at hq; simp at hq
      · intro hr; simp [Timers.applyAll, running_stop] at hr

theorem noop_pres (_st : SmfSt) (o : List Out) : PresStrong (fun st => (st, [], o)) := by
  intro st ts hi ht; exact ⟨hi, by simpa [Timers.applyAll] using ht⟩

end

/-- Each input preserves both invariants. -/
theorem input_pres (cfg : SmfConfig) (i : Input) : PresStrong (fun st =>
    handle cfg ⟨Timers.empty, 0⟩ st (.input i)) := by
  cases i with
  | start f => exact startRel_pres cfg f
  | rxComplete p => exact rxComplete_pres p
  | n1Skipped p => exact n1Skipped_pres p
  | rxModReq p =>
    intro st ts hi ht
    simp only [handle, rxModReq]
    split <;> exact noop_pres st _ st ts hi ht
  | rxRelReq p =>
    intro st ts hi ht
    simp only [handle, rxRelReq]
    repeat' split
    all_goals exact noop_pres st _ st ts hi ht
  | reestablishUp p =>
    intro st ts hi ht
    simp only [handle, reestablishUp]
    split <;> exact noop_pres st _ st ts hi ht

theorem expiry_pres' (cfg : SmfConfig) (t : SmfTimer) : PresWeak (fun st =>
    handle cfg ⟨Timers.empty, 0⟩ st (.expiry t)) := by
  cases t <;> simp only [handle]
  all_goals first | exact expiry_pres cfg | exact fun st ts hi ht => ⟨hi, by simpa [Timers.applyAll] using ht⟩

def timersOf (st : SmfSt) : Timers SmfTimer :=
  ⟨fun t => match t with
    | .t3592 => if st.pend.isSome then some 1 else none
    | _ => none⟩

theorem timersOf_tim (st : SmfSt) : Tim st (timersOf st) := by
  unfold Tim timersOf Timers.isRunning; cases st.pend <;> simp

theorem timersOf_weak (st : SmfSt) : TimWeak st (timersOf st) := by
  unfold TimWeak timersOf Timers.isRunning; cases st.pend <;> simp

theorem init_inv (cfg : SmfConfig) (info : SmfInfo) : Inv (machine cfg info).init where
  pending := by simp [machine]
  bound := by simp [machine]

/-- The invariant of the SMF machine is preserved by every input and every tick. -/
theorem machine_inv (cfg : SmfConfig) (info : SmfInfo) (ord : ExpiryOrder SmfTimer)
    (s : TState SmfSt SmfTimer) (i : TInput Input) (h : Inv s.st) :
    Inv (((machine cfg info).toMachine ord).step s i).1.st := by
  cases i with
  | input i =>
    have := (input_pres cfg i s.st (timersOf s.st) h (timersOf_tim _)).1
    exact this
  | tick =>
    unfold TimedMachine.toMachine
    dsimp only
    refine TimedMachine.handleExpiries_preserve (m := machine cfg info) (P := fun s' => Inv s'.st)
      (fun s' t hs' => ?_) _ _ h
    exact (expiry_pres' cfg t s'.st (timersOf s'.st) hs' (timersOf_weak _)).1

/-- T3592 runs exactly while a release is in progress, after every input. -/
theorem machine_input_timer (cfg : SmfConfig) (info : SmfInfo) (ord : ExpiryOrder SmfTimer)
    (s : TState SmfSt SmfTimer) (i : Input) (h : Inv s.st) (ht : Tim s.st s.timers) :
    Tim (((machine cfg info).toMachine ord).step s (.input i)).1.st
      (((machine cfg info).toMachine ord).step s (.input i)).1.timers :=
  (input_pres cfg i s.st s.timers h ht).2

/-! ## The clauses 6.3.3.3 to 6.3.3.5 on the handlers -/

/-- Expiry of T3592 with fewer than four retransmissions: the same command is sent again and T3592
is restarted. -/
@[req "REQ-24501-6.3.3.5-001"]
theorem expiry_retransmit (cfg : SmfConfig) (st : SmfSt) (p : Pending) (hp : st.pend = some p)
    (h : p.retx < maxRetransmissions) :
    (expiry cfg st).2 = ([.start .t3592 (cfg.timers .t3592)], [.sendCmd p.cmd p.skip true]) ∧
      (expiry cfg st).1.pend = some { p with retx := p.retx + 1 } := by
  simp [expiry, hp, h]

/-- Expiry of T3592 after four retransmissions: the procedure is aborted and the session released
locally; T3592 is stopped. -/
@[req "REQ-24501-6.3.3.5-002"]
theorem expiry_abort (cfg : SmfConfig) (st : SmfSt) (p : Pending) (hp : st.pend = some p)
    (h : p.retx = maxRetransmissions) :
    (expiry cfg st).1.pend = none ∧ Out.aborted ∈ (expiry cfg st).2.2 ∧
      (expiry cfg st).2.1 = [.stop .t3592] := by
  have : ¬ p.retx < maxRetransmissions := by omega
  simp [expiry, hp, this, finish_pend]

/-- A PDU SESSION RELEASE COMPLETE stops T3592 and ends the procedure. -/
@[req "REQ-24501-6.3.3.3-157"]
theorem rxComplete_stops (st : SmfSt) (p : Pending) (hp : st.pend = some p) :
    (rxComplete st st.info.psi).2.1 = [.stop .t3592] ∧ (rxComplete st st.info.psi).1.pend = none := by
  simp [rxComplete, hp, finish_pend]

/-- The skip indication ends the procedure only if the command was sent with it. -/
@[req "REQ-24501-6.3.3.4-001"]
theorem n1Skipped_needs_skip (st : SmfSt) (psi : Nat) (p : Pending) (hp : st.pend = some p)
    (h : p.skip = false) : n1Skipped st psi = (st, [], [.ignored]) := by
  simp [n1Skipped, hp, h]

@[req "REQ-24501-6.3.3.4-001"]
theorem n1Skipped_stops (st : SmfSt) (p : Pending) (hp : st.pend = some p) (h : p.skip = true) :
    (n1Skipped st st.info.psi).2.1 = [.stop .t3592] ∧ (n1Skipped st st.info.psi).1.pend = none := by
  simp [n1Skipped, hp, h, finish_pend]

/-- A PDU SESSION MODIFICATION REQUEST during the release changes nothing. -/
@[req "REQ-24501-6.3.3.5-003"]
theorem rxModReq_nochange (st : SmfSt) (psi : Nat) : (rxModReq st psi).1 = st ∧
    (rxModReq st psi).2.1 = [] := by
  unfold rxModReq; split <;> simp

/-- A PDU SESSION RELEASE REQUEST during the release never ends it. -/
@[req "REQ-24501-6.3.3.5-004" "REQ-24501-6.3.3.5-005"]
theorem rxRelReq_nochange (st : SmfSt) (psi : Nat) : (rxRelReq st psi).1 = st ∧
    (rxRelReq st psi).2.1 = [] := by
  unfold rxRelReq; (repeat' split) <;> simp

/-- Collision of the two release procedures: the request is ignored unless the command has an
Access type IE and the MA PDU session has resources on another access. -/
@[req "REQ-24501-6.3.3.5-004" "REQ-24501-6.3.3.5-005"]
theorem rxRelReq_cases (st : SmfSt) (p : Pending) (hp : st.pend = some p) (hpti : p.cmd.pti = noPti) :
    (rxRelReq st st.info.psi).2.2 =
      [if otherAccessUp st.info.ma st.info.up p.cmd.accessType then .proceedBoth else .ignoreRelReq] := by
  simp [rxRelReq, hp, hpti]
  split <;> simp_all

/-- The user-plane resources are not re-established during the release. -/
@[req "REQ-24501-6.3.3.5-006"]
theorem reestablish_refused (st : SmfSt) (h : st.pend.isSome = true) :
    (reestablishUp st st.info.psi).2.2 = [.noReestablish] ∧ (reestablishUp st st.info.psi).1 = st := by
  simp [reestablishUp, h]

/-- The initiation is refused unless the session is active with no release in progress. -/
theorem startRel_refused (cfg : SmfConfig) (st : SmfSt) (f : RelFacts) (h : st.pend.isSome = true) :
    startRel cfg st f = (st, [], [.refused]) := by
  simp [startRel, h]

/-- Initiation: the command is sent, T3592 is started and the state is PDU SESSION INACTIVE PENDING. -/
@[req "REQ-24501-6.3.3.2-027" "REQ-24501-6.3.3.2-028" "REQ-24501-6.3.3.2-029"]
theorem startRel_effect (cfg : SmfConfig) (st : SmfSt) (f : RelFacts) (h1 : st.pend = none)
    (h2 : st.state = .pduSessionActive) (h3 : f.psi = st.info.psi) :
    (startRel cfg st f).1.state = .pduSessionInactivePending ∧
      (startRel cfg st f).2.1 = [.start .t3592 (cfg.timers .t3592)] ∧
      Out.sendCmd (buildCmd cfg.pol f) (skipIndication f.skipAllowed (buildCmd cfg.pol f)) false ∈
        (startRel cfg st f).2.2 := by
  simp [startRel, h1, h2, h3]

end FiveGLean.TS24501.SM.NetRel.Smf
