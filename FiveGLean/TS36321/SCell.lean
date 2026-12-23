/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.TS36321.Ce

/-!
# TS 36.321 clauses 5.13 and 5.22: SCell activation, deactivation and dormancy

In plain words: with carrier aggregation the phone has extra cells. The network
switches each one on and off with a control element; a timer switches it off
when nothing happens. LTE adds a third **dormant** state where the phone only
reports channel quality, so that waking up is fast.

`sCell` is a timed machine for one SCell (one instance per configured SCell);
`sCellPermits` says which operations each state allows.

Theorem `deactivation_timer_only_activated`: `sCellDeactivationTimer` never
runs unless the SCell is activated.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Spec

inductive SCellTimer where
  | deactivation
  | hibernation
  | dormantDeactivation
  | cqiShort
  deriving DecidableEq, Repr

instance : Enum SCellTimer where
  all := [.deactivation, .hibernation, .dormantDeactivation, .cqiShort]
  complete t := by cases t <;> simp
  nodup := by decide

structure SCellCfg where
  /-- `sCellDeactivationTimer`; `none` for infinity or the PUCCH SCell. -/
  deactivation : Option Nat
  hibernation : Option Nat
  dormantDeactivation : Option Nat
  cqiShort : Option Nat

inductive SCellIn where
  /-- The SCell is configured with `sCellState`, or keeps the deactivated
  default. -/
  | configure (s : SCellState)
  /-- Activation/Deactivation and Hibernation control elements of the TTI:
  the bit of this SCell in each, if the element is received. -/
  | macCe (activation hibernation : Option Bool)
  /-- A grant or assignment for the SCell, or a MAC PDU on a configured
  resource. -/
  | activity

inductive SCellOut where
  | activated
  | deactivated
  | dormant
  | clearGrants
  | flushHarq
  | triggerPhr
  | useNormalCqi
  deriving DecidableEq, Repr

def startOpt (t : SCellTimer) (v : Option Nat) : List (TimerCmd SCellTimer) :=
  (v.map (fun n => [.start t n])).getD []

/-- Actions of a transition into Activated. -/
@[req "REQ-36321-5.13-010" "REQ-36321-5.13-011" "REQ-36321-5.13-012"]
def toActivated (c : SCellCfg) : List (TimerCmd SCellTimer) × List SCellOut :=
  (startOpt .deactivation c.deactivation ++ startOpt .hibernation c.hibernation ++
      startOpt .cqiShort c.cqiShort, [.activated, .triggerPhr])

/-- Actions of a deactivation. -/
@[req "REQ-36321-5.13-013" "REQ-36321-5.13-014" "REQ-36321-5.13-015" "REQ-36321-5.13-016"]
def toDeactivated : List (TimerCmd SCellTimer) × List SCellOut :=
  ([.stop .deactivation], [.deactivated, .clearGrants, .flushHarq])

/-- Actions of a transition into Dormant. -/
@[req "REQ-36321-5.22-003" "REQ-36321-5.22-004" "REQ-36321-5.22-005" "REQ-36321-5.22-006"]
def toDormant (c : SCellCfg) : List (TimerCmd SCellTimer) × List SCellOut :=
  ([.stop .deactivation, .stop .hibernation] ++
      startOpt .dormantDeactivation c.dormantDeactivation,
    [.dormant, .clearGrants, .flushHarq])

/-- The state asked for by the control elements of a TTI. -/
def requestedState (s : SCellState) : Option Bool → Option Bool → SCellState
  | some a, some h =>
    match combinedState h a with
    | .deactivated => .deactivated
    | .activated => .activated
    | .dormant => .dormant
    | .reservedCombination => s
  | some a, none => applyActivation true a s
  | none, some h => applyHibernation true h s
  | none, none => s

/-- Actions for the state `s'` requested while in `s`. An element that
activates restarts the timers even if the SCell is already activated. -/
def enter (c : SCellCfg) (s s' : SCellState) (activating : Bool) :
    List (TimerCmd SCellTimer) × List SCellOut :=
  match s' with
  | .activated => if s ≠ .activated || activating then toActivated c else ([], [])
  | .deactivated => if s ≠ .deactivated then toDeactivated else ([], [])
  | .dormant => if s ≠ .dormant then toDormant c else ([], [])

def stopAll : List (TimerCmd SCellTimer) :=
  [.stop .deactivation, .stop .hibernation, .stop .dormantDeactivation, .stop .cqiShort]

/-- Reaction to an input. A configured SCell is initially deactivated unless
`sCellState` says otherwise. -/
@[req "REQ-36321-5.13-001" "REQ-36321-5.13-003" "REQ-36321-5.13-017" "REQ-36321-5.13-018"]
def sCellInput (c : SCellCfg) (s : SCellState) :
    SCellIn → SCellState × List (TimerCmd SCellTimer) × List SCellOut
  | .configure s' =>
    let r := enter c .deactivated s' false
    (s', stopAll ++ r.1, r.2)
  | .macCe a h =>
    let s' := requestedState s a h
    (s', enter c s s' (a == some true && h != some true))
  | .activity =>
    if s = .activated then
      (s, startOpt .deactivation c.deactivation ++ startOpt .hibernation c.hibernation, [])
    else (s, [], [])

/-- Reaction to a timer expiry. With `sCellHibernationTimer` configured it takes
priority over `sCellDeactivationTimer`. -/
@[req "REQ-36321-5.13-019" "REQ-36321-5.22-009" "REQ-36321-5.22-015" "REQ-36321-5.22-016"]
def sCellExpiry (c : SCellCfg) (s : SCellState) :
    SCellTimer → SCellState × List (TimerCmd SCellTimer) × List SCellOut
  | .deactivation =>
    if s = .activated ∧ c.hibernation = none then (.deactivated, toDeactivated) else (s, [], [])
  | .hibernation => if s = .activated then (.dormant, toDormant c) else (s, [], [])
  | .dormantDeactivation =>
    if s = .dormant then
      (.deactivated, [.stop .dormantDeactivation] ++ toDeactivated.1, toDeactivated.2)
    else (s, [], [])
  | .cqiShort => if s = .activated then (s, [], [.useNormalCqi]) else (s, [], [])

def sCell (c : SCellCfg) : TimedMachine SCellState SCellIn SCellOut SCellTimer where
  init := .deactivated
  handle _ctx s
    | .input i => sCellInput c s i
    | .expiry t => sCellExpiry c s t

/-! ## Permitted operations -/

inductive SCellOp where
  | srs
  | csiReport
  | ulSch
  | rach
  | pdcchOn
  | pdcchFor
  | pucch
  deriving DecidableEq, Repr

/-- Operations allowed on an SCell: all of them when activated, only CSI
reporting when dormant, none when deactivated. -/
@[req "REQ-36321-5.13-004" "REQ-36321-5.13-007" "REQ-36321-5.13-008" "REQ-36321-5.13-009"]
def sCellPermits : SCellState → SCellOp → Bool
  | .activated, _ => true
  | .dormant, .csiReport => true
  | _, _ => false

@[req "REQ-36321-5.13-020" "REQ-36321-5.13-022" "REQ-36321-5.13-024" "REQ-36321-5.13-026"]
theorem sCellPermits_deactivated (op : SCellOp) : sCellPermits .deactivated op = false := by
  cases op <;> rfl

@[req "REQ-36321-5.22-018" "REQ-36321-5.22-019" "REQ-36321-5.22-021" "REQ-36321-5.22-023"]
theorem sCellPermits_dormant (op : SCellOp) :
    sCellPermits .dormant op = true ↔ op = .csiReport := by
  cases op <;> simp [sCellPermits]

/-! ## Invariant -/

def SCellTimerInv (s : TState SCellState SCellTimer) : Prop :=
  s.st ≠ .activated → s.timers.remaining .deactivation = none

theorem applyAll_stop_none (ts : Timers SCellTimer) (l : List (TimerCmd SCellTimer))
    (h : ∀ x ∈ l, ∀ v, x ≠ .start .deactivation v)
    (hs : ts.remaining .deactivation = none ∨ .stop .deactivation ∈ l) :
    (ts.applyAll l).remaining .deactivation = none := by
  induction l generalizing ts with
  | nil =>
    rcases hs with hs | hs
    · exact hs
    · simp at hs
  | cons x l ih =>
    rw [Timers.applyAll_cons]
    refine ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
    have hx := h x List.mem_cons_self
    cases x with
    | start t v =>
      have ht : .deactivation ≠ t := fun e => hx v (e ▸ rfl)
      rcases hs with hs | hs
      · left
        simp [Timers.apply_start, Timers.start_remaining, ht, hs]
      · right
        simpa using hs
    | stop t =>
      by_cases ht : .deactivation = t
      · left
        simp [Timers.apply_stop, Timers.stop_remaining, ht]
      · rcases hs with hs | hs
        · left
          simp [Timers.apply_stop, Timers.stop_remaining, ht, hs]
        · right
          rcases List.mem_cons.1 hs with hs | hs
          · exact absurd (by injection hs) ht
          · exact hs

theorem startOpt_no_deact {t : SCellTimer} (ht : t ≠ .deactivation) (v : Option Nat)
    (x : TimerCmd SCellTimer) (hx : x ∈ startOpt t v) (w : Nat) : x ≠ .start .deactivation w := by
  cases v with
  | none => simp [startOpt] at hx
  | some n =>
    simp [startOpt] at hx
    subst hx
    intro h
    exact ht (by injection h)

/-- Each handler keeps `sCellDeactivationTimer` stopped outside Activated. -/
theorem sCell_handle_inv (c : SCellCfg) (s : TState SCellState SCellTimer)
    (e : TEvent SCellIn SCellTimer) (h : SCellTimerInv s) :
    SCellTimerInv ((sCell c).handleEvent s e).1 := by
  intro hn
  have key : ∀ (s' : SCellState) (act : Bool), s' ≠ .activated →
      (s.st ≠ .activated ∨ s' ≠ s.st) →
      (s.timers.applyAll (enter c s.st s' act).1).remaining .deactivation = none := by
    intro s' act hs' hch
    cases s' with
    | activated => exact absurd rfl hs'
    | deactivated =>
      simp only [enter]
      split
      · rename_i hne
        refine applyAll_stop_none _ _ (fun x hx v => ?_) (Or.inr (by simp [toDeactivated]))
        simp [toDeactivated] at hx
        subst hx
        simp
      · rename_i he
        have he' : s.st = .deactivated := by simpa using he
        rcases hch with hch | hch
        · exact h hch
        · exact absurd he'.symm hch
    | dormant =>
      simp only [enter]
      split
      · refine applyAll_stop_none _ _ (fun x hx v => ?_) (Or.inr (by simp [toDormant]))
        simp only [toDormant, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl) | hx
        · simp
        · simp
        · exact startOpt_no_deact (by decide) _ _ hx v
      · rename_i he
        have he' : s.st = .dormant := by simpa using he
        rcases hch with hch | hch
        · exact h hch
        · exact absurd he'.symm hch
  have keep : s.st ≠ .activated → s.timers.remaining .deactivation = none := h
  have stops : ∀ (l : List (TimerCmd SCellTimer)), (∀ x ∈ l, ∀ v, x ≠ .start .deactivation v) →
      (s.st ≠ .activated ∨ .stop .deactivation ∈ l) →
      (s.timers.applyAll l).remaining .deactivation = none := fun l hl ho =>
    applyAll_stop_none _ _ hl (ho.imp keep id)
  cases e with
  | input i =>
    cases i with
    | configure s' =>
      change (s.timers.applyAll (stopAll ++ (enter c .deactivated s' false).1)).remaining
        .deactivation = none
      change s' ≠ .activated at hn
      refine applyAll_stop_none _ _ (fun x hx v => ?_) (Or.inr (by simp [stopAll]))
      rcases List.mem_append.1 hx with hx | hx
      · simp [stopAll] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp
      · cases s' with
        | activated => exact absurd rfl hn
        | deactivated => simp [enter] at hx
        | dormant =>
          simp only [enter, ne_eq, reduceCtorEq, not_false_eq_true, ite_true, toDormant,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl) | hx
          · simp
          · simp
          · exact startOpt_no_deact (by decide) _ _ hx v
    | macCe a hb =>
      change (s.timers.applyAll (enter c s.st (requestedState s.st a hb) _).1).remaining
        .deactivation = none
      change requestedState s.st a hb ≠ .activated at hn
      refine key _ _ hn ?_
      by_cases he : requestedState s.st a hb = s.st
      · exact Or.inl (he ▸ hn)
      · exact Or.inr he
    | activity =>
      have hs : s.st ≠ .activated := by
        intro ha
        apply hn
        change (sCellInput c s.st .activity).1 = _
        simp [sCellInput, ha]
      change (s.timers.applyAll (sCellInput c s.st .activity).2.1).remaining
        .deactivation = none
      simp only [sCellInput, hs, ite_false, Timers.applyAll_nil]
      exact h hs
  | expiry t =>
    change (s.timers.applyAll (sCellExpiry c s.st t).2.1).remaining .deactivation = none
    change (sCellExpiry c s.st t).1 ≠ .activated at hn
    cases t with
    | deactivation =>
      by_cases ha : s.st = .activated ∧ c.hibernation = none
      · simp only [sCellExpiry, ha, and_self, ite_true]
        exact stops _ (fun x hx v => by simp [toDeactivated] at hx; subst hx; simp)
          (Or.inr (by simp [toDeactivated]))
      · simp only [sCellExpiry, ha, ite_false] at hn ⊢
        exact h hn
    | hibernation =>
      by_cases ha : s.st = .activated
      · simp only [sCellExpiry, ha, ite_true]
        refine stops _ (fun x hx v => ?_) (Or.inr (by simp [toDormant]))
        simp only [toDormant, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl) | hx
        · simp
        · simp
        · exact startOpt_no_deact (by decide) _ _ hx v
      · simp only [sCellExpiry, ha, ite_false]
        exact h ha
    | dormantDeactivation =>
      by_cases ha : s.st = .dormant
      · simp only [sCellExpiry, ha, ite_true]
        refine stops _ (fun x hx v => ?_) (Or.inr (by simp [toDeactivated]))
        simp [toDeactivated] at hx
        rcases hx with rfl | rfl <;> simp
      · simp only [sCellExpiry, ha, ite_false] at hn ⊢
        exact h hn
    | cqiShort =>
      by_cases ha : s.st = .activated
      · simp only [sCellExpiry, ha, ite_true] at hn
        exact absurd rfl hn
      · simp only [sCellExpiry, ha, ite_false, Timers.applyAll_nil]
        exact h ha

/-- In every reachable state of the machine, for every order of expiries,
`sCellDeactivationTimer` runs only while the SCell is activated. -/
@[req "REQ-36321-5.13-002"]
theorem deactivation_timer_only_activated (c : SCellCfg) (ord : ExpiryOrder SCellTimer) :
    ((sCell c).toMachine ord).Stable SCellTimerInv := by
  intro s i hs
  cases i with
  | input i => exact sCell_handle_inv c s _ hs
  | tick =>
    refine TimedMachine.handleExpiries_preserve (P := SCellTimerInv)
      (fun s' t hs' => sCell_handle_inv c s' _ hs') _ _ (fun hn => ?_)
    change (s.timers.tick ord s.now).1.remaining .deactivation = none
    rw [Timers.tick_remaining, hs hn]
    rfl

/-! ## CSI reporting and deactivated or dormant behaviour -/

inductive CsiConfig where
  | short
  | normal
  deriving DecidableEq, Repr

/-- With `cqi-ShortConfigSCell` configured, an activated SCell reports with its
short period, otherwise with `cqi-ReportConfigSCell`. -/
@[req "REQ-36321-5.13-005" "REQ-36321-5.13-006"]
def csiConfig (shortConfigured : Bool) : CsiConfig := if shortConfigured then .short else .normal

@[req "REQ-36321-5.13-021" "REQ-36321-5.13-023" "REQ-36321-5.13-025"]
theorem sCellPermits_deactivated_none (op : SCellOp) : ¬ sCellPermits .deactivated op = true := by
  simp [sCellPermits_deactivated]

/-- Per TTI, the SCell is handled by the state that the control elements and
timers give it. -/
@[req "REQ-36321-5.22-001" "REQ-36321-5.22-002"]
def sCellTti (c : SCellCfg) (s : SCellState) (inputs : List SCellIn) : SCellState :=
  inputs.foldl (fun st i => (sCellInput c st i).1) s

/-- Entering the dormant state clears grants, flushes and swaps the timers. -/
@[req "REQ-36321-5.22-007" "REQ-36321-5.22-008" "REQ-36321-5.22-012"]
theorem toDormant_clears (c : SCellCfg) (n : Nat) (h : c.dormantDeactivation = some n) :
    SCellOut.clearGrants ∈ (toDormant c).2 ∧ SCellOut.flushHarq ∈ (toDormant c).2 ∧
      TimerCmd.start .dormantDeactivation n ∈ (toDormant c).1 := by
  simp [toDormant, startOpt, h]

@[req "REQ-36321-5.22-010" "REQ-36321-5.22-011"]
theorem toDormant_stops (c : SCellCfg) :
    TimerCmd.stop .deactivation ∈ (toDormant c).1 ∧
      TimerCmd.stop .hibernation ∈ (toDormant c).1 := by
  simp [toDormant]

@[req "REQ-36321-5.22-013" "REQ-36321-5.22-014"]
theorem toDeactivated_clears :
    SCellOut.clearGrants ∈ toDeactivated.2 ∧ SCellOut.flushHarq ∈ toDeactivated.2 := by
  decide

@[req "REQ-36321-5.22-017" "REQ-36321-5.22-020" "REQ-36321-5.22-022"]
theorem sCellPermits_dormant_only_csi (op : SCellOp) (h : op ≠ .csiReport) :
    sCellPermits .dormant op = false := by
  cases op <;> first | rfl | exact absurd rfl h

end FiveGLean.TS36321
