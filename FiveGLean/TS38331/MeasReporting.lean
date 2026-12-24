/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.4.1: the measurement reporting entry

The operations on a measurement reporting entry for event triggered reports of
cells. The evaluation of reporting criteria, which the requirements are linked
to, is in `FiveGLean.TS38331.MeasEvaluation`.
-/

namespace FiveGLean.TS38331.MeasTrig

open FiveGLean.Spec

/-! ## Measurement reporting entries -/

/-- The measurement reporting entry of one `measId`. -/
structure Entry where
  /-- `cellsTriggeredList` (or the relay or pool list). -/
  triggered : List Nat := []
  /-- `numberOfReportsSent`. -/
  sent : Nat := 0
  /-- `cellsMetLeavingCond`. -/
  left : List Nat := []
  deriving Repr, DecidableEq

/-- Instructions that accompany a change of the entry. -/
inductive Out where
  | report
  | startT312
  | stopPeriodicalTimer
  deriving Repr, DecidableEq

/-- The reporting configuration fields the entry depends on. -/
structure EventCfg where
  useT312 : Bool := false
  numberOfTriggeringCells : Option Nat := none
  reportOnLeave : Bool := false
  enteringLeavingReport : Bool := false
  deriving Repr

/-- The state of T310 and T312 of the corresponding SpCell. -/
structure T312Ctx where
  t310Running : Bool := false
  t312Running : Bool := false
  deriving Repr

private def t312Start (cfg : EventCfg) (t : T312Ctx) : List Out :=
  if cfg.useT312 && t.t310Running && !t.t312Running then [.startT312] else []

/-- The first cells that fulfil the entry condition. -/
def firstTrigger (cfg : EventCfg) (t : T312Ctx) (cells : List Nat) : Entry × List Out :=
  ({ triggered := cells }, t312Start cfg t ++ [.report])

/-- The list with the items it does not contain yet. -/
def addItems (listed new : List Nat) : List Nat :=
  listed ++ new.filter fun c => !listed.contains c

theorem mem_addItems (listed new : List Nat) (c : Nat) :
    c ∈ addItems listed new ↔ c ∈ listed ∨ c ∈ new := by
  by_cases h : c ∈ listed <;> simp [addItems, h]

/-- Cells not yet listed fulfil the condition while the entry exists: they are
listed and the report count starts again. -/
def furtherTrigger (cfg : EventCfg) (t : T312Ctx) (e : Entry) (cells : List Nat) :
    Entry × List Out :=
  if cells.all e.triggered.contains then (e, [])
  else ({ e with triggered := addItems e.triggered cells, sent := 0 }, t312Start cfg t ++ [.report])

/-- With `numberOfTriggeringCells`: collect cells, and report when the list
first reaches that size. -/
def countingTrigger (n : Nat) (e : Option Entry) (cells : List Nat) : Entry × List Out :=
  let old := e.getD {}
  let new := addItems old.triggered cells
  if n ≤ old.triggered.length then ({ old with triggered := new }, [])
  else if n ≤ new.length then ({ old with triggered := new, sent := 0 }, [.report])
  else ({ old with triggered := new }, [])

/-- Cells fulfil the entry condition for the event. -/
def onEnter (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat) :
    Entry × List Out :=
  match cfg.numberOfTriggeringCells, e with
  | some n, e => countingTrigger n e cells
  | none, none => firstTrigger cfg t cells
  | none, some old => furtherTrigger cfg t old cells

/-- An entry without cells is removed and its periodical timer stopped. -/
def dropIfEmpty (e : Entry) : Option Entry × List Out :=
  if e.triggered.isEmpty then (none, [.stopPeriodicalTimer]) else (some e, [])

/-- Cells fulfil the leaving condition. `reportedBefore` says whether a report
was sent for one of them. -/
def onLeave (cfg : EventCfg) (e : Entry) (leaving : List Nat) (reportedBefore : Bool) :
    Option Entry × List Out :=
  let kept := e.triggered.filter fun c => !leaving.contains c
  let report : List Out :=
    if e.triggered.any leaving.contains && cfg.reportOnLeave &&
      (cfg.numberOfTriggeringCells.isNone || reportedBefore) then [.report]
    else []
  let after := dropIfEmpty { e with triggered := kept, left := [] }
  (after.1, report ++ after.2)

/-- The cells listed in `cellsMetLeavingCond` for the report that the leaving
condition triggers. -/
def metLeaving (cfg : EventCfg) (leaving : List Nat) : List Nat :=
  if cfg.enteringLeavingReport then leaving else []

/-- Every cell that entered is listed afterwards. -/
theorem onEnter_lists (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat) :
    ∀ c ∈ cells, c ∈ (onEnter cfg t e cells).1.triggered := by
  intro c hc
  have added (l : List Nat) : c ∈ addItems l cells := (mem_addItems _ _ _).mpr (.inr hc)
  unfold onEnter countingTrigger firstTrigger furtherTrigger
  split
  · dsimp only
    split
    · exact added _
    · split <;> exact added _
  · exact hc
  · split
    · next h => exact List.contains_iff_mem.mp (List.all_eq_true.mp h c hc)
    · exact added _

/-- With `numberOfTriggeringCells`, a report only leaves when the list has at
least that many cells. -/
theorem counting_report_needs_enough (n : Nat) (e : Option Entry) (cells : List Nat)
    (h : Out.report ∈ (countingTrigger n e cells).2) :
    n ≤ (countingTrigger n e cells).1.triggered.length := by
  unfold countingTrigger at h ⊢
  dsimp only at h ⊢
  by_cases h1 : n ≤ (e.getD {}).triggered.length
  · simp only [h1, ite_true] at h
    cases h
  · by_cases h2 : n ≤ (addItems (e.getD {}).triggered cells).length
    · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, h2, ite_false] at h
      cases h

/-- Without it, entering cells that are not listed yet are reported. -/
theorem entry_reports (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat)
    (h : cfg.numberOfTriggeringCells = none)
    (fresh : ∀ old, e = some old → cells.all old.triggered.contains = false) :
    Out.report ∈ (onEnter cfg t e cells).2 := by
  cases e with
  | none => simp [onEnter, h, firstTrigger]
  | some old => simp [onEnter, h, furtherTrigger, fresh old rfl]

/-- When all cells leave, the entry is gone and the periodical timer stops. -/
theorem all_leave_removes (cfg : EventCfg) (e : Entry) (leaving : List Nat) (b : Bool)
    (h : ∀ c ∈ e.triggered, c ∈ leaving) :
    (onLeave cfg e leaving b).1 = none ∧ Out.stopPeriodicalTimer ∈ (onLeave cfg e leaving b).2 := by
  have hk : (e.triggered.filter fun c => !leaving.contains c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp [h c hc]
  unfold onLeave
  dsimp only
  rw [hk]
  simp [dropIfEmpty]

/-- Leaving only removes cells. -/
theorem onLeave_subset (cfg : EventCfg) (e e' : Entry) (leaving : List Nat) (b : Bool)
    (h : (onLeave cfg e leaving b).1 = some e') :
    ∀ c ∈ e'.triggered, c ∈ e.triggered ∧ c ∉ leaving := by
  unfold onLeave dropIfEmpty at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    intro c hc
    have := List.mem_filter.mp hc
    exact ⟨this.1, by simpa using this.2⟩

/-! ## Examples -/

#guard (onEnter {} {} none [3]).2 = [.report]
#guard (onEnter { numberOfTriggeringCells := some 2 } {} none [3]).2 = []
#guard (onEnter { numberOfTriggeringCells := some 2 } {} (some { triggered := [3] }) [4]).2
  = [.report]
#guard (onLeave { reportOnLeave := true } { triggered := [3] } [3] true).2
  = [.report, .stopPeriodicalTimer]
#guard (onEnter {} {} (some { triggered := [3] }) [3]).2 = []
#guard (onLeave { reportOnLeave := true } { triggered := [3] } [4] true).2 = []

end FiveGLean.TS38331.MeasTrig
