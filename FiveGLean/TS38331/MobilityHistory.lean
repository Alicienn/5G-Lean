/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.9: mobility history information

`VarMobilityHistoryReport`: the visited cells, and the PSCells visited under
the current PCell, both bounded, the oldest entry going first.
-/

namespace FiveGLean.TS38331.MobHistory

open FiveGLean.Spec

/-- How a cell is identified in an entry: its global identity if known. -/
inductive CellId where
  | global (cgi : Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

structure PsEntry where
  /-- `none` for a period without PSCell. -/
  cell : Option CellId
  timeSpent : Nat
  scgActive : Option Nat := none
  deriving Repr, DecidableEq

structure Entry where
  /-- `none` for the time without a suitable cell. -/
  cell : Option CellId
  timeSpent : Nat
  psCells : List PsEntry := []
  deriving Repr, DecidableEq

structure History where
  /-- Oldest first. -/
  cells : List Entry := []
  psCells : List PsEntry := []
  deriving Repr, DecidableEq

/-- A time span, from `start` to `stop`. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

/-- The time the two spans have in common. -/
def Span.common (a b : Span) : Nat := min a.stop b.stop - max a.start b.start

@[req "REQ-38331-5.7.9.2-008" "REQ-38331-5.7.9.2-009"]
def cellIdOf (cgi : Option Nat) (pci frequency : Nat) : CellId :=
  match cgi with
  | some g => .global g
  | none => .physical pci frequency

/-- Append, dropping the oldest entries past the capacity. -/
def bounded {α : Type} (cap : Nat) (l : List α) (x : α) : List α :=
  (l ++ [x]).drop (l.length + 1 - cap)

theorem bounded_length {α : Type} (cap : Nat) (l : List α) (x : α) :
    (bounded cap l x).length ≤ cap := by
  simp [bounded]
  omega

theorem bounded_keeps_new {α : Type} (cap : Nat) (h : 0 < cap) (l : List α) (x : α) :
    x ∈ bounded cap l x := by
  have : (bounded cap l x) = l.drop (l.length + 1 - cap) ++ [x] := by
    unfold bounded
    rw [List.drop_append_of_le_length (by omega)]
  rw [this]
  simp

/-! ## PSCell entries -/

/-- Removing the oldest PSCell entry reported in an earlier PCell entry, if
there is one, else the oldest entry of the running list. -/
@[req "REQ-38331-5.7.9.2-002" "REQ-38331-5.7.9.2-003" "REQ-38331-5.7.9.2-006"
  "REQ-38331-5.7.9.2-007"]
def removeOldestPsEntry (h : History) : History :=
  match h.cells.findIdx? (fun e => !e.psCells.isEmpty) with
  | some i => { h with cells := h.cells.modify i fun e => { e with psCells := e.psCells.drop 1 } }
  | none => { h with psCells := h.psCells.drop 1 }

theorem removal_keeps_cell_count (h : History) :
    (removeOldestPsEntry h).cells.length = h.cells.length := by
  unfold removeOldestPsEntry
  split <;> simp

def psCount (h : History) : Nat := h.psCells.length + (h.cells.map (·.psCells.length)).sum

/-- The oldest entry goes only when there is no room for one more. -/
@[req "REQ-38331-5.7.9.2-017" "REQ-38331-5.7.9.2-018" "REQ-38331-5.7.9.2-031"
  "REQ-38331-5.7.9.2-032"]
def removeIfFull (cap : Nat) (h : History) : History :=
  if cap ≤ psCount h then removeOldestPsEntry h else h

/-- Include a PSCell entry, after making room if necessary. -/
@[req "REQ-38331-5.7.9.2-023" "REQ-38331-5.7.9.2-024" "REQ-38331-5.7.9.2-025"
  "REQ-38331-5.7.9.2-030"]
def addPsEntry (cap : Nat) (h : History) (e : PsEntry) : History :=
  let h := removeIfFull cap h
  { h with psCells := h.psCells ++ [e] }

/-- Time without PSCell for a new addition: since the last release if there
was one, else since entering the PCell. -/
@[req "REQ-38331-5.7.9.2-004" "REQ-38331-5.7.9.2-005"]
def timeWithoutPsCell (now enteredPCell : Nat) (lastRelease : Option Nat) : Nat :=
  now - lastRelease.getD enteredPCell

/-- The entry for a period without PSCell. -/
@[req "REQ-38331-5.7.9.2-026" "REQ-38331-5.7.9.2-027" "REQ-38331-5.7.9.2-033"
  "REQ-38331-5.7.9.2-034"]
def noPsCellEntry (now entered : Nat) (lastRelease : Option Nat) : PsEntry :=
  { cell := none, timeSpent := timeWithoutPsCell now entered lastRelease }

/-- The entry for a changed or released PSCell: the time spent in it while
connected to the PCell it was used with. -/
@[req "REQ-38331-5.7.9.2-010" "REQ-38331-5.7.9.2-012"]
def psCellEntry (cgi : Option Nat) (pci frequency : Nat) (stay pCell : Span) : PsEntry :=
  { cell := some (cellIdOf cgi pci frequency), timeSpent := stay.common pCell }

/-- The accumulated activated time of the SCG during the stay, while connected
to that PCell, from a UE that records it. -/
@[req "REQ-38331-5.7.9.2-011" "REQ-38331-5.7.9.2-013"]
def withScgActivity (supported : Bool) (activeSpans : List Span) (stay pCell : Span)
    (e : PsEntry) : PsEntry :=
  if supported then
    let during : Span := ⟨max stay.start pCell.start, min stay.stop pCell.stop⟩
    { e with scgActive := some (activeSpans.map (·.common during)).sum }
  else e

theorem unsupported_scg_time_omitted (a : List Span) (s p : Span) (e : PsEntry) :
    withScgActivity false a s p e = e := rfl

/-- The PSCell entry written at a PCell change. -/
@[req "REQ-38331-5.7.9.2-019" "REQ-38331-5.7.9.2-020" "REQ-38331-5.7.9.2-021"
  "REQ-38331-5.7.9.2-022"]
def psCellAtPCellChange (cgi : Option Nat) (pci frequency : Nat) (supported : Bool)
    (activeSpans : List Span) (stay previousPCell : Span) : PsEntry :=
  withScgActivity supported activeSpans stay previousPCell
    (psCellEntry cgi pci frequency stay previousPCell)

/-! ## PCell entries -/

/-- The entry of the PCell or serving cell left. -/
@[req "REQ-38331-5.7.9.2-014" "REQ-38331-5.7.9.2-015" "REQ-38331-5.7.9.2-016"]
def pCellEntry (cgi : Option Nat) (pci frequency : Nat) (stay : Span) : Entry :=
  { cell := some (cellIdOf cgi pci frequency), timeSpent := stay.stop - stay.start }

/-- A change of cell: the entry enters the history, the running PSCell list
moves into it and starts again. -/
@[req "REQ-38331-5.7.9.2-028" "REQ-38331-5.7.9.2-029"]
def onCellChange (cap : Nat) (h : History) (previous : Entry) : History :=
  { cells := bounded cap h.cells { previous with psCells := h.psCells }, psCells := [] }

theorem history_bounded (cap : Nat) (h : History) (e : Entry) :
    (onCellChange cap h e).cells.length ≤ cap :=
  bounded_length _ _ _

/-- Coming back to a cell from 'any cell selection' or 'camped on any cell':
an entry for the time there. -/
@[req "REQ-38331-5.7.9.2-035"]
def outOfService (cap : Nat) (h : History) (away : Span) : History :=
  { h with cells := bounded cap h.cells { cell := none, timeSpent := away.stop - away.start } }

/-- A UE that stores mobility history releases it upon deregistration. -/
@[req "REQ-38331-5.7.9.3-001"]
def onDeregistration (supported : Bool) (h : History) : History :=
  if supported then {} else h

#guard ((onCellChange 2 (onCellChange 2 (onCellChange 2 {} ⟨none, 1, []⟩) ⟨none, 2, []⟩)
  ⟨none, 3, []⟩).cells.map (·.timeSpent)) = [2, 3]
#guard (psCellEntry none 5 100 ⟨5, 40⟩ ⟨20, 50⟩).timeSpent = 20
#guard (noPsCellEntry 30 10 (some 25)).timeSpent = 5

end FiveGLean.TS38331.MobHistory
