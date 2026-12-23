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
  cell : Option CellId
  timeSpent : Nat
  psCells : List PsEntry := []
  deriving Repr, DecidableEq

structure History where
  /-- Oldest first. -/
  cells : List Entry := []
  psCells : List PsEntry := []
  deriving Repr, DecidableEq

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
  unfold bounded
  rw [List.drop_append_of_le_length (by omega)]
  simp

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

/-- Time without PSCell for a new addition: since the last release if there
was one, else since entering the PCell. -/
@[req "REQ-38331-5.7.9.2-004" "REQ-38331-5.7.9.2-005"]
def timeWithoutPsCell (now enteredPCell : Nat) (lastRelease : Option Nat) : Nat :=
  now - lastRelease.getD enteredPCell

/-- The entry for a PSCell that is changed or released: time spent while
connected to the PCell it was used with. -/
@[req "REQ-38331-5.7.9.2-010" "REQ-38331-5.7.9.2-012"]
def psCellEntry (cgi : Option Nat) (pci frequency spent : Nat) : PsEntry :=
  { cell := some (cellIdOf cgi pci frequency), timeSpent := spent }

@[req "REQ-38331-5.7.9.2-011" "REQ-38331-5.7.9.2-013"]
def withScgActivity (supported : Bool) (active : Option Nat) (e : PsEntry) : PsEntry :=
  if supported then { e with scgActive := active } else e

theorem unsupported_scg_time_omitted (a : Option Nat) (e : PsEntry) :
    withScgActivity false a e = e := rfl

/-- A change of cell: the previous one enters the history, with the PSCells
visited under it. -/
@[req "REQ-38331-5.7.9.2-001"]
def onCellChange (cap : Nat) (h : History) (previous : Option CellId) (spent : Nat) : History :=
  { cells := bounded cap h.cells ⟨previous, spent, h.psCells⟩, psCells := [] }

theorem history_bounded (cap : Nat) (h : History) (c : Option CellId) (t : Nat) :
    (onCellChange cap h c t).cells.length ≤ cap :=
  bounded_length _ _ _

@[req "REQ-38331-5.7.9.3-001"]
def onDeregistration (_ : History) : History := {}

#guard ((onCellChange 2 (onCellChange 2 (onCellChange 2 {} none 1) none 2) none 3).cells.map
  (·.timeSpent)) = [2, 3]

end FiveGLean.TS38331.MobHistory
