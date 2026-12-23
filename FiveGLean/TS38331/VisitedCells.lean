/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.9.2: entries of the mobility history report

The entry of a PCell that has been left, the PSCells visited under it, and the
limit on the number of entries.
-/

namespace FiveGLean.TS38331.VisitedCells

open FiveGLean.Spec

inductive CellId where
  | cgi (global : Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

/-- The global identity where available. -/
@[req "REQ-38331-5.7.9.2-014" "REQ-38331-5.7.9.2-015" "REQ-38331-5.7.9.2-019"
  "REQ-38331-5.7.9.2-020"]
def identify (global : Option Nat) (pci frequency : Nat) : CellId :=
  global.elim (.physical pci frequency) .cgi

structure PSCell where
  cell : Option CellId
  timeSpent : Nat
  scgActive : Option Nat := none
  deriving Repr, DecidableEq

structure PCell where
  /-- Absent for the time spent without a suitable cell. -/
  cell : Option CellId
  timeSpent : Nat
  psCells : List PSCell := []
  deriving Repr, DecidableEq

/-- Adds an entry, discarding the oldest when the list is full. -/
def push {α : Type} (limit : Nat) (entries : List α) (e : α) : List α :=
  let l := entries ++ [e]
  l.drop (l.length - limit)

@[req "REQ-38331-5.7.9.2-017" "REQ-38331-5.7.9.2-018" "REQ-38331-5.7.9.2-024"
  "REQ-38331-5.7.9.2-025"]
theorem push_bounded {α : Type} (n : Nat) (l : List α) (e : α) : (push n l e).length ≤ n := by
  simp only [push, List.length_drop, List.length_append, List.length_cons, List.length_nil]
  omega

@[req "REQ-38331-5.7.9.2-031" "REQ-38331-5.7.9.2-032"]
theorem push_keeps_newest {α : Type} (n : Nat) (l : List α) (e : α) (h : 0 < n) :
    e ∈ push n l e := by
  unfold push
  have k : (l ++ [e]).length - n ≤ l.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [List.drop_append_of_le_length k]
  simp

/-- The PSCell entry: time in it, and the part with the SCG activated. -/
@[req "REQ-38331-5.7.9.2-021" "REQ-38331-5.7.9.2-022" "REQ-38331-5.7.9.2-023"
  "REQ-38331-5.7.9.2-030"]
def addPSCell (limit : Nat) (history : List PSCell) (cell : CellId) (spent : Nat)
    (active : Option Nat) : List PSCell :=
  push limit history { cell := some cell, timeSpent := spent, scgActive := active }

/-- Time without a PSCell is recorded as an entry without a cell, counted from
the last release or, without one, from entering the PCell. -/
@[req "REQ-38331-5.7.9.2-026" "REQ-38331-5.7.9.2-027" "REQ-38331-5.7.9.2-033"
  "REQ-38331-5.7.9.2-034"]
def noPSCell (now enteredPCell : Nat) (lastRelease : Option Nat) : PSCell :=
  { cell := none, timeSpent := now - lastRelease.getD enteredPCell }

theorem no_release_counts_from_entry (now t : Nat) :
    (noPSCell now t none).timeSpent = now - t := rfl

/-- Leaving a PCell closes its entry: the PSCells move into it and the running
list starts again. -/
@[req "REQ-38331-5.7.9.2-016" "REQ-38331-5.7.9.2-028" "REQ-38331-5.7.9.2-029"]
def closePCell (limit : Nat) (history : List PCell) (cell : CellId) (spent : Nat)
    (psCells : List PSCell) : List PCell × List PSCell :=
  (push limit history { cell := some cell, timeSpent := spent, psCells }, [])

@[req "REQ-38331-5.7.9.2-035"]
def outOfService (limit : Nat) (history : List PCell) (spent : Nat) : List PCell :=
  push limit history { cell := none, timeSpent := spent }

/-! ## Examples -/

#guard push 2 [1, 2] 3 = [2, 3]
#guard identify none 5 100 = .physical 5 100
#guard (noPSCell 30 10 (some 25)).timeSpent = 5

end FiveGLean.TS38331.VisitedCells
