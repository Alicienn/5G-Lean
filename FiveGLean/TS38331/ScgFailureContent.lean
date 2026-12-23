/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.3.5: what `SCGFailureInformation` records

The conditional execution conditions that were fulfilled, the failed and the
previous PSCell, and the change of primary path after an MCG failure.
-/

namespace FiveGLean.TS38331.ScgFailureContent

open FiveGLean.Spec

/-- When the handover condition and the PSCell condition were fulfilled. -/
structure Fulfilment where
  cho : Option Nat := none
  cpac : Option Nat := none
  failure : Nat := 0
  deriving Repr, DecidableEq

structure Order where
  first : Option String := none
  between : Option Nat := none
  lastToFailure : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-094" "REQ-38331-5.7.3.5-095" "REQ-38331-5.7.3.5-096"
  "REQ-38331-5.7.3.5-097"]
def order (f : Fulfilment) : Order :=
  match f.cho, f.cpac with
  | some a, some b =>
    { first := some (if a ≤ b then "cho" else "cpac"), between := some (max a b - min a b) }
  | some a, none => { first := some "cho", lastToFailure := some (f.failure - a) }
  | none, some b => { first := some "cpac", lastToFailure := some (f.failure - b) }
  | none, none => {}

theorem time_between_only_when_both (f : Fulfilment) (n : Nat)
    (h : (order f).between = some n) : f.cho.isSome ∧ f.cpac.isSome := by
  unfold order at h
  split at h <;> simp_all

inductive CellName where
  | cgi (global tac : Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

/-- Global identity and tracking area code where available. -/
@[req "REQ-38331-5.7.3.5-098" "REQ-38331-5.7.3.5-099"]
def name (global : Option (Nat × Nat)) (pci frequency : Nat) : CellName :=
  global.elim (.physical pci frequency) fun g => .cgi g.1 g.2

/-- Random access information accompanies a failed reconfiguration with sync,
and a random access problem met while T304 ran. -/
@[req "REQ-38331-5.7.3.5-100"]
def includesPerRaInfo (syncReconfigFailure randomAccessDuringT304 : Bool) : Bool :=
  syncReconfigFailure || randomAccessDuringT304

inductive Kind where
  /-- Failed PSCell change or addition. -/
  | changeOrAddition
  | radioLink
  deriving Repr, DecidableEq

structure History where
  /-- Target of the failed change or addition. -/
  target : CellName
  /-- PSCell in which the failure was declared. -/
  serving : CellName
  /-- Source of the last executed reconfiguration with sync for the SCG. -/
  executedSource : Option CellName := none
  /-- Source of the last received one, when not yet executed. -/
  receivedSource : Option CellName := none
  lastExecution : Option Nat := none
  now : Nat := 0
  deriving Repr, DecidableEq

structure Cells where
  failed : CellName
  previous : Option CellName
  timeSinceExecution : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-101" "REQ-38331-5.7.3.5-102" "REQ-38331-5.7.3.5-103"
  "REQ-38331-5.7.3.5-104"]
def cells (k : Kind) (h : History) : Cells :=
  { failed := if k = .changeOrAddition then h.target else h.serving
    previous := h.executedSource.or h.receivedSource
    timeSinceExecution := h.lastExecution.map (h.now - ·) }

@[req "REQ-38331-5.7.3.5-105" "REQ-38331-5.7.3.5-106" "REQ-38331-5.7.3.5-107"
  "REQ-38331-5.7.3.5-108"]
theorem radio_link_failure_names_serving (h : History) :
    (cells .radioLink h).failed = h.serving ∧
      (cells .radioLink h).timeSinceExecution = h.lastExecution.map (h.now - ·) ∧
      (cells .radioLink h).previous = h.executedSource.or h.receivedSource := ⟨rfl, rfl, rfl⟩

/-- The success report configuration of the source PSCell is released. -/
@[req "REQ-38331-5.7.3.5-109"]
def releaseSuccessPSCellConfig (_fromSource : Option Nat) : Option Nat := none

inductive Path where
  | direct
  | indirect
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- After an MCG failure the uplink of SRB1 moves to the other path. -/
@[req "REQ-38331-5.7.3.5-110" "REQ-38331-5.7.3.5-111"]
def newPrimaryPath (mp : Bool) : Path → Path
  | .direct => if mp then .indirect else .direct
  | .mcg => .scg
  | p => p

theorem primary_path_leaves_mcg (mp : Bool) : newPrimaryPath mp .mcg = .scg := rfl

/-! ## Examples -/

#guard (order { cho := some 3, cpac := some 8 }).between = some 5
#guard newPrimaryPath true .direct = .indirect

end FiveGLean.TS38331.ScgFailureContent
