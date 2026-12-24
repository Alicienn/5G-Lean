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

inductive First where
  | cho
  | cpac
  deriving Repr, DecidableEq

structure Order where
  first : Option First := none
  between : Option Nat := none
  lastToFailure : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-094" "REQ-38331-5.7.3.5-095" "REQ-38331-5.7.3.5-096"
  "REQ-38331-5.7.3.5-097"]
def order (f : Fulfilment) : Order :=
  match f.cho, f.cpac with
  | some a, some b =>
    { first := some (if a ≤ b then .cho else .cpac), between := some (max a b - min a b) }
  | some a, none => { first := some .cho, lastToFailure := some (f.failure - a) }
  | none, some b => { first := some .cpac, lastToFailure := some (f.failure - b) }
  | none, none => {}

theorem time_between_only_when_both (f : Fulfilment) (n : Nat)
    (h : (order f).between = some n) : f.cho.isSome ∧ f.cpac.isSome := by
  unfold order at h
  cases a : f.cho <;> cases b : f.cpac <;> simp_all

inductive CellName where
  | cgi (global tac : Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

/-- Global identity and tracking area code where available. -/
def name (global : Option (Nat × Nat)) (pci frequency : Nat) : CellName :=
  global.elim (.physical pci frequency) fun g => .cgi g.1 g.2

/-- A target candidate cell stored in a `condRRCReconfig`. -/
structure Target where
  global : Option (Nat × Nat) := none
  pci : Nat
  frequency : Nat
  deriving Repr, DecidableEq

/-- `pCellId` and `psCellId` of a CHO with candidate SCG entry, when all
triggering events of one of its execution conditions were fulfilled. -/
@[req "REQ-38331-5.7.3.5-098" "REQ-38331-5.7.3.5-099"]
def candidateNames (f : Fulfilment) (pCell psCell : Target) : Option (CellName × CellName) :=
  if f.cho.isSome || f.cpac.isSome then
    some (name pCell.global pCell.pci pCell.frequency,
      name psCell.global psCell.pci psCell.frequency)
  else none

/-- Whether the failure is one of a failed PSCell change or addition: a failed
reconfiguration with sync, or a random access problem while T304 ran. -/
def changeFailed (syncReconfigFailure randomAccessDuringT304 : Bool) : Bool :=
  syncReconfigFailure || randomAccessDuringT304

/-- A cell as physical identity and carrier frequency. -/
structure Phys where
  pci : Nat
  frequency : Nat
  deriving Repr, DecidableEq

structure History where
  /-- Target of the failed change or addition. -/
  target : Phys
  /-- PSCell in which the failure was declared. -/
  serving : Phys
  /-- Source of the last executed reconfiguration with sync for the SCG. -/
  executedSource : Option Phys := none
  /-- Source of the last received one. -/
  receivedSource : Option Phys := none
  /-- The last reconfiguration with sync was received to enter `serving`. -/
  receivedToEnterServing : Bool := false
  lastExecution : Option Nat := none
  now : Nat := 0
  deriving Repr, DecidableEq

/-- From a UE that supports one of the SCG failure reports: the failed PSCell
and the time since the last reconfiguration with sync was executed; the target
of a failed change or addition, else the PSCell in which the failure was
declared. -/
@[req "REQ-38331-5.7.3.5-101" "REQ-38331-5.7.3.5-102" "REQ-38331-5.7.3.5-105"
  "REQ-38331-5.7.3.5-106"]
def failedCell (supportsReport syncReconfigFailure randomAccessDuringT304 : Bool) (h : History) :
    Option (Phys × Option Nat) :=
  if supportsReport then
    some (if changeFailed syncReconfigFailure randomAccessDuringT304 then h.target else h.serving,
      h.lastExecution.map (h.now - ·))
  else none

/-- The previous PSCell, when the last reconfiguration with sync was received to
enter the PSCell of the failure: after a subsequent CPC execution the source of
the last execution, else that of the last reception. Without a change failure
the first case needs the subsequent CPAC robustness support. -/
@[req "REQ-38331-5.7.3.5-103" "REQ-38331-5.7.3.5-104" "REQ-38331-5.7.3.5-107"
  "REQ-38331-5.7.3.5-108"]
def previousCell (supportsReport supportsSubsequent syncReconfigFailure randomAccessDuringT304
    subsequentCpc : Bool) (h : History) : Option Phys :=
  if supportsReport && h.receivedToEnterServing then
    if subsequentCpc &&
        (changeFailed syncReconfigFailure randomAccessDuringT304 || supportsSubsequent) then
      h.executedSource
    else h.receivedSource
  else none

structure SuccessPsConfigs where
  fromPCell : Option Nat
  fromSourcePsCell : Option Nat
  deriving Repr, DecidableEq

/-- The success report configuration of the source PSCell is released. -/
@[req "REQ-38331-5.7.3.5-109"]
def releaseSuccessPSCellConfig (c : SuccessPsConfigs) : SuccessPsConfigs :=
  { c with fromSourcePsCell := none }

inductive Path where
  | direct
  | indirect
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- With split SRB1 and no PDCP duplication, after an MCG failure the primary
path leaves the failed one. -/
@[req "REQ-38331-5.7.3.5-110" "REQ-38331-5.7.3.5-111"]
def newPrimaryPath (splitSrb1 duplication mp : Bool) (p : Path) : Path :=
  if !splitSrb1 || duplication then p
  else match p with
    | .direct => if mp then .indirect else .direct
    | .mcg => .scg
    | p => p

theorem primary_path_leaves_mcg (mp : Bool) : newPrimaryPath true false mp .mcg = .scg := rfl

/-! ## Examples -/

#guard (order { cho := some 3, cpac := some 8 }).between = some 5
#guard newPrimaryPath true false true .direct = .indirect

end FiveGLean.TS38331.ScgFailureContent
