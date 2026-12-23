/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.8.7: stored context on entering RRC_INACTIVE

What is stored or replaced in the UE Inactive AS Context, and the timers that
survive. The other actions are in `Inactive.lean`.
-/

namespace FiveGLean.TS36331.InactiveEntry

/-- The contents of the UE Inactive AS Context. -/
structure Context where
  kenb : Nat
  krrcInt : Nat
  cRnti : Nat
  cellIdentity : Nat
  pci : Nat
  rohcState : Nat
  qosFlowMapping : List (Nat × Nat)
  /-- `spCellConfigCommon` of the PSCell, if configured. -/
  spCellConfigCommon : Option Nat
  otherParameters : List Nat

/-- The stored context after a release: when the release answers a resume
request, the keys, C-RNTI and cell identities are replaced. `current.cRnti` is
the C-RNTI used to receive the release. -/
@[req "REQ-36331-5.3.8.7-011" "REQ-36331-5.3.8.7-012" "REQ-36331-5.3.8.7-013"
  "REQ-36331-5.3.8.7-014"]
def refreshed (old current : Context) (afterResume : Bool) : Context :=
  if afterResume then
    { old with
      kenb := current.kenb, krrcInt := current.krrcInt, cRnti := current.cRnti
      cellIdentity := current.cellIdentity, pci := current.pci }
  else current

/-- Else the current values are stored. -/
@[req "REQ-36331-5.3.8.7-015"]
def context (stored : Option Context) (afterResume : Bool) (current : Context) : Context :=
  match stored with
  | some old => refreshed old current afterResume
  | none => current

/-- The release cause used when leaving RRC_INACTIVE on cell selection. -/
inductive InactiveRelease
  | other
  deriving Repr, DecidableEq

/-- Selecting an inter-RAT cell or another core network type leaves
RRC_INACTIVE with cause `other`. -/
@[req "REQ-36331-5.3.8.7-022"]
def leavesInactive (interRat coreChanged : Bool) : Option InactiveRelease :=
  if interRat || coreChanged then some .other else none

end FiveGLean.TS36331.InactiveEntry
