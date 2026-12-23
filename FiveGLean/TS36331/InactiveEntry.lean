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

/-- A release answering a resume request replaces the keys, C-RNTI and cell
identities of the stored context; otherwise the current values are stored.
`current.cRnti` is the C-RNTI used to receive the release. -/
@[req "REQ-36331-5.3.8.7-011" "REQ-36331-5.3.8.7-012" "REQ-36331-5.3.8.7-013"
  "REQ-36331-5.3.8.7-014" "REQ-36331-5.3.8.7-015"]
def context (stored : Option Context) (afterResume : Bool) (current : Context) : Context :=
  match stored, afterResume with
  | some old, true => { old with
      kenb := current.kenb, krrcInt := current.krrcInt, cRnti := current.cRnti
      cellIdentity := current.cellIdentity, pci := current.pci }
  | _, _ => current

/-- Selecting an inter-RAT cell or another core network type leaves
RRC_INACTIVE with cause `other`. -/
@[req "REQ-36331-5.3.8.7-022"]
def leavesInactive (interRat coreChanged : Bool) : Bool := interRat || coreChanged

end FiveGLean.TS36331.InactiveEntry
