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

/-- The timers that keep running: T302, T309, T320, T323, T325 and T330. -/
def kept : List Nat := [302, 309, 320, 323, 325, 330]

/-- Every other running timer stops. -/
@[req "REQ-36331-5.3.8.7-001" "REQ-36331-5.3.8.7-004"]
def stopTimers (running : List Nat) : List Nat := running.filter kept.contains

theorem only_kept (r : List Nat) : ∀ t ∈ stopTimers r, t ∈ kept := by
  intro t ht
  exact List.contains_iff_mem.mp (List.mem_filter.mp ht).2

/-- The identities and keys of the UE Inactive AS Context. -/
structure Context where
  kenb : Nat
  krrcInt : Nat
  cRnti : Nat
  cellIdentity : Nat
  pci : Nat
  deriving Repr, DecidableEq

/-- A release answering a resume request updates the stored context with the
current values; otherwise the context is built from them. -/
@[req "REQ-36331-5.3.8.7-011" "REQ-36331-5.3.8.7-012" "REQ-36331-5.3.8.7-013"
  "REQ-36331-5.3.8.7-014"]
def context (stored : Option Context) (afterResume : Bool) (current : Context) : Context :=
  match stored, afterResume with
  | some old, true => { old with
      kenb := current.kenb, krrcInt := current.krrcInt, cRnti := current.cRnti
      cellIdentity := current.cellIdentity, pci := current.pci }
  | _, _ => current

/-- All stored identities and keys are the current ones. -/
@[req "REQ-36331-5.3.8.7-015"]
theorem context_current (s : Option Context) (a : Bool) (c : Context) :
    context s a c = c := by
  cases s <;> cases a <;> rfl

/-- Selecting an inter-RAT cell or another core network type leaves
RRC_INACTIVE with cause `other`. -/
@[req "REQ-36331-5.3.8.7-022"]
def leavesInactive (interRat coreChanged : Bool) : Bool := interRat || coreChanged

end FiveGLean.TS36331.InactiveEntry
