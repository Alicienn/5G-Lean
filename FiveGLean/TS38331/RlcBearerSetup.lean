/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.5.4: establishing a new RLC bearer

The RLC entity and logical channel take the received configuration, or the
default one for a signalling radio bearer without it.
-/

namespace FiveGLean.TS38331.RlcBearerSetup

open FiveGLean.Spec

inductive Config where
  /-- Default configuration of clause 9.2. -/
  | default_
  | received (value : Nat)
  deriving Repr, DecidableEq

structure Received where
  logicalChannel : Nat
  srb : Bool
  rlc : Option Nat := none
  mac : Option Nat := none
  servedBearer : Nat
  deriving Repr, DecidableEq

structure Bearer where
  logicalChannel : Nat
  rlc : Config
  mac : Config
  pdcp : Nat
  deriving Repr, DecidableEq

/-- `none` when a data bearer comes without a configuration. -/
def pick (srb : Bool) : Option Nat → Option Config
  | some v => some (.received v)
  | none => if srb then some .default_ else none

/-- The RLC entity: the default one for an SRB without `rlc-Config`. -/
@[req "REQ-38331-5.3.5.5.4-008" "REQ-38331-5.3.5.5.4-009"]
def rlcEntity (r : Received) : Option Config := pick r.srb r.rlc

/-- The MAC logical channel: the default one for an SRB without
`mac-LogicalChannelConfig`. -/
@[req "REQ-38331-5.3.5.5.4-010" "REQ-38331-5.3.5.5.4-011"]
def macChannel (r : Received) : Option Config := pick r.srb r.mac

/-- The logical channel is associated with the PDCP entity of the served
bearer. -/
@[req "REQ-38331-5.3.5.5.4-012"]
def establish (r : Received) : Option Bearer :=
  match rlcEntity r, macChannel r with
  | some rlc, some mac => some { logicalChannel := r.logicalChannel, rlc, mac, pdcp := r.servedBearer }
  | _, _ => none

theorem served_bearer_associated (r : Received) (b : Bearer) (h : establish r = some b) :
    b.pdcp = r.servedBearer ∧ b.logicalChannel = r.logicalChannel := by
  unfold establish at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · simp at h

theorem default_only_for_srb (o : Option Nat) (h : pick false o = some .default_) : False := by
  cases o <;> simp [pick] at h

/-! ## Examples -/

#guard establish { logicalChannel := 1, srb := true, servedBearer := 1 } =
  some ⟨1, .default_, .default_, 1⟩
#guard establish { logicalChannel := 4, srb := false, servedBearer := 2 } = none

end FiveGLean.TS38331.RlcBearerSetup
