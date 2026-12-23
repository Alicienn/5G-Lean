/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.CellSearch
import Mathlib.Data.List.Dedup

/-!
# TS 38.213 clause 4.4: on-demand SS/PBCH blocks on an SCell

The parameters of the second (on-demand) SS/PBCH blocks, their frames, and when their
transmission starts and stops.
-/

namespace FiveGLean.TS38213.OnDemandSsb

/-- A parameter indicated by the on-demand configuration or MAC CE overrides the one of
the first blocks. -/
def override {α : Type} (od : Option α) (base : α) : α := od.getD base

/-- Frequency, SCS, power and transmitted indexes of the second blocks: the on-demand value
if provided, else the value of the first blocks. -/
structure Params where
  frequency : Nat
  scs : Nat
  powerDbm : Int
  positions : List Bool
  deriving DecidableEq, Repr

structure OdParams where
  frequency : Option Nat
  scs : Option Nat
  powerDbm : Option Int
  positions : Option (List Bool)
  deriving DecidableEq, Repr

@[req "REQ-38213-4.4-006" "REQ-38213-4.4-007" "REQ-38213-4.4-008" "REQ-38213-4.4-009"]
def effective (od : OdParams) (base : Params) : Params :=
  ⟨override od.frequency base.frequency, override od.scs base.scs,
    override od.powerDbm base.powerDbm, override od.positions base.positions⟩

theorem effective_none (base : Params) : effective ⟨none, none, none, none⟩ base = base := by
  rfl

/-- The second blocks are sent for the indicated number of half frames, or until
deactivated when no number is indicated. -/
@[req "REQ-38213-4.4-004" "REQ-38213-4.4-010" "REQ-38213-4.4-011"]
def halfFrameActive (nBursts : Option Nat) (deactivated : Bool) (burst : Nat) : Bool :=
  !deactivated && nBursts.all (burst < ·)

/-- The frames of the second blocks: `(SFN + SFN_offset) · 10 mod P = 0`, with the period
`P` in ms. -/
@[req "REQ-38213-4.4-012" "REQ-38213-4.4-013"]
def frameHasBlocks (sfn sfnOffset periodMs : Nat) : Bool := ((sfn + sfnOffset) * 10) % periodMs == 0

/-- With a period of at most 10 ms every frame has blocks. -/
theorem frameHasBlocks_10 (sfn o : Nat) : frameHasBlocks sfn o 10 = true := by
  simp [frameHasBlocks]

/-- A period of `20` ms uses every other frame. -/
theorem frameHasBlocks_20 (sfn o : Nat) : frameHasBlocks sfn o 20 = decide ((sfn + o) % 2 = 0) := by
  have h : (sfn + o) * 10 % 20 = (sfn + o) % 2 * 10 := by
    rw [show (20 : Nat) = 2 * 10 from rfl, Nat.mul_mod_mul_right]
  rcases Nat.mod_two_eq_zero_or_one (sfn + o) with h2 | h2 <;> simp [frameHasBlocks, h, h2]

/-- The activation by MAC CE applies from the first slot with the candidate block of the
first transmitted index that is not before slot `n + T`, `T = m + 3 N_slot + 1`. -/
@[req "REQ-38213-4.4-014"]
def startSlot (candidateSlots : List Nat) (n m mu : Nat) : Option Nat :=
  candidateSlots.find? (CellSearch.activationSlot n m mu ≤ ·)

/-- Deactivation by MAC CE: at `n + T` when that slot is not inside a burst of the second
blocks (`burst = (first, last)`), otherwise at the slot of the last transmitted block that
is not before `n + T`. -/
@[req "REQ-38213-4.4-015" "REQ-38213-4.4-016" "REQ-38213-4.4-017"]
def stopSlot (nT first last : Nat) (lastBlockSlots : List Nat) : Option Nat :=
  if first ≤ nT ∧ nT ≤ last then lastBlockSlots.find? (nT ≤ ·) else some nT

theorem stopSlot_not_before (nT f l s : Nat) (c : List Nat) (h : stopSlot nT f l c = some s) :
    nT ≤ s := by
  unfold stopSlot at h
  split at h
  case isTrue => have := List.find?_some h; simpa using this
  case isFalse => injection h with h; omega

/-- Without `absoluteFrequencySSB` for the SCell, on-demand blocks are not deactivated while
the SCell is activated. -/
@[req "REQ-38213-4.4-018"]
def deactivationOk (hasFirstFrequency scellActive deactivate : Bool) : Bool :=
  hasFirstFrequency || !(scellActive && deactivate)

/-- A first and second block configuration as required when the first blocks can give SIB1:
another frequency, not on the synchronisation raster, without overlap, in the BWP, and not
used for SIB1. -/
@[req "REQ-38213-4.4-020" "REQ-38213-4.4-021" "REQ-38213-4.4-022" "REQ-38213-4.4-023"]
def sib1CaseOk (sameFreq onRaster overlap inBwp usedForSib1 : Bool) : Bool :=
  !sameFreq && !onRaster && !overlap && inBwp && !usedForSib1

/-- When the first blocks cannot give SIB1: the same frequency and the same PBCH payload
apart from SFN and half frame index. -/
@[req "REQ-38213-4.4-025" "REQ-38213-4.4-026"]
def noSib1CaseOk (sameFreq samePayload : Bool) : Bool := sameFreq && samePayload

/-- A first and a second block of the same index are quasi co-located. -/
@[req "REQ-38213-4.4-027" "REQ-38213-4.4-028"]
def quasiColocated (index1 index2 : Nat) : Bool := index1 == index2

/-- In the following clauses, "SS/PBCH blocks" means the union of those of
`ServingCellConfigCommon` and of the on-demand configuration combinations. -/
@[req "REQ-38213-4.4-029" "REQ-38213-4.4-030" "REQ-38213-4.4-031"]
def allBlocks (common : Option (List Nat)) (onDemand : List (List Nat)) : List Nat :=
  (common.getD [] ++ onDemand.flatten).dedup

theorem allBlocks_nodup (c : Option (List Nat)) (o : List (List Nat)) : (allBlocks c o).Nodup :=
  List.nodup_dedup _

end FiveGLean.TS38213.OnDemandSsb
