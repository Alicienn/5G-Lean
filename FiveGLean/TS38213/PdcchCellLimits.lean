/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.1: per scheduled cell monitoring limits

With carrier aggregation a UE need not monitor more than the smaller of the per-cell and total
maxima, and the cell capability used depends on the mix of monitoring capability
configurations.
-/

namespace FiveGLean.TS38213.PdcchCellLimits

/-- Candidates or CCEs the UE need monitor for a cell without `coresetPoolIndex` values. -/
@[req "REQ-38213-10.1-290" "REQ-38213-10.1-303" "REQ-38213-10.1-320"]
def cellLimit (perCell total : Nat) : Nat := min perCell total

/-- For a cell with two `coresetPoolIndex` values the per-cell maximum is scaled by `γ`. -/
@[req "REQ-38213-10.1-292" "REQ-38213-10.1-322" "REQ-38213-10.1-321"]
def twoPoolCellLimit (gamma perCell total : Nat) : Nat := min (gamma * perCell) total

/-- Per `coresetPoolIndex` value the plain limit applies. -/
@[req "REQ-38213-10.1-293" "REQ-38213-10.1-323"]
def perPoolLimit (perCell total : Nat) : Nat := cellLimit perCell total

theorem perPoolLimit_le_two (gamma perCell total : Nat) (h : 1 ≤ gamma) :
    perPoolLimit perCell total ≤ twoPoolCellLimit gamma perCell total := by
  have : perCell ≤ gamma * perCell := by
    simpa using Nat.mul_le_mul_right perCell h
  unfold perPoolLimit cellLimit twoPoolCellLimit
  omega

/-- With slot groups the total is the maximum itself, scaled by `γ` for two pools. -/
@[req "REQ-38213-10.1-308" "REQ-38213-10.1-309" "REQ-38213-10.1-310"]
def groupTotal (twoPools : Bool) (gamma groupMax : Nat) : Nat :=
  if twoPools then gamma * groupMax else groupMax

/-- Releases of `monitoringCapabilityConfig` in use. -/
structure Configs where
  r15 : Bool
  r16 : Bool
  r17 : Bool
  deriving Repr, DecidableEq

/-- Which variant of the number of cells `N_cells^cap` is used for release `rel`: the plain
one when only that release is configured, the one of the mix otherwise. -/
structure CapVariant where
  release : Nat
  mixedWith : List Nat
  deriving Repr, DecidableEq

@[req "REQ-38213-10.1-283" "REQ-38213-10.1-295" "REQ-38213-10.1-296" "REQ-38213-10.1-301"]
def capVariant (rel : Nat) (c : Configs) : CapVariant :=
  ⟨rel, ([(15, c.r15), (16, c.r16), (17, c.r17)].filter fun p => p.2 && p.1 != rel).map (·.1)⟩

@[req "REQ-38213-10.1-311" "REQ-38213-10.1-312" "REQ-38213-10.1-316"]
theorem capVariant_r17 :
    capVariant 17 ⟨true, false, true⟩ = ⟨17, [15]⟩ ∧
      capVariant 17 ⟨false, true, true⟩ = ⟨17, [16]⟩ ∧
      capVariant 17 ⟨true, true, true⟩ = ⟨17, [15, 16]⟩ := by
  decide

/-- The BWP counted for a cell: the active one, or `firstActiveDownlinkBWP-Id` when the cell is
deactivated. -/
@[req "REQ-38213-10.1-287"]
def countedBwp (activated : Bool) (active firstActive : Nat) : Nat :=
  if activated then active else firstActive

/-- For a multi-cell DCI format 0_3 or 1_3 the candidates are counted on the scheduling cell if
it is in the set and only it has search space sets for them, else on the cell of the set with the
same search space id as on the scheduling cell. -/
@[req "REQ-38213-10.1-272" "REQ-38213-10.1-273" "REQ-38213-10.1-274"]
def countingCell (scheduling : Nat) (schedulingInSet onlyScheduling : Bool)
    (cellWithSameId : Option Nat) : Option Nat :=
  if schedulingInSet && onlyScheduling then some scheduling else cellWithSameId

end FiveGLean.TS38213.PdcchCellLimits
