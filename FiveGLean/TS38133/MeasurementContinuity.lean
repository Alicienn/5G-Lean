/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Continuity of positioning measurements (TS 38.133 clauses 5.6.8, 9.9, 12.12)

What the UE does with a positioning measurement that is ongoing when something changes
(handover, SRS reconfiguration, uplink timing change, synchronization source change), and when
the measurement period requirements stop applying.
-/

namespace FiveGLean.TS38133.MeasurementContinuity

/-- An ongoing positioning measurement. -/
inductive Measurement where
  | dlRstd
  | aggregatedRstd
  | rstdWithRscpd
  | ueRxTx
  | rscpWithUeRxTx
  | slRstd
  | slRxTx
  | slAoa
  | slRtoa
  deriving DecidableEq, Repr

/-- An event that happens during the measurement period. -/
inductive Change where
  | handover
  | servingCellChange
  | srsReconfigWithCellChange
  | srsReconfigNoCellChange
  | taCommand
  | ntaOffsetChange
  | syncSourceChange
  | notDlReferenceCell
  deriving DecidableEq, Repr

/-- Effect of an event on the ongoing measurement. -/
inductive Action where
  | continue
  | restart
  | mayRestart
  deriving DecidableEq, Repr

/-- Effect of an event on a measurement; `none` when the clause states nothing. -/
def onChange : Measurement → Change → Option Action
  | .dlRstd, .handover => some .continue
  | .aggregatedRstd, .handover => some .continue
  | .rstdWithRscpd, .handover => some .continue
  | .ueRxTx, .srsReconfigWithCellChange => some .restart
  | .ueRxTx, .srsReconfigNoCellChange => some .restart
  | .ueRxTx, .taCommand => some .restart
  | .ueRxTx, .ntaOffsetChange => some .restart
  | .ueRxTx, .notDlReferenceCell => some .mayRestart
  | .rscpWithUeRxTx, .srsReconfigWithCellChange => some .restart
  | .rscpWithUeRxTx, .srsReconfigNoCellChange => some .restart
  | .rscpWithUeRxTx, .servingCellChange => some .restart
  | .rscpWithUeRxTx, .taCommand => some .restart
  | .rscpWithUeRxTx, .ntaOffsetChange => some .restart
  | .rscpWithUeRxTx, .notDlReferenceCell => some .mayRestart
  | .slRstd, .syncSourceChange => some .restart
  | .slRxTx, .syncSourceChange => some .restart
  | .slAoa, .syncSourceChange => some .continue
  | .slRtoa, .syncSourceChange => some .restart
  | _, _ => none

/-- A handover does not restart a downlink RSTD measurement. -/
@[req "REQ-38133-9.9.2.5-003" "REQ-38133-9.9.2.7-002" "REQ-38133-9.9A.2.5.1-003"
  "REQ-38133-9.9A.2.5.2-002"]
theorem handover_continues_rstd : onChange .dlRstd .handover = some .continue := rfl

/-- A handover does not restart aggregated or carrier-phase RSTD measurements. -/
@[req "REQ-38133-9.9.2.10-005" "REQ-38133-9.9.7.5-006"]
theorem handover_continues_aggregated :
    onChange .aggregatedRstd .handover = some .continue ∧
      onChange .rstdWithRscpd .handover = some .continue := ⟨rfl, rfl⟩

/-- SRS reconfiguration caused by a PSCell or SCell addition or release restarts UE Rx-Tx. -/
@[req "REQ-38133-9.9.4.5-004" "REQ-38133-9.9.4.6-003" "REQ-38133-9.9.4.9-005"
  "REQ-38133-9.9.8.5-008"]
theorem srs_reconfig_with_cell_change_restarts :
    onChange .ueRxTx .srsReconfigWithCellChange = some .restart ∧
      onChange .rscpWithUeRxTx .srsReconfigWithCellChange = some .restart := ⟨rfl, rfl⟩

/-- SRS reconfiguration without a cell change restarts UE Rx-Tx. -/
@[req "REQ-38133-9.9.4.6-004" "REQ-38133-9.9.4.9-006" "REQ-38133-9.9.8.5-009"
  "REQ-38133-9.9C.4.5-006"]
theorem srs_reconfig_same_cell_restarts :
    onChange .ueRxTx .srsReconfigNoCellChange = some .restart ∧
      onChange .rscpWithUeRxTx .srsReconfigNoCellChange = some .restart := ⟨rfl, rfl⟩

/-- The RedCap variant of the same rule, and a serving cell change for carrier phase. -/
@[req "REQ-38133-9.9C.4.6-005" "REQ-38133-9.9.8.5-010"]
theorem redcap_and_serving_cell_restart :
    onChange .ueRxTx .srsReconfigNoCellChange = some .restart ∧
      onChange .rscpWithUeRxTx .servingCellChange = some .restart := ⟨rfl, rfl⟩

/-- Sidelink measurements restart on a synchronization source change, except AoA. -/
@[req "REQ-38133-12.12-016" "REQ-38133-12.12-030" "REQ-38133-12.12-048"
  "REQ-38133-12.12-055"]
theorem sync_source_change (m : Measurement)
    (h : m = .slRstd ∨ m = .slRxTx ∨ m = .slAoa ∨ m = .slRtoa) :
    onChange m .syncSourceChange = some (if m = .slAoa then .continue else .restart) := by
  rcases h with h | h | h | h <;> subst h <;> rfl

/-- Events after which the measurement period requirements no longer apply. -/
def periodRequirementApplies (c : Change) : Bool :=
  c != .taCommand && c != .ntaOffsetChange

/-- A TA command restarts UE Rx-Tx and voids the period requirement. -/
@[req "REQ-38133-9.9.4.6-005" "REQ-38133-9.9.4.9-007" "REQ-38133-9.9.8.5-011"
  "REQ-38133-9.9C.4.5-007"]
theorem ta_command_voids_period :
    onChange .ueRxTx .taCommand = some .restart ∧
      onChange .rscpWithUeRxTx .taCommand = some .restart ∧
      periodRequirementApplies .taCommand = false := by decide

/-- An `NTA_offset` change restarts UE Rx-Tx and voids the period requirement. -/
@[req "REQ-38133-9.9.4.5-007" "REQ-38133-9.9.4.6-006" "REQ-38133-9.9.4.9-009"
  "REQ-38133-9.9.8.5-012"]
theorem nta_offset_voids_period :
    onChange .ueRxTx .ntaOffsetChange = some .restart ∧
      onChange .rscpWithUeRxTx .ntaOffsetChange = some .restart ∧
      periodRequirementApplies .ntaOffsetChange = false := by decide

/-- The same two rules for RedCap UE Rx-Tx. -/
@[req "REQ-38133-9.9C.4.5-008" "REQ-38133-9.9C.4.6-006" "REQ-38133-9.9C.4.6-007"]
theorem redcap_timing_change_voids_period :
    (∀ c, c = .taCommand ∨ c = .ntaOffsetChange →
      onChange .ueRxTx c = some .restart ∧ periodRequirementApplies c = false) := by
  intro c h; rcases h with h | h <;> subst h <;> decide

/-- The UE Rx-Tx period requirements hold for a cell only if it is the downlink reference cell
used for SRS transmission. -/
@[req "REQ-38133-9.9.4.5-008" "REQ-38133-9.9.4.5-009" "REQ-38133-9.9.4.6-007"
  "REQ-38133-9.9.4.6-008"]
def cellRequirementsApply (cell dlReferenceCell : Nat) : Bool :=
  cell == dlReferenceCell

/-- The same reference cell condition in the remaining UE Rx-Tx clauses. -/
@[req "REQ-38133-9.9.4.9-010" "REQ-38133-9.9.4.9-011" "REQ-38133-9.9.8.5-013"
  "REQ-38133-9.9.8.5-014"]
theorem cellRequirementsApply_iff (cell ref : Nat) :
    cellRequirementsApply cell ref = true ↔ cell = ref := by
  simp [cellRequirementsApply]

/-- The same condition for RSCP measurements of clause 5.6.8. -/
@[req "REQ-38133-5.6.8.5-009" "REQ-38133-5.6.8.5-010"]
theorem not_reference_cell_not_apply (cell ref : Nat) (h : cell ≠ ref) :
    cellRequirementsApply cell ref = false := by
  simp [cellRequirementsApply, h]

/-- Outside the reference cell the measurement period may be restarted. -/
@[req "REQ-38133-9.9.4.5-010" "REQ-38133-9.9.4.6-009" "REQ-38133-9.9.4.9-012"
  "REQ-38133-9.9.8.5-015"]
theorem may_restart_outside_reference :
    onChange .ueRxTx .notDlReferenceCell = some .mayRestart ∧
      onChange .rscpWithUeRxTx .notDlReferenceCell = some .mayRestart := ⟨rfl, rfl⟩

/-- The same permission for the clause 5.6.8 measurement. -/
@[req "REQ-38133-5.6.8.5-011"]
theorem rscp_may_restart :
    onChange .rscpWithUeRxTx .notDlReferenceCell = some .mayRestart := rfl

/-- Time at which the measurement completes, given the start, the time of the event and the
period. A restart counts a full period from the event. -/
def completionTime (a : Action) (start event period : Nat) : Nat :=
  match a with
  | .restart => event + period
  | _ => start + period

/-- A restart after the start never completes earlier than the uninterrupted measurement. -/
theorem restart_never_earlier (start event period : Nat) (h : start ≤ event) :
    completionTime .continue start event period ≤ completionTime .restart start event period := by
  simp only [completionTime]; omega

/-- A restart at a later event makes the measurement strictly longer than its period. -/
theorem restart_longer_than_period (start event period : Nat) (h : start < event) :
    period < completionTime .restart start event period - start := by
  simp only [completionTime]; omega

end FiveGLean.TS38133.MeasurementContinuity
