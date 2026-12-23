/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.1: what the network may configure the UE to measure

The kinds of measurements and reports, and how measurement objects,
reporting configurations and measurement identities relate.
-/

namespace FiveGLean.TS38331.MeasScope

open FiveGLean.Spec

/-! ## Kinds of measurements and of results -/

inductive Measurement where
  | nr
  | eutra
  | utraFdd
  | l2U2nRelay
  | sidelinkCbr
  | cliSrs
  | cliRssi
  | rxTxTimeDifference
  deriving Repr, DecidableEq

inductive Result where
  | perSsb
  | perCellSsb
  | ssbIndex
  | perCsiRs
  | perCellCsiRs
  | csiRsMeasId
  | cbr
  | perSrs
  | srsIndex
  | perCliRssi
  | cliRssiIndex
  | rxTxDifference
  deriving Repr, DecidableEq

/-- The measurement types of RRC_CONNECTED, by family. -/
@[req "REQ-38331-5.5.1-003" "REQ-38331-5.5.1-004" "REQ-38331-5.5.1-005"
  "REQ-38331-5.5.1-006"]
def measurementTypes : List Measurement :=
  [.nr, .eutra, .utraFdd, .l2U2nRelay, .sidelinkCbr, .cliSrs, .cliRssi, .rxTxTimeDifference]

@[req "REQ-38331-5.5.1-007" "REQ-38331-5.5.1-016" "REQ-38331-5.5.1-017"
  "REQ-38331-5.5.1-024"]
theorem all_measurement_types (m : Measurement) : m ∈ measurementTypes := by
  cases m <;> decide

/-- What may be reported for a measurement, by reference signal. -/
@[req "REQ-38331-5.5.1-008" "REQ-38331-5.5.1-009" "REQ-38331-5.5.1-010"
  "REQ-38331-5.5.1-011"]
def ssbResults : List Result := [.perSsb, .perCellSsb, .ssbIndex]

@[req "REQ-38331-5.5.1-012" "REQ-38331-5.5.1-013" "REQ-38331-5.5.1-014"
  "REQ-38331-5.5.1-015"]
def csiRsResults : List Result := [.perCsiRs, .perCellCsiRs, .csiRsMeasId]

@[req "REQ-38331-5.5.1-018" "REQ-38331-5.5.1-019" "REQ-38331-5.5.1-020"]
def srsResults : List Result := [.perSrs, .srsIndex]

@[req "REQ-38331-5.5.1-021" "REQ-38331-5.5.1-022" "REQ-38331-5.5.1-023"]
def cliRssiResults : List Result := [.perCliRssi, .cliRssiIndex]

@[req "REQ-38331-5.5.1-025"]
def rxTxResults : List Result := [.rxTxDifference]

def resultsFor : Measurement → List Result
  | .nr => ssbResults ++ csiRsResults
  | .eutra => [.perCellSsb]
  | .utraFdd => [.perCellSsb]
  | .l2U2nRelay => [.perCellSsb]
  | .sidelinkCbr => [.cbr]
  | .cliSrs => srsResults
  | .cliRssi => cliRssiResults
  | .rxTxTimeDifference => rxTxResults

theorem every_type_reports_something (m : Measurement) : resultsFor m ≠ [] := by
  cases m <;> decide

/-! ## Objects, reporting configurations, identities -/

inductive Rat where
  | nr
  | eutra
  | utraFdd
  | l2Relay
  deriving Repr, DecidableEq

structure Object where
  id : Nat
  rat : Rat
  quantityConfig : Nat := 1
  cells : List Nat := []
  excluded : List Nat := []
  allowed : List Nat := []
  deriving Repr, DecidableEq

structure Report where
  id : Nat
  rat : Rat
  /-- A conditional reconfiguration trigger rather than a report. -/
  conditional : Bool := false
  deriving Repr, DecidableEq

structure MeasId where
  id : Nat
  object : Nat
  report : Nat
  deriving Repr, DecidableEq

structure Config where
  objects : List Object := []
  reports : List Report := []
  ids : List MeasId := []
  /-- Measurement identities linked to each conditional execution
  condition. -/
  conditions : List (List Nat) := []
  deriving Repr, DecidableEq

/-- An identity links an object and a reporting configuration of the same
RAT; a condition uses one or two identities. Objects and configurations need
not be linked. -/
@[req "REQ-38331-5.5.1-026" "REQ-38331-5.5.1-028"]
def Config.Valid (c : Config) : Prop :=
  (∀ l ∈ c.ids, ∃ o ∈ c.objects, ∃ r ∈ c.reports,
      o.id = l.object ∧ r.id = l.report ∧ o.rat = r.rat) ∧
    (∀ o ∈ c.objects, o.rat = .nr → o.quantityConfig = 1 ∨ o.quantityConfig = 2) ∧
    (∀ cond ∈ c.conditions, 1 ≤ cond.length ∧ cond.length ≤ 2)

instance : DecidablePred Config.Valid := fun _ => by unfold Config.Valid; infer_instance

@[req "REQ-38331-5.5.1-031" "REQ-38331-5.5.1-032"]
theorem unlinked_is_valid (os : List Object) (rs : List Report)
    (h : ∀ o ∈ os, o.rat = .nr → o.quantityConfig = 1 ∨ o.quantityConfig = 2) :
    ({ objects := os, reports := rs } : Config).Valid := by
  refine ⟨by simp, h, by simp⟩

/-- Cells that may trigger or be reported: excluded ones never, and only the
allowed ones when there is such a list. -/
@[req "REQ-38331-5.5.1-027"]
def applicable (o : Object) (cell : Nat) : Bool :=
  !o.excluded.contains cell && (o.allowed.isEmpty || o.allowed.contains cell)

theorem excluded_never_applicable (o : Object) (c : Nat) (h : c ∈ o.excluded) :
    applicable o c = false := by
  simp [applicable, h]

/-! ## Who configures, and the two configurations of NR-DC -/

/-- Measurements are configured by dedicated signalling to a connected UE,
and the report goes to conditional reconfiguration or to the LTM switch
evaluation where those are configured. -/
@[req "REQ-38331-5.5.1-001" "REQ-38331-5.5.1-002"]
def consumers (conditionalReconfiguration ltmSwitchConditions : Bool) : List String :=
  "report" :: (if conditionalReconfiguration then ["conditional reconfiguration"] else [])
    ++ (if ltmSwitchConditions then ["LTM cell switch"] else [])

/-- Gaps and effective measurement windows are the periods available for
measuring. -/
@[req "REQ-38331-5.5.1-029" "REQ-38331-5.5.1-030"]
def mayMeasure (needsGap needsWindow inGap inWindow : Bool) : Bool :=
  (!needsGap || inGap) && (!needsWindow || inWindow)

private def nrLink (r : Rat) : Config :=
  { objects := [{ id := 1, rat := .nr }], reports := [⟨1, r, false⟩], ids := [⟨1, 1, 1⟩] }

#guard decide (nrLink .nr).Valid
#guard !decide (nrLink .eutra).Valid

end FiveGLean.TS38331.MeasScope
