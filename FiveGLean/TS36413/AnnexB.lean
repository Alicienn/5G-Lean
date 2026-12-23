/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# SON Transfer application over the RAN Information Management (Annex B)

The application container carried in the RIM PDUs of TS 48.018.
-/

namespace FiveGLean.TS36413.Son

/-- The `SON Transfer Application Identity`. -/
inductive AppId where
  | cellLoadReporting
  | multiCellLoadReporting
  | eventTriggeredCellLoadReporting
  | hoReporting
  | eutranCellActivation
  | energySavingsIndication
  | failureEventReporting
  deriving DecidableEq, Repr

/-- The type of RAN-INFORMATION-REQUEST. -/
inductive ReportRequest where
  | single
  | multiple
  deriving DecidableEq, Repr

/-- Requests that a node discards: multiple report requests for applications that only have a
single report, and on an eHRPD access also some single report requests. -/
@[req "REQ-36413-B.1.1-001" "REQ-36413-B.1.1-002"]
def discards (ehrpd : Bool) (req : ReportRequest) (app : AppId) : Bool :=
  match req with
  | .multiple => app != .eventTriggeredCellLoadReporting
  | .single => ehrpd && app != .multiCellLoadReporting && app != .eventTriggeredCellLoadReporting

theorem multiple_discarded (e : Bool) : discards e .multiple .hoReporting = true := rfl

theorem single_kept_at_eutran (a : AppId) : discards false .single a = false := rfl

/-- The `RAT Discriminator` of a reporting cell. -/
inductive Rat where
  | eutran
  | utran
  | geran
  | ehrpd
  deriving DecidableEq, Repr

/-- A cell identity of the inter-RAT container. -/
structure CellRef where
  rat : Rat
  id : Nat
  deriving DecidableEq, Repr

/-- The header of the RAN-INFORMATION application container. -/
structure ResponseHeader where
  reportingCell : CellRef
  deriving DecidableEq, Repr

/-- The response repeats the Reporting Cell Identifier of the request, with the RAT discriminator
E-UTRAN. -/
@[req "REQ-36413-B.1.3-001" "REQ-36413-B.1.3-002" "REQ-36413-B.1.3-003" "REQ-36413-B.1.3-004"]
def responseHeader (requestCell : Nat) : ResponseHeader := { reportingCell := ⟨.eutran, requestCell⟩ }

theorem response_copies (c : Nat) :
    (responseHeader c).reportingCell.id = c ∧ (responseHeader c).reportingCell.rat = .eutran :=
  ⟨rfl, rfl⟩

/-- Cell load information of another RAT: the source cell identifier in it is ignored. -/
structure CellLoad where
  sourceCell : Nat
  load : Nat
  deriving DecidableEq, Repr

@[req "REQ-36413-B.1.5-001" "REQ-36413-B.1.5-002"]
def usedLoad (c : CellLoad) : Nat := c.load

theorem source_cell_ignored (c : CellLoad) (x : Nat) : usedLoad { c with sourceCell := x } = usedLoad c :=
  rfl

/-- The multi-cell load request, the cell activation request and the cell state indication carry
in their list the cell named as Reporting Cell Identifier. -/
@[req "REQ-36413-B.1.7-001" "REQ-36413-B.1.14-001" "REQ-36413-B.1.16-001"]
def reportingCellListed (cells : List CellRef) (reporting : CellRef) : Bool :=
  cells.contains reporting

/-- The HO Report for too early inter-RAT handover: an E-UTRAN source equal to the reporting cell
and a UTRAN or GERAN target; the "Early IRAT Handover" code point is for the RNC. -/
structure HoReport where
  source : CellRef
  target : CellRef
  earlyIratHandover : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-36413-B.1.13-001" "REQ-36413-B.1.13-002" "REQ-36413-B.1.13-003"]
def HoReport.wellFormed (r : HoReport) (reporting : CellRef) (fromRnc : Bool) : Bool :=
  decide (r.source = reporting ∧ r.source.rat = .eutran ∧
    (r.target.rat = .utran ∨ r.target.rat = .geran) ∧ (r.earlyIratHandover = true → fromRnc = true))

theorem eutran_target_rejected (r : HoReport) (c : CellRef) (f : Bool) (h : r.target.rat = .eutran) :
    r.wellFormed c f = false := by
  simp [HoReport.wellFormed, h]

/-- The failure event report is sent by the last serving cell of the UE RLF report. -/
@[req "REQ-36413-B.1.17-001"]
def failureReportingCell (lastServingCell : CellRef) : CellRef := lastServingCell

/-- The eHRPD sector capacity class: proportional to the capacity, from 1 to 100. -/
@[req "REQ-36413-B.1.21-001"]
def capacityClass (capacity maxCapacity : Nat) : Nat :=
  max 1 (min 100 (capacity * 100 / maxCapacity))

theorem capacityClass_range (c m : Nat) : 1 ≤ capacityClass c m ∧ capacityClass c m ≤ 100 := by
  unfold capacityClass
  omega

theorem capacityClass_mono (a b m : Nat) (h : a ≤ b) : capacityClass a m ≤ capacityClass b m := by
  have : a * 100 / m ≤ b * 100 / m := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  unfold capacityClass
  omega

/-- The available eHRPD capacity on a linear scale from 0 to 100. -/
@[req "REQ-36413-B.1.22-001"]
def capacityValue (available total : Nat) : Nat := min 100 (available * 100 / total)

theorem capacityValue_mono (a b t : Nat) (h : a ≤ b) : capacityValue a t ≤ capacityValue b t := by
  have : a * 100 / t ≤ b * 100 / t := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  unfold capacityValue
  omega

theorem capacityValue_full (t : Nat) (h : 0 < t) : capacityValue t t = 100 := by
  unfold capacityValue
  rw [Nat.mul_div_right 100 h]
  rfl

end FiveGLean.TS36413.Son
