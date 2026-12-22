/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Interface

/-!
# Resource Status Reporting between eNBs (TS 36.423 clauses 8.3.6 and 8.3.7)

eNB1 asks eNB2 for load measurements. A request is refused with a `RESOURCE STATUS FAILURE`
cause when it is inconsistent, and otherwise creates, extends or stops measurements.
-/

namespace FiveGLean.TS36423.Global

open FiveGLean.TS36423.EnDc (Initiator)

/-- The load report objects, by their bit in `Report Characteristics`. -/
inductive Report where
  | radioResource
  | s1TnlLoad
  | hardwareLoad
  | compositeCapacity
  | absStatus
  | rsrp
  | csi
  | neighbourCac
  deriving DecidableEq, Repr

/-- The objects of the first four bits. -/
@[req "REQ-36423-8.3.6.2-008" "REQ-36423-8.3.6.2-009" "REQ-36423-8.3.6.2-010"
  "REQ-36423-8.3.6.2-011"]
def basicBits : List Report := [.radioResource, .s1TnlLoad, .hardwareLoad, .compositeCapacity]

/-- The `Report Characteristics` bit layout: ABS status, RSRP, CSI and neighbour cell capacity
follow the basic bits. -/
@[req "REQ-36423-8.3.6.2-013" "REQ-36423-8.3.6.2-014" "REQ-36423-8.3.6.2-015"
  "REQ-36423-8.3.6.2-006"]
def reportLayout : List Report := basicBits ++ [.absStatus, .rsrp, .csi, .neighbourCac]

/-- The objects asked by a bit string. -/
def asked (bits : List Bool) : List Report :=
  ((reportLayout.zip bits).filter (·.2)).map (·.1)

/-- The `ABS Status` is reported only when eNB1 had indicated its ABS pattern. -/
@[req "REQ-36423-8.3.6.2-012" "REQ-36423-8.3.6.2-007"]
def reported (absIndicated : Bool) (l : List Report) : List Report :=
  l.filter (fun r => r != .absStatus || absIndicated)

theorem reported_no_abs (l : List Report) : Report.absStatus ∉ reported false l := by
  simp [reported]

/-- `Registration Request`. -/
inductive StatusRegistration where
  | start
  | stop
  | partialStop
  | add
  deriving DecidableEq, Repr

/-- `RESOURCE STATUS REQUEST`. -/
structure EnbStatusRequest where
  registration : StatusRegistration
  enb1Id : Nat
  enb2Id : Option Nat := none
  /-- `Report Characteristics`, meaningful only for a start. -/
  reports : List Report := []
  cells : List Nat := []
  periodicity : Option Nat := none
  rsrpPeriodicity : Option Nat := none
  csiPeriodicity : Option Nat := none
  partialSuccess : Bool := false
  deriving DecidableEq, Repr

/-- The failure causes of clause 8.3.6.4. -/
inductive StatusCause where
  | reportCharacteristicsEmpty
  | noReportPeriodicity
  | existingMeasurementId
  | unknownEnbMeasurementId
  | cellNotAvailable
  | measurementNotAvailable
  deriving DecidableEq, Repr

/-- A measurement that eNB2 runs. -/
structure EnbMeasurement where
  enb1Id : Nat
  enb2Id : Nat
  reports : List Report := []
  cells : List Nat := []
  periodicity : Option Nat := none
  deriving DecidableEq, Repr

/-- The inconsistencies of a "start" request. -/
@[req "REQ-36423-8.3.6.4-003" "REQ-36423-8.3.6.4-004" "REQ-36423-8.3.6.4-005"
  "REQ-36423-8.3.6.4-006"]
def startError (r : EnbStatusRequest) : Option StatusCause :=
  if r.reports.isEmpty then some .reportCharacteristicsEmpty
  else if r.periodicity.isNone && r.reports.any (fun x => x != .rsrp && x != .csi) then
    some .noReportPeriodicity
  else if r.rsrpPeriodicity.isNone && r.reports.contains .rsrp then some .noReportPeriodicity
  else if r.csiPeriodicity.isNone && r.reports.contains .csi then some .noReportPeriodicity
  else none

theorem startError_periodicity (r : EnbStatusRequest) (h : startError r = none) :
    (Report.rsrp ∈ r.reports → r.rsrpPeriodicity.isSome) ∧
      (Report.csi ∈ r.reports → r.csiPeriodicity.isSome) := by
  unfold startError at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h₁
        split at h
        · cases h
        · rename_i h₂
          constructor
          · intro hm
            cases hp : r.rsrpPeriodicity with
            | none => exact absurd (by simp [hp, hm] : (r.rsrpPeriodicity.isNone &&
                r.reports.contains .rsrp) = true) h₁
            | some _ => rfl
          · intro hm
            cases hp : r.csiPeriodicity with
            | none => exact absurd (by simp [hp, hm] : (r.csiPeriodicity.isNone &&
                r.reports.contains .csi) = true) h₂
            | some _ => rfl

/-- The answer of eNB2: the response with the admitted objects, or a failure with a cause. -/
abbrev StatusAnswer := Except StatusCause (List Report)

/-- Handle a "start": admit the objects eNB2 can provide; a partial admission needs the Partial
Success Indicator, and no admitted object is a failure. -/
@[req "REQ-36423-8.3.6.2-001" "REQ-36423-8.3.6.2-019" "REQ-36423-8.3.6.2-020"
  "REQ-36423-8.3.6.3-001"]
def startStatus (can : Report → Bool) (newId : Nat) (l : List EnbMeasurement)
    (r : EnbStatusRequest) : List EnbMeasurement × StatusAnswer :=
  if l.any (·.enb1Id == r.enb1Id) then (l, .error .existingMeasurementId)
  else match startError r with
    | some c => (l, .error c)
    | none =>
      let admitted := r.reports.filter can
      if admitted.isEmpty || (admitted.length < r.reports.length && !r.partialSuccess) then
        (l, .error .measurementNotAvailable)
      else
        (l ++ [{ enb1Id := r.enb1Id, enb2Id := newId, reports := admitted, cells := r.cells,
                 periodicity := r.periodicity }], .ok admitted)

/-- A second start with the ID of a running measurement is refused. -/
@[req "REQ-36423-8.3.6.4-007"]
theorem startStatus_existing (can : Report → Bool) (n : Nat) (l : List EnbMeasurement)
    (r : EnbStatusRequest) (h : l.any (·.enb1Id == r.enb1Id) = true) :
    startStatus can n l r = (l, .error .existingMeasurementId) := by
  simp [startStatus, h]

/-- An admitted measurement provides requested objects only, at least one. -/
theorem startStatus_admitted (can : Report → Bool) (n : Nat) (l : List EnbMeasurement)
    (r : EnbStatusRequest) (a : List Report) (h : (startStatus can n l r).2 = .ok a) :
    a ≠ [] ∧ ∀ x ∈ a, x ∈ r.reports ∧ can x = true := by
  unfold startStatus at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · rename_i hn
        cases h
        refine ⟨?_, fun x hx => List.mem_filter.mp hx⟩
        intro he
        simp [he] at hn

/-- Stop: the whole measurement of the eNB2 ID; the cells and report characteristics of the
request are ignored. -/
@[req "REQ-36423-8.3.6.2-002" "REQ-36423-8.3.6.2-003" "REQ-36423-8.3.6.2-005"]
def stopStatus (l : List EnbMeasurement) (enb2Id : Nat) : List EnbMeasurement :=
  l.filter (·.enb2Id != enb2Id)

/-- Partial stop: the listed cells must have been initiated before. -/
@[req "REQ-36423-8.3.6.4-009"]
def partialStopStatus (l : List EnbMeasurement) (enb2Id : Nat) (cells : List Nat) :
    List EnbMeasurement × StatusAnswer :=
  match l.find? (·.enb2Id == enb2Id) with
  | none => (l, .error .unknownEnbMeasurementId)
  | some m =>
    if cells.all m.cells.contains then
      (l.map (fun x => if x.enb2Id == enb2Id then
        { x with cells := x.cells.filter (fun c => !cells.contains c) } else x), .ok m.reports)
    else (l, .error .cellNotAvailable)

/-- Add: the listed cells must be new. -/
@[req "REQ-36423-8.3.6.4-010"]
def addStatus (l : List EnbMeasurement) (enb2Id : Nat) (cells : List Nat) :
    List EnbMeasurement × StatusAnswer :=
  match l.find? (·.enb2Id == enb2Id) with
  | none => (l, .error .unknownEnbMeasurementId)
  | some m =>
    if cells.any m.cells.contains then (l, .error .cellNotAvailable)
    else
      (l.map (fun x => if x.enb2Id == enb2Id then { x with cells := x.cells ++ cells } else x),
        .ok m.reports)

/-- eNB2's handling of a request. Stop, partial stop and add need the eNB2 measurement ID. -/
@[req "REQ-36423-8.3.6.4-008" "REQ-36423-8.3.6.2-004"]
def handleEnbStatus (can : Report → Bool) (newId : Nat) (l : List EnbMeasurement)
    (r : EnbStatusRequest) : List EnbMeasurement × StatusAnswer :=
  match r.registration, r.enb2Id with
  | .start, _ => startStatus can newId l r
  | _, none => (l, .error .unknownEnbMeasurementId)
  | .stop, some i => (stopStatus l i, .ok [])
  | .partialStop, some i => partialStopStatus l i r.cells
  | .add, some i => addStatus l i r.cells

/-- A handled request either changes nothing or is answered with a response. -/
theorem handleEnbStatus_unchanged_or_ok (can : Report → Bool) (n : Nat)
    (l : List EnbMeasurement) (r : EnbStatusRequest) :
    (handleEnbStatus can n l r).1 = l ∨ ∃ a, (handleEnbStatus can n l r).2 = .ok a := by
  unfold handleEnbStatus
  split
  · unfold startStatus
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    dsimp only
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · unfold partialStopStatus
    split
    · exact .inl rfl
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · unfold addStatus
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩

/-- A failed request leaves the measurements as they were. -/
theorem handleEnbStatus_failure (can : Report → Bool) (n : Nat) (l : List EnbMeasurement)
    (r : EnbStatusRequest) (c : StatusCause) (h : (handleEnbStatus can n l r).2 = .error c) :
    (handleEnbStatus can n l r).1 = l := by
  rcases handleEnbStatus_unchanged_or_ok can n l r with hu | ⟨a, ha⟩
  · exact hu
  · rw [ha] at h
    cases h

/-- The initiating eNB treats a response without admitted measurements as a failure. -/
@[req "REQ-36423-8.3.6.4-002"]
def initiationFailed (admitted : List Report) : Bool := admitted.isEmpty

/-- An unanswered request may only be repeated identically. -/
@[req "REQ-36423-8.3.6.4-001"]
theorem status_identical (s : Initiator EnbStatusRequest) (now size : Nat)
    (p req : EnbStatusRequest) (h : s.outstanding = some p)
    (hm : s.mayInitiate now req size = true) : req = p :=
  Initiator.identical s now size p req h hm

/-- The causes of the failure message, one per requested object that cannot be measured. -/
@[req "REQ-36423-8.3.6.3-002" "REQ-36423-8.3.6.3-003"]
def failureCauses (can : Report → Bool) (reports : List Report) : List (Report × StatusCause) :=
  (reports.filter (fun r => !can r)).map (fun r => (r, .measurementNotAvailable))

/-! ## Reporting -/

/-- Whether the next update with the given object is due: the periodicity is the minimum interval
since the last one. -/
@[req "REQ-36423-8.3.6.2-016" "REQ-36423-8.3.6.2-017" "REQ-36423-8.3.6.2-018"]
def updateDue (periodicity last now : Nat) : Bool := decide (last + periodicity ≤ now)

theorem updateDue_interval (p last now : Nat) (h : updateDue p last now = true) :
    p ≤ now - last := by
  simp [updateDue] at h
  omega

/-- An update reports the admitted measurements. -/
@[req "REQ-36423-8.3.7.2-001"]
def statusUpdate (l : List EnbMeasurement) (enb2Id : Nat) : Option (List Report × List Nat) :=
  (l.find? (·.enb2Id == enb2Id)).map (fun m => (m.reports, m.cells))

/-- eNB1 may link an RSRP report by its UE ID to other measurement results, and reads the CSI
process configuration index as an index into the configurations of that cell. -/
@[req "REQ-36423-8.3.7.2-002" "REQ-36423-8.3.7.2-003"]
def csiProcess (configurations : List Nat) (index : Nat) : Option Nat := configurations[index]?

/-- An `ABS Status` whose usable ABS pattern is all zero is ignored. -/
@[req "REQ-36423-8.3.7.4-001"]
def usableAbsStatus (usablePattern : List Bool) (status : Nat) : Option Nat :=
  if usablePattern.any id then some status else none

/-- A "stop request" in the cell reporting indicator makes eNB1 stop the reporting. -/
@[req "REQ-36423-8.3.7.2-004"]
def shouldStop (cellIndications : List Bool) : Bool := cellIndications.any id

end FiveGLean.TS36423.Global
