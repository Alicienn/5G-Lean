/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Interface

/-!
# Resource coordination and load reporting (TS 36.423 clauses 8.7.15, 8.7.21 and 8.7.22)

E-UTRA - NR cell resource coordination for spectrum sharing, and EN-DC resource status
reporting.
-/

namespace FiveGLean.TS36423.EnDc

/-! ## E-UTRA - NR cell resource coordination -/

/-- The latest resource indications the en-gNB received from the eNB, over resource units. -/
structure EnbResources where
  /-- `Data Traffic Resource Indication`. -/
  dataTraffic : Option (List Nat) := none
  /-- `Protected E-UTRA Resource Indication`. -/
  protectedPattern : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- Store newly received indications; an absent IE keeps the previous one. -/
def EnbResources.receive (old new : EnbResources) : EnbResources :=
  { dataTraffic := newer new.dataTraffic old.dataTraffic
    protectedPattern := newer new.protectedPattern old.protectedPattern }

/-- The eNB resource allocation that the en-gNB assumes: the union of the two most recent
indications, so the protected resources are the eNB's even where the data traffic indication
disagrees. -/
@[req "REQ-36423-8.7.15.2-002" "REQ-36423-8.7.15.2-003" "REQ-36423-8.7.15.2-005"
  "REQ-36423-8.7.15.2-006"]
def EnbResources.usedByEnb (r : EnbResources) (unit : Nat) : Bool :=
  (r.dataTraffic.getD []).contains unit || (r.protectedPattern.getD []).contains unit

/-- A protected resource is the eNB's, whatever the data traffic indication says. -/
theorem usedByEnb_protected (r : EnbResources) (l : List Nat) (u : Nat)
    (h : r.protectedPattern = some l) (hu : u ∈ l) : r.usedByEnb u = true := by
  simp [EnbResources.usedByEnb, h, hu]

/-- `E-UTRA - NR CELL RESOURCE COORDINATION REQUEST`, which lists at least one cell of the
other RAT. -/
structure CoordinationRequest where
  cells : List Nat
  allocation : List Nat
  nonempty : cells ≠ []

/-- Build a request; there is none without a cell. -/
@[req "REQ-36423-8.7.15.2-004" "REQ-36423-8.7.15.2-007"]
def coordinationRequest (cells allocation : List Nat) : Option CoordinationRequest :=
  if h : cells = [] then none else some ⟨cells, allocation, h⟩

/-- The two nodes exchange their intended allocations: the answer carries the receiver's own
allocation, and both then know what the other intends. -/
@[req "REQ-36423-8.7.15.1-001"]
def exchangeAllocations (request own : List Nat) : List Nat × List Nat :=
  (request, own)

/-! ## EN-DC resource status reporting -/

/-- The reports a `Report Characteristics EN-DC` bit can ask for. -/
inductive LoadReport where
  | radioResource
  | tnlCapacity
  | tnlLoad
  | hardwareLoad
  | compositeCapacity
  deriving DecidableEq, Repr

/-- `Registration Request EN-DC`. -/
inductive Registration where
  | start
  | stop
  | add
  deriving DecidableEq, Repr

/-- The bits of the `Report Characteristics EN-DC` of one side: the en-gNB is asked for NR
radio resources, TNL capacity and composite capacity; the eNB for radio resources, S1 TNL
load, hardware load and composite capacity. -/
@[req "REQ-36423-8.7.21.2.1-009" "REQ-36423-8.7.21.2.1-012" "REQ-36423-8.7.21.2.1-014"
  "REQ-36423-8.7.21.2.1-008"]
def enGnbReportBits : List LoadReport := [.radioResource, .tnlCapacity, .compositeCapacity]

/-- The bits of the eNB side, in order. -/
@[req "REQ-36423-8.7.21.2.2-009" "REQ-36423-8.7.21.2.2-010" "REQ-36423-8.7.21.2.2-011"
  "REQ-36423-8.7.21.2.2-012"]
def enbReportBits : List LoadReport := [.radioResource, .tnlLoad, .hardwareLoad,
  .compositeCapacity]

/-- The reports asked by the bit string `bits` over the layout `layout`. -/
@[req "REQ-36423-8.7.21.2.1-007" "REQ-36423-8.7.21.2.2-008" "REQ-36423-8.7.21.2.2-013"]
def requestedReports (layout : List LoadReport) (bits : List Bool) : List LoadReport :=
  ((layout.zip bits).filter (·.2)).map (·.1)

example : requestedReports enbReportBits [true, false, false, true] =
    [.radioResource, .compositeCapacity] := by decide

/-- `EN-DC RESOURCE STATUS REQUEST`. -/
structure StatusRequest where
  measurement : Nat
  registration : Registration
  reports : List LoadReport := []
  cells : List Nat := []
  periodicity : Option Nat := none
  deriving DecidableEq, Repr

/-- A measurement that a node has admitted. -/
structure Measurement where
  id : Nat
  reports : List LoadReport := []
  cells : List Nat := []
  periodicity : Option Nat := none
  /-- The number of updates already sent. -/
  sent : Nat := 0
  deriving DecidableEq, Repr

/-- Whether the cell list is required: cell specific measurements were asked. -/
@[req "REQ-36423-8.7.21.2.1-001" "REQ-36423-8.7.21.2.2-001"]
def StatusRequest.wellFormed (r : StatusRequest) : Bool :=
  r.reports.isEmpty || !r.cells.isEmpty

/-- The measurement with the given identifier. -/
def findMeasurement (l : List Measurement) (id : Nat) : Option Measurement :=
  l.find? (·.id == id)

/-- Start a measurement: admitted when every requested cell can be measured. -/
@[req "REQ-36423-8.7.21.2.1-002" "REQ-36423-8.7.21.2.2-002" "REQ-36423-8.7.21.2.1-006"
  "REQ-36423-8.7.21.2.2-007"]
def startMeasurement (can : Nat → Bool) (l : List Measurement) (r : StatusRequest) :
    List Measurement × Bool :=
  if r.wellFormed && r.cells.all can then
    (l.filter (·.id != r.measurement) ++
      [{ id := r.measurement, reports := r.reports, cells := r.cells,
         periodicity := r.periodicity }], true)
  else (l, false)

/-- Stop a measurement and its reporting; the cell list is ignored. -/
@[req "REQ-36423-8.7.21.2.1-003" "REQ-36423-8.7.21.2.2-003" "REQ-36423-8.7.21.2.2-006"]
def stopMeasurement (l : List Measurement) (id : Nat) : List Measurement :=
  l.filter (·.id != id)

/-- The cells of `add` that are not measured yet: the others are ignored. -/
@[req "REQ-36423-8.7.21.2.1-005" "REQ-36423-8.7.21.2.2-005"]
def newCells (m : Measurement) (add : List Nat) : List Nat :=
  add.filter (fun c => !m.cells.contains c)

/-- Add cells to a measurement initiated before. -/
@[req "REQ-36423-8.7.21.2.1-004" "REQ-36423-8.7.21.2.2-004"]
def addCells (can : Nat → Bool) (l : List Measurement) (r : StatusRequest) :
    List Measurement × Bool :=
  match findMeasurement l r.measurement with
  | none => (l, false)
  | some m =>
    if (newCells m r.cells).all can then
      (l.map (fun x =>
        if x.id == r.measurement then { x with cells := x.cells ++ newCells x r.cells } else x),
        true)
    else (l, false)

/-- The node's answer: `EN-DC RESOURCE STATUS RESPONSE` (`true`) or `FAILURE` (`false`). -/
@[req "REQ-36423-8.7.21.3-001"]
def handleStatusRequest (can : Nat → Bool) (l : List Measurement) (r : StatusRequest) :
    List Measurement × Bool :=
  match r.registration with
  | .start => startMeasurement can l r
  | .stop => (stopMeasurement l r.measurement, true)
  | .add => addCells can l r

/-- A failed request leaves the measurements as they were. -/
theorem handleStatusRequest_failure (can : Nat → Bool) (l : List Measurement)
    (r : StatusRequest) (h : (handleStatusRequest can l r).2 = false) :
    (handleStatusRequest can l r).1 = l := by
  unfold handleStatusRequest at h ⊢
  cases hr : r.registration with
  | start =>
    simp only [hr, startMeasurement] at h ⊢
    split at h
    · cases h
    · rename_i hn
      simp [hn]
  | stop => simp [hr] at h
  | add =>
    simp only [hr, addCells] at h ⊢
    cases hf : findMeasurement l r.measurement with
    | none => rfl
    | some m =>
      simp only [hf] at h ⊢
      split at h
      · cases h
      · rename_i hn
        simp [hn]

/-- Whether the node may send (another) update: once, or repeatedly with a periodicity. -/
@[req "REQ-36423-8.7.21.2.1-016" "REQ-36423-8.7.21.2.2-014"]
def Measurement.mayReport (m : Measurement) : Bool := m.sent == 0 || m.periodicity.isSome

/-- An `EN-DC RESOURCE STATUS UPDATE` reports the admitted measurements only. -/
@[req "REQ-36423-8.7.22.2-001"]
def reportUpdate (l : List Measurement) (id : Nat) : Option (List LoadReport × List Nat) :=
  match findMeasurement l id with
  | some m => if m.mayReport then some (m.reports, m.cells) else none
  | none => none

/-- Nothing is reported for a measurement that was stopped. -/
theorem reportUpdate_stopped (l : List Measurement) (id : Nat) :
    reportUpdate (stopMeasurement l id) id = none := by
  have : findMeasurement (stopMeasurement l id) id = none := by
    simp [findMeasurement, stopMeasurement, List.find?_eq_none]
  simp [reportUpdate, this]

/-- The SSB areas of a cell to report: all of them for a cell with more than one SSB, or the
ones of the `SSB To Report List`. -/
@[req "REQ-36423-8.7.21.2.1-010" "REQ-36423-8.7.21.2.1-011" "REQ-36423-8.7.21.2.1-015"]
def ssbAreas (supported : List Nat) (requested : Option (List Nat)) : List Nat :=
  if supported.length ≤ 1 then []
  else match requested with
    | some l => supported.filter (l.contains ·)
    | none => supported

/-- The TNL capacity indicator of a cell: the lowest capacity of the user plane interfaces,
given as (provides user plane transport, capacity). -/
@[req "REQ-36423-8.7.21.2.1-013"]
def tnlCapacity (links : List (Bool × Nat)) : Option Nat :=
  ((links.filter (·.1)).map (·.2)).min?

theorem tnlCapacity_lowest (links : List (Bool × Nat)) (c : Nat) (h : tnlCapacity links = some c)
    (x : Bool × Nat) (hx : x ∈ links) (hu : x.1 = true) : c ≤ x.2 := by
  have hm : x.2 ∈ (links.filter (·.1)).map (·.2) :=
    List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hu⟩, rfl⟩
  exact (List.min?_eq_some_iff.mp h).2 _ hm

end FiveGLean.TS36423.EnDc
