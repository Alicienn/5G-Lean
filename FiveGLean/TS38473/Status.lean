/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# Resource status reporting (TS 38.473 clauses 8.2.10 and 8.2.11)

The gNB-CU starts, extends and stops measurements on cells of the gNB-DU. The Report
Characteristics bit map chooses the information reported for each cell.
-/

namespace FiveGLean.TS38473.Status

/-- The Registration Request IE. -/
inductive Registration where
  | start
  | stop
  | add
  deriving DecidableEq, Repr, Inhabited

/-- A measurement running in the gNB-DU. -/
structure Measurement where
  cuId : Nat
  txn : Nat
  bitmap : Nat
  cells : List Nat
  periodicity : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- A RESOURCE STATUS REQUEST. -/
structure Request where
  txn : Nat
  cuId : Nat
  registration : Registration
  bitmap : Nat := 0
  cells : List Nat := []
  periodicity : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- What the gNB-DU answers. -/
inductive Response where
  | response
  | failure (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- The IEs that the bit map asks for, in bit order (bit 1 is the first). -/
def reportNames : List String :=
  ["Radio Resource Status", "TNL Capacity Indicator", "Composite Available Capacity Group",
   "Hardware Load Indicator", "Number of Active UEs", "NR-U Channel List", "Energy Cost"]

/-- The IEs that an update reports for a cell under a bit map. -/
def updateIEs (bitmap : Nat) : List String :=
  (List.range reportNames.length).filterMap fun i =>
    if bitmap.testBit i then reportNames[i]? else none

@[req "REQ-38473-8.2.10.2-009" "REQ-38473-8.2.10.2-010" "REQ-38473-8.2.10.2-013"
  "REQ-38473-8.2.10.2-014"]
def updateForCell (m : Measurement) (cell : Nat) : Option (List String) :=
  if m.cells.contains cell then some (updateIEs m.bitmap) else none

@[req "REQ-38473-8.2.10.2-018" "REQ-38473-8.2.10.2-019" "REQ-38473-8.2.10.2-020"
  "REQ-38473-8.2.10.2-021"]
def reportedNames (m : Measurement) : List String := updateIEs m.bitmap

/-- The first bit asks for the radio resource status, the seventh for the energy cost. -/
theorem updateIEs_bits :
    updateIEs 1 = ["Radio Resource Status"] ∧ updateIEs 64 = ["Energy Cost"] ∧
      updateIEs 0 = [] ∧ updateIEs 127 = reportNames := by decide

/-- The bit map of the request says which objects are measured. -/
@[req "REQ-38473-8.2.10.2-008"]
def startMeasurement (r : Request) : Measurement :=
  { cuId := r.cuId, txn := r.txn, bitmap := r.bitmap, cells := r.cells,
    periodicity := r.periodicity }

/-- The Cell To Report List has to be present when starting with cell specific
measurements, and when adding cells. -/
@[req "REQ-38473-8.2.10.2-005" "REQ-38473-8.2.10.2-006"]
def cellListOk (cellSpecific : Bool) (r : Request) : Bool :=
  match r.registration with
  | .start => !cellSpecific || !r.cells.isEmpty
  | .add => !r.cells.isEmpty
  | .stop => true

/-- The measurements of the gNB-DU. -/
abbrev State := List Measurement

/-- The measurement with this gNB-CU Measurement ID. -/
def find (s : State) (cu : Nat) : Option Measurement := List.find? (·.cuId == cu) s

/-- The gNB-DU handles a request. `capable` says whether it can provide all requested
information. -/
@[req "REQ-38473-8.2.10.2-001" "REQ-38473-8.2.10.2-002" "REQ-38473-8.2.10.2-003"
  "REQ-38473-8.2.10.2-007"]
def handle (capable : Request → Bool) (s : State) (r : Request) : State × Response :=
  match r.registration with
  | .stop => (List.filter (·.cuId != r.cuId) s, .response)
  | .add =>
    if (find s r.cuId).isNone then (s, .failure "no measurement to add cells to")
    else if capable r then
      (List.map (fun m => if m.cuId == r.cuId then
        { m with cells := m.cells ++ r.cells.filter (fun c => !m.cells.contains c) } else m) s,
       .response)
    else (s, .failure "measurement not supported")
  | .start =>
    if r.bitmap == 0 then (s, .failure "report characteristics empty")
    else match find s r.cuId with
      | some m =>
        -- A retransmission of the same request with the same Transaction ID is not new.
        if m.txn == r.txn then (s, .response)
        else (s, .failure "measurement ID already in use")
      | none =>
        if capable r then (s ++ [startMeasurement r], .response)
        else (s, .failure "measurement not supported")

/-- A request that cannot be fulfilled is answered with a failure and nothing is started. -/
@[req "REQ-38473-8.2.10.3-001"]
theorem handle_incapable (capable : Request → Bool) (s : State) (r : Request)
    (h : r.registration = .start) (hb : r.bitmap ≠ 0) (hf : find s r.cuId = none)
    (hc : capable r = false) :
    handle capable s r = (s, .failure "measurement not supported") := by
  simp [handle, h, hb, hf, hc]

/-- Cells cannot be added to a measurement that does not exist, or when the information
asked for them cannot be provided. -/
theorem add_refused (capable : Request → Bool) (s : State) (r : Request)
    (h : r.registration = .add) (hr : find s r.cuId = none ∨ capable r = false) :
    ∃ cause, handle capable s r = (s, .failure cause) := by
  rcases hr with hr | hr
  · exact ⟨"no measurement to add cells to", by simp [handle, h, hr]⟩
  · cases hf : find s r.cuId with
    | none => exact ⟨"no measurement to add cells to", by simp [handle, h, hf]⟩
    | some m => exact ⟨"measurement not supported", by simp [handle, h, hf, hr]⟩

/-- All bits 0: failure. -/
@[req "REQ-38473-8.2.10.4-002"]
theorem handle_empty_bitmap (capable : Request → Bool) (s : State) (r : Request)
    (h : r.registration = .start) (hb : r.bitmap = 0) :
    handle capable s r = (s, .failure "report characteristics empty") := by
  simp [handle, h, hb]

/-- A "start" reusing an ongoing measurement ID with another Transaction ID fails. -/
@[req "REQ-38473-8.2.10.4-003"]
theorem handle_duplicate (capable : Request → Bool) (s : State) (r : Request) (m : Measurement)
    (h : r.registration = .start) (hb : r.bitmap ≠ 0) (hf : find s r.cuId = some m)
    (ht : m.txn ≠ r.txn) :
    handle capable s r = (s, .failure "measurement ID already in use") := by
  simp [handle, h, hb, hf, ht]

/-- A retransmission with the same Transaction ID changes nothing: the gNB-CU that got no
answer may send the identical request again. -/
@[req "REQ-38473-8.2.10.4-001"]
theorem handle_retransmission (capable : Request → Bool) (s : State) (r : Request)
    (m : Measurement) (h : r.registration = .start) (hb : r.bitmap ≠ 0)
    (hf : find s r.cuId = some m) (ht : m.txn = r.txn) :
    handle capable s r = (s, .response) := by
  simp [handle, h, hb, hf, ht]

/-- Cells already measured are ignored by an "add", so no cell is measured twice. -/
@[req "REQ-38473-8.2.10.2-004"]
theorem add_nodup (m : Measurement) (l : List Nat) (hm : m.cells.Nodup) (hl : l.Nodup) :
    (m.cells ++ l.filter (fun c => !m.cells.contains c)).Nodup := by
  refine List.nodup_append.mpr ⟨hm, hl.filter _, ?_⟩
  intro a ha b hb he
  subst he
  have := (List.mem_filter.mp hb).2
  simp [ha] at this

/-- A "stop" leaves no measurement with that ID. -/
theorem stop_removes (capable : Request → Bool) (s : State) (r : Request)
    (h : r.registration = .stop) : find (handle capable s r).1 r.cuId = none := by
  simp only [handle, h, find, List.find?_eq_none, List.mem_filter]
  intro m hm
  simpa using hm.2

/-- Without a Reporting Periodicity the gNB-DU reports once. -/
@[req "REQ-38473-8.2.10.2-022"]
def reportsOnce (m : Measurement) : Bool := m.periodicity.isNone

/-! ## Cells with several SSB areas, slices or MIMO (8.2.10.2) -/

/-- The SSB areas and slices a cell supports. -/
structure CellCaps where
  ssbs : List Nat
  slices : List Nat
  mimo : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The SSB areas reported for a cell with several of them: all of them, or those of the SSB
To Report List, and only the SSB area items are then in the radio resource status. -/
@[req "REQ-38473-8.2.10.2-011" "REQ-38473-8.2.10.2-012"]
def radioSsbs (caps : CellCaps) (toReport : List Nat) : List Nat :=
  if caps.ssbs.length ≤ 1 then []
  else if toReport.isEmpty then caps.ssbs else caps.ssbs.filter (toReport.contains ·)

/-- The SSB area capacity list of the composite available capacity is chosen likewise. -/
@[req "REQ-38473-8.2.10.2-015" "REQ-38473-8.2.10.2-016"]
def capacitySsbs (caps : CellCaps) (toReport : List Nat) : List Nat := radioSsbs caps toReport

/-- The slices reported when a Slice To Report List is given for a multi-slice cell. -/
@[req "REQ-38473-8.2.10.2-017"]
def reportedSlices (caps : CellCaps) (toReport : List Nat) : List Nat :=
  if caps.slices.length ≤ 1 then [] else caps.slices.filter (toReport.contains ·)

theorem radioSsbs_supported (caps : CellCaps) (l : List Nat) :
    ∀ s ∈ radioSsbs caps l, s ∈ caps.ssbs := by
  intro s hs
  unfold radioSsbs at hs
  split at hs
  · cases hs
  · split at hs
    · exact hs
    · exact (List.mem_filter.mp hs).1

/-! ## Reporting (8.2.11) -/

/-- The gNB-DU reports the results of the admitted measurements. -/
@[req "REQ-38473-8.2.11.2-001"]
def update (s : State) (cu : Nat) (results : List (Nat × Nat)) : List (Nat × Nat) :=
  match find s cu with
  | some m => results.filter fun x => m.cells.contains x.1
  | none => []

/-- A result missing from an update is not available at the gNB-DU. -/
@[req "REQ-38473-8.2.11.2-002"]
def resultOf (upd : List (Nat × Nat)) (cell : Nat) : Option Nat :=
  (upd.find? (·.1 == cell)).map (·.2)

theorem update_admitted (s : State) (cu : Nat) (results : List (Nat × Nat)) (m : Measurement)
    (h : find s cu = some m) : ∀ x ∈ update s cu results, x.1 ∈ m.cells := by
  intro x hx
  simp only [update, h] at hx
  simpa using (List.mem_filter.mp hx).2

end FiveGLean.TS38473.Status
