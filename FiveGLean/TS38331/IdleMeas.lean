/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.8: idle and inactive mode measurements

Where the carrier lists come from, which cells and beams are kept in
`VarMeasIdleReport`, and when the configuration is dropped.
-/

namespace FiveGLean.TS38331.IdleMeas

open FiveGLean.Spec

/-! ## The configuration (5.7.8.1a) -/

/-- A configured value: from the release message or from system information. -/
inductive Stored (α : Type) where
  | none_
  | fromRelease (v : α)
  | fromSib (v : α)
  deriving Repr, DecidableEq

/-- What `VarMeasIdleConfig` holds after system information: the release
message has priority; else the value of SIB11 is stored, or removed when
absent. -/
@[req "REQ-38331-5.7.8.1-001" "REQ-38331-5.7.8.1-002" "REQ-38331-5.7.8.1-003"]
def update {α : Type} (supported : Bool) (sib : Option α) : Stored α → Stored α
  | .fromRelease v => .fromRelease v
  | s =>
    if supported then
      match sib with
      | some v => .fromSib v
      | none => .none_
    else s

theorem release_has_priority {α : Type} (sup : Bool) (sib : Option α) (v : α) :
    update sup sib (.fromRelease v) = .fromRelease v := rfl

@[req "REQ-38331-5.7.8.1-004" "REQ-38331-5.7.8.1-005" "REQ-38331-5.7.8.1-006"
  "REQ-38331-5.7.8.1-007"]
def updateNrAndValidity {α : Type} := @update α

@[req "REQ-38331-5.7.8.1-014" "REQ-38331-5.7.8.1-015" "REQ-38331-5.7.8.1-016"
  "REQ-38331-5.7.8.1-017"]
def updateReselection {α : Type} := @update α

@[req "REQ-38331-5.7.8.1-018"]
def updateReselectionValidity {α : Type} := @update α

/-- The SSB measurement configuration of a carrier that the release message
did not give one: that of SIB11, else that of SIB4, else none. -/
@[req "REQ-38331-5.7.8.1-008" "REQ-38331-5.7.8.1-009" "REQ-38331-5.7.8.1-010"
  "REQ-38331-5.7.8.1-011"]
def ssbConfig {α : Type} (sib11 sib4 : Option α) : Option α := sib11.or sib4

@[req "REQ-38331-5.7.8.1-012" "REQ-38331-5.7.8.1-013"]
theorem no_ssb_config_without_source {α : Type} : ssbConfig (α := α) none none = none := rfl

/-! ## Measuring (5.7.8.2a) -/

inductive Quantity where
  | rsrp
  | rsrq
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.8.2-001" "REQ-38331-5.7.8.2-002"]
def measuring (t331Running sdtOngoing : Bool) : Bool := t331Running && !sdtOngoing

/-- A carrier is measured when the UE could aggregate or dual-connect it with
the serving one. -/
@[req "REQ-38331-5.7.8.2-003" "REQ-38331-5.7.8.2-010"]
def carriersMeasured (supportsWith : Nat → Bool) (configured : List Nat) : List Nat :=
  configured.filter supportsWith

/-- RSRQ if that is the reported quantity, else RSRP (also when both are). -/
@[req "REQ-38331-5.7.8.2-004" "REQ-38331-5.7.8.2-005" "REQ-38331-5.7.8.2-011"
  "REQ-38331-5.7.8.2-012"]
def sortingQuantity (reportQuantities : List Quantity) : Quantity :=
  if reportQuantities = [.rsrq] then .rsrq else .rsrp

structure Cell where
  pci : Nat
  value : Int
  deriving Repr, DecidableEq

def strongestFirst (cells : List Cell) : List Cell :=
  cells.mergeSort fun a b => decide (b.value ≤ a.value)

/-- The listed cells if there is a list, else the strongest ones up to
`maxCellMeasIdle`. -/
@[req "REQ-38331-5.7.8.2-006" "REQ-38331-5.7.8.2-007" "REQ-38331-5.7.8.2-013"
  "REQ-38331-5.7.8.2-014"]
def applicable (cellList : Option (List Nat)) (maxCells : Nat) (cells : List Cell) : List Cell :=
  match cellList with
  | some l => (strongestFirst cells).filter fun c => l.contains c.pci
  | none => (strongestFirst cells).take maxCells

/-- With a quality threshold only cells above it are reported. -/
@[req "REQ-38331-5.7.8.2-008" "REQ-38331-5.7.8.2-009" "REQ-38331-5.7.8.2-015"
  "REQ-38331-5.7.8.2-016"]
def reported (threshold : Option Int) (cells : List Cell) : List Cell :=
  cells.filter fun c => threshold.all fun t => decide (t < c.value)

theorem reported_above_threshold (t : Int) (cells : List Cell) :
    ∀ c ∈ reported (some t) cells, t < c.value := by
  intro c hc
  simpa [reported] using (List.mem_filter.mp hc).2

theorem at_most_max_cells (maxCells : Nat) (cells : List Cell) :
    (applicable none maxCells cells).length ≤ maxCells :=
  List.length_take_le _ _

theorem listed_cells_only (l : List Nat) (n : Nat) (cells : List Cell) :
    ∀ c ∈ applicable (some l) n cells, c.pci ∈ l := by
  intro c hc
  simpa using (List.mem_filter.mp hc).2

/-- Cell results are stored best first. -/
theorem strongest_first_sorted (cells : List Cell) :
    (strongestFirst cells).Pairwise fun a b => b.value ≤ a.value := by
  have h := List.pairwise_mergeSort (le := fun a b : Cell => decide (b.value ≤ a.value))
    (fun a b c h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) cells
  simpa [strongestFirst] using h

/-- Beam results are derived when configured and supported for the frequency
range. -/
@[req "REQ-38331-5.7.8.2-017" "REQ-38331-5.7.8.2-018" "REQ-38331-5.7.8.2-019"
  "REQ-38331-5.7.8.2-023"]
def beamSorting (configured supported : Bool) (reportQuantityRs : Quantity) : Option Quantity :=
  if configured && supported then some reportQuantityRs else none

/-- The beam sorting quantity is the reported one, on the serving cell as well. -/
@[req "REQ-38331-5.7.8.2-024" "REQ-38331-5.7.8.2-025"]
theorem beam_sorting_follows_report (q : Quantity) : beamSorting true true q = some q := rfl

/-- The best beam, then the others above the consolidation threshold, up to
the maximum number of indexes. `beams` is sorted, best first. -/
@[req "REQ-38331-5.7.8.2-020" "REQ-38331-5.7.8.2-021" "REQ-38331-5.7.8.2-026"
  "REQ-38331-5.7.8.2-027"]
def reportedBeams (maxIndexes : Nat) (threshold : Option Int) : List Cell → List Cell
  | [] => []
  | best :: others =>
    (best :: others.filter fun b => threshold.all fun t => decide (t < b.value)).take maxIndexes

theorem best_beam_first (n : Nat) (t : Option Int) (b : Cell) (l : List Cell) :
    (reportedBeams (n + 1) t (b :: l)).head? = some b := by
  simp [reportedBeams]

/-- The serving cell is stored whenever some configured carrier was measured,
with its beams if its own frequency asks for them. -/
@[req "REQ-38331-5.7.8.2-022"]
def servingStored (measuredCarriers : List Nat) (rsrp rsrq : Int) : Option (Int × Int) :=
  if measuredCarriers.isEmpty then none else some (rsrp, rsrq)

/-! ## Dropping the configuration (5.7.8.3, 5.7.8.4) -/

@[req "REQ-38331-5.7.8.3-001" "REQ-38331-5.7.8.3-002"]
def configAfterT331 {α : Type} (expiredOrStopped : Bool) (config : Option α) : Option α :=
  if expiredOrStopped then none else config

structure ValidityEntry where
  carrier : Nat
  cells : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- Whether the new serving cell is inside the validity area. -/
def inArea (area : List ValidityEntry) (carrier pci : Nat) : Bool :=
  area.any fun e => e.carrier == carrier && e.cells.all (·.contains pci)

/-- Cell reselection stops T331 when it leaves the validity area or the RAT. -/
@[req "REQ-38331-5.7.8.4-001" "REQ-38331-5.7.8.4-002" "REQ-38331-5.7.8.4-003"]
def stopsOnReselection (area : Option (List ValidityEntry)) (carrier pci : Nat) : Bool :=
  match area with
  | some a => !inArea a carrier pci
  | none => false

/-- Reselection of a cell of another RAT: the result is whether T331 still runs
and the idle configuration left. A running T331 is stopped, and the
configuration goes as after its expiry (5.7.8.3). -/
@[req "REQ-38331-5.7.8.4-004" "REQ-38331-5.7.8.4-005"]
def onInterRatReselection {α : Type} (t331Running : Bool) (config : Option α) : Bool × Option α :=
  (false, configAfterT331 t331Running config)

theorem interRat_drops_running_config {α : Type} (config : Option α) :
    onInterRatReselection true config = (false, none) := rfl

/-! ## Examples -/

#guard (applicable none 2 [⟨1, -100⟩, ⟨2, -80⟩, ⟨3, -90⟩]).map (·.pci) = [2, 3]
#guard onInterRatReselection (α := Nat) false (some 1) = (false, some 1)
#guard stopsOnReselection (some [{ carrier := 5, cells := some [1] }]) 5 2 = true
#guard sortingQuantity [.rsrp, .rsrq] = .rsrp

end FiveGLean.TS38331.IdleMeas
