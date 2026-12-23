/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.20: idle and inactive measurements

Which cells of a configured carrier are measured and stored while T331 runs.
A measurement is one abstract number per cell, the sorting quantity.

Not modelled: beam results, validity areas and the CA and EN-DC capability
conditions.
-/

namespace FiveGLean.TS36331.IdleMeas

/-- One measured cell. -/
structure Cell where
  pci : Nat
  quantity : Int
  deriving Repr, DecidableEq

/-- One entry of the idle measurement carrier list. -/
structure Carrier where
  /-- `measCellList`, when included. -/
  cellList : Option (List Nat) := none
  /-- `maxCellMeasIdle`. -/
  maxCells : Nat := 8
  /-- `qualityThreshold`, when configured. -/
  threshold : Option Int := none
  deriving Repr, DecidableEq

/-- The applicable cells, best first: the listed ones, or the strongest
`maxCellMeasIdle`. -/
@[req "REQ-36331-5.6.20.2-006" "REQ-36331-5.6.20.2-007"]
def applicable (c : Carrier) (measured : List Cell) : List Cell :=
  let sorted := measured.mergeSort fun a b => b.quantity ≤ a.quantity
  match c.cellList with
  | some l => sorted.filter fun x => l.contains x.pci
  | none => sorted.take c.maxCells

/-- The neighbour results stored in `VarMeasIdleReport`: the applicable cells,
filtered by the quality threshold when there is one. -/
@[req "REQ-36331-5.6.20.2-009" "REQ-36331-5.6.20.2-010"]
def results (c : Carrier) (measured : List Cell) : List Cell :=
  match c.threshold with
  | some t => (applicable c measured).filter fun x => decide (t < x.quantity)
  | none => applicable c measured

/-- Every stored result was measured. -/
theorem results_measured (c : Carrier) (m : List Cell) (x : Cell) (h : x ∈ results c m) :
    x ∈ m := by
  have ha : x ∈ applicable c m := by
    unfold results at h
    split at h
    · exact (List.mem_filter.mp h).1
    · exact h
  unfold applicable at ha
  dsimp only at ha
  split at ha
  · exact List.mem_mergeSort.mp (List.mem_filter.mp ha).1
  · exact List.mem_mergeSort.mp (List.mem_of_mem_take ha)

/-- With a threshold, every stored result is above it. -/
theorem results_above (c : Carrier) (m : List Cell) (t : Int) (x : Cell)
    (ht : c.threshold = some t) (h : x ∈ results c m) : t < x.quantity := by
  simp only [results, ht] at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

end FiveGLean.TS36331.IdleMeas
