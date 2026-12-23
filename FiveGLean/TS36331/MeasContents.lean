/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.5: contents of the measurement report

The serving cell results and the neighbour cell list of `measResults`: the
applicable cells sorted by decreasing trigger quantity and cut at
`maxReportCells`. A quantity is an abstract number, larger is better.

Not modelled: the choice of quantities per `reportQuantity`, NR beam results,
CGI, location, WLAN, CBR and delay results.
-/

namespace FiveGLean.TS36331.MeasContents

/-- One measured cell with its trigger quantity. -/
structure Cell where
  pci : Nat
  quantity : Int
  deriving Repr, DecidableEq

/-- `measResults`. -/
structure Results where
  measId : Nat
  pcell : Cell
  scells : List Cell
  neighbours : List Cell
  deriving Repr, DecidableEq

/-- The neighbour list: applicable cells, best first, at most `max`. -/
@[req "REQ-36331-5.5.5.1-009" "REQ-36331-5.5.5.1-012"]
def neighbours (max : Nat) (applicable : List Cell) : List Cell :=
  (applicable.mergeSort fun a b => b.quantity ≤ a.quantity).take max

/-- Building `measResults`. With purpose `reportLocation` the SCell results are
left out. -/
@[req "REQ-36331-5.5.5.1-003" "REQ-36331-5.5.5.1-004" "REQ-36331-5.5.5.1-005"]
def build (measId max : Nat) (reportLocation : Bool) (pcell : Cell)
    (scells applicable : List Cell) : Results :=
  ⟨measId, pcell, if reportLocation then [] else scells, neighbours max applicable⟩

theorem neighbours_length (m : Nat) (l : List Cell) : (neighbours m l).length ≤ m := by
  simp [neighbours, List.length_take, Nat.min_le_left]

/-- Only applicable cells are reported. -/
theorem neighbours_applicable (m : Nat) (l : List Cell) (c : Cell)
    (h : c ∈ neighbours m l) : c ∈ l :=
  List.mem_mergeSort.mp (List.mem_of_mem_take h)

/-- The reported list is sorted, the best cell first. -/
theorem neighbours_sorted (m : Nat) (l : List Cell) :
    (neighbours m l).Pairwise fun a b => b.quantity ≤ a.quantity := by
  refine List.Pairwise.take ?_
  refine (List.pairwise_mergeSort (le := fun a b : Cell => decide (b.quantity ≤ a.quantity))
    ?_ ?_ l).imp ?_
  · intro a b c h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact Int.le_trans h2 h1
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Int.le_total b.quantity a.quantity
  · intro a b h
    exact of_decide_eq_true h

end FiveGLean.TS36331.MeasContents
