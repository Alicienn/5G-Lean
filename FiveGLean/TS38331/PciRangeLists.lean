/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.5.2.5 and 5.5.6.2: excluded and allowed cell ranges, and
stopping the measurement gaps for positioning
-/

namespace FiveGLean.TS38331.PciRangeLists

open FiveGLean.Spec

structure Range where
  index : Nat
  first : Nat
  count : Nat
  deriving Repr, DecidableEq

def contains (r : Range) (pci : Nat) : Bool := r.first ≤ pci && pci < r.first + r.count

@[req "REQ-38331-5.5.2.5-007" "REQ-38331-5.5.2.5-008"]
def addMod (list : List Range) (r : Range) : List Range :=
  if list.any (·.index == r.index) then list.map fun x => if x.index == r.index then r else x
  else list ++ [r]

@[req "REQ-38331-5.5.2.5-006" "REQ-38331-5.5.2.5-009"]
def remove (list : List Range) (index : Nat) : List Range := list.filter (·.index != index)

/-- A cell leaves a list only once every range containing it is gone. -/
def listed (list : List Range) (pci : Nat) : Bool := list.any (contains · pci)

theorem still_listed_by_other_range (list : List Range) (r : Range) (i pci : Nat)
    (m : r ∈ list) (d : r.index ≠ i) (c : contains r pci = true) :
    listed (remove list i) pci = true := by
  refine List.any_eq_true.mpr ⟨r, ?_, c⟩
  exact List.mem_filter.mpr ⟨m, by simpa using d⟩

inductive Step where
  | cancelActivationMacCe
  | deactivateGaps
  | indicateStop
  deriving Repr, DecidableEq

structure Gaps where
  /-- A UL MAC CE for gap activation is triggered. -/
  pending : Bool := false
  /-- A preconfigured measurement gap for positioning is activated. -/
  activated : Bool := false
  /-- A gap used for positioning is configured that is not that one. -/
  otherPositioningGap : Bool := false
  deriving Repr, DecidableEq

/-- Upper layers stop the location measurements: an activated gap is
deactivated, else a triggered activation is cancelled; another gap used for
positioning is given back through the stop indication. -/
@[req "REQ-38331-5.5.6.2-004" "REQ-38331-5.5.6.2-005" "REQ-38331-5.5.6.2-006"]
def stop (g : Gaps) : List Step :=
  (if g.activated then [.deactivateGaps]
   else if g.pending then [.cancelActivationMacCe] else []) ++
    (if g.otherPositioningGap then [.indicateStop] else [])

/-! ## Examples -/

#guard listed (remove [⟨1, 0, 10⟩, ⟨2, 5, 10⟩] 1) 7
#guard stop { pending := true, activated := true } = [.deactivateGaps]

end FiveGLean.TS38331.PciRangeLists
