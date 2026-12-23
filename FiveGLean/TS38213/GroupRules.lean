/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 9: cell groups, PUCCH groups and linked candidates
-/

namespace FiveGLean.TS38213.GroupRules

/-! ### Cell groups and PUCCH groups -/

/-- A cell group (MCG or SCG) or a PUCCH group (primary or secondary). -/
inductive Group | mcg | scg | primaryPucch | secondaryPucch
  deriving Repr, DecidableEq

/-- The cell called "primary cell" by the clause in a group. -/
inductive PrimaryCell | pcell | pscell | pucchSCell
  deriving Repr, DecidableEq

/-- The clause applies to both cell groups, and the primary cell of the SCG is the PSCell. -/
@[req "REQ-38213-9-001" "REQ-38213-9-002" "REQ-38213-9-003" "REQ-38213-9-004"]
def primaryOfCellGroup : Group → PrimaryCell
  | .scg => .pscell
  | .secondaryPucch => .pucchSCell
  | _ => .pcell

/-- With a PUCCH SCell the clause applies to both PUCCH groups; the primary cell of the
secondary one is the PUCCH-SCell. -/
@[req "REQ-38213-9-005" "REQ-38213-9-006" "REQ-38213-9-007" "REQ-38213-9-008"]
def servingCells (group : Group) (primary secondary : List Nat) : List Nat :=
  if group = .secondaryPucch then secondary else primary

/-- In the secondary PUCCH group a parameter with a `secondaryPUCCHgroup` form, when provided,
replaces the common one. -/
def effective {α : Type} (group : Group) (common secondary : Option α) : Option α :=
  if group = .secondaryPucch ∧ secondary.isSome then secondary else common

structure Params where
  codebook : Option Nat
  spatialBundlingPucch : Option Bool
  spatialBundlingPusch : Option Bool
  muxDiffPrio : Option Bool
  simultaneous : Option Bool
  simultaneousSamePriority : Option Bool
  sSCell : Option Nat
  sSCellPattern : Option Nat
  sSCellDyn : Option Bool
  enhType3 : Option Nat
  retx : Option Bool
  deriving Repr, DecidableEq

@[req "REQ-38213-9-009" "REQ-38213-9-010" "REQ-38213-9-011" "REQ-38213-9-012"]
def codebookParams (g : Group) (c s : Params) : Params :=
  { c with
    codebook := effective g c.codebook s.codebook
    spatialBundlingPucch := effective g c.spatialBundlingPucch s.spatialBundlingPucch
    spatialBundlingPusch := effective g c.spatialBundlingPusch s.spatialBundlingPusch
    muxDiffPrio := effective g c.muxDiffPrio s.muxDiffPrio }

@[req "REQ-38213-9-013" "REQ-38213-9-014" "REQ-38213-9-015" "REQ-38213-9-016"]
def cellParams (g : Group) (c s : Params) : Params :=
  { c with
    simultaneous := effective g c.simultaneous s.simultaneous
    simultaneousSamePriority := effective g c.simultaneousSamePriority s.simultaneousSamePriority
    sSCell := effective g c.sSCell s.sSCell
    sSCellPattern := effective g c.sSCellPattern s.sSCellPattern }

@[req "REQ-38213-9-017" "REQ-38213-9-018" "REQ-38213-9-019"]
def retxParams (g : Group) (c s : Params) : Params :=
  { c with
    sSCellDyn := effective g c.sSCellDyn s.sSCellDyn
    enhType3 := effective g c.enhType3 s.enhType3
    retx := effective g c.retx s.retx }

theorem effective_primary {α : Type} (a b : Option α) : effective .primaryPucch a b = a := by
  simp [effective]

/-- One codebook per PUCCH group for the sets of cells of a multi-cell DCI format. -/
@[req "REQ-38213-9-020" "REQ-38213-9-021" "REQ-38213-9-022"]
def mcSetsOk (groupOfCell : Nat → Nat) (setCells multicastCells : List Nat) : Bool :=
  multicastCells.all fun c => !(setCells.map groupOfCell).contains (groupOfCell c)

/-- With a PUCCH-sSCell in unpaired spectrum the clause applies to it; a codebook list entry
replaces `pdsch-HARQ-ACK-Codebook`. -/
@[req "REQ-38213-9-023" "REQ-38213-9-024"]
def codebookOf (list : Option (List Nat)) (entry base : Nat) : Nat :=
  match list with
  | some l => l[entry]?.getD base
  | none => base

/-! ### Linked PDCCH candidates -/

/-- A PDCCH reception with two linked candidates: the union of their occasions, from the start
of the earlier to the end of the later one. -/
structure Occasion where
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

@[req "REQ-38213-9-025" "REQ-38213-9-026" "REQ-38213-9-027" "REQ-38213-9-028"]
def linkedOccasion (a b : Occasion) : Occasion := ⟨min a.first b.first, max a.last b.last⟩

theorem linkedOccasion_covers (a b : Occasion) :
    (linkedOccasion a b).first ≤ a.first ∧ a.last ≤ (linkedOccasion a b).last ∧
    (linkedOccasion a b).first ≤ b.first ∧ b.last ≤ (linkedOccasion a b).last := by
  simp only [linkedOccasion]; omega

/-- Both candidates belong to the reception even if only one is monitored. -/
@[req "REQ-38213-9-029"]
def linkedCandidates (a b : Nat) (_monitorsA _monitorsB : Bool) : List Nat := [a, b]

end FiveGLean.TS38213.GroupRules
