/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type1Occasions
import FiveGLean.TS38213.Type2McLoop

/-!
# TS 38.213 clauses 9.1.2.1 and 9.1.3.1: row sets and multi-cell scheduling conditions

The conditions and set operations inside the codebook pseudo-code that are not loops.
-/

namespace FiveGLean.TS38213.HarqRows

open Type1Occ

/-! ### Type-1 row sets (clause 9.1.2.1) -/

/-- Without `ca-SlotOffset` on the PDSCH and PUCCH cells the slot offset between them is 0. -/
@[req "REQ-38213-9.1.2.1-086"]
def caOffset (configured : Option Nat) : Nat := configured.getD 0

inductive RowSource | bundledLastSlivs | allSlivsOfMultiPdsch | rows
  deriving Repr, DecidableEq

/-- Which set `R` is built: with a multi-PDSCH allocation list, time domain bundling takes the
last SLIVs, no bundling takes all of them; else the rows of the table. -/
@[req "REQ-38213-9.1.2.1-149" "REQ-38213-9.1.2.1-152" "REQ-38213-9.1.2.1-155"]
def rowSource (multiList bundling : Bool) : RowSource :=
  if multiList then (if bundling then .bundledLastSlivs else .allSlivsOfMultiPdsch) else .rows

/-- `C(R)`, the number of rows, and `m`, the smallest last symbol; the loop over `R` removes
the rows that start at or before `m`. -/
@[req "REQ-38213-9.1.2.1-176" "REQ-38213-9.1.2.1-177" "REQ-38213-9.1.2.1-178"
  "REQ-38213-9.1.2.1-181"]
def overlapGroup (r : Row) (rs : List Row) : List Row :=
  (r :: rs).filter fun x => x.sliv.start ≤ smallestLast r rs

theorem overlapGroup_subset (r : Row) (rs : List Row) (x : Row) (h : x ∈ overlapGroup r rs) :
    x ∈ r :: rs := (List.mem_filter.1 h).1

/-- The CBG variant of the single-cell case applies to a UE with one serving cell and
`PDSCH-CodeBlockGroupTransmission`. -/
@[req "REQ-38213-9.1.2.1-203" "REQ-38213-9.1.2.1-205" "REQ-38213-9.1.2.1-210"]
def cbgSingleCell (nCells : Nat) (cbgProvided : Bool) : Bool := nCells == 1 && cbgProvided

/-! ### Type-2 multi-cell scheduling conditions (clause 9.1.3.1) -/

/-- `N_cells^DL` is the number of configured serving cells. -/
@[req "REQ-38213-9.1.3.1-031"]
def nCellsDl (cells : List Nat) : Nat := cells.length

/-- With a multi-PDSCH list, spatial bundling and no `nrofHARQ-BundlingGroups`, bits are
generated over all PDSCH receptions of the DCI format on the cell. -/
@[req "REQ-38213-9.1.3.1-155"]
def bundlesAllReceptions (multiList spatial groups : Bool) : Bool := multiList && spatial && !groups

/-- A monitoring occasion before an active UL BWP change of the PUCCH cell is skipped when the
PUCCH starts at or after the change slot. -/
@[req "REQ-38213-9.1.3.1-221"]
def skippedOccasion (occasionSlot changeSlot pucchStartSlot : Nat) : Bool :=
  decide (occasionSlot < changeSlot) && decide (changeSlot ≤ pucchStartSlot)

/-- A DCI format that schedules several transport blocks on several cells belongs to the
smallest of those cell indexes. -/
@[req "REQ-38213-9.1.3.1-224"]
def anchorCell (cells : List Nat) : Option Nat := cells.min?

theorem anchorCell_mem (cells : List Nat) (c : Nat) (h : anchorCell cells = some c) : c ∈ cells :=
  List.min?_mem h

/-- DCI format 1_3 keeps the first sub-codebook when the UE has no multi-PDSCH list in the
PUCCH group, or bundling groups 1, or at most one PDSCH per cell. -/
@[req "REQ-38213-9.1.3.1-333" "REQ-38213-9.1.3.1-334" "REQ-38213-9.1.3.1-335"]
def firstSubCodebook (noMultiList onePdschPerCell groupsOne : Bool) : Bool :=
  noMultiList || onePdschPerCell || groupsOne

/-- Else a DCI format 1_3 with several PDSCH receptions, on one or several cells, goes to the
second one. -/
@[req "REQ-38213-9.1.3.1-340" "REQ-38213-9.1.3.1-352"]
def secondSubCodebook (pdschCount cellCount : Nat) : Bool := 1 < pdschCount || 1 < cellCount

/-- With `nrofHARQ-BundlingGroups`, a dormancy indication counts as receptions of the smallest
TBG or reception group, decoded correctly, the other receptions counting as incorrect. -/
@[req "REQ-38213-9.1.3.1-355" "REQ-38213-9.1.3.1-379" "REQ-38213-9.1.3.1-380"]
def dormancyValues (nGroups : Nat) : List Bool := (List.range nGroups).map (· == 0)

theorem dormancyValues_length (n : Nat) : (dormancyValues n).length = n := by
  simp [dormancyValues]

/-- A unicast DCI format with HARQ-ACK information but no PDSCH is counted too. -/
@[req "REQ-38213-9.1.3.1-371"]
def counted (hasHarqInfo schedulesPdsch : Bool) : Bool := schedulesPdsch || hasHarqInfo

/-- With a multi-PDSCH list for DCI format 1_3 on cell `mc`, the procedure above generates the
bits of the set of cells. -/
@[req "REQ-38213-9.1.3.1-390"]
def setValues (perCell : List (List Bool)) : List Bool := perCell.flatten

end FiveGLean.TS38213.HarqRows
