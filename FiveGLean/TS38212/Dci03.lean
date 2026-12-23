/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci02
import FiveGLean.TS38212.Dci13

/-!
# TS 38.212 clause 7.3.1.1.4: the multi-cell uplink DCI format 0_3

Format 0_3 schedules PUSCHs of several cells: common fields and one block per scheduled cell.
Theorems: the payload padded to the largest entry of the combo list holds every entry, the DMRS
sequence initialization and beta offset fields are absent exactly when no cell of the set can use
them, and a shared (type 1A) field is never wider than one block per cell (type 2).

The precoding, SRS resource indicator and antenna port widths of each cell are inputs: they are
those of format 0_1, checked against their tables in `Dci01`.
-/

namespace FiveGLean.TS38212.Dci03

open FiveGLean.TS38212.Fallback (clog fdraBits)
open FiveGLean.TS38212.Multicast (Allocation)
open FiveGLean.TS38212.Dci11 (bwpBits flag)
open FiveGLean.TS38212.Dci12 (freqBits adaptationBits)
open FiveGLean.TS38212.Dci13 (PortsType foldr_max_le_sum le_foldr_max foldr_max_mem)

/-! ## The block of one scheduled cell -/

/-- Frequency domain resource allocation of the cell: types 0 and 1, or interlaced (type 2) with
`nRbSets` RB sets at 30 kHz or 15 kHz subcarrier spacing. -/
inductive Frequency
  | contiguous (alloc : Allocation) (nRB start granularity nRBG : Nat)
  | interlaced (is30kHz : Bool) (nRbSets : Nat)

/-- The width of a frequency domain block; the interlaced form is 5 or 6 interlace bits and `Y`
RB set bits. -/
@[req "REQ-38212-7.3.1.1.4-023" "REQ-38212-7.3.1.1.4-026" "REQ-38212-7.3.1.1.4-036"
  "REQ-38212-7.3.1.1.4-038"]
def Frequency.bits : Frequency → Nat
  | .contiguous a nRB start k nRBG => freqBits a nRB start k nRBG
  | .interlaced is30kHz nRbSets => (if is30kHz then 5 else 6) + fdraBits nRbSets

/-- The configuration of one cell that the width of its blocks depends on. -/
structure CellBlock where
  freq : Frequency
  /-- Largest number of PUSCHs of an entry (`1` without multi-PUSCH scheduling). -/
  maxPusch : Nat
  rvBits : Fin 3
  harqBits : Fin 6
  sriBits : Nat
  precodingBits : Nat
  antennaBits : Nat
  /-- PTRS-DMRS association is present (2 bits). -/
  ptrs : Bool
  /-- `betaOffsets = dynamic` for this cell. -/
  dynamicBeta : Bool
  transformPrecoding : Bool

/-- MCS, new data indicator, redundancy version, HARQ process, power command and PTRS-DMRS
association of one cell. -/
@[req "REQ-38212-7.3.1.1.4-054" "REQ-38212-7.3.1.1.4-058" "REQ-38212-7.3.1.1.4-086"
  "REQ-38212-7.3.1.1.4-166"]
def CellBlock.fixedBits (b : CellBlock) : Nat :=
  5 + max 1 b.maxPusch + max 1 b.maxPusch * b.rvBits.val + b.harqBits.val + 2 +
    (if b.ptrs then 2 else 0)

def CellBlock.bits (b : CellBlock) : Nat := b.freq.bits + b.fixedBits

/-! ## Shared or per cell fields -/

/-- A field configured as type 1A (one field as wide as the widest cell of the set) or type 2
(one block per scheduled cell). -/
@[req "REQ-38212-7.3.1.1.4-088" "REQ-38212-7.3.1.1.4-090" "REQ-38212-7.3.1.1.4-103"
  "REQ-38212-7.3.1.1.4-105"]
def sharedBits (t : PortsType) (width : CellBlock → Nat) (set scheduled : List CellBlock) : Nat :=
  match t with
  | .type1a => (set.map width).foldr max 0
  | .type2 => (scheduled.map width).sum

theorem sharedBits_type1a_le (width : CellBlock → Nat) (cells : List CellBlock) :
    sharedBits .type1a width cells cells ≤ sharedBits .type2 width cells cells :=
  foldr_max_le_sum _

/-! ## Common fields -/

/-- The configuration of the common fields. List parameters give the number of entries, `0` when
the list is not configured. -/
structure Common where
  nCellSets : Nat
  nCombos : Nat
  nBwpMax : Nat
  nTdra : Nat
  hopping : Bool
  dynamicCodebook : Bool
  twoSubCodebooks : Bool
  sriType : PortsType
  tpmiType : PortsType
  portsType : PortsType
  nSrs : Nat
  nSrsOffset : Nat
  csiRequestBits : Fin 7
  nAccess : Nat
  olpcBits : Fin 3
  priority : Bool
  minSchedulingOffset : Bool
  dormancyGroups : Nat
  adaptation : Bool
  skippingDurations : Nat
  searchSpaceGroups : Nat
  mgCancellation : Bool

/-- Identifier, cell set, scheduled cells, bandwidth part, time and frequency hopping. -/
@[req "REQ-38212-7.3.1.1.4-003" "REQ-38212-7.3.1.1.4-009" "REQ-38212-7.3.1.1.4-045"
  "REQ-38212-7.3.1.1.4-047"]
def Common.head (c : Common) : List Nat :=
  [1, clog c.nCellSets, clog c.nCombos, bwpBits c.nBwpMax, clog c.nTdra, flag c.hopping]

/-- The downlink assignment indices: 1 or 2 bits, then 0 or 2 bits. -/
@[req "REQ-38212-7.3.1.1.4-076" "REQ-38212-7.3.1.1.4-077" "REQ-38212-7.3.1.1.4-080"
  "REQ-38212-7.3.1.1.4-081"]
def Common.dai (c : Common) : List Nat :=
  [if c.dynamicCodebook then 2 else 1, if c.dynamicCodebook && c.twoSubCodebooks then 2 else 0]

/-- SRS request to the measurement gap cancellation. -/
@[req "REQ-38212-7.3.1.1.4-159" "REQ-38212-7.3.1.1.4-175" "REQ-38212-7.3.1.1.4-197"
  "REQ-38212-7.3.1.1.4-207"]
def Common.tail (c : Common) : List Nat :=
  [clog c.nSrs, clog c.nSrsOffset, c.csiRequestBits.val, 1, clog c.nAccess, c.olpcBits.val,
   flag c.priority, flag c.minSchedulingOffset, c.dormancyGroups,
   if c.adaptation then adaptationBits c.skippingDurations c.searchSpaceGroups else 0,
   flag c.mgCancellation]

/-- The beta offset indicator: present when some cell of the set has dynamic beta offsets. -/
@[req "REQ-38212-7.3.1.1.4-168" "REQ-38212-7.3.1.1.4-169" "REQ-38212-7.3.1.1.4-170"]
def betaBits (set : List CellBlock) : Nat := if set.any (·.dynamicBeta) then 2 else 0

/-- The DMRS sequence initialization: present when some cell of the set does not use transform
precoding. -/
@[req "REQ-38212-7.3.1.1.4-173"]
def dmrsInitBits (set : List CellBlock) : Nat :=
  if set.any (fun b => !b.transformPrecoding) then 1 else 0

theorem betaBits_eq_zero (set : List CellBlock) :
    betaBits set = 0 ↔ ∀ b ∈ set, b.dynamicBeta = false := by
  unfold betaBits
  split <;> simp_all [List.any_eq_true]

theorem dmrsInitBits_eq_zero (set : List CellBlock) :
    dmrsInitBits set = 0 ↔ ∀ b ∈ set, b.transformPrecoding = true := by
  unfold dmrsInitBits
  split <;> simp_all [List.any_eq_true]

/-- The information bits for the cells `scheduled` out of the cell set `set`. -/
@[req "REQ-38212-7.3.1.1.4-001" "REQ-38212-7.3.1.1.4-007"]
def size (c : Common) (set scheduled : List CellBlock) : Nat :=
  c.head.sum + c.dai.sum + c.tail.sum + betaBits set + dmrsInitBits set +
    (scheduled.map CellBlock.bits).sum + sharedBits c.sriType (·.sriBits) set scheduled +
    sharedBits c.tpmiType (·.precodingBits) set scheduled +
    sharedBits c.portsType (·.antennaBits) set scheduled

/-! ## Padding to the largest combination -/

/-- The payload size with a combo list: the size of the largest entry. -/
@[req "REQ-38212-7.3.1.1.4-208"]
def paddedSize (c : Common) (set : List CellBlock) (combos : List (List CellBlock)) : Nat :=
  (combos.map (size c set)).foldr max 0

theorem size_le_paddedSize (c : Common) (set : List CellBlock) (combos : List (List CellBlock))
    (s : List CellBlock) (h : s ∈ combos) : size c set s ≤ paddedSize c set combos :=
  le_foldr_max (List.mem_map_of_mem h)

theorem paddedSize_attained (c : Common) (set : List CellBlock) (combos : List (List CellBlock))
    (h : combos ≠ []) : ∃ s ∈ combos, size c set s = paddedSize c set combos :=
  List.mem_map.1 (foldr_max_mem _ (by simpa using h))

/-! ## Unscheduled cells -/

/-- Without a combo list, a cell is not scheduled when its frequency block `v` of `width` bits is
the marker of its allocation: zeros for type 0 and interlaced 30 kHz, ones for type 1 and
interlaced 15 kHz, either for dynamic switching. -/
@[req "REQ-38212-7.3.1.1.4-041" "REQ-38212-7.3.1.1.4-042" "REQ-38212-7.3.1.1.4-043"]
def cellUnscheduled (f : Frequency) (v : Nat) : Bool :=
  match f with
  | .contiguous a .. =>
    Dci13.cellUnscheduled a f.bits v
  | .interlaced is30kHz _ => if is30kHz then v == 0 else v == 2 ^ f.bits - 1

end FiveGLean.TS38212.Dci03
