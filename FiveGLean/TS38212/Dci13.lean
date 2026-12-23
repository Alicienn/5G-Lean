/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Dci12

/-!
# TS 38.212 clause 7.3.1.2.4: the multi-cell downlink DCI format 1_3

Format 1_3 schedules several cells at once: some fields are common, the others are a sequence of
blocks, one per scheduled cell. Theorems: the payload padded to the largest entry of the combo
list holds every entry, a cell is marked unscheduled by a value that is never a type 1
allocation, and the shared antenna port field (type 1A) is never wider than one block per cell
(type 2) over the same cells.

Not covered here: the fields reinterpreted for SCell dormancy and the deactivated SCell rules.
-/

namespace FiveGLean.TS38212.Dci13

open FiveGLean.TS38212.Fallback (clog fdraBits allOnes_not_allocation)
open FiveGLean.TS38212.Multicast (Allocation)
open FiveGLean.TS38212.Dci11 (bwpBits flag)
open FiveGLean.TS38212.Dci12 (freqBits adaptationBits)

/-! ## The block of one scheduled cell -/

/-- The configuration of one cell that the width of its blocks depends on. -/
structure CellBlock where
  alloc : Allocation
  nRB : Nat
  start : Nat
  granularity : Nat
  nRBG : Nat
  /-- Largest number of PDSCHs of an entry (`1` without multi-PDSCH scheduling). -/
  maxPdsch : Nat
  rvBits : Fin 3
  twoCodewords : Bool
  harqBits : Fin 6
  antennaBits : Nat

/-- The frequency domain resource assignment block. -/
@[req "REQ-38212-7.3.1.2.4-018" "REQ-38212-7.3.1.2.4-022" "REQ-38212-7.3.1.2.4-025"
  "REQ-38212-7.3.1.2.4-026"]
def CellBlock.freq (b : CellBlock) : Nat := freqBits b.alloc b.nRB b.start b.granularity b.nRBG

/-- One new data indicator bit per schedulable PDSCH. -/
@[req "REQ-38212-7.3.1.2.4-060" "REQ-38212-7.3.1.2.4-062" "REQ-38212-7.3.1.2.4-082"
  "REQ-38212-7.3.1.2.4-084"]
def CellBlock.ndi (b : CellBlock) : Nat := max 1 b.maxPdsch

/-- `m_A × m_B` redundancy version bits. -/
@[req "REQ-38212-7.3.1.2.4-064" "REQ-38212-7.3.1.2.4-067" "REQ-38212-7.3.1.2.4-071"
  "REQ-38212-7.3.1.2.4-089"]
def CellBlock.rv (b : CellBlock) : Nat := b.ndi * b.rvBits.val

/-- MCS, new data indicator and redundancy version of one transport block. -/
@[req "REQ-38212-7.3.1.2.4-056" "REQ-38212-7.3.1.2.4-058" "REQ-38212-7.3.1.2.4-080"]
def CellBlock.transportBlock (b : CellBlock) : Nat := 5 + b.ndi + b.rv

/-- All blocks of a cell; the second transport block only for cells with two codewords. -/
@[req "REQ-38212-7.3.1.2.4-054" "REQ-38212-7.3.1.2.4-075" "REQ-38212-7.3.1.2.4-099"
  "REQ-38212-7.3.1.2.4-101"]
def CellBlock.bits (b : CellBlock) : Nat :=
  b.freq + b.transportBlock + (if b.twoCodewords then b.transportBlock else 0) + b.harqBits.val

/-! ## Antenna ports -/

/-- `antennaPortsDCI1-3`. -/
inductive PortsType
  | type1a | type2
  deriving Repr, DecidableEq

/-- The antenna port field: with type 1A one field wide enough for every cell of the set, with
type 2 one block per scheduled cell. -/
@[req "REQ-38212-7.3.1.2.4-124" "REQ-38212-7.3.1.2.4-127" "REQ-38212-7.3.1.2.4-130"]
def portBits (t : PortsType) (set scheduled : List CellBlock) : Nat :=
  match t with
  | .type1a => (set.map (·.antennaBits)).foldr max 0
  | .type2 => (scheduled.map (·.antennaBits)).sum

theorem foldr_max_le_sum (l : List Nat) : l.foldr max 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.sum_cons]
    omega

/-- Over the same cells the shared field is never wider than the blocks. -/
theorem portBits_type1a_le (cells : List CellBlock) :
    portBits .type1a cells cells ≤ portBits .type2 cells cells :=
  foldr_max_le_sum _

/-! ## Common fields -/

/-- The configuration of the common fields. List parameters give the number of entries, `0` when
the list is not configured. -/
structure Common where
  nCellSets : Nat
  nCombos : Nat
  nBwpMax : Nat
  nTdra : Nat
  vrb : Bool
  bundling : Bool
  nRateMatch : Nat
  nZp : Nat
  dynamicCodebook : Bool
  nHarqTimings : Nat
  oneShot : Bool
  nEnhType3 : Nat
  harqRetx : Bool
  portsType : PortsType
  nTci : Nat
  nSrs : Nat
  nSrsOffset : Nat
  priority : Bool
  nAccess : Nat
  minSchedulingOffset : Bool
  dormancyGroups : Nat
  adaptation : Bool
  skippingDurations : Nat
  searchSpaceGroups : Nat
  pucchCell : Bool
  mgCancellation : Bool

/-- Identifier, cell set, scheduled cells and bandwidth part. -/
@[req "REQ-38212-7.3.1.2.4-003" "REQ-38212-7.3.1.2.4-006" "REQ-38212-7.3.1.2.4-009"
  "REQ-38212-7.3.1.2.4-008"]
def Common.head (c : Common) : List Nat := [1, clog c.nCellSets, clog c.nCombos, bwpBits c.nBwpMax]

/-- Time domain resource assignment to the ZP CSI-RS trigger. -/
@[req "REQ-38212-7.3.1.2.4-033" "REQ-38212-7.3.1.2.4-035" "REQ-38212-7.3.1.2.4-044"
  "REQ-38212-7.3.1.2.4-049"]
def Common.schedule (c : Common) : List Nat :=
  [clog c.nTdra, flag c.vrb, flag c.bundling, clog c.nRateMatch, clog c.nZp]

/-- Downlink assignment index, power command, PUCCH fields and HARQ-ACK codebook control. -/
@[req "REQ-38212-7.3.1.2.4-103" "REQ-38212-7.3.1.2.4-107" "REQ-38212-7.3.1.2.4-108"
  "REQ-38212-7.3.1.2.4-109"]
def Common.feedback (c : Common) : List Nat :=
  [if c.dynamicCodebook then 4 else 0, 2, 3, clog c.nHarqTimings, flag c.oneShot,
   clog c.nEnhType3, flag c.harqRetx]

/-- TCI to the measurement gap cancellation. -/
@[req "REQ-38212-7.3.1.2.4-135" "REQ-38212-7.3.1.2.4-158" "REQ-38212-7.3.1.2.4-169"
  "REQ-38212-7.3.1.2.4-190"]
def Common.tail (c : Common) : List Nat :=
  [clog c.nTci, clog c.nSrs, clog c.nSrsOffset, 1, flag c.priority, clog c.nAccess,
   flag c.minSchedulingOffset, c.dormancyGroups,
   if c.adaptation then adaptationBits c.skippingDurations c.searchSpaceGroups else 0,
   flag c.pucchCell, flag c.mgCancellation]

def Common.bits (c : Common) : Nat :=
  c.head.sum + c.schedule.sum + c.feedback.sum + c.tail.sum

/-- The information bits for the cells `scheduled` out of the cell set `set`. -/
@[req "REQ-38212-7.3.1.2.4-001" "REQ-38212-7.3.1.2.4-007"]
def size (c : Common) (set scheduled : List CellBlock) : Nat :=
  c.bits + (scheduled.map CellBlock.bits).sum + portBits c.portsType set scheduled

/-- Scheduling one more cell adds its blocks, and its antenna port block with type 2. -/
theorem size_cons (c : Common) (set scheduled : List CellBlock) (b : CellBlock) :
    size c set (b :: scheduled) =
      size c set scheduled + b.bits + (if c.portsType = .type2 then b.antennaBits else 0) := by
  unfold size portBits
  cases c.portsType <;>
    simp only [List.map_cons, List.sum_cons, reduceCtorEq, ite_true, ite_false] <;> omega

/-! ## Padding to the largest combination -/

/-- The payload size with a combo list: the size of the largest entry. -/
@[req "REQ-38212-7.3.1.2.4-191"]
def paddedSize (c : Common) (set : List CellBlock) (combos : List (List CellBlock)) : Nat :=
  (combos.map (size c set)).foldr max 0

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · omega
    · have := ih h'
      omega

theorem foldr_max_mem (l : List Nat) (h : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      have := ih (by simp)
      simp only [List.foldr_cons] at this ⊢
      rcases Nat.le_total y (max z (zs.foldr max 0)) with hle | hle
      · rw [Nat.max_eq_right hle]
        exact List.mem_cons_of_mem _ this
      · rw [Nat.max_eq_left hle]
        exact List.mem_cons_self

/-- Every entry of the combo list fits the padded payload. -/
theorem size_le_paddedSize (c : Common) (set : List CellBlock) (combos : List (List CellBlock))
    (s : List CellBlock) (h : s ∈ combos) : size c set s ≤ paddedSize c set combos :=
  le_foldr_max (List.mem_map_of_mem h)

/-- No more zeros than needed are appended: some entry fills the payload exactly. -/
theorem paddedSize_attained (c : Common) (set : List CellBlock) (combos : List (List CellBlock))
    (h : combos ≠ []) : ∃ s ∈ combos, size c set s = paddedSize c set combos :=
  List.mem_map.1 (foldr_max_mem _ (by simpa using h))

/-! ## Unscheduled cells -/

/-- Without a combo list, a cell is not scheduled when its frequency block `v` is all zeros
(type 0), all ones (type 1), or either (dynamic switching). -/
@[req "REQ-38212-7.3.1.2.4-029" "REQ-38212-7.3.1.2.4-030" "REQ-38212-7.3.1.2.4-031"]
def cellUnscheduled (a : Allocation) (width v : Nat) : Bool :=
  match a with
  | .type0 => v == 0
  | .type1 => v == 2 ^ width - 1
  | .dynamicSwitch => v == 0 || v == 2 ^ width - 1

/-- The type 1 marker is never an allocation: it is not below the number `N(N+1)/2` of type 1
allocations. -/
theorem unscheduled_not_allocation (n v : Nat) (h : 2 ≤ n)
    (hv : cellUnscheduled .type1 (fdraBits n) v = true) : n * (n + 1) / 2 ≤ v := by
  have := allOnes_not_allocation n h
  simp only [cellUnscheduled, beq_iff_eq] at hv
  omega

end FiveGLean.TS38212.Dci13
