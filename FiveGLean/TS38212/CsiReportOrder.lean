/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Data.List.Sort

/-!
# TS 38.212 clauses 6.3.1.1.2 and 6.3.2.1.2: the order of CSI reports in the UCI bit sequences

Tables 6.3.1.1.2-12 to -14 (PUCCH) and 6.3.2.1.2-6 and -7 (PUSCH). The reports are numbered from
1 in increasing order of priority value. A report is one segment, or two when it is of two parts:
CSI part 1 goes to the first bit sequence, and the second sequence holds first the wideband
segment (or group 0) of every report that has a part 2, then the subband segments (or groups 1
and 2). `CsiReportOrderRows.lean` (generated) compares the printed rows with these functions.
-/

namespace FiveGLean.TS38212.Csi.Order

/-- A segment of a UCI bit sequence, with the number of its CSI report. -/
inductive Segment where
  /-- A report that is not of two parts. -/
  | whole (report : Nat)
  | part1 (report : Nat)
  /-- CSI part 2 wideband, or CSI part 2 group 0. -/
  | part2Wideband (report : Nat)
  /-- CSI part 2 subband, or CSI part 2 groups 1 and 2. -/
  | part2Subband (report : Nat)
  deriving DecidableEq, Repr

/-- Table -12: no report is of two parts. -/
def onePartSequence (n : Nat) : List Segment := (List.range n).map fun i => .whole (i + 1)

/-- Tables -13 and 6.3.2.1.2-6: `twoPart` says, report by report, whether it is of two parts. -/
def firstSequence (twoPart : List Bool) : List Segment :=
  (List.range twoPart.length).map fun i =>
    if twoPart[i]? = some true then .part1 (i + 1) else .whole (i + 1)

/-- The numbers of the reports that have a CSI part 2. -/
def withPart2 (hasPart2 : List Bool) : List Nat :=
  ((List.range hasPart2.length).filter fun i => hasPart2[i]? == some true).map (· + 1)

/-- Tables -14 and 6.3.2.1.2-7. -/
def secondSequence (hasPart2 : List Bool) : List Segment :=
  (withPart2 hasPart2).map .part2Wideband ++ (withPart2 hasPart2).map .part2Subband

theorem onePart_get (n k : Nat) (h : k < n) : (onePartSequence n)[k]? = some (.whole (k + 1)) := by
  simp [onePartSequence, h]

theorem first_whole (r : List Bool) (k : Nat) (h : r[k]? = some false) :
    (firstSequence r)[k]? = some (.whole (k + 1)) := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [firstSequence, List.getElem?_map, List.getElem?_range hk, Option.map_some, h]
  rfl

theorem first_part1 (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    (firstSequence r)[k]? = some (.part1 (k + 1)) := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [firstSequence, List.getElem?_map, List.getElem?_range hk, Option.map_some, h]
  rfl

theorem mem_withPart2 (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    k + 1 ∈ withPart2 r := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [h]⟩, rfl⟩

/-- The wideband segment of a report is in the first half of the second sequence. -/
theorem wideband_in_first_half (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    Segment.part2Wideband (k + 1) ∈ (secondSequence r).take (withPart2 r).length := by
  rw [secondSequence, List.take_left' (List.length_map _)]
  exact List.mem_map_of_mem (mem_withPart2 r k h)

/-- The subband segment of a report comes after the wideband segments of all reports. -/
theorem subband_in_second_half (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    Segment.part2Subband (k + 1) ∈ (secondSequence r).drop (withPart2 r).length := by
  rw [secondSequence, List.drop_left' (List.length_map _)]
  exact List.mem_map_of_mem (mem_withPart2 r k h)

/-! ## Priority order (Clause 5.2.5 of TS 38.214) -/

/-- The reports in increasing order of their priority value. -/
@[req "REQ-38212-6.3.1.1.2-974" "REQ-38212-6.3.1.1.2-1001" "REQ-38212-6.3.2.1.2-1965"
  "REQ-38212-6.3.2.1.2-1998"]
def byPriority {α : Type} (priority : α → Nat) (reports : List α) : List α :=
  reports.insertionSort fun a b => priority a ≤ priority b

theorem byPriority_sorted {α : Type} (priority : α → Nat) (reports : List α) :
    (byPriority priority reports).Pairwise fun a b => priority a ≤ priority b := by
  have : IsTrans α fun a b => priority a ≤ priority b := ⟨fun _ _ _ => Nat.le_trans⟩
  have : Std.Total fun a b => priority a ≤ priority b := ⟨fun _ _ => Nat.le_total _ _⟩
  exact List.pairwise_insertionSort _ _

theorem byPriority_perm {α : Type} (priority : α → Nat) (reports : List α) :
    (byPriority priority reports).Perm reports :=
  List.perm_insertionSort _ _

/-! ## Short sequences -/

/-- A UCI bit sequence shorter than 3 bits is filled with zeros. -/
@[req "REQ-38212-6.3.1.1.2-952"]
def padToThree (bits : List Bool) : List Bool := bits ++ List.replicate (3 - bits.length) false

theorem padToThree_length (bits : List Bool) : (padToThree bits).length = max bits.length 3 := by
  simp only [padToThree, List.length_append, List.length_replicate]
  omega

end FiveGLean.TS38212.Csi.Order
