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

/-- Whether or not it is of two parts, report `#(k + 1)` is at position `k` of the first
sequence: as its CSI part 1, or as the whole report. -/
theorem first_get (r : List Bool) (k : Nat) (h : k < r.length) :
    (firstSequence r)[k]? =
      some (if r[k]? = some true then .part1 (k + 1) else .whole (k + 1)) := by
  rw [firstSequence, List.getElem?_map, List.getElem?_range h, Option.map_some]

theorem mem_withPart2 (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    k + 1 ∈ withPart2 r := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [h]⟩, rfl⟩

/-- Report `#(k + 1)` comes, among the reports that have a part 2, after those with a lower
number. -/
theorem withPart2_rank (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    (withPart2 r)[(withPart2 (r.take k)).length]? = some (k + 1) := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  have htake : withPart2 (r.take k) =
      ((List.range k).filter fun i => r[i]? == some true).map (· + 1) := by
    rw [withPart2, List.length_take_of_le (Nat.le_of_lt hk)]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.getElem?_take_of_lt (List.mem_range.mp hi)]
  have hsplit : r.length = k + ((r.length - k - 1) + 1) := by omega
  rw [htake, withPart2, hsplit, List.range_add, List.filter_append, List.map_append,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.range_succ_eq_map]
  simp [h]

theorem length_withPart2_take_lt (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    (withPart2 (r.take k)).length < (withPart2 r).length :=
  (List.getElem?_eq_some_iff.mp (withPart2_rank r k h)).1

/-- The wideband segments are first in the second sequence, in the order of the report numbers. -/
theorem wideband_position (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    (secondSequence r)[(withPart2 (r.take k)).length]? = some (.part2Wideband (k + 1)) := by
  rw [secondSequence, List.getElem?_append_left (by
      rw [List.length_map]; exact length_withPart2_take_lt r k h),
    List.getElem?_map, withPart2_rank r k h]
  rfl

/-- The subband segments come after the wideband segments of all reports, in the same order. -/
theorem subband_position (r : List Bool) (k : Nat) (h : r[k]? = some true) :
    (secondSequence r)[(withPart2 r).length + (withPart2 (r.take k)).length]? =
      some (.part2Subband (k + 1)) := by
  rw [secondSequence, List.getElem?_append_right (by
      rw [List.length_map]; exact Nat.le_add_right _ _),
    List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, withPart2_rank r k h]
  rfl

/-! ## CSI part 2 made of groups -/

/-- What a segment of the second UCI bit sequence holds: CSI part 2 of a report is made of
wideband and subband information, or of group 0 and groups 1 and 2. -/
inductive Part2Content where
  | wideband
  | group0
  | subband
  | groups1And2
  deriving DecidableEq, Repr

/-- Table 6.3.2.1.2-7 with the content of each segment and the number of its CSI report:
`grouped n` says whether CSI part 2 of report `#n` is made of groups. -/
def secondContents (grouped : Nat → Bool) (hasPart2 : List Bool) : List (Part2Content × Nat) :=
  (withPart2 hasPart2).map (fun n => (if grouped n then .group0 else .wideband, n)) ++
    (withPart2 hasPart2).map (fun n => (if grouped n then .groups1And2 else .subband, n))

/-- Group 0 of a report is where the wideband segment of CSI part 2 goes. -/
theorem group0_position (grouped : Nat → Bool) (r : List Bool) (k : Nat) (h : r[k]? = some true)
    (hg : grouped (k + 1) = true) :
    (secondContents grouped r)[(withPart2 (r.take k)).length]? = some (.group0, k + 1) := by
  rw [secondContents, List.getElem?_append_left (by
      rw [List.length_map]; exact length_withPart2_take_lt r k h),
    List.getElem?_map, withPart2_rank r k h]
  simp [hg]

/-- Groups 1 and 2 of a report are where the subband segment of CSI part 2 goes. -/
theorem groups_position (grouped : Nat → Bool) (r : List Bool) (k : Nat) (h : r[k]? = some true)
    (hg : grouped (k + 1) = true) :
    (secondContents grouped r)[(withPart2 r).length + (withPart2 (r.take k)).length]? =
      some (.groups1And2, k + 1) := by
  rw [secondContents, List.getElem?_append_right (by
      rw [List.length_map]; exact Nat.le_add_right _ _),
    List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, withPart2_rank r k h]
  simp [hg]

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
