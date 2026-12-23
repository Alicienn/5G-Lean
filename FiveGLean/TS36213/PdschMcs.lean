/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PdschSchemes
import FiveGLean.TS36213.TbsTable

/-!
# TS 36.213 clause 7.1.7: modulation order and transport block size

The four MCS tables, which table a UE uses, the transport block size index with its
alternative rows, the column indicator of the transport block size table, the BL/CE tables and
the redundancy version.
-/

namespace FiveGLean.TS36213.Pdsch

open Tbs

/-! ### MCS tables (clause 7.1.7.1) -/

/-- One row of an MCS table: modulation order, modulation order for a PDSCH sent only in the
second slot, and the transport block size index; reserved rows have no index. -/
structure McsRow where
  qm : Nat
  qmSecondSlot : Nat
  tbsIndex : Option Nat
deriving DecidableEq, Repr

private def rows (q q' : Nat) (itbs : List Nat) : List McsRow :=
  itbs.map (⟨q, q', some ·⟩)

private def reserved (qs : List Nat) : List McsRow := qs.map fun q => ⟨q, q, none⟩

/-- Table 7.1.7.1-1. -/
def mcsTable1 : List McsRow :=
  rows 2 2 (List.range' 0 5) ++ rows 2 4 (List.range' 5 5) ++ rows 4 6 (List.range' 9 7)
    ++ rows 6 6 (List.range' 15 12) ++ reserved [2, 4, 6]

/-- Table 7.1.7.1-1A, used for 256QAM. -/
def mcsTable1A : List McsRow :=
  rows 2 2 [0, 2, 4] ++ rows 2 4 [6, 8] ++ rows 4 6 [10, 11, 12, 13, 14] ++ rows 4 8 [15]
    ++ rows 6 8 [16, 17, 18, 19, 20, 21, 22, 23, 24]
    ++ rows 8 8 [25, 27, 28, 29, 30, 31, 32, 33] ++ reserved [2, 4, 6, 8]

/-- Table 7.1.7.1-1B, used for 1024QAM. -/
def mcsTable1B : List McsRow :=
  rows 2 2 [0, 2, 4] ++ rows 2 4 [6, 8] ++ rows 4 6 [11, 13] ++ rows 4 8 [15]
    ++ rows 6 8 [16, 18, 20, 21, 22, 23, 24] ++ rows 8 8 [25, 27, 28, 29, 30, 31, 32, 33]
    ++ rows 10 10 [34, 35, 36, 37] ++ reserved [2, 4, 6, 8, 10]

/-- Table 7.1.7.1-1C, used with `altMCS-Table`. -/
def mcsTable1C : List McsRow :=
  rows 2 2 (List.range' 0 5) ++ rows 2 4 (List.range' 5 5) ++ rows 4 6 (List.range' 9 7)
    ++ rows 6 6 (List.range' 15 11) ++ rows 6 6 [27, 28]
    ++ rows 8 8 [25, 27, 28, 29, 30, 31, 32, 33, 33] ++ rows 10 10 [34, 35, 36, 37, 37]
    ++ rows 2 2 [0, 2] ++ rows 4 6 [9, 11, 13] ++ rows 6 6 [15, 17, 19, 21]
    ++ rows 8 8 [25, 28, 30, 32] ++ rows 10 10 [34, 36] ++ reserved [2, 4, 6, 8, 10]

/-- The tables have the number of rows their MCS field width allows. -/
theorem mcsTable_lengths : mcsTable1.length = 32 ∧ mcsTable1A.length = 32 ∧
    mcsTable1B.length = 32 ∧ mcsTable1C.length = 64 := by
  decide

/-- A PDSCH sent only in the second slot never uses a lower modulation order for the same MCS
index. -/
theorem secondSlot_order_ge : (mcsTable1 ++ mcsTable1A ++ mcsTable1B ++ mcsTable1C).all
    (fun r => r.qm ≤ r.qmSecondSlot) = true := by
  decide

/-! ### Table selection -/

/-- RNTI classes that select a rule. -/
inductive PdschRnti where
  | pRaSi
  | sc
  | cRnti
  | sps
  | other
deriving DecidableEq, Repr

/-- The higher layer configuration that steers the MCS rules. -/
structure McsConfig where
  altMcs : Bool := false
  altCqi256 : Bool := false
  altCqi256Stti : Bool := false
  altCqi1024 : Bool := false
  altCqi1024Stti : Bool := false
  a26 : Bool := false
  a33 : Bool := false
  b33 : Bool := false
  a37 : Bool := false
  a33Stti : Bool := false
  b33Stti : Bool := false
  a37Stti : Bool := false

/-- DCI formats 1, 1B, 1D and 2x, the unicast formats other than 1A. -/
def isUnicastDl (f : DlFormat) : Bool :=
  f == .f1 || f == .f1B || f == .f1D || f == .f2 || f == .f2A || f == .f2B || f == .f2C
    || f == .f2D

/-- The slot and subslot formats 7-1A to 7-1G. -/
def isSlotFormat (f : DlFormat) : Bool :=
  f == .f7_1A || f == .f7_1B || f == .f7_1C || f == .f7_1D || f == .f7_1E || f == .f7_1F
    || f == .f7_1G

/-- The four MCS tables. -/
inductive McsTableId where
  | t1
  | t1A
  | t1B
  | t1C
deriving DecidableEq, Repr

/-- The MCS table a UE uses, in the order of clause 7.1.7.1. The list of formats for
`altCQI-Table-STTI` there omits 7-1D, which clause 7.1.7.2 includes: 7-1D is taken with the
others. -- see AMB-3621307 -/
def mcsTableFor (c : McsConfig) (r : PdschRnti) (f : DlFormat) : McsTableId :=
  if c.altMcs && isUnicastDl f && r == .cRnti then .t1C
  else if c.altCqi1024 && isUnicastDl f && r == .cRnti then .t1B
  else if c.altCqi1024Stti && isSlotFormat f && (r == .cRnti || r == .sps) then .t1B
  else if c.altCqi256 && isUnicastDl f && r == .cRnti then .t1A
  else if c.altCqi256Stti && isSlotFormat f && r == .cRnti then .t1A
  else .t1

/-- With `altMCS-Table`, a C-RNTI unicast format other than 1A uses Table 7.1.7.1-1C. -/
@[req "REQ-36213-7.1.7.1-002" "REQ-36213-7.1.7.1-003" "REQ-36213-7.1.7.2-004"]
theorem mcsTableFor_altMcs (c : McsConfig) (f : DlFormat) (hc : c.altMcs = true)
    (hf : isUnicastDl f = true) : mcsTableFor c .cRnti f = .t1C := by
  simp [mcsTableFor, hc, hf]

/-- With the 1024QAM table and not `altMCS-Table`, those formats use Table 7.1.7.1-1B. -/
@[req "REQ-36213-7.1.7.1-004" "REQ-36213-7.1.7.1-005" "REQ-36213-7.1.7.2-013"]
theorem mcsTableFor_1024 (c : McsConfig) (f : DlFormat) (ha : c.altMcs = false)
    (hc : c.altCqi1024 = true) (hf : isUnicastDl f = true) : mcsTableFor c .cRnti f = .t1B := by
  simp [mcsTableFor, ha, hc, hf]

/-- With the 1024QAM short TTI table, the slot formats of C-RNTI and SPS C-RNTI use Table
7.1.7.1-1B. -/
@[req "REQ-36213-7.1.7.1-006" "REQ-36213-7.1.7.2-015"]
theorem mcsTableFor_1024Stti (c : McsConfig) (r : PdschRnti) (f : DlFormat)
    (hc : c.altCqi1024Stti = true) (hf : isSlotFormat f = true) (hr : r = .cRnti ∨ r = .sps) :
    mcsTableFor c r f = .t1B := by
  have hu : isUnicastDl f = false := by cases f <;> simp_all [isSlotFormat, isUnicastDl]
  rcases hr with rfl | rfl <;> simp [mcsTableFor, hu, hc, hf]

/-- With the 256QAM table and neither of the two above, C-RNTI unicast formats use Table
7.1.7.1-1A. -/
@[req "REQ-36213-7.1.7.1-007" "REQ-36213-7.1.7.1-008" "REQ-36213-7.1.7.2-007"]
theorem mcsTableFor_256 (c : McsConfig) (f : DlFormat) (ha : c.altMcs = false)
    (hb : c.altCqi1024 = false) (hc : c.altCqi256 = true) (hf : isUnicastDl f = true) :
    mcsTableFor c .cRnti f = .t1A := by
  have hs : isSlotFormat f = false := by cases f <;> simp_all [isSlotFormat, isUnicastDl]
  simp [mcsTableFor, ha, hb, hc, hf, hs]

/-- With the 256QAM short TTI table and not the 1024QAM one, C-RNTI slot formats use Table
7.1.7.1-1A. -/
@[req "REQ-36213-7.1.7.1-009" "REQ-36213-7.1.7.2-010"]
theorem mcsTableFor_256Stti (c : McsConfig) (f : DlFormat) (hb : c.altCqi1024Stti = false)
    (hc : c.altCqi256Stti = true) (hf : isSlotFormat f = true) :
    mcsTableFor c .cRnti f = .t1A := by
  have hu : isUnicastDl f = false := by cases f <;> simp_all [isSlotFormat, isUnicastDl]
  simp [mcsTableFor, hu, hb, hc, hf]

/-- Format 1A and, without the 1024QAM short TTI table, semi-persistent scheduling use Table
7.1.7.1-1. -/
@[req "REQ-36213-7.1.7.2-005" "REQ-36213-7.1.7.2-008" "REQ-36213-7.1.7.2-011"]
theorem mcsTableFor_1A_sps (c : McsConfig) (r : PdschRnti) (f : DlFormat) :
    mcsTableFor c r .f1A = .t1 ∧ (c.altCqi1024Stti = false → mcsTableFor c .sps f = .t1) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [mcsTableFor, isUnicastDl, isSlotFormat]
  · simp [mcsTableFor, h]

/-- Without any of the optional parameters, as for a BL/CE UE, the basic table is used. -/
@[req "REQ-36213-7.1.7.1-010" "REQ-36213-7.1.7.1-011" "REQ-36213-7.1.7.2-018"
  "REQ-36213-7.1.7.2-019"]
theorem mcsTableFor_default (r : PdschRnti) (f : DlFormat) : mcsTableFor {} r f = .t1 := by
  simp [mcsTableFor]

/-- The rows of a table. -/
def mcsRows : McsTableId → List McsRow
  | .t1 => mcsTable1
  | .t1A => mcsTable1A
  | .t1B => mcsTable1B
  | .t1C => mcsTable1C

/-- `Q_m`: 2 for paging, random access, system information and SC-RNTI, for DCI format 6-1B,
SystemInformationBlockType1-BR, BL/CE SI messages and repeated CEModeA PUSCH enhancement;
otherwise the value of the table row, in the second slot column when only the second slot is
used. -/
@[req "REQ-36213-7.1.7.1-001"]
def modulationOrder (forcedQpsk secondSlotOnly : Bool) (t : McsTableId) (imcs : Nat) :
    Option Nat :=
  if forcedQpsk then some 2
  else (mcsRows t)[imcs]?.map fun r => if secondSlotOnly then r.qmSecondSlot else r.qm

/-- Every modulation order of an MCS index is 2, 4, 6, 8 or 10. -/
theorem modulationOrder_values (s : Bool) (t : McsTableId) (i q : Nat)
    (h : modulationOrder false s t i = some q) : q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10 := by
  have all : ∀ t : McsTableId, (mcsRows t).all (fun r =>
      (r.qm == 2 || r.qm == 4 || r.qm == 6 || r.qm == 8 || r.qm == 10) &&
      (r.qmSecondSlot == 2 || r.qmSecondSlot == 4 || r.qmSecondSlot == 6 ||
        r.qmSecondSlot == 8 || r.qmSecondSlot == 10)) = true := by
    intro t; cases t <;> decide
  simp only [modulationOrder, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have := List.all_eq_true.mp (all t) r (List.mem_of_getElem? hr)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  split <;> omega

/-! ### Transport block size index (clause 7.1.7.2) -/

/-- Which alternative row of the transport block size table an MCS index uses. -/
def alternative (c : McsConfig) (t : McsTableId) (f : DlFormat) (imcs : Nat) : TbsAlt :=
  let f2 := f == .f2C || f == .f2D
  let f1 := f == .f1 || f == .f1B || f == .f2 || f == .f2A
  let s1 := f == .f7_1F || f == .f7_1G
  let s2 := f == .f7_1B || f == .f7_1C || f == .f7_1D
  match t, imcs with
  | .t1, 28 => if f2 && c.a26 then .a else .plain
  | .t1A, 27 =>
    if f2 && c.a33 then .a else if f1 && c.b33 then .b
    else if s1 && c.a33Stti then .a else if s2 && c.b33Stti then .b else .plain
  | .t1B, 22 =>
    if f2 && c.a33 then .a else if f1 && c.b33 then .b
    else if s1 && c.a33Stti then .a else if s2 && c.b33Stti then .b else .plain
  | .t1B, 26 => if (!isSlotFormat f && c.a37) || (s1 && c.a37Stti) then .a else .plain
  | .t1C, 37 => .a
  | .t1C, 38 => if f1 && c.b33 then .b else .plain
  | .t1C, 42 => .a
  | _, _ => .plain

/-- The transport block size index of an MCS index in a table; `none` for reserved MCS indices,
whose transport block size comes from an earlier assignment. -/
def tbsIndexOf (c : McsConfig) (t : McsTableId) (f : DlFormat) (imcs : Nat) :
    Option TbsIndex :=
  ((mcsRows t)[imcs]?.bind (·.tbsIndex)).map (⟨·, alternative c t f imcs⟩)

/-- Every index given by an MCS row has a row in the transport block size table. -/
theorem mcs_rows_in_tbsTable :
    (mcsTable1 ++ mcsTable1A ++ mcsTable1B ++ mcsTable1C).all
      (fun r => (r.tbsIndex.map fun i => (tbsRow ⟨i, .plain⟩).isSome).getD true) = true := by
  decide +kernel

/-- The indices that system information, paging and random access use: for DCI formats 1A and
6-1A the index is the MCS index, up to 26. -/
@[req "REQ-36213-7.1.7.2-001"]
def commonTbsIndex (imcs : Nat) : Option TbsIndex :=
  if imcs ≤ 26 then some ⟨imcs, .plain⟩ else none

/-- Each such index has a row in the table. -/
theorem commonTbsIndex_row : ∀ i < 27, ((commonTbsIndex i).bind tbsRow).isSome = true := by
  decide +kernel

/-- Table 7.1.7.2.3-1, for DCI formats 1C and 6-2 and for SC-RNTI. -/
def tbsTable1C : List Nat :=
  [40, 56, 72, 120, 136, 144, 176, 208, 224, 256, 280, 296, 328, 336, 392, 488, 552, 600, 632,
    696, 776, 840, 904, 1000, 1064, 1128, 1224, 1288, 1384, 1480, 1608, 1736]

/-- The size for DCI format 1C, 6-2 or SC-RNTI: the index is the MCS index. -/
@[req "REQ-36213-7.1.7.2-002" "REQ-36213-7.1.7.2-003"]
def tbs1C (imcs : Nat) : Option Nat := tbsTable1C[imcs]?

/-- The table has one increasing size for each of the 32 indices, all whole bytes. -/
theorem tbsTable1C_increasing : tbsTable1C.length = 32 ∧
    tbsTable1C.Pairwise (· < ·) ∧ tbsTable1C.all (· % 8 == 0) = true := by
  decide

/-- A transport block of DCI formats 2 to 2D is disabled when its MCS is 0 and its redundancy
version is 1. -/
def transportBlockDisabled (imcs rv : Nat) : Bool := imcs == 0 && rv == 1

/-! ### Sizes taken from an earlier assignment -/

/-- The bounds on the indices of the earlier assignments that reserved MCS indices refer to:
first for the latest DCI of the same transport block, then for the semi-persistent one. -/
inductive Branch where
  | sps256
  | spsStti256
  | sps1024
  | unicast1024
  | stti1024
  | mpdcch
  | unicastDefault
deriving DecidableEq, Repr

/-- The bounds of each branch of clause 7.1.7.2; `mpdcch` and `unicastDefault` bound the MCS
index, the others the transport block size index. -/
def Branch.bounds : Branch → Nat × Nat
  | .sps256 => (33, 26)
  | .spsStti256 => (33, 26)
  | .sps1024 => (37, 26)
  | .unicast1024 => (37, 37)
  | .stti1024 => (37, 37)
  | .mpdcch => (28, 28)
  | .unicastDefault => (28, 28)

/-- The size of a transport block with a reserved MCS index: that of the latest control
channel for the block with an index in range, else that of the latest semi-persistent
assignment with an index in range. -/
@[req "REQ-36213-7.1.7.2-006" "REQ-36213-7.1.7.2-009" "REQ-36213-7.1.7.2-012"
  "REQ-36213-7.1.7.2-014"]
def earlierTbs (b : Branch) (latestDci sps : Option (Nat × Nat)) : Option Nat :=
  match latestDci.filter (·.1 ≤ b.bounds.1) with
  | some a => some a.2
  | none => (sps.filter (·.1 ≤ b.bounds.2)).map (·.2)

/-- The bounds of the SPDCCH, MPDCCH and default branches. -/
@[req "REQ-36213-7.1.7.2-016" "REQ-36213-7.1.7.2-017" "REQ-36213-7.1.7.2-020"]
theorem Branch.bounds_short : Branch.stti1024.bounds = (37, 37) ∧
    Branch.mpdcch.bounds = (28, 28) ∧ Branch.unicastDefault.bounds = (28, 28) := by
  decide

/-- The size found comes from one of the two earlier assignments. -/
theorem earlierTbs_source (b : Branch) (d s : Option (Nat × Nat)) (t : Nat)
    (h : earlierTbs b d s = some t) : (∃ i, d = some (i, t)) ∨ (∃ i, s = some (i, t)) := by
  unfold earlierTbs at h
  split at h
  · rename_i a ha
    refine Or.inl ⟨a.1, ?_⟩
    rw [(Option.filter_eq_some_iff.mp ha).1]
    simp only [Option.some.injEq] at h
    rw [← h]
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a.1, (Option.filter_eq_some_iff.mp ha).1⟩

/-- What the physical layer hands to higher layers. -/
structure TbReport where
  ndi : Bool
  harqProcess : Nat
  size : Nat

/-- The NDI and HARQ process of the control channel go up with the transport block size. -/
@[req "REQ-36213-7.1.7.2-021"]
def report (ndi : Bool) (harq size : Nat) : TbReport := { ndi, harqProcess := harq, size }

/-! ### Width of the MCS field (clause 7.1.7) -/

/-- Which DCI a PDSCH assignment uses, for the width of its MCS field. -/
inductive McsDci where
  | f6_1A (extended : Bool) (multiTbOfFourOrSix : Bool)
  | f6_1B
  | f6_2
  | other (bits : Nat)

/-- The width of the MCS field a UE reads first: for format 6-1A, 5 bits with 64QAM configured
in the UE-specific search space without repetition unless 4 or 6 transport blocks are
scheduled, else 4; 3 bits for 6-2, 4 for 6-1B, and the 5 or 6 bits of the other formats. -/
@[req "REQ-36213-7.1.7-001"]
def mcsFieldBits : McsDci → Nat
  | .f6_1A true false => 5
  | .f6_1A _ _ => 4
  | .f6_1B => 4
  | .f6_2 => 3
  | .other b => b

/-- The values of a 4-bit MCS field of format 6-1A stay within the 15 that may be indicated. -/
theorem mcsFieldBits_6_1A_narrow (e m : Bool) (h : ¬ (e = true ∧ m = false)) :
    2 ^ mcsFieldBits (.f6_1A e m) - 1 = 15 := by
  cases e <;> cases m <;> simp_all [mcsFieldBits]

/-! ### Column indicator (clause 7.1.7) -/

/-- The share of the allocation that counts for a transport block in DwPTS: 3/8 for special
subframe configurations 9 and 10 with normal CP and 7 with extended CP, 3/4 for the others, and
the whole allocation outside DwPTS. -/
def dwptsShare (dwpts : Bool) (normalCp : Bool) (config : Nat) : Nat × Nat :=
  if !dwpts then (1, 1)
  else if (normalCp && (config == 9 || config == 10)) || (!normalCp && config == 7) then (3, 8)
  else (3, 4)

/-- The column `N_PRB` of the transport block size table: the allocated blocks `n` scaled by
the DwPTS share and by `altMCS-Table-scaling` `alpha = a / b`, at least 1. -/
def columnIndicator (n : Nat) (share alpha : Nat × Nat) : Nat :=
  max (n * share.1 * alpha.1 / (share.2 * alpha.2)) 1

/-- `altMCS-Table-scaling` applies to MCS indices 44 to 58 only. -/
def alphaFor (imcs : Nat) (scaling : Nat × Nat) : Nat × Nat :=
  if 44 ≤ imcs ∧ imcs ≤ 58 then scaling else (1, 1)

/-- The column never exceeds the number of allocated blocks, for shares and scalings of at
most 1. -/
theorem columnIndicator_le (n : Nat) (s a : Nat × Nat) (hs : s.1 ≤ s.2) (ha : a.1 ≤ a.2)
    (hn : 1 ≤ n) : 1 ≤ columnIndicator n s a ∧ columnIndicator n s a ≤ n := by
  unfold columnIndicator
  refine ⟨Nat.le_max_right _ _, Nat.max_le.mpr ⟨?_, hn⟩⟩
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc, Nat.mul_comm (s.2 * a.2)]
  exact Nat.mul_le_mul_left n (Nat.mul_le_mul hs ha)

/-- Outside DwPTS and without scaling the column is the number of allocated blocks. -/
theorem columnIndicator_plain (n : Nat) (hn : 1 ≤ n) :
    columnIndicator n (dwptsShare false true 0) (1, 1) = n := by
  simp [columnIndicator, dwptsShare, Nat.max_eq_left hn]

/-! ### Slot and subslot rounding (clause 7.1.7) -/

/-- Distance of a candidate size from `tbs * num / den`, multiplied by `den`. -/
def scaledDistance (tbs num den v : Nat) : Nat := (v * den - tbs * num) + (tbs * num - v * den)

/-- The valid size closest to the scaled size, the larger one on a tie. -/
def closestSize (tbs num den : Nat) : List Nat → Option Nat
  | [] => none
  | v :: rest =>
    match closestSize tbs num den rest with
    | none => some v
    | some w =>
      if scaledDistance tbs num den v < scaledDistance tbs num den w ∨
          (scaledDistance tbs num den v = scaledDistance tbs num den w ∧ w < v) then some v
      else some w

/-- The rounded size is one of the valid sizes and none is closer. -/
theorem closestSize_spec (tbs num den : Nat) (l : List Nat) (w : Nat)
    (h : closestSize tbs num den l = some w) :
    w ∈ l ∧ ∀ v ∈ l, scaledDistance tbs num den w ≤ scaledDistance tbs num den v := by
  induction l generalizing w with
  | nil => simp [closestSize] at h
  | cons x rest ih =>
    unfold closestSize at h
    split at h
    · rename_i hr
      have : rest = [] := by
        cases rest with
        | nil => rfl
        | cons y ys =>
          unfold closestSize at hr
          split at hr
          · simp at hr
          · split at hr <;> simp at hr
      subst this
      simp only [Option.some.injEq] at h
      subst h; simp
    · rename_i u hu
      obtain ⟨hmem, hmin⟩ := ih u hu
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by simp, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Nat.le_refl _
        · have := hmin v hv; omega
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem _ hmem, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · exact hmin v hv

/-- The sizes of the one-layer table that enter the rounding: indices up to 26A, or up to 33B
for a UE configured with `altCQI-Table-STTI`. A UE configured with the 1024QAM short TTI
table alone is given all rows. -- see AMB-3621303 -/
@[req "REQ-36213-7.1.7-002" "REQ-36213-7.1.7-003"]
def roundingSizes (c : McsConfig) : List Nat :=
  let top := if c.altCqi1024Stti then 37 else if c.altCqi256Stti then 33 else 26
  (tbsTable.filter (·.1.index ≤ top)).flatMap (·.2)

/-! ### Decoding restrictions (clause 7.1.7) -/

/-- A UE may skip an initial transmission whose effective code rate exceeds 0.932, the rate
being the information bits including CRC over the physical channel bits. -/
@[req "REQ-36213-7.1.7-004"]
def maySkipCodeRate (initial : Bool) (infoBits channelBits : Nat) : Bool :=
  initial && decide (932 * channelBits < 1000 * infoBits)

/-- A code rate of at most 0.932 has to be decoded. -/
theorem maySkipCodeRate_low (i : Bool) (b p : Nat) (h : 1000 * b ≤ 932 * p) :
    maySkipCodeRate i b p = false := by
  have : ¬ 932 * p < 1000 * b := by omega
  simp [maySkipCodeRate, this]

/-- No PDSCH is assumed in DwPTS for special subframe configurations 0 and 5 with normal CP, 0
and 4 with extended CP, and configuration 10 with `ssp10-CRS-LessDwPTS`, for a UE that is not
BL/CE. -/
@[req "REQ-36213-7.1.7-005"]
def noPdschInDwpts (blce normalCp ssp10CrsLess : Bool) (config : Nat) : Bool :=
  !blce && (if normalCp then config == 0 || config == 5 || (config == 10 && ssp10CrsLess)
    else config == 0 || config == 4)

/-- A BL/CE UE drops the PDSCH in a BL/CE special subframe when the MPDCCH of its search space
is dropped there, or when the PDSCH carries SI messages. -/
@[req "REQ-36213-7.1.7-006"]
def blceDropInSpecial (mpdcchDropped siMessage : Bool) : Bool := mpdcchDropped || siMessage

/-! ### BL/CE tables (clauses 7.1.7.2.6 to 7.1.7.2.8) -/

/-- Table 7.1.7.2.7-1, the sizes of SystemInformationBlockType1-BR; index 0 is not applicable
and indices above 18 are reserved. -/
def tbsSib1Br : List Nat :=
  [208, 208, 208, 256, 256, 256, 328, 328, 328, 504, 504, 504, 712, 712, 712, 936, 936, 936]

/-- The SIB1-BR size of `schedulingInfoSIB1-BR`, which is also the transport block size
index. -/
def sib1BrSize (itbs : Nat) : Option Nat := if itbs = 0 then none else tbsSib1Br[itbs - 1]?

/-- The CEModeB rule with up to 1.4 MHz: index 0 to 9 and 4 or 6 blocks in the one-layer
table. -/
@[req "REQ-36213-7.1.7.2.6-001"]
def tbsCeModeB (itbs nPrb : Nat) : Option Nat :=
  if itbs ≤ 9 ∧ (nPrb = 4 ∨ nPrb = 6) then tbs ⟨itbs, .plain⟩ nPrb else none

/-- All twenty combinations have a size, of at most 1000 bits. -/
theorem tbsCeModeB_values : ∀ i < 10, ∀ n ∈ [4, 6],
    ∃ t, tbsCeModeB i n = some t ∧ t ≤ 1000 := by
  have : ((List.range 10).all fun i => [4, 6].all fun n =>
      (tbsCeModeB i n).any (· ≤ 1000)) = true := by
    decide +kernel
  intro i hi n hn
  have h := List.all_eq_true.mp (List.all_eq_true.mp this i (List.mem_range.mpr hi)) n hn
  exact (Option.any_eq_true _ _).mp h |>.imp fun t ht => ⟨ht.1, of_decide_eq_true ht.2⟩

/-- Table 7.1.7.2.8-1: the sizes for 15 to 24 blocks and indices 0 to 14 at 5 MHz; shorter
rows end where the table has no entry. -/
def tbsTable5MHz : List (List Nat) :=
  [[392, 424, 456, 488, 504, 536, 568, 600, 616, 648],
   [520, 568, 600, 632, 680, 712, 744, 776, 808, 872],
   [648, 696, 744, 776, 840, 872, 936, 968, 1000, 1064],
   [872, 904, 968, 1032, 1096, 1160, 1224, 1256, 1320, 1384],
   [1064, 1128, 1192, 1288, 1352, 1416, 1480, 1544, 1608, 1736],
   [1320, 1384, 1480, 1544, 1672, 1736, 1864, 1928, 2024, 2088],
   [1544, 1672, 1736, 1864, 1992, 2088, 2216, 2280, 2408, 2472],
   [1800, 1928, 2088, 2216, 2344, 2472, 2536, 2664, 2792, 2984],
   [2088, 2216, 2344, 2536, 2664, 2792, 2984, 3112, 3240, 3368],
   [2344, 2536, 2664, 2856, 2984, 3112, 3368, 3496, 3624, 3752],
   [2664, 2792, 2984, 3112, 3368, 3496, 3752, 3880, 4008, 4008],
   [2984, 3240, 3496, 3624, 3880, 4008, 4008, 4008],
   [3368, 3624, 3880, 4008, 4008],
   [3880, 4008, 4008],
   [4008]]

/-- The 5 MHz size: the one-layer table up to 14 blocks, Table 7.1.7.2.8-1 from 15. -/
def tbs5MHz (itbs n : Nat) : Option Nat :=
  if 14 < itbs then none
  else if n ≤ 14 then tbs ⟨itbs, .plain⟩ n else (tbsTable5MHz[itbs]?).bind (·[n - 15]?)

/-- The 5 MHz table stops at 4008 bits. -/
theorem tbsTable5MHz_le : tbsTable5MHz.all (fun r => r.all (· ≤ 4008)) = true := by
  decide

/-- The 5 MHz table continues each row of the one-layer table without decreasing. -/
theorem tbsTable5MHz_continues : ((List.range 15).all fun i =>
    (tbs ⟨i, .plain⟩ 14).all fun a =>
      decide (a ≤ ((tbsTable5MHz.getD i []).getD 0 a))) = true := by
  decide +kernel

/-- The cap CEModeA UEs with 64QAM apply to the size found in the one-layer table: 4008 bits at
5 MHz, 27376 above 5 MHz, else 1736 or 1000 bits. -/
def capCeModeA (bandwidthMHz5 above5 maxTbs : Bool) (t : Nat) : Nat :=
  min t (if above5 then 27376 else if bandwidthMHz5 then 4008 else if maxTbs then 1736 else 1000)

/-! ### Redundancy version (clauses 7.1.7.1 and 7.1.7.3) -/

/-- Table 7.1.7.1-2: the redundancy version of a redundancy version index. -/
def rvOfIndex (rv : Fin 4) : Fin 4 := ([0, 2, 3, 1] : List (Fin 4)).getD rv.val 0

/-- The table is a permutation: each redundancy version is reached once. -/
theorem rvOfIndex_injective : ∀ a b : Fin 4, rvOfIndex a = rvOfIndex b → a = b := by
  decide

/-- The redundancy version of DCI format 1C: 0 for P-RNTI and RA-RNTI, and for SI-RNTI the one
TS 36.321 gives for the system information occasion. -/
@[req "REQ-36213-7.1.7.3-001" "REQ-36213-7.1.7.3-002"]
def rv1C (siRnti : Bool) (fromMac : Fin 4) : Fin 4 := if siRnti then fromMac else 0

end FiveGLean.TS36213.Pdsch
