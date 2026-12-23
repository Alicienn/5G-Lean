/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.TbsTable

/-!
# TS 36.213 clause 8.6: PUSCH modulation order, redundancy version, TBS and UCI offsets

The uplink MCS tables 8.6.1-1, 8.6.1-2, 8.6.1-2A and 8.6.1-3, the redundancy version rules, the
source of the MCS of a retransmission, the EDT transport block sizes and the offset values of
Tables 8.6.3-1 to 8.6.3-3 (in thousandths).
-/

namespace FiveGLean.TS36213.Ul

open Tbs (TbsIndex TbsAlt tbsRow)

/-! ### MCS tables (clause 8.6.1) -/

/-- A row of an uplink MCS table: the modulation order and the TBS index; rows 29 to 31 carry a
redundancy version only. -/
structure UlMcsRow where
  qm : Nat
  itbs : Option TbsIndex
  rv : Nat
deriving DecidableEq, Repr

private def plainRows (q : Nat) (l : List Nat) : List UlMcsRow :=
  l.map fun i => ⟨q, some ⟨i, .plain⟩, 0⟩

private def reservedRows : List UlMcsRow := [⟨0, none, 1⟩, ⟨0, none, 2⟩, ⟨0, none, 3⟩]

/-- Table 8.6.1-1. -/
def ulMcsTable1 : List UlMcsRow :=
  plainRows 2 (List.range 11) ++ plainRows 4 (List.range' 10 10) ++
    plainRows 6 (List.range' 19 8) ++ reservedRows

/-- Table 8.6.1-3, used with 256QAM. -/
def ulMcsTable3 : List UlMcsRow :=
  plainRows 2 [0, 2, 4, 6, 8, 10] ++ plainRows 4 [11, 12, 13, 14, 16, 17, 18, 19] ++
    plainRows 6 [20, 21, 22, 23, 24, 25, 27, 28, 29] ++ plainRows 8 [30, 31, 32] ++
    [⟨8, some ⟨32, .a⟩, 0⟩] ++ plainRows 8 [33, 34] ++ reservedRows

/-- Both tables have the 32 values of the 5-bit MCS field. -/
theorem ulMcsTable_lengths : ulMcsTable1.length = 32 ∧ ulMcsTable3.length = 32 := by
  decide

/-- Every TBS index of the two tables has a row of Table 7.1.7.2.1-1. -/
theorem ulMcs_rows_in_tbsTable : (ulMcsTable1 ++ ulMcsTable3).all
    (fun r => r.itbs.all fun i => (tbsRow i).isSome) = true := by
  decide +kernel

/-- Table 8.6.1-2 for BL/CE UEs. -/
def ulMcsTable2 : List (Nat × Nat) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (⟨2, ·⟩) ++ [10, 11, 12, 13, 14].map (⟨4, ·⟩)

/-- Table 8.6.1-2A, used with `ce-pusch-nb-maxTbs-config`. -/
def ulMcsTable2A : List (Nat × Nat) :=
  [0, 2, 4, 5, 6, 8, 10].map (⟨2, ·⟩) ++ [10, 12, 14, 16, 17, 18, 19, 20, 21].map (⟨4, ·⟩)

/-- The extended table reaches a higher TBS index with the same 4-bit field. -/
theorem ulMcsTable2_ge : ulMcsTable2.length = 16 ∧ ulMcsTable2A.length = 16 ∧
    (ulMcsTable2.zip ulMcsTable2A).all (fun p => decide (p.1.2 ≤ p.2.2)) = true := by
  decide

/-- The configuration of a subframe PUSCH grant that selects the MCS table. -/
structure UlMcsSelect where
  /-- `enable256QAM` is configured (`Enable256QAMSTTI` for slot and subslot PUSCH). -/
  enable256 : Bool
  /-- The grant is in the UE-specific search space with C-RNTI. -/
  ussCRnti : Bool
  /-- With `tpc-SubframeSet` or without, the DCI format and subframe set enable 256QAM. -/
  formatEnabled : Bool

/-- Table 8.6.1-3 applies when 256QAM is configured and the grant qualifies; otherwise Table
8.6.1-1. -/
@[req "REQ-36213-8.6-001" "REQ-36213-8.6.1-004" "REQ-36213-8.6.1-005" "REQ-36213-8.6.2-003"]
def ulMcsRows (s : UlMcsSelect) : List UlMcsRow :=
  if s.enable256 && s.ussCRnti && s.formatEnabled then ulMcsTable3 else ulMcsTable1

/-- The TBS index of MCS `i`; the same table selection applies to subframe, slot and subslot
PUSCH. -/
@[req "REQ-36213-8.6.2-002" "REQ-36213-8.6.2-004" "REQ-36213-8.6.2-005"]
def ulTbsIndex (s : UlMcsSelect) (i : Nat) : Option TbsIndex :=
  ((ulMcsRows s)[i]?).bind (·.itbs)

/-- MCS 0 to 28 give a TBS index, 29 to 31 do not. -/
theorem ulTbsIndex_isSome : ∀ (a b c : Bool), ∀ i < 32,
    (ulTbsIndex ⟨a, b, c⟩ i).isSome = decide (i < 29) := by
  decide

/-- The modulation order of MCS `i` for a UE limited to 16QAM (no 64QAM capability, or
configured for QPSK and 16QAM only). -/
def cappedQm (limit16 : Bool) (qm : Nat) : Nat := if limit16 then min 4 qm else qm

/-! ### Source of the MCS of a retransmission (clauses 8.6.1 and 8.6.2) -/

/-- A grant previously received for the same transport block. -/
structure PriorGrant where
  latest : Option Nat
  initial : Option Nat
  sps : Option Nat
  rar : Option Nat

/-- The MCS that sets the modulation order: the DCI of the latest grant with an MCS of 0 to 28,
else the semi-persistent assignment or the random access response grant. LAA partial PUSCH
modes 2 and 3 use it for MCS 30. -/
@[req "REQ-36213-8.6.1-001" "REQ-36213-8.6.1-002" "REQ-36213-8.6.1-003"]
def qmSource (g : PriorGrant) : Option Nat := g.latest.or (g.sps.or g.rar)

/-- The MCS that sets the transport block size: that of the initial grant, or for LAA partial
PUSCH with MCS 30 that of the latest one, else the semi-persistent or random access grant. -/
@[req "REQ-36213-8.6.2-006" "REQ-36213-8.6.2-007" "REQ-36213-8.6.2-008"]
def tbsSource (laaPartial30 : Bool) (g : PriorGrant) : Option Nat :=
  (if laaPartial30 then g.latest else g.initial).or (g.sps.or g.rar)

/-- With a DCI for the block, semi-persistent and random access grants are not used. -/
theorem tbsSource_dci (b : Bool) (g : PriorGrant) (i : Nat) (h : g.initial = some i)
    (hl : g.latest = some i) : tbsSource b g = some i := by
  cases b <;> simp [tbsSource, h, hl]

/-- A transport block of DCI format 4 is disabled by MCS 0 with several blocks or MCS 28 with
one; of formats 4A/4B by MCS 29. -/
@[req "REQ-36213-8.6.2-001"]
def ulTbDisabled (format4A4B : Bool) (imcs nPrb : Nat) : Bool :=
  if format4A4B then imcs == 29
  else (imcs == 0 && decide (1 < nPrb)) || (imcs == 28 && nPrb == 1)

/-- The number of processes beyond which the CSI-only grant has no block limit. -/
def csiOnlyLimit (processes : Nat) (advancedOrFeCoMp : Bool) : Option Nat :=
  if advancedOrFeCoMp || 5 < processes then none
  else if processes ≤ 1 then some 4 else some 20

/-- Whether a grant with MCS 29 and a CSI request carries CSI without UL-SCH. -/
def csiOnly (imcs nPrb processes : Nat) (advancedOrFeCoMp : Bool) : Bool :=
  imcs == 29 && decide (0 < processes) &&
    (csiOnlyLimit processes advancedOrFeCoMp).all fun l => decide (nPrb ≤ l)

/-- A CSI-only grant has no transport block of its own: its MCS has no TBS index. -/
theorem csiOnly_no_tbs (s : UlMcsSelect) (imcs nPrb p : Nat) (a : Bool)
    (h : csiOnly imcs nPrb p a = true) : ulTbsIndex s imcs = none := by
  simp only [csiOnly, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1]
  obtain ⟨x, y, z⟩ := s
  revert x y z
  decide

/-! ### BL/CE transport block sizes (clause 8.6.2) -/

/-- The TBS index of a BL/CE grant: Table 8.6.1-2A with `ce-pusch-nb-maxTbs-config` in the
UE-specific search space, else Table 8.6.1-2; a random access response grant outside EDT uses
clause 6.2. -/
@[req "REQ-36213-8.6.2-009" "REQ-36213-8.6.2-010" "REQ-36213-8.6.2-011"]
def blceTbsIndex (maxTbsConfig ussGrant fromRar : Bool) (imcs : Nat) : Option Nat :=
  if fromRar then none
  else if maxTbsConfig && ussGrant then (ulMcsTable2A[imcs]?).map (·.2)
  else (ulMcsTable2[imcs]?).map (·.2)

/-- The PRB count of a CEModeB grant: 6 for the two-block allocation values `'110'` and
`'111'`, else 3; TBS indices 0 to 10. -/
@[req "REQ-36213-8.6.2-013"]
def ceModeBPrbs (raField : Nat) : Nat := if raField = 6 ∨ raField = 7 then 6 else 3

/-- A retransmission of an EDT random access message uses Table 8.6.1-2 with clause 7.1.7.2.1;
the TBS index must be in the range allowed after the previous attempt. -/
@[req "REQ-36213-8.6.2-012"]
def edtRetransmissionValid (ceModeB withEdtTb : Bool) (imcs : Nat) : Bool :=
  if withEdtTb then imcs == 15 else decide (imcs ≤ if ceModeB then 3 else 7)

/-- Table 8.6.2-1: the allowed EDT sizes of CEModeA for `edt-TBS` and whether
`edt-SmallTBS-Subset` is configured. -/
def edtTbsCeModeA : List (Nat × Bool × List Nat) := [
  (408, false, [328, 408]), (504, false, [328, 408, 456, 504]), (504, true, [408, 504]),
  (600, false, [328, 408, 504, 600]), (600, true, [408, 600]), (712, false, [328, 456, 600, 712]),
  (712, true, [456, 712]), (808, false, [328, 504, 712, 808]), (808, true, [504, 808]),
  (936, false, [328, 504, 712, 936]), (936, true, [504, 936]),
  (1000, false, [328, 536, 776, 1000]), (1000, true, [536, 1000])]

/-- Table 8.6.2-2: the same for CEModeB. -/
def edtTbsCeModeB : List (Nat × Bool × List Nat) := [
  (408, false, [328, 408]), (456, false, [328, 408, 456]), (456, true, [408, 456]),
  (504, false, [328, 408, 456, 504]), (504, true, [408, 504]), (600, false, [328, 408, 504, 600]),
  (600, true, [408, 600]), (712, false, [328, 456, 600, 712]), (712, true, [456, 712]),
  (808, false, [328, 504, 712, 808]), (808, true, [504, 808]), (936, false, [328, 504, 712, 936]),
  (936, true, [504, 936])]

/-- Every EDT size set has its largest member equal to the configured `edt-TBS`, and the subset
is contained in the set without it. -/
theorem edtTbs_bounds : (edtTbsCeModeA ++ edtTbsCeModeB).all (fun e =>
    e.2.2.getLast? == some e.1 && e.2.2.all (fun t => decide (t ≤ e.1)) &&
    (!e.2.1 || (edtTbsCeModeA ++ edtTbsCeModeB).any fun f =>
      f.1 == e.1 && !f.2.1 && e.2.2.all (f.2.2.contains ·))) = true := by
  decide

/-- The number of repetitions of the Msg3 retransmission with a smaller EDT size: the smallest
multiple of `M` not below `TBS_Msg3 / TBS_max · N_Msg3`. -/
def edtRepetitions (tbsMsg3 tbsMax nMsg3 : Nat) : Nat :=
  let m := if 4 < nMsg3 then 4 else 1
  m * ((tbsMsg3 * nMsg3 + tbsMax * m - 1) / (tbsMax * m))

/-- The repetition number is large enough, `k · M` with the smallest such `k`. -/
theorem edtRepetitions_spec (t tm n : Nat) (h : 0 < tm) :
    t * n ≤ tm * edtRepetitions t tm n := by
  have key : ∀ m, 0 < m → t * n ≤ tm * (m * ((t * n + tm * m - 1) / (tm * m))) := by
    intro m hm
    have hd : 0 < tm * m := Nat.mul_pos h hm
    have h1 := Nat.div_add_mod (t * n + tm * m - 1) (tm * m)
    have h2 := Nat.mod_lt (t * n + tm * m - 1) hd
    rw [← Nat.mul_assoc]
    omega
  exact key _ (by split <;> omega)

/-! ### Redundancy version (clause 8.6.1) -/

/-- The three `rv-SPS-UL-Repetitions` settings. -/
inductive SpsRvSeq where
  | allZero
  | cycling
  | alternating
deriving DecidableEq, Repr

/-- Table 8.6.1-0: the redundancy version of repetition `k ≥ 1`. -/
def spsRv (s : SpsRvSeq) (k : Nat) : Nat :=
  let i := (k - 1) % 4
  match s with
  | .allZero => 0
  | .cycling => [0, 2, 3, 1].getD i 0
  | .alternating => if i % 2 = 0 then 0 else 3

/-- The settings are named by the versions of the first six repetitions. -/
theorem spsRv_names :
    (List.range' 1 6).map (spsRv .allZero) = [0, 0, 0, 0, 0, 0] ∧
      (List.range' 1 6).map (spsRv .cycling) = [0, 2, 3, 1, 0, 2] ∧
      (List.range' 1 6).map (spsRv .alternating) = [0, 3, 0, 3, 0, 3] := by
  decide

/-- The redundancy version from the `rv` field on a LAA SCell, where the two-subframe formats
0B/4B have one bit. -/
def laaRv (twoCodewordsFormat : Bool) (rv : Nat) : Nat := if twoCodewordsFormat then 2 * rv else rv

/-! ### UCI offsets (clause 8.6.3) -/

/-- Table 8.6.3-1, HARQ-ACK and AUL-UCI offsets in thousandths. -/
def betaHarqTable : List Nat := [2000, 2500, 3125, 4000, 5000, 6250, 8000, 10000, 12625, 15875,
  20000, 31000, 50000, 80000, 126000, 1000]

/-- Table 8.6.3-2, RI offsets; `none` is reserved. -/
def betaRiTable : List (Option Nat) := [some 1250, some 1625, some 2000, some 2500, some 3125,
  some 4000, some 5000, some 6250, some 8000, some 10000, some 12625, some 15875, some 20000,
  none, none, none]

/-- Table 8.6.3-3, CQI offsets; `none` is reserved. -/
def betaCqiTable : List (Option Nat) := [none, none, some 1125, some 1250, some 1375, some 1625,
  some 1750, some 2000, some 2250, some 2500, some 2875, some 3125, some 3500, some 4000,
  some 5000, some 6250]

/-- Apart from the last HARQ-ACK entry, each table increases with its index. -/
theorem betaTables_increasing :
    betaHarqTable.length = 16 ∧ betaRiTable.length = 16 ∧ betaCqiTable.length = 16 ∧
    betaHarqTable.dropLast.Pairwise (· < ·) ∧ (betaRiTable.filterMap id).Pairwise (· < ·) ∧
      (betaCqiTable.filterMap id).Pairwise (· < ·) := by
  decide

/-- The indices signalled for one codeword set, where `x` is the index for more than 22 HARQ-ACK
bits when configured. -/
structure BetaIndices where
  harq : Nat
  harqX : Option Nat
  ri : Nat
  cqi : Nat

/-- The HARQ-ACK index: the one for more than 22 bits when that many bits are sent and it is
configured. -/
@[req "REQ-36213-8.6.3-001" "REQ-36213-8.6.3-002" "REQ-36213-8.6.3-008"
  "REQ-36213-8.6.3-009"]
def harqIndex (b : BetaIndices) (nAck : Nat) : Nat :=
  if 22 < nAck then b.harqX.getD b.harq else b.harq

/-- Up to 22 bits, or without the extra index, the ordinary index is used. -/
theorem harqIndex_base (b : BetaIndices) (n : Nat) (h : n ≤ 22 ∨ b.harqX = none) :
    harqIndex b n = b.harq := by
  unfold harqIndex
  split
  · rcases h with h | h
    · omega
    · simp [h]
  · rfl

/-- Slot and subslot PUSCH take their own configured indices, with the same split at 22 bits. -/
@[req "REQ-36213-8.6.3-004" "REQ-36213-8.6.3-005"]
def slotHarqIndex (slot : BetaIndices) (nAck : Nat) : Nat := harqIndex slot nAck

/-- Subslot PUSCH has two sets; the beta offset indicator of DCI format 7-0 picks the first when
0 and the second otherwise. -/
@[req "REQ-36213-8.6.3-006" "REQ-36213-8.6.3-007"]
def subslotIndices (indicator : Bool) (first second : BetaIndices) : BetaIndices :=
  if indicator then second else first

/-- In a subframe of uplink power control subframe set 2 the set-2 indices replace the others,
for single and multiple codewords alike. -/
@[req "REQ-36213-8.6.3-010"]
def setIndices (subframeSet2 : Bool) (first second : BetaIndices) : BetaIndices :=
  if subframeSet2 then second else first

/-- The HARQ-ACK offset of an autonomous PUSCH. -/
@[req "REQ-36213-8.6.3-003"]
def aulUciOffset (index : Nat) : Option Nat := betaHarqTable[index]?

end FiveGLean.TS36213.Ul
