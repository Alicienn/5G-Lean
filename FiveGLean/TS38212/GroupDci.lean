/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38212.FallbackDci
import FiveGLean.TS38213.GroupCommonDci
import Mathlib.Data.List.Sort

/-!
# TS 38.212 clause 7.3.1.3: the group common DCI formats 2_0 to 2_9

The payload layout of each format as TS 38.212 orders its fields, the size conditions, and the
way a UE finds its block. TS 38.213 (modelled in `FiveGLean.TS38213.GroupCommonDci`) reads the
fields; where the two meet, the theorems compare them.

In DCI format 2_2 the two specifications disagree on the order of the two fields of a block
(`dci22_layout_conflict`).
-/

namespace FiveGLean.TS38212.GroupDci

open FiveGLean.TS38212.Fallback (natBits length_natBits clog)
open FiveGLean.TS38213.GroupDci (fieldBits tpcBlock tpcBlockLen Dci23Type dci23FieldLen)

/-! ## Blocks -/

/-- A block of `w` bits can be read back at position `i * w` of the concatenated blocks. -/
theorem fieldBits_flatten (bs : List Bits) (w i : Nat) (h : ∀ b ∈ bs, b.length = w)
    (hi : i < bs.length) : fieldBits bs.flatten (i * w) w = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    have hb : b.length = w := h b List.mem_cons_self
    cases i with
    | zero => simp [fieldBits, List.take_left' hb]
    | succ i =>
      have := ih i (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by simpa using hi)
      unfold fieldBits at this ⊢
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' hb]
      simpa using this

theorem length_flatten_const (bs : List Bits) (w : Nat) (h : ∀ b ∈ bs, b.length = w) :
    bs.flatten.length = bs.length * w := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb : b.length = w := h b List.mem_cons_self
    have := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [hb, this, Nat.succ_mul, Nat.add_comm]

/-- Zeros appended after the fields do not move them. -/
theorem fieldBits_dciPadTo (n pos len : Nat) (a : Bits) (h : pos + len ≤ a.length) :
    fieldBits (dciPadTo n a) pos len = fieldBits a pos len := by
  unfold fieldBits dciPadTo
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-! ## Format 2_0 -/

/-- The fields of DCI format 2_0: slot format indicators, available RB set indicators, COT
duration indicators and search space set group switching flags, each list empty when the
corresponding parameter is not configured. -/
structure Fmt20 where
  sfi : List Bits
  availableRbSet : List Bits
  cotDuration : List Bits
  switchFlags : List Bool

@[req "REQ-38212-7.3.1.3.1-004" "REQ-38212-7.3.1.3.1-006" "REQ-38212-7.3.1.3.1-008"
  "REQ-38212-7.3.1.3.1-010"]
def Fmt20.payload (f : Fmt20) : Bits :=
  f.sfi.flatten ++ f.availableRbSet.flatten ++ f.cotDuration.flatten ++ f.switchFlags

/-- The configured size of format 2_0 is at most 128 bits. -/
@[req "REQ-38212-7.3.1.3.1-011"]
def size20Ok (n : Nat) : Bool := n ≤ 128

/-! ## Formats 2_1, 2_4 and 2_5 -/

/-- DCI format 2_1: the pre-emption indications in order. -/
@[req "REQ-38212-7.3.1.3.2-003"]
def payload21 (indications : List Bits) : Bits := indications.flatten

/-- The configured size of format 2_1 is at most 126 bits. -/
@[req "REQ-38212-7.3.1.3.2-004"]
def size21Ok (n : Nat) : Bool := n ≤ 126

/-- At most nine 14-bit pre-emption indications fit in format 2_1. -/
theorem at_most_nine_indications (ind : List Bits) (h : ∀ b ∈ ind, b.length = 14)
    (hs : size21Ok (payload21 ind).length = true) : ind.length ≤ 9 := by
  simp only [size21Ok, payload21, decide_eq_true_eq, length_flatten_const ind 14 h] at hs
  omega

/-- DCI format 2_4: the cancellation indications, of `ci-PayloadSize` bits each. -/
@[req "REQ-38212-7.3.1.3.5-003"]
def payload24 (indications : List Bits) : Bits := indications.flatten

/-- `dci-PayloadSizeForCI` is at most 126 bits. -/
@[req "REQ-38212-7.3.1.3.5-004"]
def size24Ok (n : Nat) : Bool := n ≤ 126

/-- DCI format 2_5: the availability indicators. -/
@[req "REQ-38212-7.3.1.3.6-003"]
def payload25 (indicators : List Bits) : Bits := indicators.flatten

/-- The configured size of format 2_5 is at most 128 bits. -/
@[req "REQ-38212-7.3.1.3.6-004"]
def size25Ok (n : Nat) : Bool := n ≤ 128

/-! ## Format 2_2 -/

/-- A block of DCI format 2_2 in the field order of TS 38.212: the closed loop indicator (0 or
1 bit), then the 2-bit TPC command. -/
@[req "REQ-38212-7.3.1.3.3-005" "REQ-38212-7.3.1.3.3-008"]
def block22 (loop : Option Bool) (cmd : Nat) : Bits := loop.toList ++ natBits 2 cmd

theorem length_block22 (loop : Option Bool) (cmd : Nat) :
    (block22 loop cmd).length = tpcBlockLen loop.isSome := by
  cases loop <;> simp [block22, tpcBlockLen, length_natBits]

/-- A block as the configuration gives it: the closed loop indicator is present only with two
power control adjustment states (`twoPUSCH-PC-AdjustmentStates` for TPC-PUSCH-RNTI,
`twoPUCCH-PC-AdjustmentStates` for TPC-PUCCH-RNTI), so a block has 3 bits with them and 2
without. -/
@[req "REQ-38212-7.3.1.3.3-006" "REQ-38212-7.3.1.3.3-007"]
def block22Configured (twoStates loop : Bool) (cmd : Nat) : Bits :=
  block22 (if twoStates then some loop else none) cmd

theorem length_block22Configured (twoStates loop : Bool) (cmd : Nat) :
    (block22Configured twoStates loop cmd).length = if twoStates then 3 else 2 := by
  cases twoStates <;> simp [block22Configured, block22, length_natBits]

/-- Format 2_2: the blocks, padded with zeros to the size of format 1_0 in a common search
space (`size10`), which the information bits must not exceed. -/
@[req "REQ-38212-7.3.1.3.3-003" "REQ-38212-7.3.1.3.3-009" "REQ-38212-7.3.1.3.3-010"]
def payload22 (size10 : Nat) (blocks : List Bits) : Option Bits :=
  if blocks.flatten.length ≤ size10 then some (dciPadTo size10 blocks.flatten) else none

theorem length_payload22 (size10 : Nat) (blocks : List Bits) (p : Bits)
    (h : payload22 size10 blocks = some p) : p.length = size10 := by
  unfold payload22 at h
  split at h
  · injection h with h
    subst h
    rw [length_dciPadTo]
    omega
  · contradiction

/-- With blocks of equal width, block `i` of an encoded format 2_2 starts at bit `i * w`. -/
theorem read_payload22 (size10 w i : Nat) (blocks : List Bits) (p : Bits)
    (h : payload22 size10 blocks = some p) (hw : ∀ b ∈ blocks, b.length = w)
    (hi : i < blocks.length) : fieldBits p (i * w) w = blocks[i] := by
  unfold payload22 at h
  split at h
  · injection h with h
    subst h
    have hlen := length_flatten_const blocks w hw
    have : (i + 1) * w ≤ blocks.length * w := Nat.mul_le_mul_right _ hi
    rw [fieldBits_dciPadTo _ _ _ _ (by rw [Nat.succ_mul] at this; omega),
      fieldBits_flatten blocks w i hw hi]
  · contradiction

/-- TS 38.213 clause 11.3 appends the closed loop index to the TPC command, TS 38.212 puts the
closed loop indicator first: a block encoded as TS 38.212 orders it (index 1, command 0) is read
by the TS 38.213 layout as command 2 with index 0. -/
theorem dci22_layout_conflict :
    tpcBlock (block22 (some true) 0) 0 true = some ⟨2, some 0⟩ := by decide +kernel

/-- Without a closed loop indicator the two layouts agree. -/
theorem dci22_layout_agrees_one_loop :
    ∀ cmd ∈ [0, 1, 2, 3], tpcBlock (block22 none cmd) 0 false = some ⟨cmd, none⟩ := by
  decide +kernel

/-! ## Format 2_3 -/

/-- A block of DCI format 2_3: the SRS request (0 or 2 bits), then the TPC commands, then the
closed loop indicators of the carriers that have two adjustment states. A block of type B has one
command and at most one indicator. -/
@[req "REQ-38212-7.3.1.3.4-007" "REQ-38212-7.3.1.3.4-010" "REQ-38212-7.3.1.3.4-011"]
def block23 (srsRequest : Option Nat) (cmds : List Nat) (loops : List Bool) : Bits :=
  (srsRequest.map (natBits 2)).getD [] ++ (cmds.map (natBits 2)).flatten ++ loops

/-- A block of type A has the length that TS 38.213 clause 11.4 gives. -/
theorem length_block23_typeA (srs : Option Nat) (cmds : List Nat) (loops : List Bool) :
    (block23 srs cmds loops).length = dci23FieldLen .typeA cmds.length srs.isSome loops.length := by
  have h : (cmds.map (natBits 2)).flatten.length = cmds.length * 2 := by
    have := length_flatten_const (cmds.map (natBits 2)) 2 (by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb
      exact length_natBits _ _)
    simpa using this
  cases srs <;> simp [block23, dci23FieldLen, h, length_natBits] <;> omega

/-- A block of type B is the SRS request (0 or 2 bits), a TPC command of 2 bits and the closed
loop indicator if there is one. This is the length that TS 38.213 clause 11.4 gives. -/
@[req "REQ-38212-7.3.1.3.4-014" "REQ-38212-7.3.1.3.4-017"]
theorem length_block23_typeB (srs : Option Nat) (cmd : Nat) (loop : Option Bool) :
    (block23 srs [cmd] loop.toList).length =
        (if srs.isSome then 2 else 0) + 2 + loop.toList.length ∧
      (block23 srs [cmd] loop.toList).length =
        dci23FieldLen .typeB 1 srs.isSome loop.toList.length := by
  cases srs <;> cases loop <;> simp [block23, dci23FieldLen, length_natBits]

/-- A block of type B as the configuration gives it: the closed loop indicator is present only
with `srs-TwoSeparatePowerControlAdjustmentStates` for the UL carrier. -/
@[req "REQ-38212-7.3.1.3.4-018"]
def block23TypeB (srsRequest : Option Nat) (cmd : Nat) (twoStates loop : Bool) : Bits :=
  block23 srsRequest [cmd] (if twoStates then [loop] else [])

/-- Format 2_3 is padded to the size of format 1_0 in a common search space like format 2_2. -/
@[req "REQ-38212-7.3.1.3.4-004" "REQ-38212-7.3.1.3.4-019" "REQ-38212-7.3.1.3.4-020"]
def payload23 (size10 : Nat) (blocks : List Bits) : Option Bits := payload22 size10 blocks

/-! ## Format 2_6 -/

/-- A block of DCI format 2_6: the wake-up indication and one SCell dormancy bit for each of the
configured dormancy groups (at most five). -/
@[req "REQ-38212-7.3.1.3.7-006"]
def block26 (wakeUp : Bool) (dormancy : List Bool) : Option Bits :=
  if dormancy.length ≤ 5 then some (wakeUp :: dormancy) else none

theorem length_block26 (wakeUp : Bool) (dormancy : List Bool) (b : Bits)
    (h : block26 wakeUp dormancy = some b) : 1 ≤ b.length ∧ b.length ≤ 6 := by
  unfold block26 at h
  split at h
  · injection h with h
    subst h
    simp only [List.length_cons]
    omega
  · contradiction

/-- The SCell dormancy bitmap: one bit for each configured dormancy group, given as pairs of
`DormancyGroupID` and bit, from the most significant bit in ascending order of the identifier. -/
@[req "REQ-38212-7.3.1.3.7-007" "REQ-38212-7.3.1.1.2-267"]
def dormancyBits (groups : List (Nat × Bool)) : List Bool :=
  (groups.insertionSort fun a b => a.1 ≤ b.1).map (·.2)

theorem length_dormancyBits (groups : List (Nat × Bool)) :
    (dormancyBits groups).length = groups.length := by
  simp [dormancyBits, (List.perm_insertionSort _ groups).length_eq]

example : dormancyBits [(3, true), (1, false), (2, true)] = [false, true, true] := by decide

/-! ## Format 2_7 -/

/-- Width of the paging indication field: one bit for each subgroup of each paging occasion. -/
@[req "REQ-38212-7.3.1.3.8-003"]
def pagingBits (nPo nSg : Nat) : Nat := nPo * nSg

/-- The bit of subgroup `sg` of paging occasion `po`. -/
@[req "REQ-38212-7.3.1.3.8-006"]
def pagingBit (nSg po sg : Nat) : Nat := po * nSg + sg

/-- Each subgroup of each paging occasion has its own bit inside the field. -/
theorem pagingBit_injective (nPo nSg po sg po' sg' : Nat) (hsg : sg < nSg) (hsg' : sg' < nSg)
    (hpo : po < nPo) :
    pagingBit nSg po sg < pagingBits nPo nSg ∧
      (pagingBit nSg po sg = pagingBit nSg po' sg' → po = po' ∧ sg = sg') := by
  unfold pagingBit pagingBits
  constructor
  · have : (po + 1) * nSg ≤ nPo * nSg := Nat.mul_le_mul_right _ hpo
    rw [Nat.succ_mul] at this
    omega
  · intro h
    have hn : 0 < nSg := by omega
    have key : ∀ a b, b < nSg → (a * nSg + b) / nSg = a ∧ (a * nSg + b) % nSg = b := by
      intro a b hb
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hb,
        Nat.mod_eq_of_lt hb]
      exact ⟨rfl, rfl⟩
    have h1 := key po sg hsg
    have h2 := key po' sg' hsg'
    rw [h] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- Width of the TRS availability indication: one plus the highest `indBitID`, `0` when no
resource set has one. -/
@[req "REQ-38212-7.3.1.3.8-007"]
def trsBits (indBitIds : List Nat) : Nat :=
  if indBitIds.isEmpty then 0 else indBitIds.foldl max 0 + 1

/-- Format 2_7: paging indication then TRS availability indication; the remaining bits up to
`payloadSizeDCI-2-7` are reserved. -/
@[req "REQ-38212-7.3.1.3.8-009" "REQ-38212-7.3.1.3.8-010" "REQ-38212-7.3.1.3.8-008"]
def payload27 (size : Nat) (paging trs : Bits) : Option Bits :=
  payload22 size [paging, trs]

/-! ## Format 2_8 -/

/-- Width of a time resource indication field: `max {⌈log₂ I⌉, 1}`. -/
def timeResourceBits (i : Nat) : Nat := max (clog i) 1

/-- Format 2_8: the `N` beam indices, then the `N` time resource indications; index `n` goes
with indication `n`. -/
@[req "REQ-38212-7.3.1.3.9-003" "REQ-38212-7.3.1.3.9-004" "REQ-38212-7.3.1.3.9-008"]
def payload28 (beamWidth i : Nat) (fields : List (Nat × Nat)) : Bits :=
  (fields.map fun f => natBits beamWidth f.1).flatten ++
    (fields.map fun f => natBits (timeResourceBits i) f.2).flatten

theorem length_payload28 (beamWidth i : Nat) (fields : List (Nat × Nat)) :
    (payload28 beamWidth i fields).length =
      fields.length * (beamWidth + timeResourceBits i) := by
  have h : ∀ (w : Nat) (g : Nat × Nat → Nat),
      (fields.map fun f => natBits w (g f)).flatten.length = fields.length * w := by
    intro w g
    have := length_flatten_const (fields.map fun f => natBits w (g f)) w (by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb
      exact length_natBits _ _)
    simpa using this
  rw [payload28, List.length_append, h, h, Nat.mul_add]

/-- The size of format 2_8 is at most 128 bits. -/
@[req "REQ-38212-7.3.1.3.9-010"]
def size28Ok (n : Nat) : Bool := n ≤ 128

/-! ## Format 2_9 -/

/-- `cellDTX-DRX-ConfigType`. -/
inductive DtxDrx
  | dtx | drx | dtxdrx
  deriving Repr, DecidableEq

/-- Width of the cell DTX/DRX indication of a block (`none`: activation by L1 not configured). -/
@[req "REQ-38212-7.3.1.3.10-010" "REQ-38212-7.3.1.3.10-011"]
def cellDtxBits : Option DtxDrx → Nat
  | some .dtxdrx => 2
  | some _ => 1
  | none => 0

/-- The cell DTX/DRX indication: with `dtxdrx` the most significant bit is for the cell DTX
configuration and the least significant one for the cell DRX configuration. -/
@[req "REQ-38212-7.3.1.3.10-009"]
def cellDtxField (type : DtxDrx) (dtx drx : Bool) : List Bool :=
  match type with
  | .dtxdrx => [dtx, drx]
  | .dtx => [dtx]
  | .drx => [drx]

theorem length_cellDtxField (type : DtxDrx) (dtx drx : Bool) :
    (cellDtxField type dtx drx).length = cellDtxBits (some type) := by
  cases type <;> rfl

/-- Width of the NES-mode indication: 1 bit on the primary cell when `nesEvent` is configured. -/
@[req "REQ-38212-7.3.1.3.10-012"]
def nesBits (nesEvent primaryCell : Bool) : Nat := if nesEvent && primaryCell then 1 else 0

/-- Width of the SSB periodicity indication for `n` additional periodicities. -/
@[req "REQ-38212-7.3.1.3.10-019" "REQ-38212-7.3.1.3.10-020" "REQ-38212-7.3.1.3.10-021"]
def ssbPeriodicityBits (n : Nat) : Nat := if n = 1 then 1 else if n = 2 then 2 else 0

/-- Format 2_9: the blocks; the bits after them up to the configured size are reserved. -/
@[req "REQ-38212-7.3.1.3.10-004" "REQ-38212-7.3.1.3.10-014" "REQ-38212-7.3.1.3.10-024"]
def payload29 (size : Nat) (blocks : List Bits) : Option Bits := payload22 size blocks

/-- A cell DTX/DRX and NES block has at most three bits. -/
theorem cellDtx_block_le (c : Option DtxDrx) (nes pc : Bool) :
    cellDtxBits c + nesBits nes pc ≤ 3 := by
  have h1 : cellDtxBits c ≤ 2 := by
    rcases c with _ | c
    · decide
    · cases c <;> decide
  have h2 : nesBits nes pc ≤ 1 := by
    unfold nesBits
    split <;> omega
  omega

end FiveGLean.TS38212.GroupDci
