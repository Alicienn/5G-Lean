/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1D

/-!
# TS 24.501 clause 9.11.3 (part H): Ciphering key data

* 9.11.3.18C Ciphering key data
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Positioning SIB types -/

/-- Positioning SIB types of the E-UTRA positioning SIB bitmap (octets k+2 to k+7). -/
inductive EutraPosSib where
  | t1_1
  | t1_2
  | t1_3
  | t1_4
  | t1_5
  | t1_6
  | t1_7
  | t1_8
  | t2_1
  | t2_2
  | t2_3
  | t2_4
  | t2_5
  | t2_6
  | t2_7
  | t2_8
  | t2_9
  | t2_10
  | t2_11
  | t2_12
  | t2_13
  | t2_14
  | t2_15
  | t2_16
  | t2_17
  | t2_18
  | t2_19
  | t2_20
  | t2_21
  | t2_22
  | t2_23
  | t2_24
  | t2_25
  | t3_1
  | t4_1
  | t5_1
  | t1_9
  | t1_10
  | t2_17a
  | t2_18a
  | t2_20a
  | t2_26
  | t2_27
  | t1_11
  | t1_12
  deriving Repr, DecidableEq

def EutraPosSib.pos : EutraPosSib → Nat × Nat
  | .t1_1 => (0, 8)
  | .t1_2 => (0, 7)
  | .t1_3 => (0, 6)
  | .t1_4 => (0, 5)
  | .t1_5 => (0, 4)
  | .t1_6 => (0, 3)
  | .t1_7 => (0, 2)
  | .t1_8 => (0, 1)
  | .t2_1 => (1, 8)
  | .t2_2 => (1, 7)
  | .t2_3 => (1, 6)
  | .t2_4 => (1, 5)
  | .t2_5 => (1, 4)
  | .t2_6 => (1, 3)
  | .t2_7 => (1, 2)
  | .t2_8 => (1, 1)
  | .t2_9 => (2, 8)
  | .t2_10 => (2, 7)
  | .t2_11 => (2, 6)
  | .t2_12 => (2, 5)
  | .t2_13 => (2, 4)
  | .t2_14 => (2, 3)
  | .t2_15 => (2, 2)
  | .t2_16 => (2, 1)
  | .t2_17 => (3, 8)
  | .t2_18 => (3, 7)
  | .t2_19 => (3, 6)
  | .t2_20 => (3, 5)
  | .t2_21 => (3, 4)
  | .t2_22 => (3, 3)
  | .t2_23 => (3, 2)
  | .t2_24 => (3, 1)
  | .t2_25 => (4, 8)
  | .t3_1 => (4, 7)
  | .t4_1 => (4, 6)
  | .t5_1 => (4, 5)
  | .t1_9 => (4, 4)
  | .t1_10 => (4, 3)
  | .t2_17a => (4, 2)
  | .t2_18a => (4, 1)
  | .t2_20a => (5, 8)
  | .t2_26 => (5, 7)
  | .t2_27 => (5, 6)
  | .t1_11 => (5, 5)
  | .t1_12 => (5, 4)

def EutraPosSib.all : List EutraPosSib :=
  [.t1_1, .t1_2, .t1_3, .t1_4, .t1_5, .t1_6, .t1_7, .t1_8, .t2_1, .t2_2, .t2_3, .t2_4, .t2_5, .t2_6, .t2_7, .t2_8, .t2_9, .t2_10, .t2_11, .t2_12, .t2_13, .t2_14, .t2_15, .t2_16, .t2_17, .t2_18, .t2_19, .t2_20, .t2_21, .t2_22, .t2_23, .t2_24, .t2_25, .t3_1, .t4_1, .t5_1, .t1_9, .t1_10, .t2_17a, .t2_18a, .t2_20a, .t2_26, .t2_27, .t1_11, .t1_12]

/-- Positioning SIB types of the NR positioning SIB bitmap (octets p+2 to p+8). -/
inductive NrPosSib where
  | t1_1
  | t1_2
  | t1_3
  | t1_4
  | t1_5
  | t1_6
  | t1_7
  | t1_8
  | t2_1
  | t2_2
  | t2_3
  | t2_4
  | t2_5
  | t2_6
  | t2_7
  | t2_8
  | t2_9
  | t2_10
  | t2_11
  | t2_12
  | t2_13
  | t2_14
  | t2_15
  | t2_16
  | t2_17
  | t2_18
  | t2_19
  | t2_20
  | t2_21
  | t2_22
  | t2_23
  | t3_1
  | t4_1
  | t5_1
  | t6_1
  | t6_2
  | t6_3
  | t6_4
  | t6_5
  | t6_6
  | t1_9
  | t1_10
  | t2_24
  | t2_25
  | t2_17a
  | t2_18a
  | t2_20a
  | t2_26
  | t2_27
  | t1_11
  | t1_12
  | t6_7
  | t7_1
  | t7_2
  | t7_3
  | t7_4
  deriving Repr, DecidableEq

def NrPosSib.pos : NrPosSib → Nat × Nat
  | .t1_1 => (0, 8)
  | .t1_2 => (0, 7)
  | .t1_3 => (0, 6)
  | .t1_4 => (0, 5)
  | .t1_5 => (0, 4)
  | .t1_6 => (0, 3)
  | .t1_7 => (0, 2)
  | .t1_8 => (0, 1)
  | .t2_1 => (1, 8)
  | .t2_2 => (1, 7)
  | .t2_3 => (1, 6)
  | .t2_4 => (1, 5)
  | .t2_5 => (1, 4)
  | .t2_6 => (1, 3)
  | .t2_7 => (1, 2)
  | .t2_8 => (1, 1)
  | .t2_9 => (2, 8)
  | .t2_10 => (2, 7)
  | .t2_11 => (2, 6)
  | .t2_12 => (2, 5)
  | .t2_13 => (2, 4)
  | .t2_14 => (2, 3)
  | .t2_15 => (2, 2)
  | .t2_16 => (2, 1)
  | .t2_17 => (3, 8)
  | .t2_18 => (3, 7)
  | .t2_19 => (3, 6)
  | .t2_20 => (3, 5)
  | .t2_21 => (3, 4)
  | .t2_22 => (3, 3)
  | .t2_23 => (3, 2)
  | .t3_1 => (3, 1)
  | .t4_1 => (4, 8)
  | .t5_1 => (4, 7)
  | .t6_1 => (4, 6)
  | .t6_2 => (4, 5)
  | .t6_3 => (4, 4)
  | .t6_4 => (4, 3)
  | .t6_5 => (4, 2)
  | .t6_6 => (4, 1)
  | .t1_9 => (5, 8)
  | .t1_10 => (5, 7)
  | .t2_24 => (5, 6)
  | .t2_25 => (5, 5)
  | .t2_17a => (5, 4)
  | .t2_18a => (5, 3)
  | .t2_20a => (5, 2)
  | .t2_26 => (5, 1)
  | .t2_27 => (6, 8)
  | .t1_11 => (6, 7)
  | .t1_12 => (6, 6)
  | .t6_7 => (6, 5)
  | .t7_1 => (6, 4)
  | .t7_2 => (6, 3)
  | .t7_3 => (6, 2)
  | .t7_4 => (6, 1)

def NrPosSib.all : List NrPosSib :=
  [.t1_1, .t1_2, .t1_3, .t1_4, .t1_5, .t1_6, .t1_7, .t1_8, .t2_1, .t2_2, .t2_3, .t2_4, .t2_5, .t2_6, .t2_7, .t2_8, .t2_9, .t2_10, .t2_11, .t2_12, .t2_13, .t2_14, .t2_15, .t2_16, .t2_17, .t2_18, .t2_19, .t2_20, .t2_21, .t2_22, .t2_23, .t3_1, .t4_1, .t5_1, .t6_1, .t6_2, .t6_3, .t6_4, .t6_5, .t6_6, .t1_9, .t1_10, .t2_24, .t2_25, .t2_17a, .t2_18a, .t2_20a, .t2_26, .t2_27, .t1_11, .t1_12, .t6_7, .t7_1, .t7_2, .t7_3, .t7_4]


/-- Position (octet index from the first bitmap octet, bit) of every assigned type. -/
def EutraPosSib.positions : List (Nat × Nat) := EutraPosSib.all.map EutraPosSib.pos
def NrPosSib.positions : List (Nat × Nat) := NrPosSib.all.map NrPosSib.pos

/-- Bit `b` (1 to 8) of octet `i` of a bitmap; "non-included bits shall be assumed to be zero". -/
def bitmapBit (bm : Bytes) (p : Nat × Nat) : Bool :=
  match bm[p.1]? with
  | some o => bit o p.2
  | none => false

/-- "Unassigned bits shall be ignored by a UE. Non-included bits shall be assumed to be zero by
a UE." Only the assigned positions are consulted. -/
@[req "REQ-24501-9.11.3.18C-004" "REQ-24501-9.11.3.18C-005" "REQ-24501-9.11.3.18C-007"
  "REQ-24501-9.11.3.18C-008"]
def EutraPosSib.applicable (bm : Bytes) (t : EutraPosSib) : Bool := bitmapBit bm t.pos

@[req "REQ-24501-9.11.3.18C-007" "REQ-24501-9.11.3.18C-008"]
def NrPosSib.applicable (bm : Bytes) (t : NrPosSib) : Bool := bitmapBit bm t.pos

/-- All bits that are set are assigned. -/
def unassignedZero (assigned : List (Nat × Nat)) (bm : Bytes) : Bool :=
  (List.range bm.length).all fun i =>
    (List.range 8).all fun b => !(bit (bm.getD i 0) (b + 1)) || assigned.contains (i, b + 1)

/-! ## Ciphering data set -/

/-- A ciphering data set (figure 9.11.3.18C.2). -/
structure CipheringDataSet where
  setId : Fin 65536
  /-- 128 bit ciphering key. -/
  key : Bytes
  /-- The c0 counter (c0 length in bits 5 to 1, at most 16 octets). -/
  c0 : Bytes
  /-- E-UTRA positioning SIB bitmap (length in bits 4 to 1). -/
  eutraPosSibs : Bytes
  /-- NR positioning SIB bitmap (length in bits 4 to 1). -/
  nrPosSibs : Bytes
  /-- UTC time (octets 2 to 6 of the Time zone and time IE of TS 24.008). -/
  validityStart : Bytes
  /-- Validity duration in minutes. -/
  validityDuration : Fin 65536
  /-- Tracking areas; empty means the entire serving PLMN. -/
  taiList : TaiList
  deriving Repr, DecidableEq

namespace CipheringDataSet

/-- Lengths and sizes. "Any unassigned bits shall be coded as zero" in both bitmaps. The set is
applicable to at least one type (note), and the c0 counter has at least one octet: with these
two conditions the smallest set has 31 octets, the IE 34 octets as in the clause. -/
@[req "REQ-24501-9.11.3.18C-006" "REQ-24501-9.11.3.18C-009"]
def wf (d : CipheringDataSet) : Prop :=
  d.key.length = 16 ∧ 1 ≤ d.c0.length ∧ d.c0.length ≤ 16 ∧
  d.eutraPosSibs.length ≤ 15 ∧ d.nrPosSibs.length ≤ 15 ∧ d.validityStart.length = 5 ∧
  unassignedZero EutraPosSib.positions d.eutraPosSibs = true ∧
  unassignedZero NrPosSib.positions d.nrPosSibs = true ∧
  (d.eutraPosSibs ≠ [] ∨ d.nrPosSibs ≠ []) ∧ d.taiList.wfLv

/-- "Bits 8 to 6 of octet 19 are spare and shall be coded as zero." (the octet holds the c0
length, at most 16). -/
@[req "REQ-24501-9.11.3.18C-003"]
def encode (d : CipheringDataSet) : Bytes :=
  beEncode 2 d.setId.val ++ d.key ++ octet d.c0.length :: d.c0 ++
    octet d.eutraPosSibs.length :: d.eutraPosSibs ++
    octet d.nrPosSibs.length :: d.nrPosSibs ++
    d.validityStart ++ beEncode 2 d.validityDuration.val ++ d.taiList.encodeLv

/-- Reads a field whose length is in the low `len` bits of the first octet. -/
def takeLf (len : Nat) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: r => takeN (field b 1 len) r

theorem takeLf_enc {len : Nat} (hl : len ≤ 8) (l r : Bytes) (h : l.length < 2 ^ len) :
    takeLf len (octet l.length :: (l ++ r)) = some (l, r) := by
  have hp : 2 ^ len ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hl
  have h8 : l.length < 256 :=
    Nat.lt_of_lt_of_le h (Nat.le_trans hp (by decide))
  have : field (octet l.length) 1 len = l.length := by
    rw [field_octet h8]; simp [Nat.mod_eq_of_lt h]
  simp [takeLf, this, takeN_append]

def decU16 (bs : Bytes) : Fin 65536 := ⟨beDecode bs % 65536, Nat.mod_lt _ (by decide)⟩

theorem decU16_encode (n : Fin 65536) : decU16 (beEncode 2 n.val) = n := by
  apply Fin.ext
  have h : n.val < 256 ^ 2 := by have := n.isLt; omega
  simp [decU16, beDecode_beEncode_of_lt h, Nat.mod_eq_of_lt n.isLt]

/-- Decodes one ciphering data set off the front. -/
def decodePrefix (bs : Bytes) : Option (CipheringDataSet × Bytes) :=
  (takeN 2 bs).bind fun (id, r1) =>
  (takeN 16 r1).bind fun (key, r2) =>
  (takeLf 5 r2).bind fun (c0, r3) =>
  (takeLf 4 r3).bind fun (eu, r4) =>
  (takeLf 4 r4).bind fun (nr, r5) =>
  (takeN 5 r5).bind fun (st, r6) =>
  (takeN 2 r6).bind fun (du, r7) =>
  (takeLv r7).bind fun (tb, r8) =>
  (TaiList.decode tb).map fun tl => (⟨decU16 id, key, c0, eu, nr, st, decU16 du, tl⟩, r8)

theorem decodePrefix_encode (d : CipheringDataSet) (h : d.wf) (r : Bytes) :
    decodePrefix (d.encode ++ r) = some (d, r) := by
  obtain ⟨hk, hc1, hc2, he, hn, hs, -, -, -, ht⟩ := h
  obtain ⟨id, key, c0, eu, nr, st, du, tl⟩ := d
  simp only at hk hc1 hc2 he hn hs ht
  have hid : (beEncode 2 id.val).length = 2 := by simp
  have hdu : (beEncode 2 du.val).length = 2 := by simp
  simp only [encode, decodePrefix, List.append_assoc, List.cons_append]
  rw [takeN_append hid]
  simp only [Option.bind_some]
  rw [takeN_append hk]
  simp only [Option.bind_some]
  rw [takeLf_enc (by decide) c0 _ (by omega)]
  simp only [Option.bind_some]
  rw [takeLf_enc (by decide) eu _ (by omega)]
  simp only [Option.bind_some]
  rw [takeLf_enc (by decide) nr _ (by omega)]
  simp only [Option.bind_some]
  rw [takeN_append hs]
  simp only [Option.bind_some]
  rw [takeN_append hdu]
  simp only [Option.bind_some]
  simp only [TaiList.encodeLv]
  rw [takeLv_lv ht.2]
  simp [TaiList.decode_encode_of_forall tl ht.1, decU16_encode]

end CipheringDataSet

/-- Ciphering key data: ciphering data sets. -/
structure CipheringKeyData where
  sets : List CipheringDataSet
  deriving Repr, DecidableEq

namespace CipheringKeyData

def encode (c : CipheringKeyData) : Bytes := c.sets.flatMap CipheringDataSet.encode

/-- At most 16 sets; the IE is 34 to 2675 octets (value part: at most 2672 octets). -/
def wf (c : CipheringKeyData) : Prop :=
  1 ≤ c.sets.length ∧ c.sets.length ≤ 16 ∧ (∀ d ∈ c.sets, d.wf) ∧ c.encode.length ≤ 2672

def decodeSets : Nat → Bytes → Option (List CipheringDataSet)
  | 0, _ => some []
  | _ + 1, [] => some []
  | n + 1, bs =>
    match CipheringDataSet.decodePrefix bs with
    | some (d, r) => (decodeSets n r).map (d :: ·)
    | none => none

/-- "The UE shall store the complete list received. If more than 16 ciphering data sets are
included in this information element, the UE shall store the first 16 ciphering data sets and
ignore the remaining octets of the information element." -/
@[req "REQ-24501-9.11.3.18C-001" "REQ-24501-9.11.3.18C-002"]
def decode (bs : Bytes) : Option CipheringKeyData := (decodeSets 16 bs).map (⟨·⟩)

theorem decodeSets_encode (ds : List CipheringDataSet) (hw : ∀ d ∈ ds, d.wf) :
    ∀ n, ds.length ≤ n → decodeSets n (ds.flatMap CipheringDataSet.encode) = some ds := by
  induction ds with
  | nil => intro n _; cases n <;> simp [decodeSets]
  | cons d ds ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 : d.wf := hw d (by simp)
    have h2 : ∀ x ∈ ds, x.wf := fun x hx => hw x (by simp [hx])
    have hne : d.encode ++ ds.flatMap CipheringDataSet.encode ≠ [] := by
      simp [CipheringDataSet.encode]
    simp only [List.flatMap_cons]
    cases hh : d.encode ++ ds.flatMap CipheringDataSet.encode with
    | nil => exact absurd hh hne
    | cons a b =>
      rw [← hh, decodeSets, CipheringDataSet.decodePrefix_encode d h1]
      · simp [ih h2 m (by simp at hn; omega)]
      · exact hne

theorem decode_encode (c : CipheringKeyData) (h : c.wf) : decode c.encode = some c := by
  obtain ⟨-, h2, h3, -⟩ := h
  simp [decode, encode, decodeSets_encode c.sets h3 16 h2]

end CipheringKeyData

/-- A ciphering data set applicable to E-UTRA positioning SIB type 1-1 (octet k+2, bit 8),
c0 = AA, validity from 2026-12-18 10:30 (BCD, swapped nibbles: 62 21 81 01 03), 60 minutes,
applicable in the whole serving PLMN. -/
def exampleSet : CipheringDataSet :=
  ⟨1, List.replicate 16 0x11, [0xAA], [0x80], [], [0x62, 0x21, 0x81, 0x01, 0x03], 60, ⟨[]⟩⟩

#guard exampleSet.encode =
  [0x00, 0x01] ++ List.replicate 16 0x11 ++ [0x01, 0xAA, 0x01, 0x80, 0x00,
    0x62, 0x21, 0x81, 0x01, 0x03, 0x00, 0x3C, 0x00]
#guard (CipheringKeyData.decode (CipheringKeyData.encode ⟨[exampleSet]⟩)) = some ⟨[exampleSet]⟩
#guard EutraPosSib.applicable [0x80] .t1_1
#guard !EutraPosSib.applicable [0x80] .t1_2
#guard !EutraPosSib.applicable [0x80] .t2_1
#guard unassignedZero EutraPosSib.positions [0, 0, 0, 0, 0, 0xF8]
#guard !unassignedZero EutraPosSib.positions [0, 0, 0, 0, 0, 0x01]
#guard unassignedZero NrPosSib.positions [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
-- The unassigned bits 3 to 1 of octet k+7 are not consulted (here set to one).
#guard EutraPosSib.applicable [0, 0, 0, 0, 0, 0x07] .t1_12 = false
example : exampleSet.wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  exact ⟨by decide, by decide⟩

end FiveGLean.TS24501.IE.Mm1
