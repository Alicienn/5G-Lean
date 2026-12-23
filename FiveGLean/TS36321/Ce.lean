/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.Pdu

/-!
# TS 36.321 clause 6.1.3: MAC control elements

In plain words: control elements are the small messages the MAC layers of the
phone and the base station exchange inside a MAC PDU: "here is how much data
I have waiting" (buffer status report), "adjust your transmit timing"
(timing advance command), "switch this secondary cell on" and so on. Each one
has a fixed or computable size and a bit layout drawn in a figure; the layouts
used here were checked against the rendered figures of the document.

Every codec has a round-trip theorem: parsing what was built gives it back.
The buffer size tables (6.1.3.1-1, 6.1.3.1-2 and 6.1.3.10-1) map a number of
bytes to an index; the theorems say the chosen range really contains the
number.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Buffer size and data volume tables -/

/-- Upper bounds of table 6.1.3.1-1: index `i` covers
`(bound (i-1), bound i]`, index 0 is "BS = 0" and index 63 is `BS > 150000`. -/
def bsBounds : List Nat :=
  [0, 10, 12, 14, 17, 19, 22, 26, 31, 36, 42, 49, 57, 67, 78, 91, 107, 125, 146, 171, 200,
    234, 274, 321, 376, 440, 515, 603, 706, 826, 967, 1132, 1326, 1552, 1817, 2127, 2490,
    2915, 3413, 3995, 4677, 5476, 6411, 7505, 8787, 10287, 12043, 14099, 16507, 19325,
    22624, 26487, 31009, 36304, 42502, 49759, 58255, 68201, 79846, 93479, 109439, 128125,
    150000]

/-- Upper bounds of the extended table 6.1.3.1-2 (`extendedBSR-Sizes`). -/
def bsBoundsExt : List Nat :=
  [0, 10, 13, 16, 19, 23, 29, 35, 43, 53, 65, 80, 98, 120, 147, 181, 223, 274, 337, 414, 509,
    625, 769, 945, 1162, 1429, 1757, 2161, 2657, 3267, 4017, 4940, 6074, 7469, 9185, 11294,
    13888, 17077, 20999, 25822, 31752, 39045, 48012, 59039, 72598, 89272, 109774, 134986,
    165989, 204111, 250990, 308634, 379519, 466683, 573866, 705666, 867737, 1067031,
    1312097, 1613447, 1984009, 2439678, 3000000]

/-- Upper bounds of the data volume table 6.1.3.10-1. -/
def dvBounds : List Nat := [0, 10, 14, 19, 26, 36, 49, 67, 91, 125, 171, 234, 321, 768, 1500]

/-- Index of the first bound that is at least `v` (the length of the list
when `v` exceeds them all). -/
def levelOf : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, v => if v ≤ b then 0 else levelOf bs v + 1

theorem levelOf_le_length (bs : List Nat) (v : Nat) : levelOf bs v ≤ bs.length := by
  induction bs with
  | nil => simp [levelOf]
  | cons b bs ih => simp only [levelOf, List.length_cons]; split <;> omega

/-- The value lies at or below the upper bound of its level. -/
theorem levelOf_upper (bs : List Nat) (v : Nat) (h : levelOf bs v < bs.length) :
    v ≤ bs.getD (levelOf bs v) 0 := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hv : v ≤ b
    · simp [levelOf, hv]
    · simp only [levelOf, ite_eq_right hv, List.length_cons] at h ⊢
      simpa using ih (by omega)

/-- The value is above every bound below its level. -/
theorem levelOf_lower (bs : List Nat) (v i : Nat) (h : i < levelOf bs v) : bs.getD i 0 < v := by
  induction bs generalizing i with
  | nil => simp [levelOf] at h
  | cons b bs ih =>
    by_cases hv : v ≤ b
    · simp [levelOf, hv] at h
    · simp only [levelOf, ite_eq_right hv] at h
      cases i with
      | zero => simp; omega
      | succ i => simpa using ih i (by omega)

theorem levelOf_mono (bs : List Nat) {a b : Nat} (h : a ≤ b) : levelOf bs a ≤ levelOf bs b := by
  induction bs with
  | nil => simp [levelOf]
  | cons x bs ih =>
    simp only [levelOf]
    split
    · omega
    · next ha => rw [ite_eq_right (by omega : ¬ b ≤ x)]; omega

/-- The buffer size index of a BSR. -/
@[req "REQ-36321-6.1.3.1-001"]
def bsIndex (extended : Bool) (bytes : Nat) : Nat :=
  levelOf (if extended then bsBoundsExt else bsBounds) bytes

/-- Both tables have indices 0 to 63. -/
theorem bsIndex_lt (e : Bool) (v : Nat) : bsIndex e v < 64 := by
  have h := levelOf_le_length (if e then bsBoundsExt else bsBounds) v
  unfold bsIndex
  cases e <;> simp [bsBounds, bsBoundsExt] at h ⊢ <;> omega

/-- The data volume index of a DPR. -/
def dvIndex (bytes : Nat) : Nat := levelOf dvBounds bytes

theorem dvIndex_lt (v : Nat) : dvIndex v < 16 := by
  have h := levelOf_le_length dvBounds v
  unfold dvIndex
  simp [dvBounds] at h ⊢
  omega

/-- The bytes that count in a buffer status: the data available for
transmission in RLC and PDCP, RLC and MAC headers excluded (6.1.3.1). -/
@[req "REQ-36321-6.1.3.1-001" "REQ-36321-6.1.3.1-002"]
def bufferBytes (rlcData pdcpData : Nat) : Nat := rlcData + pdcpData

/-- Bytes of a DPR data volume: PDCP, RLC and RRC layer data (6.1.3.10). -/
@[req "REQ-36321-6.1.3.10-001"]
def dataVolumeBytes (rlcData pdcpData rrcData : Nat) : Nat := rlcData + pdcpData + rrcData

/-! ## BSR control elements -/

/-- Short and truncated BSR: LCG ID (2 bits) and buffer size (6 bits). -/
structure ShortBsr where
  lcg : Fin 4
  size : Fin 64
  deriving Repr, DecidableEq

def ShortBsr.encode (b : ShortBsr) : Bytes := [octet (b.lcg.val * 64 + b.size.val)]

def ShortBsr.decode : Bytes → Option ShortBsr
  | [a] => some ⟨⟨a.toNat / 64, by have := a.toNat_lt; omega⟩, ⟨a.toNat % 64, by omega⟩⟩
  | _ => none

theorem ShortBsr.decode_encode (b : ShortBsr) : ShortBsr.decode b.encode = some b := by
  have h : (octet (b.lcg.val * 64 + b.size.val)).toNat = b.lcg.val * 64 + b.size.val :=
    toNat_octet (by omega)
  cases b with
  | mk l s =>
    simp only [ShortBsr.encode, ShortBsr.decode, h, Option.some.injEq, ShortBsr.mk.injEq]
    constructor <;> (ext; simp only; omega)

/-- Long BSR: the buffer sizes of LCG 0 to 3, 6 bits each (3 octets). -/
structure LongBsr where
  s0 : Fin 64
  s1 : Fin 64
  s2 : Fin 64
  s3 : Fin 64
  deriving Repr, DecidableEq

def LongBsr.value (b : LongBsr) : Nat :=
  b.s0.val * 262144 + b.s1.val * 4096 + b.s2.val * 64 + b.s3.val

def LongBsr.encode (b : LongBsr) : Bytes := beEncode 3 b.value

def LongBsr.ofValue (v : Nat) : LongBsr :=
  ⟨⟨v / 262144 % 64, by omega⟩, ⟨v / 4096 % 64, by omega⟩, ⟨v / 64 % 64, by omega⟩,
    ⟨v % 64, by omega⟩⟩

def LongBsr.decode (bs : Bytes) : Option LongBsr :=
  if bs.length = 3 then some (LongBsr.ofValue (beDecode bs)) else none

theorem LongBsr.decode_encode (b : LongBsr) : LongBsr.decode b.encode = some b := by
  have hv : b.value < 256 ^ 3 := by unfold LongBsr.value; omega
  have hl : b.encode.length = 3 := by simp [LongBsr.encode, beEncode]
  rw [LongBsr.decode, ite_eq_left hl, LongBsr.encode, beDecode_beEncode_of_lt hv]
  cases b with
  | mk a b c d =>
    simp only [LongBsr.ofValue, LongBsr.value, Option.some.injEq, LongBsr.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext; simp only; omega)

/-! ## Single-octet elements -/

/-- An octet made of an `a`-bit field followed by a field of `8 - a` bits. -/
def twoFields (scale hi lo : Nat) : Bytes := [octet (hi * scale + lo)]

theorem toNat_twoFields {scale hi lo : Nat} (hl : lo < scale) (hh : hi * scale + lo < 256) :
    ∃ b, twoFields scale hi lo = [b] ∧ b.toNat / scale = hi ∧ b.toNat % scale = lo := by
  refine ⟨octet (hi * scale + lo), rfl, ?_, ?_⟩ <;> rw [toNat_octet hh]
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- Timing Advance Command: TAG Id (2 bits), TA index (6 bits). -/
structure TaCommand where
  tag : Fin 4
  ta : Fin 64
  deriving Repr, DecidableEq

def TaCommand.encode (c : TaCommand) : Bytes := [octet (c.tag.val * 64 + c.ta.val)]

def TaCommand.decode : Bytes → Option TaCommand
  | [a] => some ⟨⟨a.toNat / 64, by have := a.toNat_lt; omega⟩, ⟨a.toNat % 64, by omega⟩⟩
  | _ => none

theorem TaCommand.decode_encode (c : TaCommand) : TaCommand.decode c.encode = some c := by
  have h : (octet (c.tag.val * 64 + c.ta.val)).toNat = c.tag.val * 64 + c.ta.val :=
    toNat_octet (by omega)
  cases c
  simp only [TaCommand.encode, TaCommand.decode, h, Option.some.injEq, TaCommand.mk.injEq]
  constructor <;> (ext; simp only; omega)

/-- PHR: two reserved bits (0) and the power headroom level (6 bits). -/
def encodePhr (ph : Fin 64) : Bytes := [octet ph.val]

/-- Reserved bits are ignored on receipt (6.1.1). -/
def decodePhr : Bytes → Option (Fin 64)
  | [a] => some ⟨a.toNat % 64, by omega⟩
  | _ => none

theorem decodePhr_encodePhr (ph : Fin 64) : decodePhr (encodePhr ph) = some ph := by
  have h : (octet ph.val).toNat = ph.val := toNat_octet (by omega)
  simp only [encodePhr, decodePhr, h, Option.some.injEq]
  ext; simp only; omega

/-- DPR with a 2-bit PH: `R R PH(2) DV(4)` (figure 6.1.3.10-1). -/
def encodeDpr (ph : Fin 4) (dv : Fin 16) : Bytes := [octet (ph.val * 16 + dv.val)]

/-- DPR with extended PH reporting: `PH(4) DV(4)` (figure 6.1.3.10-1a). -/
def encodeDprExt (ph : Fin 16) (dv : Fin 16) : Bytes := [octet (ph.val * 16 + dv.val)]

def decodeDpr : Bytes → Option (Fin 4 × Fin 16)
  | [a] => some (⟨a.toNat / 16 % 4, by omega⟩, ⟨a.toNat % 16, by omega⟩)
  | _ => none

theorem decodeDpr_encodeDpr (ph : Fin 4) (dv : Fin 16) :
    decodeDpr (encodeDpr ph dv) = some (ph, dv) := by
  have h : (octet (ph.val * 16 + dv.val)).toNat = ph.val * 16 + dv.val := toNat_octet (by omega)
  simp only [encodeDpr, decodeDpr, h, Option.some.injEq, Prod.mk.injEq]
  constructor <;> (ext; simp only; omega)

/-- AS RAI codepoints (table 6.1.3.19-1). -/
inductive AsRai where
  | noInformation
  | noSubsequentData
  | singleDlExpected
  | reserved
  deriving Repr, DecidableEq

def AsRai.code : AsRai → Fin 4
  | .noInformation => 0
  | .noSubsequentData => 1
  | .singleDlExpected => 2
  | .reserved => 3

def AsRai.ofCode (c : Fin 4) : AsRai :=
  if c.val = 0 then .noInformation else if c.val = 1 then .noSubsequentData
  else if c.val = 2 then .singleDlExpected else .reserved

theorem AsRai.ofCode_code (r : AsRai) : AsRai.ofCode r.code = r := by cases r <;> rfl

/-- DCQR and AS RAI: `AS RAI(2) R R quality(4)` (figure 6.1.3.19-1). -/
def encodeDcqrAsRai (rai : AsRai) (quality : Fin 16) : Bytes :=
  [octet (rai.code.val * 64 + quality.val)]

def decodeDcqrAsRai : Bytes → Option (AsRai × Fin 16)
  | [a] => some (AsRai.ofCode ⟨a.toNat / 64, by have := a.toNat_lt; omega⟩,
      ⟨a.toNat % 16, by omega⟩)
  | _ => none

theorem decodeDcqrAsRai_encode (r : AsRai) (q : Fin 16) :
    decodeDcqrAsRai (encodeDcqrAsRai r q) = some (r, q) := by
  have h : (octet (r.code.val * 64 + q.val)).toNat = r.code.val * 64 + q.val :=
    toNat_octet (by have := r.code.isLt; omega)
  have h1 : (⟨(r.code.val * 64 + q.val) / 64, by have := r.code.isLt; omega⟩ : Fin 4) = r.code := by
    ext; simp only; omega
  simp only [encodeDcqrAsRai, decodeDcqrAsRai, h, h1, AsRai.ofCode_code, Option.some.injEq,
    Prod.mk.injEq, true_and]
  ext; simp only; omega

/-- Differential Koffset: `R R value(6)` (figure 6.1.3.21-1). -/
def encodeDiffKoffset (k : Fin 64) : Bytes := [octet k.val]

/-- GNSS Measurement Command: `T R R R gap length(4)` (figure 6.1.3.22-1). -/
structure GnssMeasCmd where
  /-- `true` (T = 1): store the gap length for autonomous measurement. -/
  autonomous : Bool
  gapLength : Fin 16
  deriving Repr, DecidableEq

def GnssMeasCmd.encode (c : GnssMeasCmd) : Bytes :=
  [octet ((if c.autonomous then 128 else 0) + c.gapLength.val)]

def GnssMeasCmd.decode : Bytes → Option GnssMeasCmd
  | [a] => some ⟨a.toNat / 128 == 1, ⟨a.toNat % 16, by omega⟩⟩
  | _ => none

theorem GnssMeasCmd.decode_encode (c : GnssMeasCmd) : GnssMeasCmd.decode c.encode = some c := by
  cases c with
  | mk t g =>
    have h : (octet ((if t then 128 else 0) + g.val)).toNat = (if t then 128 else 0) + g.val :=
      toNat_octet (by split <;> omega)
    simp only [GnssMeasCmd.encode, GnssMeasCmd.decode, h, Option.some.injEq,
      GnssMeasCmd.mk.injEq]
    constructor
    · cases t <;> simp <;> omega
    · ext; cases t <;> simp <;> omega

/-- Seconds of a GNSS measurement gap length (table 6.1.3.22-1). -/
def gnssGapSeconds (c : Fin 16) : Option Nat :=
  [1, 2, 3, 4, 5, 6, 7, 13, 19, 25, 31][c.val]?

/-- GNSS Validity Duration Report: `R R R R duration(4)`. -/
def encodeGnssValidity (d : Fin 16) : Bytes := [octet d.val]

/-- Timing Advance Report: `R R TA(14)` over two octets (figure 6.1.3.20-1). -/
def encodeTaReport (ta : Fin 16384) : Bytes := beEncode 2 ta.val

def decodeTaReport (bs : Bytes) : Option (Fin 16384) :=
  if bs.length = 2 then some ⟨beDecode bs % 16384, by omega⟩ else none

theorem decodeTaReport_encodeTaReport (ta : Fin 16384) :
    decodeTaReport (encodeTaReport ta) = some ta := by
  have h : ta.val < 256 ^ 2 := by omega
  have hl : (encodeTaReport ta).length = 2 := by simp [encodeTaReport, beEncode]
  rw [decodeTaReport, ite_eq_left hl, encodeTaReport, Option.some.injEq]
  ext
  simp only [beDecode_beEncode_of_lt h]
  omega

/-- C-RNTI control element: the 16-bit C-RNTI. -/
def encodeCrnti (r : Fin 65536) : Bytes := beEncode 2 r.val

/-- UE Contention Resolution Identity: the first 48 bits of the CCCH SDU. -/
def crIdentity (ccchSdu : Bytes) : Bytes := ccchSdu.take 6

/-- The identity matches the 48 first bits of the CCCH SDU sent in Msg3. -/
def crMatches (identity ccchSdu : Bytes) : Bool := identity == crIdentity ccchSdu

theorem crMatches_self (sdu : Bytes) : crMatches (crIdentity sdu) sdu = true := by
  simp [crMatches]

/-- With rach-Skip or rach-SkipSCG (a UL DCCH transmission) the contents of
the identity are ignored: any value counts. -/
@[req "REQ-36321-6.1.3.4-001"]
def crAccepted (rachSkip : Bool) (identity ccchSdu : Bytes) : Bool :=
  rachSkip || crMatches identity ccchSdu

theorem crAccepted_rachSkip (i s : Bytes) : crAccepted true i s = true := rfl

/-- Recommended bit rate: `LCID(4) UL/DL(1) BitRate(6) X(1) R(4)`. -/
structure RecBitRate where
  lcid : Fin 16
  uplink : Bool
  rate : Fin 64
  multiplier : Bool
  deriving Repr, DecidableEq

def RecBitRate.value (r : RecBitRate) : Nat :=
  r.lcid.val * 4096 + (if r.uplink then 2048 else 0) + r.rate.val * 32
    + (if r.multiplier then 16 else 0)

def RecBitRate.encode (r : RecBitRate) : Bytes := beEncode 2 r.value

def RecBitRate.ofValue (v : Nat) : RecBitRate :=
  ⟨⟨v / 4096 % 16, by omega⟩, v / 2048 % 2 == 1, ⟨v / 32 % 64, by omega⟩, v / 16 % 2 == 1⟩

def RecBitRate.decode (bs : Bytes) : Option RecBitRate :=
  if bs.length = 2 then some (RecBitRate.ofValue (beDecode bs)) else none

theorem RecBitRate.decode_encode (r : RecBitRate) : RecBitRate.decode r.encode = some r := by
  have hv : r.value < 256 ^ 2 := by unfold RecBitRate.value; split <;> split <;> omega
  have hl : r.encode.length = 2 := by simp [RecBitRate.encode, beEncode]
  rw [RecBitRate.decode, ite_eq_left hl, RecBitRate.encode, beDecode_beEncode_of_lt hv]
  cases r with
  | mk l u b m =>
    simp only [RecBitRate.ofValue, RecBitRate.value, Option.some.injEq, RecBitRate.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext; cases u <;> cases m <;> simp <;> omega
    · cases u <;> cases m <;> simp <;> omega
    · ext; cases u <;> cases m <;> simp <;> omega
    · cases u <;> cases m <;> simp <;> omega

/-- Bit rate field (table 6.1.3.13-1), kbit/s. Index 0 means "no
recommendation"; indices from 57 are reserved. -/
def bitRateKbps (i : Fin 64) : Option Nat :=
  [none, some 0, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36,
    some 40, some 48, some 56, some 72, some 88, some 104, some 120, some 140, some 160,
    some 180, some 200, some 220, some 240, some 260, some 280, some 300, some 350, some 400,
    some 450, some 500, some 600, some 700, some 800, some 900, some 1000, some 1100,
    some 1200, some 1300, some 1400, some 1500, some 1750, some 2000, some 2250, some 2500,
    some 2750, some 3000, some 3500, some 4000, some 4500, some 5000, some 5500, some 6000,
    some 6500, some 7000, some 7500, some 8000].getD i.val none

/-- Logical channel identity of the recommended bit rate element
(table 6.1.3.13-2); codepoint 0 is reserved. -/
def bitRateLcid (c : Fin 16) : Option Nat :=
  if c.val = 0 then none else if c.val = 1 then some 32 else if c.val = 2 then some 33
  else if c.val ≤ 10 then some c.val else some (c.val + 23)

/-! ## Cell bitmaps: activation, hibernation, AUL confirmation, duplication -/

/-- Fields `C1 .. C31` of an activation, hibernation or AUL confirmation
element: octet 0 holds `C7 .. C1` and the reserved bit, octet `k` holds
`C(8k+7) .. C(8k)`. `long` selects the four-octet format, used when some
ServCellIndex exceeds 7. -/
def encodeCellBitmap (long : Bool) (c : Fin 32 → Bool) : Bytes :=
  let oct (k : Nat) : UInt8 := octet
    (((List.range 8).map (fun j =>
      if h : 8 * k + j < 32 then
        (if c ⟨8 * k + j, h⟩ && decide (8 * k + j ≠ 0) then 2 ^ j else 0) else 0)).sum)
  if long then [oct 0, oct 1, oct 2, oct 3] else [oct 0]

/-- The value of field `Ci` in a received element (`false` when the element
is too short to hold it). -/
def cellBit (bs : Bytes) (i : Fin 32) : Bool :=
  match bs[i.val / 8]? with
  | some b => b.toNat / 2 ^ (i.val % 8) % 2 == 1
  | none => false

/-- The long format is used when a ServCellIndex is larger than 7. -/
def longBitmap (servCellIndexes : List Nat) : Bool := servCellIndexes.any (7 < ·)

theorem encodeCellBitmap_length (long : Bool) (c : Fin 32 → Bool) :
    (encodeCellBitmap long c).length = if long then 4 else 1 := by
  unfold encodeCellBitmap; cases long <;> rfl

/-- An octet built from the seven fields `C1 .. C7` leaves its reserved bit
0. -/
theorem reservedBit_zero : ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
    (octet ((if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)
      + (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0)
      + (if b7 then 128 else 0))).toNat % 2 = 0 := by decide

/-- The reserved bit (position of `C0`) is sent as 0. -/
theorem cellBit_reserved (c : Fin 32 → Bool) : cellBit (encodeCellBitmap false c) 0 = false := by
  have h := reservedBit_zero (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  have e : encodeCellBitmap false c = [octet ((if c 1 then 2 else 0) + (if c 2 then 4 else 0)
      + (if c 3 then 8 else 0) + (if c 4 then 16 else 0) + (if c 5 then 32 else 0)
      + (if c 6 then 64 else 0) + (if c 7 then 128 else 0))] := by
    simp [encodeCellBitmap, List.range_succ, Nat.add_assoc]
  rw [e]
  unfold cellBit
  simp only [Fin.val_zero, Nat.zero_div, List.getElem?_cons_zero, Nat.zero_mod, Nat.pow_zero,
    Nat.div_one, h]
  rfl

/-- SCell state asked for by the pair (Hibernation `Ci`, Activation `Ci`)
when both elements are received (table 6.1.3.15-1). -/
inductive SCellCmdState where
  | deactivated
  | activated
  | reservedCombination
  | dormant
  deriving Repr, DecidableEq

@[req "REQ-36321-6.1.3.15-004" "REQ-36321-6.1.3.15-005"]
def combinedState (hibernation activation : Bool) : SCellCmdState :=
  match hibernation, activation with
  | false, false => .deactivated
  | false, true => .activated
  | true, false => .reservedCombination
  | true, true => .dormant

/-- With only an Activation/Deactivation element, `Ci = 1` activates an SCell
that is activated or deactivated (and is ignored otherwise), `Ci = 0`
deactivates it. A field for an unconfigured index is ignored. -/
inductive SCellState where
  | deactivated
  | activated
  | dormant
  deriving Repr, DecidableEq

@[req "REQ-36321-6.1.3.8-001" "REQ-36321-6.1.3.8-002" "REQ-36321-6.1.3.8-003"]
def applyActivation (configured ci : Bool) (s : SCellState) : SCellState :=
  if !configured then s
  else if ci then (if s = .dormant then s else .activated)
  else .deactivated

/-- With only a Hibernation element, `Ci = 1` makes the SCell dormant and
`Ci = 0` activates it from activated or dormant (otherwise ignored). -/
@[req "REQ-36321-6.1.3.15-001" "REQ-36321-6.1.3.15-002" "REQ-36321-6.1.3.15-003"]
def applyHibernation (configured ci : Bool) (s : SCellState) : SCellState :=
  if !configured then s
  else if ci then .dormant
  else if s = .deactivated then s else .activated

/-- Unconfigured indexes are ignored by both elements. -/
theorem applyActivation_unconfigured (ci : Bool) (s : SCellState) :
    applyActivation false ci s = s := rfl

theorem applyHibernation_unconfigured (ci : Bool) (s : SCellState) :
    applyHibernation false ci s = s := rfl

/-- A `Ci = 1` Activation field never wakes a dormant cell. -/
theorem applyActivation_dormant_kept : applyActivation true true .dormant = .dormant := rfl

/-- AUL confirmation: `Ci = 1` iff a PDCCH with AUL activation or release for
SCell `i` was received in the TTI that triggered the confirmation. -/
@[req "REQ-36321-6.1.3.16-001"]
def aulConfirmationField (configured pdcchInTriggerTti : Bool) : Bool :=
  configured && pdcchInTriggerTti

/-- PDCP duplication activation/deactivation: one octet of `D1 .. D8`; `Di`
is bit `i - 1` (figure 6.1.3.17-1). -/
def duplicationBit (octet_ : UInt8) (i : Fin 8) : Bool := octet_.toNat / 2 ^ i.val % 2 == 1

/-- `Di = 1` asks to activate duplication of the `i`-th DRB, `0` to
deactivate it. -/
@[req "REQ-36321-6.1.3.17-001"]
def duplicationCommand (octet_ : UInt8) (i : Fin 8) : Bool := duplicationBit octet_ i

/-! ## Power headroom report entries (extended and dual connectivity PHR) -/

/-- One power headroom entry: `P V PH(6)`, followed by `R R PCMAX(6)` exactly
when `V = 0`. -/
structure PhEntry where
  p : Bool
  ph : Fin 64
  /-- `none` means `V = 1` (reference format, no PCMAX octet). -/
  pcmax : Option (Fin 64)
  deriving Repr, DecidableEq

def PhEntry.encode (e : PhEntry) : Bytes :=
  let v := if e.pcmax.isNone then 64 else 0
  let first := octet ((if e.p then 128 else 0) + v + e.ph.val)
  match e.pcmax with
  | some c => [first, octet c.val]
  | none => [first]

def PhEntry.decode : Bytes → Option (PhEntry × Bytes)
  | [] => none
  | a :: rest =>
    let p := a.toNat / 128 == 1
    let ph : Fin 64 := ⟨a.toNat % 64, by omega⟩
    if a.toNat / 64 % 2 = 1 then some (⟨p, ph, none⟩, rest)
    else match rest with
      | c :: rest' => some (⟨p, ph, some ⟨c.toNat % 64, by omega⟩⟩, rest')
      | [] => none

theorem PhEntry.decode_encode (e : PhEntry) (rest : Bytes) :
    PhEntry.decode (e.encode ++ rest) = some (e, rest) := by
  cases e with
  | mk p ph pc =>
    have hph := ph.isLt
    cases pc with
    | none =>
      have h : (octet ((if p then 128 else 0) + 64 + ph.val)).toNat
          = (if p then 128 else 0) + 64 + ph.val := toNat_octet (by split <;> omega)
      have hv : ((if p then 128 else 0) + 64 + ph.val) / 64 % 2 = 1 := by split <;> omega
      have hp : (((if p then 128 else 0) + 64 + ph.val) / 128 == 1) = p := by
        cases p <;> simp <;> omega
      have hm : (⟨((if p then 128 else 0) + 64 + ph.val) % 64, by omega⟩ : Fin 64) = ph := by
        ext; cases p <;> simp <;> omega
      simp [PhEntry.encode, PhEntry.decode, h, hv, hp, hm]
    | some c =>
      have h : (octet ((if p then 128 else 0) + ph.val)).toNat
          = (if p then 128 else 0) + ph.val := toNat_octet (by split <;> omega)
      have h2 : (octet c.val).toNat = c.val := toNat_octet (by omega)
      have hv : ¬ ((if p then 128 else 0) + ph.val) / 64 % 2 = 1 := by split <;> omega
      have hp : (((if p then 128 else 0) + ph.val) / 128 == 1) = p := by
        cases p <;> simp <;> omega
      have hm : (⟨((if p then 128 else 0) + ph.val) % 64, by omega⟩ : Fin 64) = ph := by
        ext; cases p <;> simp <;> omega
      have hc : (⟨c.val % 64, by omega⟩ : Fin 64) = c := by ext; simp only; omega
      simp [PhEntry.encode, PhEntry.decode, h, h2, hv, hp, hm, hc]

/-- Power backoff bit `P`: 1 if PCMAX would have differed without backoff due
to power management. -/
@[req "REQ-36321-6.1.3.6-001" "REQ-36321-6.1.3.6-004"]
def pBit (pcmaxWithBackoff pcmaxWithoutBackoff : Nat) : Bool :=
  pcmaxWithBackoff != pcmaxWithoutBackoff

/-- With EN-DC, NGEN-DC or NE-DC and no dynamic power sharing, the octets of a
serving cell of the other MAC entity may be omitted; in NE-DC the PCell of the
other entity is kept. -/
@[req "REQ-36321-6.1.3.6-002" "REQ-36321-6.1.3.6-003"]
def mayOmitOtherCell (neDc dynamicSharing isOtherPCell : Bool) : Bool :=
  !dynamicSharing && !(neDc && isOtherPCell)

theorem mayOmit_neDc_pcell (d : Bool) : mayOmitOtherCell true d true = false := by
  cases d <;> rfl

/-- Octets of the Extended PHR: presence bitmap(s) then the entries, in the
order chosen by the caller (Type 2, Type 1, Type 3 of the PCell, then SCells by
index). -/
def encodeExtendedPhr (long : Bool) (present : Fin 32 → Bool) (entries : List PhEntry) : Bytes :=
  encodeCellBitmap long present ++ (entries.map PhEntry.encode).flatten

/-- Parse `n` entries. -/
def decodePhEntries : Nat → Bytes → Option (List PhEntry)
  | 0, [] => some []
  | 0, _ => none
  | n + 1, bs =>
    match PhEntry.decode bs with
    | some (e, rest) =>
      match decodePhEntries n rest with
      | some es => some (e :: es)
      | none => none
    | none => none

theorem decodePhEntries_encode (es : List PhEntry) :
    decodePhEntries es.length (es.map PhEntry.encode).flatten = some es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, decodePhEntries,
      PhEntry.decode_encode, ih]

/-! ## MCH scheduling information -/

/-- One MTCH of the MSI: LCID (5 bits) and Stop MTCH (11 bits); 2047 means
"not scheduled", 2043 to 2046 are reserved. -/
structure MtchStop where
  lcid : Fin 32
  stop : Fin 2048
  deriving Repr, DecidableEq

def MtchStop.encode (m : MtchStop) : Bytes := beEncode 2 (m.lcid.val * 2048 + m.stop.val)

def MtchStop.ofValue (v : Nat) : MtchStop :=
  ⟨⟨v / 2048 % 32, by omega⟩, ⟨v % 2048, by omega⟩⟩

def MtchStop.scheduled (m : MtchStop) : Bool := m.stop.val != 2047

def MtchStop.reserved (m : MtchStop) : Bool := 2043 ≤ m.stop.val && m.stop.val ≤ 2046

/-- Parse `n` MTCH entries. -/
def decodeMsi : Nat → Bytes → Option (List MtchStop × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, a :: b :: rest =>
    match decodeMsi n rest with
    | some (l, r) => some (MtchStop.ofValue (a.toNat * 256 + b.toNat) :: l, r)
    | none => none
  | _ + 1, _ => none

theorem MtchStop.encode_eq (m : MtchStop) :
    ∃ a b, m.encode = [a, b] ∧ MtchStop.ofValue (a.toNat * 256 + b.toNat) = m := by
  have hv : m.lcid.val * 2048 + m.stop.val < 256 ^ 2 := by omega
  have hl : m.encode.length = 2 := by simp [MtchStop.encode, beEncode]
  have hd : beDecode m.encode = m.lcid.val * 2048 + m.stop.val := by
    rw [MtchStop.encode, beDecode_beEncode_of_lt hv]
  match h : m.encode, hl with
  | [a, b], _ =>
    refine ⟨a, b, rfl, ?_⟩
    have : a.toNat * 256 + b.toNat = m.lcid.val * 2048 + m.stop.val := by
      rw [← hd, h]; simp [beDecode]
    rw [this]
    cases m with
    | mk l s =>
      simp only [MtchStop.ofValue, MtchStop.mk.injEq]
      constructor <;> (ext; simp only; omega)

/-- The MSI of `n` MTCHs decodes back, leaving the following octets (the
suspension list of the Extended MSI) untouched. -/
@[req "REQ-36321-6.1.3.7-001" "REQ-36321-6.1.3.7-002" "REQ-36321-6.1.3.7-003"]
theorem decodeMsi_encode (l : List MtchStop) (rest : Bytes) :
    decodeMsi l.length ((l.map MtchStop.encode).flatten ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨a, b, he, hd⟩ := MtchStop.encode_eq m
    simp only [List.map_cons, List.flatten_cons, he, List.cons_append, List.nil_append,
      List.length_cons, decodeMsi, ih, hd]

/-- One suspension entry of the Extended MSI: LCID (5 bits) and `S` = 000. -/
def encodeSuspend (lcid : Fin 32) : UInt8 := octet (lcid.val * 8)

/-- Parse a suspension octet; values of `S` other than 000 are reserved. -/
@[req "REQ-36321-6.1.3.7-005" "REQ-36321-6.1.3.7-006" "REQ-36321-6.1.3.7-007"]
def decodeSuspend (b : UInt8) : Option (Fin 32) :=
  if b.toNat % 8 = 0 then some ⟨b.toNat / 8 % 32, by omega⟩ else none

theorem decodeSuspend_encodeSuspend (l : Fin 32) : decodeSuspend (encodeSuspend l) = some l := by
  have h : (octet (l.val * 8)).toNat = l.val * 8 := toNat_octet (by omega)
  simp only [encodeSuspend, decodeSuspend, h, Nat.mul_mod_left, ite_true, Option.some.injEq]
  ext; simp only; omega

/-- The suspended LCIDs are a subset of the MTCH LCIDs of the same MSI. -/
@[req "REQ-36321-6.1.3.7-004"]
def suspendSubset (suspended : List (Fin 32)) (mtch : List MtchStop) : Bool :=
  suspended.all (fun l => mtch.any (fun m => m.lcid == l))

/-! ## Padding (6.1.6, 6.1.7) -/

/-- Padding at the end of an SL-SCH or MCH PDU may have any value: the reader
keeps only the announced octets. -/
@[req "REQ-36321-6.1.6-001" "REQ-36321-6.1.7-001"]
def stripPadding (announced : Nat) (bs : Bytes) : Bytes := bs.take announced

theorem stripPadding_any (p pad : Bytes) : stripPadding p.length (p ++ pad) = p := by
  simp [stripPadding]

end FiveGLean.TS36321
