/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.TS38323.Basic

/-!
# TS 38.323 clause 6: PDCP PDU formats

In plain words: a PDCP Data PDU is a short header (the sequence number, and
on some bearers a D/C bit, an SDU type and a sidelink key identity), the
packet, and optionally a 4-octet integrity tag MAC-I at the end. A PDCP
Control PDU carries feedback for the peer: a status report (which packets
arrived), header-compression feedback (ROHC, EHC, UDC) or an SN gap report.

The bit layouts below are those of figures 6.2.2.1-1 to 6.2.3.5-1. Fields
are written most significant bit first (6.3.1). Reserved bits are written as
0 and ignored on receipt (6.3.6). Reserved values (SDU type `101`-`111`, PDU
type `101`-`111`) make the PDU invalid (5.10).

A PDCP PDU is delimited by the lower layer (RLC hands over one whole PDU), so
the decoders here read a whole octet string: the data field runs to the end
of the PDU, minus the 4 octets of MAC-I when the bearer carries one. The
round-trip theorems are `decode (encode p) = .ok p`.

| Format | Figure | Header |
|---|---|---|
| `srb` | 6.2.2.1-1 | `R R R R SN(12)` + data + MAC-I |
| `drb12` | 6.2.2.2-1 | `D/C R R R SN(12)` + data + MAC-I (optional) |
| `drb18` | 6.2.2.3-1 | `D/C R R R R R SN(18)` + data + MAC-I (optional) |
| `slBcast` | 6.2.2.4-1 | `SDU type(3) R SN(12)` + data |
| `slSrb` | 6.2.2.5-1 | `R R R R SN(12) KNRP-sess ID(16)` + data + MAC-I (optional) |
| `slDrb12` | 6.2.2.6-1 | `D/C SDU type(3) SN(12) KNRP-sess ID(16)` + data + MAC-I (optional) |
| `slDrb18` | 6.2.2.7-1 | `D/C SDU type(3) R R SN(18) KNRP-sess ID(16)` + data + MAC-I (optional) |
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Data PDUs -/

/-- The seven Data PDU formats of clause 6.2.2. -/
inductive DataFormat where
  | srb | drb12 | drb18 | slBcast | slSrb | slDrb12 | slDrb18
  deriving Repr, DecidableEq, Inhabited

namespace DataFormat

/-- The format used by a bearer (clauses 6.2.2.1-6.2.2.7 "This format is
applicable for ..."). -/
@[req "REQ-38323-6.3.1-001"]
def ofKind : RbKind → SnLength → DataFormat
  | .srb, _ => .srb
  | .drb _, .len12 | .mrb _, .len12 => .drb12
  | .drb _, .len18 | .mrb _, .len18 => .drb18
  | .slSrb0, _ | .slSrb4, _ | .slDrbGroupcast, _ => .slBcast
  | .slSrbUnicast, _ => .slSrb
  | .slDrbUnicast _, .len12 => .slDrb12
  | .slDrbUnicast _, .len18 => .slDrb18

/-- Length of the SN field. -/
def snBits : DataFormat → Nat
  | .drb18 | .slDrb18 => 18
  | _ => 12

/-- The format has a D/C bit (so the bearer also has Control PDUs). -/
def hasDc : DataFormat → Bool
  | .srb | .slBcast | .slSrb => false
  | _ => true

/-- The format has an SDU type field (6.3.12). -/
def hasSduType : DataFormat → Bool
  | .slBcast | .slDrb12 | .slDrb18 => true
  | _ => false

/-- The format has a KNRP-sess ID field (6.3.13). -/
def hasKnrp : DataFormat → Bool
  | .slSrb | .slDrb12 | .slDrb18 => true
  | _ => false

/-- Header length in octets. -/
def headerLen : DataFormat → Nat
  | .srb | .drb12 | .slBcast => 2
  | .drb18 => 3
  | .slSrb | .slDrb12 => 4
  | .slDrb18 => 5

end DataFormat

/-- SDU type (table 6.3.12-1). Values 5 to 7 are reserved. -/
inductive SduType where
  | ip | nonIp | ethernet | unstructured | arp
  deriving Repr, DecidableEq, Inhabited

/-- Code of an SDU type. -/
def SduType.code : SduType → Nat
  | .ip => 0 | .nonIp => 1 | .ethernet => 2 | .unstructured => 3 | .arp => 4

/-- SDU type from its code; reserved codes give `none`. -/
def SduType.ofCode? : Nat → Option SduType
  | 0 => some .ip | 1 => some .nonIp | 2 => some .ethernet | 3 => some .unstructured
  | 4 => some .arp | _ => none

theorem SduType.ofCode_code (t : SduType) : SduType.ofCode? t.code = some t := by
  cases t <;> rfl

/-- A PDCP Data PDU as it is on the wire. `data` and `macI` are the
(possibly ciphered) octets of the data field and of the MAC-I field (6.3.3,
6.3.4). Fields that a format does not carry are 0. -/
structure DataPdu where
  sn : Nat
  /-- SDU type code (6.3.12), 0 when the format has no SDU type field. -/
  sduType : Nat := 0
  /-- KNRP-sess ID (6.3.13), 0 when absent. -/
  knrpSessId : Nat := 0
  data : Bytes
  macI : Option Bytes := none
  deriving Repr, DecidableEq, Inhabited

/-- Well-formed Data PDUs of a format; `mac` says whether the bearer carries
a MAC-I (`PdcpConfig.macIPresent`). -/
def DataPdu.Wf (f : DataFormat) (mac : Bool) (p : DataPdu) : Prop :=
  p.sn < 2 ^ f.snBits ∧
  (if f.hasSduType then p.sduType < 5 else p.sduType = 0) ∧
  (if f.hasKnrp then p.knrpSessId < 65536 else p.knrpSessId = 0) ∧
  (match p.macI with
   | some m => mac = true ∧ m.length = 4
   | none => mac = false)

/-- Encoding of the Data PDU header (figures 6.2.2.1-1 to 6.2.2.7-1). D/C is
1 (Data PDU, table 6.3.7-1), reserved bits are 0 (6.3.6). -/
@[req "REQ-38323-6.3.1-001" "REQ-38323-6.3.6-001"]
def encodeDataHeader (f : DataFormat) (p : DataPdu) : Bytes :=
  let k := [octet (p.knrpSessId / 256), octet (p.knrpSessId % 256)]
  match f with
  | .srb => [octet (p.sn / 256), octet (p.sn % 256)]
  | .drb12 => [octet (128 + p.sn / 256), octet (p.sn % 256)]
  | .drb18 => [octet (128 + p.sn / 65536), octet (p.sn / 256 % 256), octet (p.sn % 256)]
  | .slBcast => [octet (p.sduType * 32 + p.sn / 256), octet (p.sn % 256)]
  | .slSrb => [octet (p.sn / 256), octet (p.sn % 256)] ++ k
  | .slDrb12 => [octet (128 + p.sduType * 16 + p.sn / 256), octet (p.sn % 256)] ++ k
  | .slDrb18 =>
    [octet (128 + p.sduType * 16 + p.sn / 65536), octet (p.sn / 256 % 256), octet (p.sn % 256)] ++ k

/-- Encoding of a Data PDU: header, data, MAC-I. -/
def encodeData (f : DataFormat) (p : DataPdu) : Bytes :=
  encodeDataHeader f p ++ p.data ++ p.macI.getD []

/-- Header fields read by the decoder. -/
structure DataHeader where
  sn : Nat
  sduType : Nat
  knrp : Nat
  deriving Repr, DecidableEq

/-- Checks the D/C bit of a first octet: 1 for a Data PDU. -/
def isDataOctet (a : UInt8) : Bool := a.toNat / 128 == 1

/-- Checks an SDU type code: reserved values are invalid (5.10). -/
def checkSduType (h : DataHeader) (r : Bytes) : Except DecodeError (DataHeader × Bytes) :=
  if h.sduType < 5 then .ok (h, r) else .error (.invalid "reserved SDU type")

/-- Decoder of the Data PDU header; reserved bits are ignored (6.3.6). -/
@[req "REQ-38323-6.3.6-002" "REQ-38323-5.10-002"]
def decodeDataHeader (f : DataFormat) (bs : Bytes) : Except DecodeError (DataHeader × Bytes) :=
  match f, bs with
  | .srb, a :: b :: r => .ok (⟨a.toNat % 16 * 256 + b.toNat, 0, 0⟩, r)
  | .drb12, a :: b :: r =>
    if isDataOctet a then .ok (⟨a.toNat % 16 * 256 + b.toNat, 0, 0⟩, r)
    else .error (.invalid "D/C")
  | .drb18, a :: b :: c :: r =>
    if isDataOctet a then .ok (⟨a.toNat % 4 * 65536 + b.toNat * 256 + c.toNat, 0, 0⟩, r)
    else .error (.invalid "D/C")
  | .slBcast, a :: b :: r => checkSduType ⟨a.toNat % 16 * 256 + b.toNat, a.toNat / 32, 0⟩ r
  | .slSrb, a :: b :: c :: d :: r =>
    .ok (⟨a.toNat % 16 * 256 + b.toNat, 0, c.toNat * 256 + d.toNat⟩, r)
  | .slDrb12, a :: b :: c :: d :: r =>
    if isDataOctet a then
      checkSduType ⟨a.toNat % 16 * 256 + b.toNat, a.toNat / 16 % 8, c.toNat * 256 + d.toNat⟩ r
    else .error (.invalid "D/C")
  | .slDrb18, a :: b :: c :: d :: e :: r =>
    if isDataOctet a then
      checkSduType ⟨a.toNat % 4 * 65536 + b.toNat * 256 + c.toNat, a.toNat / 16 % 8,
        d.toNat * 256 + e.toNat⟩ r
    else .error (.invalid "D/C")
  | f, bs => .error (.truncated f.headerLen bs.length)

/-- Decoder of a whole Data PDU. With `mac`, the last 4 octets are MAC-I. -/
def decodeData (f : DataFormat) (mac : Bool) (bs : Bytes) : Except DecodeError DataPdu :=
  match decodeDataHeader f bs with
  | .error e => .error e
  | .ok (h, r) =>
    if mac then
      if 4 ≤ r.length then
        .ok { sn := h.sn, sduType := h.sduType, knrpSessId := h.knrp,
              data := r.take (r.length - 4), macI := some (r.drop (r.length - 4)) }
      else .error (.truncated 4 r.length)
    else .ok { sn := h.sn, sduType := h.sduType, knrpSessId := h.knrp, data := r, macI := none }

theorem decodeDataHeader_encode (f : DataFormat) (p : DataPdu) (r : Bytes)
    (h1 : p.sn < 2 ^ f.snBits)
    (h2 : if f.hasSduType then p.sduType < 5 else p.sduType = 0)
    (h3 : if f.hasKnrp then p.knrpSessId < 65536 else p.knrpSessId = 0) :
    decodeDataHeader f (encodeDataHeader f p ++ r) = .ok (⟨p.sn, p.sduType, p.knrpSessId⟩, r) := by
  cases f <;>
    simp only [DataFormat.snBits, DataFormat.hasSduType, DataFormat.hasKnrp, ite_true,
      Bool.false_eq_true, ite_false, Nat.reducePow] at h1 h2 h3 <;>
    simp (disch := omega) [encodeDataHeader, decodeDataHeader, isDataOctet, checkSduType,
      toNat_octet, h2, h3] <;>
    (repeat' split) <;>
    first
    | omega
    | (exfalso; omega)
    | (congr 2; try simp only [DataHeader.mk.injEq, and_true]
       omega)

/-- Round trip of every Data PDU format. -/
theorem decodeData_encodeData (f : DataFormat) (mac : Bool) (p : DataPdu) (hp : p.Wf f mac) :
    decodeData f mac (encodeData f p) = .ok p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold decodeData encodeData
  rw [List.append_assoc, decodeDataHeader_encode f p _ h1 h2 h3]
  cases p with
  | mk sn st k data macI =>
    cases macI with
    | none =>
      simp only at h4; subst h4; simp
    | some m =>
      obtain ⟨rfl, hm⟩ := h4
      simp only [Option.getD_some, List.length_append, hm, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel, List.take_left', List.drop_left']

/-! ## Control PDUs -/

/-- PDCP Control PDUs (clause 6.2.3). Bitmaps are octet strings: their length
in bits is a multiple of 8 (5.4.1, 5.16.1). -/
inductive ControlPdu where
  /-- PDCP status report (6.2.3.1): FMC (6.3.9) and Bitmap (6.3.10). -/
  | statusReport (fmc : Nat) (bitmap : Bytes)
  /-- Interspersed ROHC feedback (6.2.3.2, 6.3.11). -/
  | rohcFeedback (fb : Bytes)
  /-- EHC feedback (6.2.3.3). -/
  | ehcFeedback (fb : Bytes)
  /-- UDC feedback (6.2.3.4): FE bit (6.3.14). -/
  | udcFeedback (fe : Bool)
  /-- PDCP SN gap report (6.2.3.5): FDC (6.3.15) and Discard Bitmap (6.3.16). -/
  | snGapReport (fdc : Nat) (bitmap : Bytes)
  deriving Repr, DecidableEq, Inhabited

namespace ControlPdu

/-- PDU type code (table 6.3.8-1). -/
def typeCode : ControlPdu → Nat
  | .statusReport .. => 0
  | .rohcFeedback _ => 1
  | .ehcFeedback _ => 2
  | .udcFeedback _ => 3
  | .snGapReport .. => 4

/-- Well-formed Control PDUs: 32-bit FMC and FDC. -/
def Wf : ControlPdu → Prop
  | .statusReport fmc _ => fmc < 2 ^ 32
  | .snGapReport fdc _ => fdc < 2 ^ 32
  | _ => True

/-- Which bearers a Control PDU applies to (6.2.3.x: "This format is
applicable for ..."). A Control PDU received on another bearer is invalid
(5.10). -/
@[req "REQ-38323-5.10-001"]
def applicable : ControlPdu → RbKind → Bool
  | .statusReport .., k => match k with
    | .drb _ | .slDrbUnicast true | .mrb true => true
    | _ => false
  | .rohcFeedback _, k => match k with
    | .drb _ | .slDrbUnicast _ | .mrb _ => true
    | _ => false
  | .ehcFeedback _, k => match k with
    | .drb _ | .mrb _ => true
    | _ => false
  | .udcFeedback _, k => k == .drb true
  | .snGapReport .., k => match k with
    | .drb _ => true
    | _ => false

end ControlPdu

/-- Encoding of a Control PDU (figures 6.2.3.1-1 to 6.2.3.5-1): `D/C = 0`,
PDU type, then the fields; reserved bits 0. -/
@[req "REQ-38323-6.3.1-001" "REQ-38323-6.3.6-001"]
def encodeControl : ControlPdu → Bytes
  | .statusReport fmc bm => octet 0 :: beEncode 4 fmc ++ bm
  | .rohcFeedback fb => octet 16 :: fb
  | .ehcFeedback fb => octet 32 :: fb
  | .udcFeedback fe => [octet (48 + if fe then 8 else 0)]
  | .snGapReport fdc bm => octet 64 :: beEncode 4 fdc ++ bm

/-- Decoder of a whole Control PDU. Reserved PDU types are invalid (5.10). -/
@[req "REQ-38323-6.3.6-002" "REQ-38323-5.10-001" "REQ-38323-5.10-002"]
def decodeControl : Bytes → Except DecodeError ControlPdu
  | [] => .error (.truncated 1 0)
  | a :: r =>
    if a.toNat / 128 ≠ 0 then .error (.invalid "D/C")
    else match a.toNat / 16 % 8 with
      | 0 => if 4 ≤ r.length then .ok (.statusReport (beDecode (r.take 4)) (r.drop 4))
             else .error (.truncated 4 r.length)
      | 1 => .ok (.rohcFeedback r)
      | 2 => .ok (.ehcFeedback r)
      | 3 => if r.isEmpty then .ok (.udcFeedback (a.toNat / 8 % 2 == 1))
             else .error (.invalid "UDC feedback length")
      | 4 => if 4 ≤ r.length then .ok (.snGapReport (beDecode (r.take 4)) (r.drop 4))
             else .error (.truncated 4 r.length)
      | _ => .error (.invalid "reserved PDU type")

theorem take_drop_beEncode (n : Nat) (bm : Bytes) (h : n < 2 ^ 32) :
    beDecode ((beEncode 4 n ++ bm).take 4) = n ∧ (beEncode 4 n ++ bm).drop 4 = bm := by
  have hl : (beEncode 4 n).length = 4 := length_beEncode 4 n
  refine ⟨?_, ?_⟩
  · rw [List.take_left' hl]; exact beDecode_beEncode_of_lt (by simpa using h)
  · exact List.drop_left' hl

/-- Round trip of every Control PDU. -/
theorem decodeControl_encodeControl (c : ControlPdu) (hc : c.Wf) :
    decodeControl (encodeControl c) = .ok c := by
  cases c with
  | statusReport fmc bm =>
    obtain ⟨_, h2⟩ := take_drop_beEncode fmc bm hc
    simp [encodeControl, decodeControl, toNat_octet, length_beEncode, h2,
      beDecode_beEncode_of_lt (show fmc < 256 ^ 4 by simpa [ControlPdu.Wf] using hc)]
  | snGapReport fdc bm =>
    obtain ⟨_, h2⟩ := take_drop_beEncode fdc bm hc
    simp [encodeControl, decodeControl, toNat_octet, length_beEncode, h2,
      beDecode_beEncode_of_lt (show fdc < 256 ^ 4 by simpa [ControlPdu.Wf] using hc)]
  | rohcFeedback fb => simp [encodeControl, decodeControl, toNat_octet]
  | ehcFeedback fb => simp [encodeControl, decodeControl, toNat_octet]
  | udcFeedback fe => cases fe <;> simp [encodeControl, decodeControl, toNat_octet]

/-! ## PDUs -/

/-- A PDCP PDU. -/
inductive Pdu where
  | data (p : DataPdu)
  | control (c : ControlPdu)
  deriving Repr, DecidableEq, Inhabited

/-- Encoding of a PDU. -/
def encodePdu (f : DataFormat) : Pdu → Bytes
  | .data p => encodeData f p
  | .control c => encodeControl c

/-- Well-formed PDUs of a format. Only formats with a D/C bit have Control PDUs. -/
def Pdu.Wf (f : DataFormat) (mac : Bool) : Pdu → Prop
  | .data p => p.Wf f mac
  | .control c => f.hasDc = true ∧ c.Wf

/-- Decoder of a whole PDU: the D/C bit (6.3.7) tells a Data PDU from a Control
PDU on the bearers that have both. -/
@[req "REQ-38323-6.3.1-001"]
def decodePdu (f : DataFormat) (mac : Bool) (bs : Bytes) : Except DecodeError Pdu :=
  if f.hasDc then
    match bs with
    | [] => .error (.truncated 1 0)
    | a :: _ =>
      if isDataOctet a then (decodeData f mac bs).map .data
      else (decodeControl bs).map .control
  else (decodeData f mac bs).map .data

/-- The first octet of an encoded Data PDU with a D/C bit has D/C = 1. -/
theorem encodeData_head (f : DataFormat) (p : DataPdu) (hf : f.hasDc = true)
    (h1 : p.sn < 2 ^ f.snBits)
    (h2 : if f.hasSduType then p.sduType < 5 else p.sduType = 0) :
    ∃ a r, encodeData f p = a :: r ∧ isDataOctet a = true := by
  cases f <;> simp only [DataFormat.hasDc, Bool.false_eq_true] at hf <;>
    simp only [DataFormat.snBits, DataFormat.hasSduType, ite_true, ite_false,
      Bool.false_eq_true] at h1 h2 <;>
    refine ⟨_, _, rfl, ?_⟩ <;>
    simp (disch := omega) [isDataOctet, toNat_octet] <;> omega

theorem encodeControl_head (c : ControlPdu) :
    ∃ a r, encodeControl c = a :: r ∧ isDataOctet a = false := by
  cases c with
  | udcFeedback fe => cases fe <;> exact ⟨_, _, rfl, by decide⟩
  | _ => exact ⟨_, _, rfl, by decide⟩

/-- Round trip of every PDCP PDU. -/
theorem decodePdu_encodePdu (f : DataFormat) (mac : Bool) (p : Pdu) (hp : p.Wf f mac) :
    decodePdu f mac (encodePdu f p) = .ok p := by
  cases p with
  | data d =>
    unfold decodePdu encodePdu
    have hd := decodeData_encodeData f mac d hp
    split
    · rename_i hf
      obtain ⟨a, r, he, ha⟩ := encodeData_head f d hf hp.1 hp.2.1
      simp only [he, ha, ite_true]; rw [← he, hd]; rfl
    · rw [hd]; rfl
  | control c =>
    obtain ⟨hf, hc⟩ := hp
    unfold decodePdu encodePdu
    obtain ⟨a, r, he, ha⟩ := encodeControl_head c
    simp only [hf, he, ite_true, ha, Bool.false_eq_true, ite_false]
    rw [← he, decodeControl_encodeControl c hc]; rfl

/-! ## Bitmaps -/

/-- The bits of a bitmap, first (most significant) bit of the first octet
first: bit position `N` (6.3.10, 6.3.16) is element `N - 1`. -/
def bitmapBits (bm : Bytes) : List Bool :=
  bm.flatMap fun b => (List.range 8).map fun i => b.toNat / 2 ^ (7 - i) % 2 == 1

/-- Pack bits into octets, most significant bit first, padding the last
octet with zeros (the "rounded up to the next multiple of 8" of 5.4.1 and
5.16.1). -/
def bitsToBytes : List Bool → Bytes
  | [] => []
  | b :: bs' =>
    let bs := b :: bs'
    let chunk := bs.take 8
    let v := (List.range 8).foldl (fun acc i => acc * 2 + if chunk.getD i false then 1 else 0) 0
    octet v :: bitsToBytes ((b :: bs').drop 8)
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The COUNTs marked `1` in a bitmap that starts after `first`: bit position
`N` stands for COUNT `(first + N) mod 2^32` (tables 6.3.10-1 and 6.3.16-1). -/
def bitmapCounts (first : Nat) (bm : Bytes) : List Nat :=
  ((bitmapBits bm).zipIdx 1).filterMap fun (b, n) => if b then some ((first + n) % 2 ^ 32) else none

end FiveGLean.TS38323
