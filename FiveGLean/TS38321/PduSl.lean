/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Pdu

/-!
# TS 38.321 clauses 6.1.4, 6.1.6, 6.2.4: transparent MAC PDU and SL-SCH MAC PDU

In plain words: the transparent MAC PDU (used on BCH, PCH, DL-SCH carrying
BCCH, and SL-BCH) is just one MAC SDU that fills the transport block. A MAC PDU
on the SL-SCH starts with a fixed 4-octet SL-SCH subheader (version `V`, the 16
most significant bits of the source Layer-2 ID and the 8 most significant bits
of the destination Layer-2 ID, figure 6.1.6-1) and continues with the usual
subPDUs (R/F/LCID/L subheaders, LCID values of table 6.2.4-1). The placement
rule of 6.1.6 puts the SDU subPDUs first, then the MAC CE subPDU, then padding.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- The transparent MAC PDU of clause 6.1.4 is the MAC SDU itself. -/
def encodeTransparent (sdu : Bytes) : Bytes := sdu

/-- Decoder of the transparent MAC PDU (the transport block is the SDU). -/
def decodeTransparent (tb : Bytes) : Bytes := tb

theorem decodeTransparent_encode (sdu : Bytes) : decodeTransparent (encodeTransparent sdu) = sdu := rfl

/-- The SL-SCH subheader of figure 6.1.6-1: `V` (4 bits), 4 reserved bits, `SRC`
(16 bits), `DST` (8 bits). -/
structure SlschSubheader where
  v : Nat
  src : Nat
  dst : Nat
  deriving Repr, DecidableEq, Inhabited

namespace SlschSubheader

def fmt : Fmt := { hdr := [.v 4, .r 4, .v 16, .v 8] }
def toVal (x : SlschSubheader) : Val := { hdr := [x.v, x.src, x.dst] }
def ofVal (v : Val) : SlschSubheader :=
  { v := v.hdr.getD 0 0, src := v.hdr.getD 1 0, dst := v.hdr.getD 2 0 }
theorem ofVal_toVal (x : SlschSubheader) : ofVal (toVal x) = x := by cases x; simp [ofVal, toVal]
def encode (x : SlschSubheader) : Bytes := fmt.encode x.toVal
def decode (bs : Bytes) : Except DecodeError SlschSubheader := (fmt.decode bs).map ofVal
def Wf (x : SlschSubheader) : Prop := fmt.Wf x.toVal
theorem fmt_valid : fmt.Valid := by simp [Fmt.Valid, fmt, Layout.width, Layout.Fld.width]
theorem decode_encode (x : SlschSubheader) (h : x.Wf) : decode (encode x) = .ok x := by
  unfold decode encode
  rw [Fmt.decode_encode fmt fmt_valid _ h]
  exact congrArg Except.ok (ofVal_toVal x)
theorem length_encode (x : SlschSubheader) : x.encode.length = 4 := by
  simp [encode, Fmt.encode, Fmt.encodeTail, toVal, fmt, length_encodeFixed, Layout.width, Layout.Fld.width]

end SlschSubheader

/-- An SL-SCH MAC PDU: the SL-SCH subheader and one or more subPDUs. -/
structure SlschPdu where
  header : SlschSubheader
  subs : List SubPdu
  deriving Repr, DecidableEq

def encodeSlsch (p : SlschPdu) : Bytes := p.header.encode ++ encodePdu .sl p.subs

/-- Decoder of a whole SL-SCH MAC PDU. -/
@[req "REQ-38321-5.22.2.3-001"]
def decodeSlsch (bs : Bytes) : Except DecodeError SlschPdu :=
  if 4 ≤ bs.length then
    match SlschSubheader.decode (bs.take 4), decodePdu .sl (bs.drop 4) with
    | .ok h, .ok ss => .ok { header := h, subs := ss }
    | .error e, _ => .error e
    | _, .error e => .error e
  else .error (.truncated 4 bs.length)

/-- Well-formed SL-SCH PDU: at least one subPDU (6.1.6), the SL-SCH subheader
fits, and the subPDUs form a well-formed PDU. -/
def SlschPdu.Wf (p : SlschPdu) : Prop :=
  p.header.Wf ∧ p.subs ≠ [] ∧ PduWf .sl p.subs

theorem decodeSlsch_encodeSlsch (p : SlschPdu) (h : p.Wf) : decodeSlsch (encodeSlsch p) = .ok p := by
  obtain ⟨hh, _, hs⟩ := h
  have hl := SlschSubheader.length_encode p.header
  have e1 : (p.header.encode ++ encodePdu .sl p.subs).take 4 = p.header.encode := by
    rw [← hl]; exact List.take_left' rfl
  have e2 : (p.header.encode ++ encodePdu .sl p.subs).drop 4 = encodePdu .sl p.subs := by
    rw [← hl]; exact List.drop_left' rfl
  unfold decodeSlsch encodeSlsch
  simp [e1, e2, hl, SlschSubheader.decode_encode p.header hh, decodePdu_encodePdu .sl p.subs hs]

end FiveGLean.TS38321
