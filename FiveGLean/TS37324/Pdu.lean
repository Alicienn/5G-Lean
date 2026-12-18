/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec

/-!
# TS 37.324 clause 6: SDAP PDU formats

An SDAP PDU is a byte-aligned bit string (clause 6.2.1). Clause 6.3.1: the left
most bit is the first and most significant bit. In the 3GPP octet numbering of
`Core/Bytes.lean` that is bit 8 of the first octet, so the first octet of every
SDAP header is laid out, from bit 8 down to bit 1:

| PDU | bit 8 | bit 7 | bits 6 to 1 |
|---|---|---|---|
| UL data PDU with header (figure 6.2.2.3-1) | D/C = 1 | R | QFI |
| DL data PDU with header (figure 6.2.2.2-1) | RDI | RQI | QFI |
| SL data PDU with header (figure 6.2.2.4-1) | D/C = 1 | R | PQFI |
| End-marker control PDU (figure 6.2.3-1) | D/C = 0 | R | QFI / PQFI |

A data PDU without SDAP header (figure 6.2.2.1-1) is the SDAP SDU itself, so
there is no codec for it. The SDU of a PDU with header is the rest of the PDU.
The figures were read with `tools/emf_text.py`.
-/

namespace FiveGLean.TS37324

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A QoS flow identifier (clause 6.3.4, 6 bits). -/
abbrev QFI := Fin 64

/-- Fixed-width constant for the D/C, R, RDI and RQI bits: bit `n` set. -/
def bitVal (b : Bool) (weight : Nat) : Nat := if b then weight else 0

/-- UL SDAP data PDU header (figure 6.2.2.3-1): D/C = 1, R = 0, QFI. -/
structure UlHeader where
  /-- QoS flow the PDU belongs to (clause 6.3.4). -/
  qfi : QFI
  deriving DecidableEq, Repr

/-- DL SDAP data PDU header (figure 6.2.2.2-1): RDI, RQI, QFI. -/
structure DlHeader where
  /-- Reflective QoS flow to DRB mapping Indication (clause 6.3.7). -/
  rdi : Bool
  /-- Reflective QoS Indication (clause 6.3.6). -/
  rqi : Bool
  /-- QoS flow the PDU belongs to (clause 6.3.4). -/
  qfi : QFI
  deriving DecidableEq, Repr

/-- SL SDAP data PDU header for unicast of NR sidelink communication
(figure 6.2.2.4-1): D/C = 1, R = 0, PQFI. -/
structure SlHeader where
  /-- PC5 QoS flow the PDU belongs to (clause 6.3.8). -/
  pqfi : QFI
  deriving DecidableEq, Repr

/-- End-marker control PDU (figure 6.2.3-1): D/C = 0, R = 0, QFI or PQFI. -/
structure EndMarker where
  /-- QoS flow (or PC5 QoS flow) whose mapping to this DRB stops. -/
  qfi : QFI
  deriving DecidableEq, Repr

/-- The 6-bit field of an octet as a QFI. -/
def qfiOf (b : UInt8) : QFI := ⟨field b 1 6, field_lt b 1 6⟩

@[simp] theorem qfiOf_val (b : UInt8) : (qfiOf b).val = field b 1 6 := rfl

/-- Clause 6.3.5: reserved bits are set to 0 by the sender; the first octet of
a PDU with header and the D/C bit given. -/
def octet1 (dc : Bool) (q : QFI) : UInt8 := octet (bitVal dc 128 + q.val)

/-- Clause 6.3.1: bit order, and 6.3.5: the sender sets R to 0. -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-001"]
def UlHeader.encode (h : UlHeader) : Bytes := [octet1 true h.qfi]

/-- Clause 6.3.3: D/C = 1 is a data PDU. Clause 6.3.5: R is ignored. -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-002"]
def UlHeader.decode : Decoder UlHeader := do
  let b ← Decoder.byte
  if field b 8 1 = 1 then return ⟨qfiOf b⟩
  else Decoder.fail (.invalid "SDAP UL data PDU: D/C is 0")

/-- Clause 6.3.1 and 6.3.5 for the DL header: RDI is bit 8, RQI bit 7. -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-001"]
def DlHeader.encode (h : DlHeader) : Bytes :=
  [octet (bitVal h.rdi 128 + bitVal h.rqi 64 + h.qfi.val)]

/-- DL header decoder: every first octet is a valid DL header. -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-002"]
def DlHeader.decode : Decoder DlHeader := do
  let b ← Decoder.byte
  return ⟨field b 8 1 = 1, field b 7 1 = 1, qfiOf b⟩

/-- SL data PDU header encoder. -/
-- see AMB-9402
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-001"]
def SlHeader.encode (h : SlHeader) : Bytes := [octet1 true h.pqfi]

/-- SL data PDU header decoder. -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-002"]
def SlHeader.decode : Decoder SlHeader := do
  let b ← Decoder.byte
  if field b 8 1 = 1 then return ⟨qfiOf b⟩
  else Decoder.fail (.invalid "SDAP SL data PDU: D/C is 0")

/-- End-marker control PDU encoder (clause 6.2.3, D/C = 0 as in table 6.3.3-1). -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-001"]
def EndMarker.encode (e : EndMarker) : Bytes := [octet1 false e.qfi]

/-- End-marker control PDU decoder: D/C must be 0. -/
@[req "REQ-37324-6.3.1-001" "REQ-37324-6.3.5-002"]
def EndMarker.decode : Decoder EndMarker := do
  let b ← Decoder.byte
  if field b 8 1 = 0 then return ⟨qfiOf b⟩
  else Decoder.fail (.invalid "SDAP end-marker control PDU: D/C is 1")

/-! ## Bit-level lemmas -/

theorem field_octet1 (dc : Bool) (q : QFI) :
    field (octet1 dc q) 8 1 = (if dc then 1 else 0) ∧ field (octet1 dc q) 1 6 = q.val ∧
    field (octet1 dc q) 7 1 = 0 := by
  revert q; cases dc <;> decide

theorem field_dl (a b : Bool) (q : QFI) :
    field (octet (bitVal a 128 + bitVal b 64 + q.val)) 8 1 = (if a then 1 else 0) ∧
    field (octet (bitVal a 128 + bitVal b 64 + q.val)) 7 1 = (if b then 1 else 0) ∧
    field (octet (bitVal a 128 + bitVal b 64 + q.val)) 1 6 = q.val := by
  revert q; cases a <;> cases b <;> decide

theorem qfiOf_octet1 (dc : Bool) (q : QFI) : qfiOf (octet1 dc q) = q :=
  Fin.ext (field_octet1 dc q).2.1

theorem qfiOf_dl (a b : Bool) (q : QFI) :
    qfiOf (octet (bitVal a 128 + bitVal b 64 + q.val)) = q :=
  Fin.ext (field_dl a b q).2.2

/-! ## Round trips -/

theorem UlHeader.roundTrip (h : UlHeader) (rest : Bytes) :
    UlHeader.decode (h.encode ++ rest) = .ok (h, rest) := by
  have hd := (field_octet1 true h.qfi).1
  simp only [UlHeader.encode, UlHeader.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp [hd, qfiOf_octet1]

theorem DlHeader.roundTrip (h : DlHeader) (rest : Bytes) :
    DlHeader.decode (h.encode ++ rest) = .ok (h, rest) := by
  obtain ⟨a, b, q⟩ := h
  obtain ⟨h1, h2, _⟩ := field_dl a b q
  simp only [DlHeader.encode, DlHeader.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [qfiOf_dl, h1, h2]
  cases a <;> cases b <;> simp

theorem SlHeader.roundTrip (h : SlHeader) (rest : Bytes) :
    SlHeader.decode (h.encode ++ rest) = .ok (h, rest) := by
  have hd := (field_octet1 true h.pqfi).1
  simp only [SlHeader.encode, SlHeader.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp [hd, qfiOf_octet1]

theorem EndMarker.roundTrip (e : EndMarker) (rest : Bytes) :
    EndMarker.decode (e.encode ++ rest) = .ok (e, rest) := by
  have hd := (field_octet1 false e.qfi).1
  simp only [EndMarker.encode, EndMarker.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp [hd, qfiOf_octet1]

/-- The codecs in the `Core.Codec` format (every value is well formed). -/
def UlHeader.codec : Codec UlHeader := ⟨UlHeader.encode, UlHeader.decode, fun _ => True⟩
def DlHeader.codec : Codec DlHeader := ⟨DlHeader.encode, DlHeader.decode, fun _ => True⟩
def SlHeader.codec : Codec SlHeader := ⟨SlHeader.encode, SlHeader.decode, fun _ => True⟩
def EndMarker.codec : Codec EndMarker := ⟨EndMarker.encode, EndMarker.decode, fun _ => True⟩

theorem UlHeader.codec_roundTrip : UlHeader.codec.RoundTrip := fun h rest _ => h.roundTrip rest
theorem DlHeader.codec_roundTrip : DlHeader.codec.RoundTrip := fun h rest _ => h.roundTrip rest
theorem SlHeader.codec_roundTrip : SlHeader.codec.RoundTrip := fun h rest _ => h.roundTrip rest
theorem EndMarker.codec_roundTrip : EndMarker.codec.RoundTrip := fun h rest _ => h.roundTrip rest

/-! ## D/C distinguishes data from control (table 6.3.3-1) -/

/-- An end-marker control PDU is never accepted as a UL data PDU. -/
theorem UlHeader.decode_endMarker (e : EndMarker) (rest : Bytes) :
    ∃ err, UlHeader.decode (e.encode ++ rest) = .error err := by
  obtain ⟨hd, _, _⟩ := field_octet1 false e.qfi
  simp only [EndMarker.encode, UlHeader.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp [hd, Decoder.fail]

/-- A UL data PDU header is never accepted as an end-marker control PDU. -/
theorem EndMarker.decode_ulHeader (h : UlHeader) (rest : Bytes) :
    ∃ err, EndMarker.decode (h.encode ++ rest) = .error err := by
  obtain ⟨hd, _, _⟩ := field_octet1 true h.qfi
  simp only [UlHeader.encode, EndMarker.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp [hd, Decoder.fail]

/-- Reserved bit R: the decoder ignores it (clause 6.3.5), so flipping it does
not change the decoded UL header. -/
theorem UlHeader.decode_ignores_R (q : QFI) (rest : Bytes) :
    UlHeader.decode (octet (128 + 64 + q.val) :: rest) = .ok (⟨q⟩, rest) := by
  have hd : field (octet (128 + 64 + q.val)) 8 1 = 1 ∧ field (octet (128 + 64 + q.val)) 1 6 = q.val := by
    revert q; decide
  simp only [UlHeader.decode, Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp [hd.1]
  exact Fin.ext (by simpa [qfiOf] using hd.2)

end FiveGLean.TS37324
