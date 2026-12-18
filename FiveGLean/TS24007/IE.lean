/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.TS24007.Format

/-!
# TS 24.007 clause 11.2.1 and 11.2.2: codecs of standard information elements

One codec per format of table 11.1, following the figures of clause
11.2.1.1.4 (bit 8 is the most significant bit of an octet):

| Shape | Octets |
|---|---|
| type 1, V (pair) | `v₂ (bits 8-5) | v₁ (bits 4-1)` |
| type 1, TV | `IEI (bits 8-5) | value (bits 4-1)` |
| type 2, T | `IEI` |
| type 3, V / TV | `[IEI] value(k octets)` |
| type 4, LV / TLV | `[IEI] LI value(LI octets)`, LI one octet |
| type 6, LV-E / TLV-E | `[IEI] LI₁ LI₂ value`, LI two octets, big-endian |

Every codec has a round-trip theorem and a canonicity theorem (the decoder
accepts exactly the encodings). Clause 11.2.2.1 adds the extension-bit octet
groups and the rule that additional octets at the end of an IE, or beyond the
octets known to this version of the protocol, are ignored.
-/

namespace FiveGLean.TS24007

open FiveGLean.Core FiveGLean.Core.Bytes

namespace IE

/-! ## IEI checks -/

/-- Reads one octet and checks it is the expected IEI. -/
def expectIEI (iei : UInt8) : Decoder Unit := do
  let b ← Decoder.byte
  if b = iei then return () else Decoder.fail (.invalid s!"expected IEI {iei}, found {b}")

theorem expectIEI_cons (iei : UInt8) (r : Bytes) : expectIEI iei (iei :: r) = .ok ((), r) := by
  unfold expectIEI
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp

/-! ## Type 1 -/

/-- Type 1, format TV: IEI in bits 8 to 5, value in bits 4 to 1 (figure 11.3). -/
@[req "REQ-24007-11.2.1.1.1-002"]
def tv1 (iei : Fin 16) : Codec (Fin 16) where
  encode v := [ofNibbles iei v]
  decode := do
    let b ← Decoder.byte
    if hi b = iei then return lo b else Decoder.fail (.invalid "type 1 IEI")
  wf _ := True

theorem tv1_roundTrip (iei : Fin 16) : (tv1 iei).RoundTrip := by
  intro v rest _
  simp only [tv1, List.cons_append, List.nil_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp

theorem tv1_canonical (iei : Fin 16) : (tv1 iei).Canonical := by
  intro bs v rest h
  cases bs with
  | nil => simp [tv1, Decoder.byte, StateT.bind, bind, Except.bind] at h
  | cons b r =>
    simp only [tv1] at h
    rw [Decoder.bind_ok (Decoder.byte_cons _ _)] at h
    split at h
    · rename_i hb
      cases h
      refine ⟨trivial, ?_⟩
      simp only [tv1, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      rw [← hb, ofNibbles_hi_lo]
    · cases h

/-- Two type 1 values of format V sharing one octet: the first in bits 4 to 1,
the second in bits 8 to 5 (clause 11.2.3.3). -/
def halfPair : Codec (Fin 16 × Fin 16) where
  encode p := [ofNibbles p.2 p.1]
  decode := do
    let b ← Decoder.byte
    return (lo b, hi b)
  wf _ := True

theorem halfPair_roundTrip : halfPair.RoundTrip := by
  intro p rest _
  simp only [halfPair, List.cons_append, List.nil_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp

/-! ## Type 2 -/

/-- Type 2, format T: the IEI octet alone (figure 11.4). -/
def t2 (iei : UInt8) : Codec Unit where
  encode _ := [iei]
  decode := expectIEI iei
  wf _ := True

theorem t2_roundTrip (iei : UInt8) : (t2 iei).RoundTrip := fun _ rest _ => expectIEI_cons iei rest

/-! ## Type 3 -/

/-- Type 3, format V: a value of fixed length `len ≥ 1` (figure 11.5). -/
def v3 (len : Nat) : Codec Bytes := Codec.fixed len

/-- Type 3, format TV: IEI octet then a value of fixed length (figure 11.6). -/
def tv3 (iei : UInt8) (len : Nat) : Codec Bytes where
  encode v := iei :: v
  decode := do
    expectIEI iei
    Decoder.take len
  wf v := v.length = len

theorem tv3_roundTrip (iei : UInt8) (len : Nat) : (tv3 iei len).RoundTrip := by
  intro v rest h
  simp only [tv3, List.cons_append]
  rw [Decoder.bind_ok (expectIEI_cons _ _)]
  exact Decoder.take_append_of_length h rest

/-! ## Type 4 -/

/-- Type 4, format LV: a one-octet LI holding the number of value octets, then
the value (figure 11.7, clause 11.2.1.1.2). -/
@[req "REQ-24007-11.2.1.1.1-002"]
def lv : Codec Bytes where
  encode v := octet v.length :: v
  decode := do
    let l ← Decoder.byte
    Decoder.take l.toNat
  wf v := v.length ≤ 255

theorem lv_roundTrip : lv.RoundTrip := by
  intro v rest h
  have h' : v.length ≤ 255 := h
  simp only [lv, List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), toNat_octet (by omega)]
  exact Decoder.take_append _ _

theorem lv_canonical : lv.Canonical := by
  intro bs v rest h
  cases bs with
  | nil => simp [lv, Decoder.byte, StateT.bind, bind, Except.bind] at h
  | cons l r =>
    simp only [lv] at h
    rw [Decoder.bind_ok (Decoder.byte_cons _ _)] at h
    unfold Decoder.take at h
    split at h
    · rename_i hl
      cases h
      have := l.toNat_lt
      refine ⟨by simp only [lv, List.length_take]; omega, ?_⟩
      simp only [lv, List.cons_append, List.length_take, Nat.min_eq_left hl, octet_toNat,
        List.take_append_drop]
    · cases h

/-- Type 4, format TLV: IEI octet, then LV (figure 11.8). -/
def tlv (iei : UInt8) : Codec Bytes where
  encode v := iei :: lv.encode v
  decode := do
    expectIEI iei
    lv.decode
  wf := lv.wf

theorem tlv_roundTrip (iei : UInt8) : (tlv iei).RoundTrip := by
  intro v rest h
  simp only [tlv, List.cons_append]
  rw [Decoder.bind_ok (expectIEI_cons _ _)]
  exact lv_roundTrip v rest h

/-! ## Type 6 -/

/-- Type 6, format LV-E: a two-octet LI, bit 8 of the first octet being the
most significant bit, then the value (figure 11.9, clause 11.2.1.1.2). -/
@[req "REQ-24007-11.2.1.1.1-002"]
def lve : Codec Bytes where
  encode v := beEncode 2 v.length ++ v
  decode := do
    let l ← Decoder.beNat 2
    Decoder.take l
  wf v := v.length ≤ 65535

theorem lve_roundTrip : lve.RoundTrip := by
  intro v rest h
  have h' : v.length ≤ 65535 := h
  simp only [lve, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.beNat_append 2 _ _ (by omega))]
  exact Decoder.take_append _ _

/-- Type 6, format TLV-E: IEI octet, then LV-E (figure 11.10). -/
def tlve (iei : UInt8) : Codec Bytes where
  encode v := iei :: lve.encode v
  decode := do
    expectIEI iei
    lve.decode
  wf := lve.wf

theorem tlve_roundTrip (iei : UInt8) : (tlve iei).RoundTrip := by
  intro v rest h
  simp only [tlve, List.cons_append]
  rw [Decoder.bind_ok (expectIEI_cons _ _)]
  exact lve_roundTrip v rest h

/-! ## Value parts: fields, extension-bit octet groups, ignored octets -/

/-- A field of the value part (clause 11.2.1.1.1): `len` bits of octet `b`,
the lowest one being bit `lowBit` (3GPP numbering). -/
@[req "REQ-24007-11.2.1.1.1-003"]
def valueField (b : UInt8) (lowBit len : Nat) : Nat := field b lowBit len

/-- Bits 7 to 1 of an octet. -/
def low7 (b : UInt8) : Fin 128 := ⟨b.toNat % 128, Nat.mod_lt _ (by decide)⟩

/-- An octet of an extension-bit group: bit 8 is `1` for the last octet of the
group and `0` when the group continues, bits 7 to 1 carry `v`. -/
def extOctet (last : Bool) (v : Fin 128) : UInt8 := octet ((if last then 128 else 0) + v.val)

/-- Encodes a non-empty octet group with the extension mechanism of clause
11.2.2.1 c): every octet has bit 8 = `0` except the last, which has bit 8 = `1`. -/
def extGroupEncode : List (Fin 128) → Bytes
  | [] => []
  | [v] => [extOctet true v]
  | v :: vs => extOctet false v :: extGroupEncode vs

/-- Reads an octet group up to and including the first octet with bit 8 = `1`
(clause 11.2.2.1 c). The group cannot have a hole: octet Nb is only read after
N and Na. -/
@[req "REQ-24007-11.2.2.1-003"]
def extGroupDecode : Decoder (List (Fin 128)) := fun bs =>
  match bs with
  | [] => .error (.truncated 1 0)
  | b :: r =>
    if 128 ≤ b.toNat then .ok ([low7 b], r)
    else match extGroupDecode r with
      | .ok (vs, r') => .ok (low7 b :: vs, r')
      | .error e => .error e

theorem extOctet_toNat (last : Bool) (v : Fin 128) :
    (extOctet last v).toNat = (if last then 128 else 0) + v.val := by
  unfold extOctet; apply toNat_octet; cases last <;> simp <;> omega

theorem extGroupDecode_encode (vs : List (Fin 128)) (h : vs ≠ []) (rest : Bytes) :
    extGroupDecode (extGroupEncode vs ++ rest) = .ok (vs, rest) := by
  induction vs with
  | nil => exact absurd rfl h
  | cons v vs ih =>
    have hv := v.isLt
    have hl : low7 (extOctet false v) = v := by
      apply Fin.ext; simp [low7, extOctet_toNat]
    have hl' : low7 (extOctet true v) = v := by
      apply Fin.ext; simp [low7, extOctet_toNat]
    cases vs with
    | nil =>
      simp [extGroupEncode, extGroupDecode, extOctet_toNat, hl']
    | cons w ws =>
      have ih' := ih (List.cons_ne_nil _ _)
      have hnot : ¬ (128 ≤ (extOctet false v).toNat) := by rw [extOctet_toNat]; simp [hv]
      show extGroupDecode (extOctet false v :: (extGroupEncode (w :: ws) ++ rest)) = _
      simp only [extGroupDecode, hnot, ite_false, ih', hl]

/-- Reads an extension-bit octet group of which this version of the protocol
knows the first `known` octets; additional octets defined by later versions are
consumed and their contents ignored (clause 11.2.2.1 c). -/
@[req "REQ-24007-11.2.2.1-004" "REQ-24007-11.2.2.1-005" "REQ-24007-11.2.2.1-006"]
def extGroupKnown (known : Nat) : Decoder (List (Fin 128)) := do
  let vs ← extGroupDecode
  return vs.take known

theorem extGroupKnown_ignores_additional (known : Nat) (vs extra : List (Fin 128))
    (h : vs.length = known) (hne : vs ++ extra ≠ []) (rest : Bytes) :
    extGroupKnown known (extGroupEncode (vs ++ extra) ++ rest) = .ok (vs, rest) := by
  unfold extGroupKnown
  rw [Decoder.bind_ok (extGroupDecode_encode _ hne rest)]
  simp [← h]

/-- Decodes a value part with a decoder that knows the octets defined by this
version of the protocol; octets after them (added at the end of the IE by a
later version, or beyond the length the value part specification allows for a
type 4 or type 6 IE) are ignored (clauses 11.2.2.1 g and 11.4.2). -/
@[req "REQ-24007-11.2.2.1-009" "REQ-24007-11.2.2.1-010" "REQ-24007-11.4.2-001"
  "REQ-24007-11.4-001"]
def decodeValueIgnoringExtra {α : Type} (d : Decoder α) (value : Bytes) : Except DecodeError α :=
  Decoder.runPrefix d value

theorem decodeValueIgnoringExtra_append {α : Type} (c : Codec α) (h : c.RoundTrip) (x : α)
    (hx : c.wf x) (extra : Bytes) :
    decodeValueIgnoringExtra c.decode (c.encode x ++ extra) = .ok x := by
  simp [decodeValueIgnoringExtra, Decoder.runPrefix, h x extra hx, Except.map]

/-- Clause 11.4.2: a type 4 or type 6 IE that is shorter than this version of
the value part specification, but correctly encoded according to an earlier
version, should not be considered a syntactical error. The value part is
decoded by trying the current version and then, when the implementation
follows the recommendation, each earlier version in turn. -/
@[req "REQ-24007-11.4.2-002"]
def decodeValueVersions {α : Type} (acceptEarlier : Bool) (current : Decoder α)
    (earlier : List (Decoder α)) (value : Bytes) : Except DecodeError α :=
  match decodeValueIgnoringExtra current value with
  | .ok a => .ok a
  | .error e =>
    if acceptEarlier then
      earlier.foldl (fun acc d => match acc with
        | .ok a => .ok a
        | .error _ => decodeValueIgnoringExtra d value) (.error e)
    else .error e

end IE
end FiveGLean.TS24007
