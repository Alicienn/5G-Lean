/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Tlv

/-!
# TS 29.274 GTPv2-C header and messages (clauses 5 and 6)

The header is `version | P | T | MP`, message type, a 2-octet length, the
optional TEID, a 3-octet sequence number and one octet holding the message
priority. A datagram holds one message, or a triggered response followed by one
piggybacked initial message.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-- GTPv2-C protocol version (clause 5.5.1). -/
@[req "REQ-29274-5.5.1-003"]
def version : Nat := 2

/-- Header fields. `teid = none` means T = 0. -/
structure Header where
  msgType : Nat
  teid : Option Nat := none
  seq : Nat := 0
  /-- Message priority, `none` when MP = 0. -/
  priority : Option Nat := none
  /-- Piggybacking flag P. -/
  piggyback : Bool := false
  deriving DecidableEq, Repr

/-- Field widths. The MP flag exists only in the format carrying a TEID. -/
@[req "REQ-29274-5.5.1-027"]
def Header.wf (h : Header) : Bool :=
  decide (h.msgType < 256) && decide (h.seq < 2 ^ 24) &&
    (match h.teid with | none => h.priority.isNone | some t => decide (t < 2 ^ 32)) &&
    (match h.priority with | none => true | some p => decide (p < 16))

/-- Octet 1: version in bits 8 to 6, P in bit 5, T in bit 4, MP in bit 3,
spare bits 2 and 1 sent as zero. -/
@[req "REQ-29274-5.1-004" "REQ-29274-5.1-005" "REQ-29274-5.1-006" "REQ-29274-5.5.1-002"]
def Header.firstOctet (h : Header) : Nat :=
  version * 32 + (if h.piggyback then 16 else 0) + (if h.teid.isSome then 8 else 0) +
    (if h.priority.isSome then 4 else 0)

theorem Header.firstOctet_lt (h : Header) : h.firstOctet < 256 := by
  unfold Header.firstOctet version
  cases h.piggyback <;> cases h.teid <;> cases h.priority <;> simp

/-- The flags are recovered from octet 1 and the spare bits are zero. -/
@[req "REQ-29274-5.1-003" "REQ-29274-5.1-007" "REQ-29274-5.5.1-015" "REQ-29274-5.5.1-016"]
theorem Header.firstOctet_bits (h : Header) :
    h.firstOctet / 32 = 2 ∧ (h.firstOctet / 16 % 2 = 1 ↔ h.piggyback = true) ∧
      (h.firstOctet / 8 % 2 = 1 ↔ h.teid.isSome = true) ∧
      (h.firstOctet / 4 % 2 = 1 ↔ h.priority.isSome = true) ∧ h.firstOctet % 4 = 0 := by
  unfold Header.firstOctet version
  cases h.piggyback <;> cases h.teid <;> cases h.priority <;> simp

/-- Octets following the first four that belong to the header. -/
def Header.tailLength (h : Header) : Nat := if h.teid.isSome then 8 else 4

/-- Encode with a given Message Length field. -/
@[req "REQ-29274-5.1-002" "REQ-29274-5.3-001" "REQ-29274-5.4-001" "REQ-29274-5.5.1-013"]
def Header.encode (h : Header) (len : Nat) : List UInt8 :=
  [Bytes.octet h.firstOctet, Bytes.octet h.msgType] ++ Bytes.beEncode 2 len ++
    (match h.teid with | none => [] | some t => Bytes.beEncode 4 t) ++
    Bytes.beEncode 3 h.seq ++ [Bytes.octet (h.priority.getD 0 * 16)]

/-- The header is a multiple of four octets. -/
@[req "REQ-29274-5.1-001" "REQ-29274-5.5.1-012"]
theorem Header.encode_length (h : Header) (len : Nat) :
    (h.encode len).length = 4 + h.tailLength := by
  cases e : h.teid <;> simp [Header.encode, Header.tailLength, e]

/-- Why a received header is rejected. -/
inductive HeaderError where
  /-- Too short to hold the header. -/
  | tooShort
  /-- Version other than 2. -/
  | version (v : Nat)
  deriving DecidableEq, Repr

/-- Decode a header, returning it with the Message Length field. Spare bits,
and the priority bits when MP = 0, are ignored. -/
@[req "REQ-29274-5.3-002" "REQ-29274-5.4-002" "REQ-29274-5.5.1-028" "REQ-29274-5.5.1-029"]
def Header.decode : List UInt8 → Except HeaderError (Header × Nat × List UInt8)
  | o1 :: ty :: l1 :: l2 :: r =>
    if o1.toNat / 32 ≠ version then .error (.version (o1.toNat / 32))
    else
      let hasTeid := o1.toNat / 8 % 2 == 1
      let body := if hasTeid then (readNat 4 r).map (fun p => (some p.1, p.2)) else some (none, r)
      match body with
      | none => .error .tooShort
      | some (teid, r1) =>
        match readNat 3 r1 with
        | none => .error .tooShort
        | some (seq, r2) =>
          match r2 with
          | [] => .error .tooShort
          | last :: r3 =>
            .ok ({ msgType := ty.toNat, teid, seq,
                   priority := if hasTeid && o1.toNat / 4 % 2 == 1
                     then some (last.toNat / 16) else none,
                   piggyback := o1.toNat / 16 % 2 == 1 },
                 l1.toNat * 256 + l2.toNat, r3)
  | _ => .error .tooShort

theorem Header.decode_encode (h : Header) (len : Nat) (rest : List UInt8)
    (hw : h.wf = true) (hl : len < 65536) :
    Header.decode (h.encode len ++ rest) = .ok (h, len, rest) := by
  obtain ⟨ty, teid, seq, pr, pb⟩ := h
  simp only [Header.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hty, hseq⟩, ht⟩, hpr⟩ := hw
  have e : Bytes.beEncode 2 len =
      [Bytes.octet (len / 256 % 256), Bytes.octet (len % 256)] := by
    simp [Bytes.beEncode]
  have hn : (Bytes.octet (len / 256 % 256)).toNat * 256 +
      (Bytes.octet (len % 256)).toNat = len := by
    rw [Bytes.toNat_octet (by omega), Bytes.toNat_octet (by omega)]
    omega
  have hs : ∀ x : List UInt8, readNat 3 (Bytes.beEncode 3 seq ++ x) = some (seq, x) :=
    fun x => readNat_beEncode_append x (by simpa using hseq)
  have h1 := Header.firstOctet_lt ⟨ty, teid, seq, pr, pb⟩
  simp only [Header.encode, e, List.cons_append, List.nil_append, List.append_assoc,
    Header.decode, Bytes.toNat_octet h1, Bytes.toNat_octet hty, hn]
  cases teid with
  | none =>
    cases pr with
    | some p => simp at ht
    | none =>
      cases pb <;>
        simp [Header.firstOctet, version, hs]
  | some t =>
    have h4 : ∀ x : List UInt8, readNat 4 (Bytes.beEncode 4 t ++ x) = some (t, x) :=
      fun x => readNat_beEncode_append x (by simpa using ht)
    cases pr with
    | none => cases pb <;> simp [Header.firstOctet, version, hs, h4]
    | some p =>
      simp only [decide_eq_true_eq] at hpr
      have hp : (Bytes.octet (p * 16)).toNat / 16 = p := by
        rw [Bytes.toNat_octet (by omega)]; omega
      cases pb <;> simp [Header.firstOctet, version, hs, h4, hp]

/-! ## Messages -/

/-- A GTPv2-C message: header and information elements. -/
structure Message where
  header : Header
  ies : List Ie := []
  deriving DecidableEq, Repr

/-- The Message Length field: everything after the first four octets. -/
@[req "REQ-29274-5.5.1-020" "REQ-29274-5.5.1-021"]
def Message.length (m : Message) : Nat := m.header.tailLength + (encodeIes m.ies).length

/-- Field widths of a whole message. -/
def Message.wf (m : Message) : Bool :=
  m.header.wf && m.ies.all Ie.wf && decide (m.length < 65536)

/-- Encode a message: the header followed by zero or more IEs. -/
@[req "REQ-29274-5.6-001" "REQ-29274-4.3-001"]
def Message.encode (m : Message) : List UInt8 := m.header.encode m.length ++ encodeIes m.ies

/-- Why a received message is rejected. -/
inductive MessageError where
  | header (e : HeaderError)
  /-- The Length field disagrees with the octets present. -/
  | invalidLength
  /-- An IE header or value is truncated. -/
  | malformedIe
  deriving DecidableEq, Repr

/-- Decode one message, returning the octets that follow it. -/
def Message.decode (bs : List UInt8) : Except MessageError (Message × List UInt8) :=
  match Header.decode bs with
  | .error e => .error (.header e)
  | .ok (h, len, r) =>
    if len < h.tailLength ∨ r.length < len - h.tailLength then .error .invalidLength
    else
      match decodeIes (r.take (len - h.tailLength)) with
      | none => .error .malformedIe
      | some ies => .ok ({ header := h, ies }, r.drop (len - h.tailLength))

theorem Message.decode_encode (m : Message) (rest : List UInt8) (h : m.wf = true) :
    Message.decode (m.encode ++ rest) = .ok (m, rest) := by
  simp only [Message.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hh, hi⟩, hl⟩ := h
  have d := Header.decode_encode m.header m.length (encodeIes m.ies ++ rest) hh hl
  simp only [Message.encode, List.append_assoc, Message.decode, d]
  have : m.length - m.header.tailLength = (encodeIes m.ies).length := by
    unfold Message.length; omega
  rw [ite_eq_right (by unfold Message.length at *; simp only [List.length_append]; omega)]
  simp [this, decodeIes_encode m.ies hi]

/-! ## Datagrams and piggybacking (clauses 4.2.0 and 5.5.1) -/

/-- Content of one UDP datagram. -/
structure Datagram where
  first : Message
  piggybacked : Option Message := none
  deriving DecidableEq, Repr

/-- The P flag announces exactly one following message, which itself has P = 0. -/
@[req "REQ-29274-5.5.1-005" "REQ-29274-5.5.1-006" "REQ-29274-5.5.1-007"]
def Datagram.wf (d : Datagram) : Bool :=
  d.first.wf &&
    match d.piggybacked with
    | none => !d.first.header.piggyback
    | some m => d.first.header.piggyback && m.wf && !m.header.piggyback

/-- Each message keeps its own length and sequence number; the piggybacked one
follows immediately and nothing follows it. -/
@[req "REQ-29274-4.2.0-005" "REQ-29274-5.5.1-022" "REQ-29274-5.5.1-023"]
def Datagram.encode (d : Datagram) : List UInt8 :=
  d.first.encode ++ (match d.piggybacked with | none => [] | some m => m.encode)

/-- Decode a whole datagram: trailing octets are a length error. -/
def Datagram.decode (bs : List UInt8) : Except MessageError Datagram :=
  match Message.decode bs with
  | .error e => .error e
  | .ok (m, r) =>
    if m.header.piggyback then
      match Message.decode r with
      | .error e => .error e
      | .ok (p, []) =>
        if p.header.piggyback then .error .invalidLength
        else .ok { first := m, piggybacked := some p }
      | .ok _ => .error .invalidLength
    else if r.isEmpty then .ok { first := m } else .error .invalidLength

theorem Datagram.decode_encode (d : Datagram) (h : d.wf = true) :
    Datagram.decode d.encode = .ok d := by
  obtain ⟨m, p⟩ := d
  cases p with
  | none =>
    simp only [Datagram.wf, Bool.and_eq_true, Bool.not_eq_true'] at h
    have d1 := Message.decode_encode m [] h.1
    simp only [List.append_nil] at d1
    simp [Datagram.decode, Datagram.encode, d1, h.2]
  | some p =>
    simp only [Datagram.wf, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hm, ⟨hf, hp⟩, hpp⟩ := h
    have d1 := Message.decode_encode m p.encode hm
    have d2 := Message.decode_encode p [] hp
    simp only [List.append_nil] at d2
    simp [Datagram.decode, Datagram.encode, d1, d2, hf, hpp]

end FiveGLean.TS29274
