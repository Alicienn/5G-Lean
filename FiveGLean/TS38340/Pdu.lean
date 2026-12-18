/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec

/-!
# TS 38.340 clause 6: BAP PDU formats

A BAP PDU is a byte-aligned bit string (clause 6.2.1). Bit layouts (figures
6.2.2-1 and 6.2.3.x-1, read with `tools/emf_text.py`), from bit 8 to bit 1 of
each octet, with the left most bit being the most significant (clause 6.3.1):

* Data PDU: octet 1 = `D/C=1 | R R R | DESTINATION[9..6]`, octet 2 =
  `DESTINATION[5..0] | PATH[9..8]`, octet 3 = `PATH[7..0]`, then the BAP SDU.
* Control PDU: octet 1 = `D/C=0 | PDU type (4 bits) | R R R`, then the body.
  Flow control feedback per BH RLC channel: repeated entries of the BH RLC
  channel ID (16 bits) and the Available Buffer Size (24 bits). Flow control
  feedback per BAP routing ID: repeated entries of the BAP routing ID (20
  bits), four R bits and the Available Buffer Size (24 bits), see AMB-9411.
  The other control PDUs consist of octet 1 only.
-/

namespace FiveGLean.TS38340

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A BAP address (clause 6.3.2, 10 bits). -/
abbrev BapAddr := Fin 1024
/-- A BAP path identity (clause 6.3.3, 10 bits). -/
abbrev PathId := Fin 1024
/-- A BH RLC channel ID (clause 6.3.8, 16 bits). -/
abbrev ChanId := Fin 65536
/-- An Available Buffer Size in kilobytes (clause 6.3.10, 24 bits). -/
abbrev BufSize := Fin 16777216

/-- A BAP routing ID: the BAP address in the leftmost 10 bits and the BAP path identity
in the rightmost 10 bits (clause 6.3.9). -/
structure RoutingId where
  /-- BAP address (leftmost 10 bits). -/
  addr : BapAddr
  /-- BAP path identity (rightmost 10 bits). -/
  path : PathId
  deriving DecidableEq, Repr

/-- The 20-bit value of a routing ID. -/
def RoutingId.toNat (r : RoutingId) : Nat := r.addr.val * 1024 + r.path.val

/-- The routing ID of a 20-bit value (the leftmost 10 bits are the BAP address). -/
def RoutingId.ofNat (n : Nat) : RoutingId :=
  ⟨⟨n / 1024 % 1024, Nat.mod_lt _ (by decide)⟩, ⟨n % 1024, Nat.mod_lt _ (by decide)⟩⟩

theorem RoutingId.ofNat_toNat (r : RoutingId) : RoutingId.ofNat r.toNat = r := by
  obtain ⟨⟨a, ha⟩, ⟨p, hp⟩⟩ := r
  simp only [RoutingId.toNat, RoutingId.ofNat]
  have h1 : (a * 1024 + p) / 1024 % 1024 = a := by omega
  have h2 : (a * 1024 + p) % 1024 = p := by omega
  simp [h1, h2]

theorem RoutingId.toNat_lt (r : RoutingId) : r.toNat < 2 ^ 20 := by
  obtain ⟨⟨a, ha⟩, ⟨p, hp⟩⟩ := r
  simp only [RoutingId.toNat]; omega

/-! ## Data PDU header -/

/-- The header of a BAP Data PDU (figure 6.2.2-1): DESTINATION and PATH. -/
structure DataHeader where
  /-- The BAP address of the destination IAB-node or IAB-donor-DU. -/
  dest : BapAddr
  /-- The BAP path identity. -/
  path : PathId
  deriving DecidableEq, Repr

/-- The routing ID carried by a header. -/
def DataHeader.rid (h : DataHeader) : RoutingId := ⟨h.dest, h.path⟩

/-- The header with DESTINATION and PATH set from a routing ID. -/
def DataHeader.ofRid (r : RoutingId) : DataHeader := ⟨r.addr, r.path⟩

/-- Clause 6.2.2 and 6.3.5: D/C = 1, R = 0. -/
@[req "REQ-38340-6.3.1-001" "REQ-38340-6.3.5-001"]
def DataHeader.encode (h : DataHeader) : Bytes :=
  [octet (128 + h.dest.val / 64), octet (h.dest.val % 64 * 4 + h.path.val / 256),
   octet (h.path.val % 256)]

/-- Decoder of a BAP Data PDU header: D/C must be 1, R is ignored (clause 6.3.5). The SDU is
the rest of the PDU. -/
@[req "REQ-38340-6.3.1-001" "REQ-38340-6.3.5-002"]
def DataHeader.decode : Decoder DataHeader := do
  let b1 ← Decoder.byte
  let b2 ← Decoder.byte
  let b3 ← Decoder.byte
  if field b1 8 1 = 1 then
    let d := field b1 1 4 * 64 + field b2 3 6
    let p := field b2 1 2 * 256 + b3.toNat
    return ⟨⟨d % 1024, Nat.mod_lt _ (by decide)⟩, ⟨p % 1024, Nat.mod_lt _ (by decide)⟩⟩
  else Decoder.fail (.invalid "BAP data PDU: D/C is 0")

theorem DataHeader.decode_encode (h : DataHeader) (rest : Bytes) :
    DataHeader.decode (h.encode ++ rest) = .ok (h, rest) := by
  obtain ⟨⟨d, hd⟩, ⟨p, hp⟩⟩ := h
  have key : ∀ d p : Nat, d < 1024 → p < 1024 →
      field (octet (128 + d / 64)) 8 1 = 1 ∧
      field (octet (128 + d / 64)) 1 4 * 64 + field (octet (d % 64 * 4 + p / 256)) 3 6 = d ∧
      field (octet (d % 64 * 4 + p / 256)) 1 2 * 256 + (octet (p % 256)).toNat = p := by
    intro d p hd hp
    have e1 : (octet (128 + d / 64)).toNat = 128 + d / 64 := toNat_octet (by omega)
    have e2 : (octet (d % 64 * 4 + p / 256)).toNat = d % 64 * 4 + p / 256 := toNat_octet (by omega)
    have e3 : (octet (p % 256)).toNat = p % 256 := toNat_octet (by omega)
    simp only [field, e1, e2, e3]
    omega
  obtain ⟨k1, k2, k3⟩ := key d p hd hp
  simp only [DataHeader.encode, DataHeader.decode, List.cons_append, List.nil_append,
    Decoder.bind_ok (Decoder.byte_cons _ _), k1, k2, k3, ite_true]
  simp [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hp]

/-- Header round trip. -/
theorem DataHeader.roundTrip (h : DataHeader) (rest : Bytes) :
    DataHeader.decode (h.encode ++ rest) = .ok (h, rest) := DataHeader.decode_encode h rest

/-- The codec of the data PDU header. -/
def DataHeader.codec : Codec DataHeader := ⟨DataHeader.encode, DataHeader.decode, fun _ => True⟩

theorem DataHeader.codec_roundTrip : DataHeader.codec.RoundTrip := fun h rest _ => h.roundTrip rest

/-! ## Control PDUs -/

/-- One entry of the flow control feedback per BH RLC channel (figure 6.2.3.1-1). -/
@[req "REQ-38340-6.3.10-001"]
structure FcChannelEntry where
  /-- The BH RLC channel whose flow control information is provided (clause 6.3.8). -/
  chan : ChanId
  /-- The maximum traffic volume the transmitter should send, in kilobytes (clause 6.3.10). -/
  buf : BufSize
  deriving DecidableEq, Repr

/-- One entry of the flow control feedback per BAP routing ID (figure 6.2.3.1-2). -/
structure FcRouteEntry where
  /-- The BAP routing ID (clause 6.3.9). -/
  rid : RoutingId
  /-- The Available Buffer Size in kilobytes (clause 6.3.10). -/
  buf : BufSize
  deriving DecidableEq, Repr

/-- The PDU types of table 6.3.7-1 (0110 to 1111 are reserved). -/
inductive PduType where
  | fcPerChannel | fcPerRoutingId | fcPolling | bhRlfIndication | bhRlfDetection
  | bhRlfRecovery
  deriving DecidableEq, Repr

/-- Table 6.3.7-1. -/
def PduType.code : PduType → Nat
  | fcPerChannel => 0 | fcPerRoutingId => 1 | fcPolling => 2 | bhRlfIndication => 3
  | bhRlfDetection => 4 | bhRlfRecovery => 5

/-- Table 6.3.7-1 read backwards: the reserved values give `none`. -/
def PduType.ofCode? (n : Nat) : Option PduType :=
  match n with
  | 0 => some fcPerChannel | 1 => some fcPerRoutingId | 2 => some fcPolling
  | 3 => some bhRlfIndication | 4 => some bhRlfDetection | 5 => some bhRlfRecovery
  | _ => none

theorem PduType.ofCode?_code (t : PduType) : PduType.ofCode? t.code = some t := by
  cases t <;> rfl

theorem PduType.code_lt (t : PduType) : t.code < 8 := by cases t <;> decide

/-- A BAP Control PDU. -/
inductive ControlPdu where
  /-- Flow control feedback per BH RLC channel (clause 6.2.3.1). -/
  | fcPerChannel (entries : List FcChannelEntry)
  /-- Flow control feedback per BAP routing ID (clause 6.2.3.1). -/
  | fcPerRoutingId (entries : List FcRouteEntry)
  /-- Flow control polling (clause 6.2.3.2). -/
  | fcPolling
  /-- BH RLF indication (clause 6.2.3.3). -/
  | bhRlfIndication
  /-- BH RLF detection indication (clause 6.2.3.4). -/
  | bhRlfDetection
  /-- BH RLF recovery indication (clause 6.2.3.5). -/
  | bhRlfRecovery
  deriving DecidableEq, Repr

/-- The type of a control PDU. -/
def ControlPdu.type : ControlPdu → PduType
  | .fcPerChannel _ => .fcPerChannel
  | .fcPerRoutingId _ => .fcPerRoutingId
  | .fcPolling => .fcPolling
  | .bhRlfIndication => .bhRlfIndication
  | .bhRlfDetection => .bhRlfDetection
  | .bhRlfRecovery => .bhRlfRecovery

/-- Octet 1 of a control PDU: D/C = 0, the PDU type, R = 0 (clauses 6.3.5 to 6.3.7). -/
def ControlPdu.octet1 (t : PduType) : UInt8 := octet (t.code * 16)

/-- Entry of the flow control feedback per BH RLC channel: 5 octets. -/
def FcChannelEntry.encode (e : FcChannelEntry) : Bytes := beEncode 2 e.chan.val ++ beEncode 3 e.buf.val

/-- Entry of the flow control feedback per BAP routing ID: 6 octets, the 20-bit routing ID
in the first 20 bits and four R bits (set to 0). -/
-- see AMB-9411
def FcRouteEntry.encode (e : FcRouteEntry) : Bytes :=
  beEncode 3 (e.rid.toNat * 16) ++ beEncode 3 e.buf.val

/-- Decoder of one per-channel entry. -/
def FcChannelEntry.decode : Decoder FcChannelEntry := do
  let c ← Decoder.beNat 2
  let b ← Decoder.beNat 3
  return ⟨⟨c % 65536, Nat.mod_lt _ (by decide)⟩, ⟨b % 16777216, Nat.mod_lt _ (by decide)⟩⟩

/-- Decoder of one per-routing-ID entry; the R bits are ignored (clause 6.3.5). -/
-- see AMB-9411
def FcRouteEntry.decode : Decoder FcRouteEntry := do
  let r ← Decoder.beNat 3
  let b ← Decoder.beNat 3
  return ⟨RoutingId.ofNat (r / 16), ⟨b % 16777216, Nat.mod_lt _ (by decide)⟩⟩

theorem FcChannelEntry.decode_encode (e : FcChannelEntry) (rest : Bytes) :
    FcChannelEntry.decode (e.encode ++ rest) = .ok (e, rest) := by
  obtain ⟨⟨c, hc⟩, ⟨b, hb⟩⟩ := e
  simp only [FcChannelEntry.encode, FcChannelEntry.decode, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.beNat_append 2 c _ (by simpa using hc)),
    Decoder.bind_ok (Decoder.beNat_append 3 b rest (by simpa using hb))]
  simp [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hb]

theorem FcRouteEntry.decode_encode (e : FcRouteEntry) (rest : Bytes) :
    FcRouteEntry.decode (e.encode ++ rest) = .ok (e, rest) := by
  obtain ⟨r, ⟨b, hb⟩⟩ := e
  have hr := r.toNat_lt
  simp only [FcRouteEntry.encode, FcRouteEntry.decode, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.beNat_append 3 (r.toNat * 16) _ (by simp; omega)),
    Decoder.bind_ok (Decoder.beNat_append 3 b rest (by simpa using hb))]
  have : r.toNat * 16 / 16 = r.toNat := by omega
  simp [this, RoutingId.ofNat_toNat, Nat.mod_eq_of_lt hb]

/-- Decode as many entries as the input holds (with a fuel bound), failing on a partial
entry. -/
def manyFuel {α : Type} (d : Decoder α) : Nat → Decoder (List α)
  | 0 => fun bs => if bs = [] then .ok ([], []) else .error (.invalid "BAP control PDU: trailing octets")
  | n + 1 => fun bs =>
    if bs = [] then .ok ([], []) else
      match d bs with
      | .error e => .error e
      | .ok (a, r) =>
        match manyFuel d n r with
        | .error e => .error e
        | .ok (as, r') => .ok (a :: as, r')

theorem manyFuel_encode {α : Type} (d : Decoder α) (enc : α → Bytes)
    (hd : ∀ a rest, d (enc a ++ rest) = .ok (a, rest)) (hne : ∀ a, enc a ≠ [])
    (xs : List α) (fuel : Nat) (hf : xs.length ≤ fuel) :
    manyFuel d fuel (xs.flatMap enc) = .ok (xs, []) := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> simp [manyFuel]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at hf
    | succ n =>
      have h1 : (x :: xs).flatMap enc ≠ [] := by
        simp only [List.flatMap_cons]
        intro h; exact hne x (List.append_eq_nil_iff.mp h).1
      have h2 := hd x (xs.flatMap enc)
      simp only [List.flatMap_cons] at h1 ⊢
      simp only [manyFuel, h1, ite_false, h2]
      rw [ih n (by simpa using hf)]

theorem FcChannelEntry.encode_ne (e : FcChannelEntry) : e.encode ≠ [] := by
  simp [FcChannelEntry.encode, beEncode]

theorem FcRouteEntry.encode_ne (e : FcRouteEntry) : e.encode ≠ [] := by
  simp [FcRouteEntry.encode, beEncode]

/-- Encoding of a control PDU. -/
@[req "REQ-38340-6.3.1-001" "REQ-38340-6.3.5-001"]
def ControlPdu.encode : ControlPdu → Bytes
  | .fcPerChannel es => octet1 .fcPerChannel :: es.flatMap FcChannelEntry.encode
  | .fcPerRoutingId es => octet1 .fcPerRoutingId :: es.flatMap FcRouteEntry.encode
  | .fcPolling => [octet1 .fcPolling]
  | .bhRlfIndication => [octet1 .bhRlfIndication]
  | .bhRlfDetection => [octet1 .bhRlfDetection]
  | .bhRlfRecovery => [octet1 .bhRlfRecovery]

/-- Decoding of a whole control PDU. D/C must be 0; reserved PDU types are rejected
(clause 5.5: a control PDU with reserved or invalid values is discarded), R bits are
ignored (clause 6.3.5), and a PDU type without body must have none. -/
-- see AMB-9412
@[req "REQ-38340-6.3.1-001" "REQ-38340-6.3.5-002" "REQ-38340-5.5-001"]
def ControlPdu.decode (bs : Bytes) : Except DecodeError ControlPdu :=
  match bs with
  | [] => .error (.truncated 1 0)
  | b :: body =>
    if field b 8 1 ≠ 0 then .error (.invalid "BAP control PDU: D/C is 1") else
    match PduType.ofCode? (field b 5 4) with
    | none => .error (.invalid "BAP control PDU: reserved PDU type")
    | some .fcPerChannel =>
      (manyFuel FcChannelEntry.decode body.length body).map fun p => .fcPerChannel p.1
    | some .fcPerRoutingId =>
      (manyFuel FcRouteEntry.decode body.length body).map fun p => .fcPerRoutingId p.1
    | some t =>
      if body = [] then
        .ok (match t with
          | .fcPolling => .fcPolling | .bhRlfIndication => .bhRlfIndication
          | .bhRlfDetection => .bhRlfDetection | _ => .bhRlfRecovery)
      else .error (.invalid "BAP control PDU: unexpected body")

theorem field_octet1 (t : PduType) :
    field (ControlPdu.octet1 t) 8 1 = 0 ∧ field (ControlPdu.octet1 t) 5 4 = t.code := by
  have h : (ControlPdu.octet1 t).toNat = t.code * 16 := toNat_octet (by have := t.code_lt; omega)
  simp only [field, h]
  have := t.code_lt
  constructor <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega

theorem ControlPdu.decode_encode (c : ControlPdu) : ControlPdu.decode c.encode = .ok c := by
  cases c with
  | fcPerChannel es =>
    obtain ⟨h1, h2⟩ := field_octet1 .fcPerChannel
    simp only [ControlPdu.encode, ControlPdu.decode, h1, h2, PduType.code, PduType.ofCode?]
    simp only [ne_eq, not_true_eq_false, ite_false]
    have hl : (es.flatMap FcChannelEntry.encode).length = 5 * es.length := by
      induction es with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, FcChannelEntry.encode, ih]; omega
    rw [manyFuel_encode FcChannelEntry.decode FcChannelEntry.encode
      (fun a r => FcChannelEntry.decode_encode a r) FcChannelEntry.encode_ne es _ (by omega)]
    rfl
  | fcPerRoutingId es =>
    obtain ⟨h1, h2⟩ := field_octet1 .fcPerRoutingId
    simp only [ControlPdu.encode, ControlPdu.decode, h1, h2, PduType.code, PduType.ofCode?]
    simp only [ne_eq, not_true_eq_false, ite_false]
    have hl : (es.flatMap FcRouteEntry.encode).length = 6 * es.length := by
      induction es with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, FcRouteEntry.encode, ih]; omega
    rw [manyFuel_encode FcRouteEntry.decode FcRouteEntry.encode
      (fun a r => FcRouteEntry.decode_encode a r) FcRouteEntry.encode_ne es _ (by omega)]
    rfl
  | fcPolling =>
    obtain ⟨h1, h2⟩ := field_octet1 .fcPolling
    simp [ControlPdu.encode, ControlPdu.decode, h1, h2, PduType.code, PduType.ofCode?]
  | bhRlfIndication =>
    obtain ⟨h1, h2⟩ := field_octet1 .bhRlfIndication
    simp [ControlPdu.encode, ControlPdu.decode, h1, h2, PduType.code, PduType.ofCode?]
  | bhRlfDetection =>
    obtain ⟨h1, h2⟩ := field_octet1 .bhRlfDetection
    simp [ControlPdu.encode, ControlPdu.decode, h1, h2, PduType.code, PduType.ofCode?]
  | bhRlfRecovery =>
    obtain ⟨h1, h2⟩ := field_octet1 .bhRlfRecovery
    simp [ControlPdu.encode, ControlPdu.decode, h1, h2, PduType.code, PduType.ofCode?]

/-- The decoder never accepts a reserved PDU type. -/
theorem ControlPdu.decode_reserved (b : UInt8) (body : Bytes) (h : field b 8 1 = 0)
    (hr : 6 ≤ field b 5 4) : ∃ e, ControlPdu.decode (b :: body) = .error e := by
  have : PduType.ofCode? (field b 5 4) = none := by
    unfold PduType.ofCode?
    split <;> simp_all <;> omega
  simp [ControlPdu.decode, h, this]

/-! ## A BAP PDU -/

/-- A BAP PDU: a data PDU (header and SDU) or a control PDU. -/
inductive BapPdu where
  | data (h : DataHeader) (sdu : Bytes)
  | control (c : ControlPdu)
  deriving DecidableEq, Repr

def BapPdu.encode : BapPdu → Bytes
  | .data h sdu => h.encode ++ sdu
  | .control c => c.encode

/-- The D/C bit (bit 8 of octet 1, table 6.3.6-1) selects the PDU kind. -/
@[req "REQ-38340-6.3.1-001"]
def BapPdu.decode (bs : Bytes) : Except DecodeError BapPdu :=
  match bs with
  | [] => .error (.truncated 1 0)
  | b :: _ =>
    if field b 8 1 = 1 then
      (DataHeader.decode bs).map fun p => .data p.1 p.2
    else (ControlPdu.decode bs).map .control

theorem ControlPdu.encode_head (c : ControlPdu) :
    ∃ b body, c.encode = b :: body ∧ field b 8 1 = 0 := by
  cases c with
  | fcPerChannel es => exact ⟨_, _, rfl, (field_octet1 _).1⟩
  | fcPerRoutingId es => exact ⟨_, _, rfl, (field_octet1 _).1⟩
  | fcPolling => exact ⟨_, _, rfl, (field_octet1 _).1⟩
  | bhRlfIndication => exact ⟨_, _, rfl, (field_octet1 _).1⟩
  | bhRlfDetection => exact ⟨_, _, rfl, (field_octet1 _).1⟩
  | bhRlfRecovery => exact ⟨_, _, rfl, (field_octet1 _).1⟩

theorem BapPdu.decode_encode (p : BapPdu) : BapPdu.decode p.encode = .ok p := by
  cases p with
  | data h sdu =>
    have hh := DataHeader.decode_encode h sdu
    have h1 : field (octet (128 + h.dest.val / 64)) 8 1 = 1 := by
      have e1 : (octet (128 + h.dest.val / 64)).toNat = 128 + h.dest.val / 64 :=
        toNat_octet (by have := h.dest.isLt; omega)
      simp only [field, e1]; have := h.dest.isLt; omega
    simp only [DataHeader.encode, List.cons_append] at hh ⊢
    simp only [BapPdu.encode, DataHeader.encode, List.cons_append, BapPdu.decode, h1, ite_true]
    rw [hh]; rfl
  | control c =>
    obtain ⟨b, body, he, hf⟩ := c.encode_head
    have hd := ControlPdu.decode_encode c
    simp only [BapPdu.encode, he, BapPdu.decode, hf, show (0 : Nat) ≠ 1 by decide, ite_false]
    rw [he] at hd
    rw [hd]; rfl

end FiveGLean.TS38340
