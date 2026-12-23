/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec
import FiveGLean.TS23040.Numeric

/-!
# TS 24.011: the messages of the relay layer (SM-RP)

RP-DATA, RP-SMMA, RP-ACK and RP-ERROR (clauses 7.3 and 8.2): the message type indicator
(three bits, whose meaning depends on the direction), the message reference, the service
centre addresses, the user data holding the TPDU and the cause.
-/

namespace FiveGLean.TS24011

open FiveGLean.Core FiveGLean.Core.Bytes
open FiveGLean.TS23040 (Semi semiEncode semiLenient length_semiEncode semiLenient_semiEncode)

/-- Direction of an RP message. -/
inductive RpDir where
  | msToNetwork
  | networkToMs
  deriving DecidableEq, Repr

/-! ## Addresses (clauses 8.2.5.1 and 8.2.5.2) -/

/-- A service centre address: type of number, numbering plan and digits, coded as the
called party BCD number of TS 24.008. -/
structure RpAddress where
  ton : Fin 8
  npi : Fin 16
  digits : List Semi
  deriving DecidableEq, Repr

namespace RpAddress

/-- At most 20 digits: the contents are at most 11 octets. -/
def wf (a : RpAddress) : Prop := a.digits.length ≤ 20

/-- Octet 3: extension bit set, type of number, numbering plan. -/
def toaOctet (a : RpAddress) : UInt8 := UInt8.ofNat (128 + 16 * a.ton.val + a.npi.val)

end RpAddress

/-- The address element: its length and contents, the length being zero when there is no
address. Digit 1 is in bits 1 to 4, and an odd number of digits ends with the mark 1111. -/
@[req "REQ-24011-8.2.5.1-001" "REQ-24011-8.2.5.2-001"]
def addressElement : Option RpAddress → Bytes
  | none => [0]
  | some a =>
    UInt8.ofNat (1 + (semiEncode a.digits).length) :: a.toaOctet :: semiEncode a.digits

/-- Reads an address element. -/
def readAddress : Decoder (Option RpAddress) := do
  let len ← Decoder.byte
  if len.toNat = 0 then return none
  else
    let toa ← Decoder.byte
    let bs ← Decoder.take (len.toNat - 1)
    return some ⟨⟨toa.toNat / 16 % 8, Nat.mod_lt _ (by decide)⟩,
      ⟨toa.toNat % 16, Nat.mod_lt _ (by decide)⟩, semiLenient bs⟩

theorem readAddress_element {a : Option RpAddress} (h : ∀ x ∈ a, x.wf) (rest : Bytes) :
    readAddress (addressElement a ++ rest) = .ok (a, rest) := by
  cases a with
  | none => rfl
  | some a =>
    have hw : a.digits.length ≤ 20 := h a rfl
    have hl : (semiEncode a.digits).length ≤ 10 := by rw [length_semiEncode]; omega
    have hn : (UInt8.ofNat (1 + (semiEncode a.digits).length)).toNat
        = 1 + (semiEncode a.digits).length := by
      rw [UInt8.toNat_ofNat']; omega
    have h0 : ¬ 1 + (semiEncode a.digits).length = 0 := by omega
    have ht : a.toaOctet.toNat = 128 + 16 * a.ton.val + a.npi.val := by
      have := a.ton.isLt
      have := a.npi.isLt
      simp [RpAddress.toaOctet]
      omega
    have h1 : a.toaOctet.toNat / 16 % 8 = a.ton.val := by
      rw [ht]; have := a.ton.isLt; have := a.npi.isLt; omega
    have h2 : a.toaOctet.toNat % 16 = a.npi.val := by
      rw [ht]; have := a.npi.isLt; omega
    unfold addressElement readAddress
    simp only [List.cons_append]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _), hn]
    simp only [ite_eq_right h0]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _),
      Decoder.bind_ok (Decoder.take_append_of_length (by omega) rest)]
    simp only [h1, h2, Fin.eta, semiLenient_semiEncode, Decoder.pure_apply]

/-! ## The messages -/

/-- The content that follows the message reference. -/
inductive RpBody where
  /-- RP-DATA: originator and destination service centre addresses and the TPDU. -/
  | data (originator destination : Option RpAddress) (tpdu : Bytes)
  /-- RP-SMMA: the mobile has memory available. -/
  | smma
  | ack (tpdu : Option Bytes)
  /-- RP-ERROR: the cause value, its diagnostic octet and possibly a TPDU. -/
  | error (cause : Fin 128) (diagnostic : Option UInt8) (tpdu : Option Bytes)
  deriving DecidableEq, Repr

/-- A relay layer message. -/
structure RpMessage where
  reference : UInt8
  body : RpBody
  deriving DecidableEq, Repr

namespace RpMessage

/-- The message type indicator, table 8.3: the direction decides between a value and its
reserved neighbour. RP-SMMA only goes from the mobile. -/
@[req "REQ-24011-8.2.1-001" "REQ-24011-8.2.1-002"]
def mti : RpDir → RpBody → Fin 8
  | .msToNetwork, .data .. => 0
  | .networkToMs, .data .. => 1
  | .msToNetwork, .ack _ => 2
  | .networkToMs, .ack _ => 3
  | .msToNetwork, .error .. => 4
  | .networkToMs, .error .. => 5
  | _, .smma => 6

/-- The optional RP-User data of RP-ACK and RP-ERROR: IEI 0x41, length, TPDU. -/
def userDataTlv : Option Bytes → Bytes
  | none => []
  | some t => 0x41 :: UInt8.ofNat t.length :: t

/-- The cause element: its length, the cause value and the diagnostic octet. -/
def causeElement (cause : Fin 128) : Option UInt8 → Bytes
  | none => [1, UInt8.ofNat cause.val]
  | some d => [2, UInt8.ofNat cause.val, d]

/-- The elements after the message reference. -/
def bodyOctets : RpBody → Bytes
  | .data o d t => addressElement o ++ (addressElement d ++ UInt8.ofNat t.length :: t)
  | .smma => []
  | .ack t => userDataTlv t
  | .error c diag t => causeElement c diag ++ userDataTlv t

/-- Message type indicator (spare bits zero), message reference, then the other
information elements. -/
@[req "REQ-24011-8.2.1-003" "REQ-24011-8.2.1-004"]
def encode (dir : RpDir) (m : RpMessage) : Bytes :=
  UInt8.ofNat (mti dir m.body).val :: m.reference :: bodyOctets m.body

/-- The addresses are at most 11 octets of contents and the TPDU at most 232 octets;
RP-SMMA is only sent by the mobile. -/
def wf (dir : RpDir) (m : RpMessage) : Prop :=
  match m.body with
  | .data o d t => (∀ x ∈ o, x.wf) ∧ (∀ x ∈ d, x.wf) ∧ t.length ≤ 232
  | .smma => dir = .msToNetwork
  | .ack t => ∀ x ∈ t, x.length ≤ 232
  | .error _ _ t => ∀ x ∈ t, x.length ≤ 232

end RpMessage

/-- What a receiver finds in the octets of a relay layer message. -/
inductive RpReceived where
  /-- Too short for the message type and reference: ignored. -/
  | tooShort
  /-- A reserved message type indicator. -/
  | reserved (reference : UInt8)
  /-- A mandatory element is missing or wrong; `wasError` when the message is an
  RP-ERROR. -/
  | badMandatory (reference : UInt8) (wasError : Bool)
  | message (m : RpMessage)
  deriving DecidableEq, Repr

/-- The TPDU of an optional RP-User data element; other elements are ignored, and so is a
length beyond the message. -/
def readUserDataTlv : Bytes → Option Bytes
  | 0x41 :: len :: r => if len.toNat ≤ r.length then some (r.take len.toNat) else none
  | _ => none

/-- Reads the body of RP-DATA. -/
def readData : Decoder RpBody := do
  let o ← readAddress
  let d ← readAddress
  let len ← Decoder.byte
  let t ← Decoder.take len.toNat
  return .data o d t

/-- Reads the body of RP-ERROR. Only the first two octets of a longer cause are used. -/
def readError : Bytes → Option RpBody
  | len :: c :: r =>
    if 1 ≤ len.toNat ∧ len.toNat - 1 ≤ r.length then
      some (.error ⟨c.toNat % 128, Nat.mod_lt _ (by decide)⟩ (r.take (len.toNat - 1)).head?
        (readUserDataTlv (r.drop (len.toNat - 1))))
    else none
  | _ => none

/-- The message type indicator with its direction. -/
def rpKind (dir : RpDir) (mti : Nat) : Option Nat :=
  match dir, mti with
  | .msToNetwork, 0 | .networkToMs, 1 => some 0
  | .msToNetwork, 2 | .networkToMs, 3 => some 1
  | .msToNetwork, 4 | .networkToMs, 5 => some 2
  | .msToNetwork, 6 => some 3
  | _, _ => none

/-- Reads a relay layer message sent in direction `dir`. An RP-DATA with both addresses
present is accepted. -/
@[req "REQ-24011-7.3.1-001" "REQ-24011-9.3.1-001"]
def RpMessage.receive (dir : RpDir) : Bytes → RpReceived
  | o1 :: mr :: rest =>
    match rpKind dir (o1.toNat % 8) with
    | none => .reserved mr
    | some 0 =>
      match readData rest with
      | .ok (b, _) => .message ⟨mr, b⟩
      | .error _ => .badMandatory mr false
    | some 1 => .message ⟨mr, .ack (readUserDataTlv rest)⟩
    | some 2 =>
      match readError rest with
      | some b => .message ⟨mr, b⟩
      | none => .badMandatory mr true
    | some _ => .message ⟨mr, .smma⟩
  | _ => .tooShort

namespace RpMessage

theorem readUserDataTlv_tlv {t : Option Bytes} (h : ∀ x ∈ t, x.length ≤ 232) :
    readUserDataTlv (userDataTlv t) = t := by
  cases t with
  | none => rfl
  | some x =>
    have hx : x.length ≤ 232 := h x rfl
    have hl : (UInt8.ofNat x.length).toNat = x.length := by
      rw [UInt8.toNat_ofNat']; omega
    simp [userDataTlv, readUserDataTlv, hl]

theorem rpKind_mti (dir : RpDir) (b : RpBody) (h : b = .smma → dir = .msToNetwork) :
    rpKind dir ((UInt8.ofNat (mti dir b).val).toNat % 8) =
      some (match b with | .data .. => 0 | .ack _ => 1 | .error .. => 2 | .smma => 3) := by
  cases b with
  | smma =>
    have := h rfl
    subst this
    rfl
  | data => cases dir <;> rfl
  | ack => cases dir <;> rfl
  | error => cases dir <;> rfl

theorem readData_octets {o d : Option RpAddress} {t : Bytes} (ho : ∀ x ∈ o, x.wf)
    (hd : ∀ x ∈ d, x.wf) (ht : t.length ≤ 232) :
    readData (bodyOctets (.data o d t)) = .ok (.data o d t, []) := by
  have hl : (UInt8.ofNat t.length).toNat = t.length := by rw [UInt8.toNat_ofNat']; omega
  have htake := Decoder.take_append_of_length (n := t.length) (xs := t) rfl []
  rw [List.append_nil] at htake
  unfold readData bodyOctets
  rw [Decoder.bind_ok (readAddress_element ho _), Decoder.bind_ok (readAddress_element hd _),
    Decoder.bind_ok (Decoder.byte_cons _ _), hl, Decoder.bind_ok htake]
  rfl

theorem readError_octets (c : Fin 128) (diag : Option UInt8) {t : Option Bytes}
    (ht : ∀ x ∈ t, x.length ≤ 232) :
    readError (bodyOctets (.error c diag t)) = some (.error c diag t) := by
  have hc : (⟨c.val % 128, Nat.mod_lt _ (by decide)⟩ : Fin 128) = c :=
    Fin.ext (Nat.mod_eq_of_lt c.isLt)
  have htlv := readUserDataTlv_tlv ht
  cases diag with
  | none =>
    simp only [bodyOctets, causeElement, List.cons_append, List.nil_append, readError]
    simp [hc, htlv]
  | some d =>
    simp only [bodyOctets, causeElement, List.cons_append, List.nil_append, readError]
    simp [hc, htlv]

/-- Every well-formed relay layer message is received as itself in its direction. -/
theorem receive_encode {dir : RpDir} {m : RpMessage} (h : m.wf dir) :
    receive dir (m.encode dir) = .message m := by
  obtain ⟨mr, b⟩ := m
  have hk := rpKind_mti dir b (by
    intro hb
    subst hb
    exact h)
  unfold encode receive
  simp only [hk]
  cases b with
  | data o d t =>
    obtain ⟨ho, hd, ht⟩ := h
    simp only [readData_octets ho hd ht]
  | smma => rfl
  | ack t => simp only [bodyOctets, readUserDataTlv_tlv h]
  | error c diag t => simp only [readError_octets c diag h]

end RpMessage

end FiveGLean.TS24011
