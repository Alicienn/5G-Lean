/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec
import FiveGLean.TS24007.Header

/-!
# TS 24.011: the messages of the CM sublayer (SM-CP)

CP-DATA, CP-ACK and CP-ERROR (clauses 7.2 and 8.1): an octet with the protocol
discriminator "SMS messages" and the transaction identifier of TS 24.007, the message type
and, for CP-DATA, the CP-User data (the RPDU) or, for CP-ERROR, the CP-Cause.
-/

namespace FiveGLean.TS24011

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007

/-! ## CP-Cause (clause 8.1.4.2) -/

/-- The causes of table 8.2. -/
inductive CpCause where
  | networkFailure
  | congestion
  | invalidTransactionIdentifier
  | semanticallyIncorrect
  | invalidMandatoryInformation
  | messageTypeNonExistent
  | messageNotCompatibleWithState
  | informationElementNonExistent
  | protocolError
  deriving DecidableEq, Repr

namespace CpCause

/-- The number of a cause. -/
def value : CpCause → Nat
  | .networkFailure => 17
  | .congestion => 22
  | .invalidTransactionIdentifier => 81
  | .semanticallyIncorrect => 95
  | .invalidMandatoryInformation => 96
  | .messageTypeNonExistent => 97
  | .messageNotCompatibleWithState => 98
  | .informationElementNonExistent => 99
  | .protocolError => 111

/-- Every other value is treated as cause 111. -/
@[req "REQ-24011-8.1.4.2-001"]
def ofValue (v : Nat) : CpCause :=
  match v with
  | 17 => .networkFailure
  | 22 => .congestion
  | 81 => .invalidTransactionIdentifier
  | 95 => .semanticallyIncorrect
  | 96 => .invalidMandatoryInformation
  | 97 => .messageTypeNonExistent
  | 98 => .messageNotCompatibleWithState
  | 99 => .informationElementNonExistent
  | _ => .protocolError

theorem ofValue_value (c : CpCause) : ofValue c.value = c := by cases c <;> rfl

theorem value_lt (c : CpCause) : c.value < 128 := by cases c <;> decide

end CpCause

/-! ## The messages -/

/-- The content that follows the message type. -/
inductive CpBody where
  /-- CP-DATA with its CP-User data, the RPDU. -/
  | data (rpdu : Bytes)
  | ack
  | error (cause : CpCause)
  deriving DecidableEq, Repr

/-- A CM sublayer message. -/
structure CpMessage where
  ti : TI
  body : CpBody
  deriving DecidableEq, Repr

namespace CpMessage

/-- Message types of table 8.1. -/
def messageType : CpBody → UInt8
  | .data _ => 0x01
  | .ack => 0x04
  | .error _ => 0x10

/-- TI values 0 to 6 (the value 111 is not used), and at most 248 octets of RPDU. -/
def wf (m : CpMessage) : Prop :=
  m.ti.value ≤ 6 ∧ match m.body with
    | .data r => r.length ≤ 248
    | _ => True

/-- The octets after the message type. -/
def bodyOctets : CpBody → Bytes
  | .data r => UInt8.ofNat r.length :: r
  | .ack => []
  | .error c => [UInt8.ofNat c.value]

/-- The layout: transaction identifier and protocol discriminator, message type, then the
other information elements. -/
@[req "REQ-24011-8.1.1-001" "REQ-24011-8.1.1-002" "REQ-24011-8.1.1-003"
  "REQ-24011-8.1.1-004"]
def encode (m : CpMessage) : Bytes :=
  TI.encode PD.sms.toNibble m.ti ++ messageType m.body :: bodyOctets m.body

end CpMessage

/-- What a receiver finds in the octets of a CM message. -/
inductive CpReceived where
  /-- Too short for a message type: ignored. -/
  | tooShort
  /-- Another protocol, or TI value 111: ignored. -/
  | ignored
  /-- A message type that is not defined. -/
  | unknownType (ti : TI)
  /-- A mandatory element is missing or wrong. -/
  | badMandatory (ti : TI) (isCpError : Bool)
  | message (m : CpMessage)
  deriving DecidableEq, Repr

/-- Reads a CM message. A CP-User data longer than 248 octets, or cut short, is a wrong
mandatory element. -/
@[req "REQ-24011-9.2.1-001" "REQ-24011-9.2.2-001" "REQ-24011-8.1.1-005"]
def CpMessage.receive : Bytes → CpReceived
  | o1 :: mt :: rest =>
    if field o1 1 4 != 9 || field o1 5 3 == 7 then .ignored
    else
      let ti : TI := ⟨field o1 8 1 == 1, field o1 5 3⟩
      match mt.toNat with
      | 0x01 =>
        match rest with
        | len :: r =>
          if len.toNat ≤ 248 ∧ len.toNat ≤ r.length then .message ⟨ti, .data (r.take len.toNat)⟩
          else .badMandatory ti false
        | [] => .badMandatory ti false
      | 0x04 => .message ⟨ti, .ack⟩
      | 0x10 =>
        match rest with
        | c :: _ => .message ⟨ti, .error (CpCause.ofValue (c.toNat % 128))⟩
        | [] => .badMandatory ti true
      | _ => .unknownType ti
  | _ => .tooShort

namespace CpMessage

private theorem header_fields (flag : Bool) (v : Fin 7) :
    let o := ofNibbles (TI.highNibble flag v.val) PD.sms.toNibble
    field o 1 4 = 9 ∧ field o 5 3 = v.val ∧ (field o 8 1 == 1) = flag := by
  revert flag v
  decide

/-- Every well-formed CM message is received as itself. -/
theorem receive_encode {m : CpMessage} (h : m.wf) : receive m.encode = .message m := by
  obtain ⟨⟨flag, v⟩, body⟩ := m
  obtain ⟨hv, hb⟩ := h
  simp only at hv hb
  obtain ⟨h1, h2, h3⟩ := header_fields flag ⟨v, by omega⟩
  simp only at h1 h2 h3
  have hne : v ≠ 7 := by omega
  cases body with
  | data r =>
    simp only at hb
    have hl : (UInt8.ofNat r.length).toNat = r.length := by
      rw [UInt8.toNat_ofNat']; omega
    simp [encode, TI.encode, hv, receive, messageType, bodyOctets, h1, h2, h3, hne, hl, hb]
  | ack => simp [encode, TI.encode, hv, receive, messageType, bodyOctets, h1, h2, h3, hne]
  | error c =>
    have hc : CpCause.ofValue (c.value % 128) = c := by cases c <;> rfl
    simp only [encode, TI.encode, hv, ite_true, List.cons_append, List.nil_append, receive,
      messageType, bodyOctets, h1, h2, h3]
    simp [hne, hc]

/-- A CP-DATA carrying an RPDU of at most 248 octets is at most 251 octets. -/
theorem length_encode_le {m : CpMessage} (h : m.wf) : m.encode.length ≤ 251 := by
  obtain ⟨⟨flag, v⟩, body⟩ := m
  obtain ⟨hv, hb⟩ := h
  simp only at hv hb
  cases body with
  | data r => simp only at hb; simp [encode, TI.encode, hv, bodyOctets]; omega
  | ack => simp [encode, TI.encode, hv, bodyOctets]
  | error c => simp [encode, TI.encode, hv, bodyOctets]

end CpMessage

end FiveGLean.TS24011
