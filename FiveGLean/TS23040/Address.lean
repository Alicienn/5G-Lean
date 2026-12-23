/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Coding

/-!
# TS 23.040: TP address fields (clause 9.1.2.5)

An address field is the Address-Length (number of useful semi-octets of the
Address-Value), the Type-of-Address and the Address-Value, at most 12 octets in all.
The Address-Value is either semi-octet digits or, for Type-of-number `101`, GSM 7 bit
text.
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- Address-Value. -/
inductive AddrValue where
  | digits (ds : List Semi)
  | alpha (text : List Septet)
  deriving DecidableEq, Repr

/-- A TP address field. `ton` is the type of number, `npi` the numbering plan. -/
structure Address where
  ton : Fin 8
  npi : Fin 16
  value : AddrValue
  deriving DecidableEq, Repr

namespace Address

/-- Number of useful semi-octets of the Address-Value. -/
def length : Address → Nat
  | ⟨_, _, .digits ds⟩ => ds.length
  | ⟨_, _, .alpha t⟩ => (7 * t.length + 3) / 4

/-- Type of number `101`: alphanumeric. -/
def isAlpha (a : Address) : Bool := a.ton.val == 5

/-- A well-formed address: the value kind matches the type of number, the numbering
plan of an alphanumeric address is `0000`, and the whole field fits in 12 octets. -/
@[req "REQ-23040-9.1.2.5-007"]
def wf (a : Address) : Prop :=
  match a.value with
  | .digits ds => a.ton.val ≠ 5 ∧ ds.length ≤ 20
  | .alpha t => a.ton.val = 5 ∧ a.npi.val = 0 ∧ t.length ≤ 11

instance (a : Address) : Decidable a.wf := by
  unfold wf; split <;> infer_instance

/-- The Type-of-Address octet, extension bit set. -/
def toaOctet (a : Address) : UInt8 := UInt8.ofNat (128 + 16 * a.ton.val + a.npi.val)

/-- The octets of the Address-Value. -/
def valueOctets : AddrValue → Bytes
  | .digits ds => semiEncode ds
  | .alpha t => packSeptets t

/-- The encoded address field. -/
def encode (a : Address) : Bytes :=
  UInt8.ofNat a.length :: a.toaOctet :: valueOctets a.value

/-- Decoder of an address field. A clear extension bit is refused. -/
def decode : Decoder Address := do
  let len ← Decoder.byte
  let toa ← Decoder.byte
  let n := len.toNat
  let bs ← Decoder.take ((n + 1) / 2)
  if toa.toNat < 128 then Decoder.fail (.invalid "type of address extension bit")
  else
    let ton : Fin 8 := ⟨toa.toNat / 16 % 8, Nat.mod_lt _ (by decide)⟩
    let npi : Fin 16 := ⟨toa.toNat % 16, Nat.mod_lt _ (by decide)⟩
    if ton.val = 5 then
      return ⟨ton, npi, .alpha (unpackSeptets (n * 4 / 7) bs)⟩
    else
      return ⟨ton, npi, .digits ((semiLenient bs).take n)⟩

theorem toaOctet_toNat (a : Address) : a.toaOctet.toNat = 128 + 16 * a.ton.val + a.npi.val := by
  have := a.ton.isLt
  have := a.npi.isLt
  simp [toaOctet]
  omega

theorem length_lt_256 {a : Address} (h : a.wf) : a.length < 256 := by
  obtain ⟨t, n, v⟩ := a
  cases v with
  | digits ds => simp only [wf] at h; simp only [length]; omega
  | alpha s => simp only [wf] at h; simp only [length]; omega

theorem length_valueOctets (a : Address) :
    (valueOctets a.value).length = (a.length + 1) / 2 := by
  obtain ⟨t, n, v⟩ := a
  cases v with
  | digits ds => simp only [valueOctets, length, length_semiEncode]
  | alpha s => simp only [valueOctets, length, length_packSeptets, septetOctets]; omega

/-- Round trip of the address field. -/
theorem decode_encode {a : Address} (h : a.wf) (rest : Bytes) :
    decode (a.encode ++ rest) = .ok (a, rest) := by
  have hl : (UInt8.ofNat a.length).toNat = a.length := by
    simp [Nat.mod_eq_of_lt (length_lt_256 h)]
  have h128 : ¬ a.toaOctet.toNat < 128 := by rw [toaOctet_toNat]; omega
  have hton : a.toaOctet.toNat / 16 % 8 = a.ton.val := by
    rw [toaOctet_toNat]; have := a.ton.isLt; have := a.npi.isLt; omega
  have hnpi : a.toaOctet.toNat % 16 = a.npi.val := by
    rw [toaOctet_toNat]; have := a.npi.isLt; omega
  unfold encode decode
  simp only [List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _), hl,
    Decoder.bind_ok (Decoder.take_append_of_length (length_valueOctets a) rest)]
  simp only [ite_eq_right h128, hton, hnpi, Fin.eta]
  obtain ⟨t, n, v⟩ := a
  cases v with
  | digits ds =>
    simp only [wf] at h
    simp [h.1, valueOctets, length, semiLenient_semiEncode]
  | alpha s =>
    simp only [wf] at h
    have e : (7 * s.length + 3) / 4 * 4 / 7 = s.length := by omega
    simp [h.1, valueOctets, length, e, unpack_pack]

/-- The whole field is at most 12 octets long. -/
theorem length_encode_le {a : Address} (h : a.wf) : a.encode.length ≤ 12 := by
  have hv := length_valueOctets a
  have hl : a.length ≤ 20 := by
    obtain ⟨t, n, v⟩ := a
    cases v with
    | digits ds => simp only [wf] at h; simp only [length]; omega
    | alpha s => simp only [wf] at h; simp only [length]; omega
  simp only [encode, List.length_cons, hv]; omega

/-! ## Interpretation of the Type-of-Address values -/

/-- The meaning of a type of number. -/
inductive Ton where
  | unknown
  | international
  | national
  | networkSpecific
  | subscriber
  | alphanumeric
  | abbreviated
  deriving DecidableEq, Repr

/-- The type of number as a mobile reads it: the reserved value is read as unknown, the
received value being kept unchanged in the address. -/
@[req "REQ-23040-9.1.2.5-001"]
def tonMeaning (t : Fin 8) : Ton :=
  match t.val with
  | 1 => .international
  | 2 => .national
  | 3 => .networkSpecific
  | 4 => .subscriber
  | 5 => .alphanumeric
  | 6 => .abbreviated
  | _ => .unknown

/-- The numbering plans with a defined meaning. -/
def npiDefined (p : Fin 16) : Bool := [0, 1, 3, 4, 5, 6, 8, 9, 10].contains p.val

/-- The numbering plan as a mobile reads it: reserved values are read as unknown. -/
@[req "REQ-23040-9.1.2.5-010"]
def npiMeaning (p : Fin 16) : Fin 16 := if npiDefined p then p else 0

/-- A service centre may reject a type of number that is reserved or that it does not
support. -/
@[req "REQ-23040-9.1.2.5-002"]
def scMayRejectTon (supported : List Ton) (t : Fin 8) : Bool :=
  t.val == 7 || !supported.contains (tonMeaning t)

/-- A service centre may also reject an unsupported or reserved numbering plan. -/
@[req "REQ-23040-9.1.2.5-011"]
def scMayRejectNpi (supported : List (Fin 16)) (p : Fin 16) : Bool :=
  !npiDefined p || !supported.contains p

/-- A conforming service centre never transmits a reserved type of number. -/
@[req "REQ-23040-9.1.2.5-003"]
def scSendableTon (t : Fin 8) : Bool := t.val != 7

/-- A conforming service centre never transmits a reserved numbering plan. -/
@[req "REQ-23040-9.1.2.5-012"]
def scSendableNpi (p : Fin 16) : Bool := npiDefined p || p.val == 15

/-- An international number is accepted even for a recipient of the same country. -/
@[req "REQ-23040-9.1.2.5-004"]
def internationalAccepted (_sameCountry : Bool) : Bool := true

/-- Prefix or escape digits are removed from a number sent in national format. -/
@[req "REQ-23040-9.1.2.5-005"]
def nationalDigits (escape digits : List Semi) : List Semi :=
  if escape.isPrefixOf digits then digits.drop escape.length else digits

/-- A subscriber number is used only with a protocol identifier referring to the higher
layer application that defines it. -/
@[req "REQ-23040-9.1.2.5-006"]
def subscriberAllowed (pidRefersToApplication : Bool) (a : Address) : Bool :=
  tonMeaning a.ton != .subscriber || pidRefersToApplication

/-- Addresses of network entities (SC, MSC, SGSN, MS) always use the E.164 plan. -/
@[req "REQ-23040-9.1.2.5-008"]
def networkEntityNpi : Fin 16 := 1

/-- Whether an address of a network entity uses the required plan. -/
def networkEntityOk (a : Address) : Bool := a.npi == networkEntityNpi

/-- An SME may be addressed with any specified numbering plan. -/
@[req "REQ-23040-9.1.2.5-009"]
def smeNpiAllowed (p : Fin 16) : Bool := npiDefined p

end Address

end FiveGLean.TS23040
