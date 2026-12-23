/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Bytes
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clause 8 and annex H: coding of identities, attributes and payloads

The access network identity, the private Notify type ranges, the handling of spare bits and
unknown values, IMEI digits with the end mark, the MCC field of the emergency numbers payload
and the BCD coding of PLMN identities.
-/

namespace FiveGLean.TS24302.Coding

open FiveGLean.Spec FiveGLean.Core

/-! ## Access network identity (8.1.1) -/

/-- An ANID is at most 253 octets of UTF-8 (NFKC is applied by the sender) and holds no
terminating null. -/
@[req "REQ-24302-8.1.1.1-001" "REQ-24302-8.1.1.1-002" "REQ-24302-8.1.1.1-003"]
def anidValid (s : String) : Bool := s.utf8ByteSize ≤ 253 && !s.toList.contains '\x00'

/-- The Network Name field of AT_KDF_INPUT carries the ANID. -/
@[req "REQ-24302-8.2.2.1-001"]
def networkName (anid : String) : Bytes := anid.toUTF8.toList

/-! ## Notify type ranges (8.1.2) -/

/-- Values of TS 24.502 in the private error and status ranges; those of this document are
outside. -/
@[req "REQ-24302-8.1.2.2-001" "REQ-24302-8.1.2.3-003"]
def reservedFor24502 (notifyType : Nat) : Bool :=
  (15500 ≤ notifyType && notifyType ≤ 15599) || (55500 ≤ notifyType && notifyType ≤ 55599)

/-- The status types of this document used in the model. -/
@[req "REQ-24302-8.1.2.3-001" "REQ-24302-8.1.2.3-002"]
def statusTypes : List Nat :=
  [40961, 41041, 41050, 41051, 41101, 41112, 41134, 41288, 41304, 41501, 42011, 42014, 42015]

theorem statusTypes_not_reserved : ∀ t ∈ statusTypes, reservedFor24502 t = false := by
  decide

/-! ## Spare bits and unknown values (8.1.4.0, 8.2.10.1, 8.2.6) -/

/-- The bits of an octet selected by a mask. -/
def defined (mask b : UInt8) : UInt8 := b &&& mask

/-- A sender clears the spare bits, a receiver does not look at them. -/
@[req "REQ-24302-8.1.4.0-001" "REQ-24302-8.2.10.1-001"]
def send (mask value : UInt8) : UInt8 := defined mask value

@[req "REQ-24302-8.1.4.0-002" "REQ-24302-8.2.10.1-002"]
def receive (mask b : UInt8) : UInt8 := defined mask b

theorem spare_ignored (mask v s : UInt8) (hs : s &&& mask = 0) :
    receive mask (send mask v ||| s) = receive mask v := by
  unfold receive send defined
  apply UInt8.toBitVec_inj.1
  have h : s.toBitVec &&& mask.toBitVec = 0 := by
    rw [← UInt8.toBitVec_and, hs]
    rfl
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
  ext i hi
  have := congrArg (fun x => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.ofNat_eq_ofNat,
    BitVec.getElem_zero] at this ⊢
  cases hv : v.toBitVec[i] <;> cases hm : mask.toBitVec[i] <;> simp_all

/-- An EAP-AKA attribute as read: the type says whether it may be skipped. -/
structure Attribute where
  type : Nat
  value : List UInt8
  /-- The value is one the receiver knows. -/
  known : Bool
  deriving DecidableEq, Repr

def skippable (a : Attribute) : Bool := 128 ≤ a.type

/-- A skippable attribute with an unknown value is ignored and the rest handled. -/
@[req "REQ-24302-8.2.6-001"]
def handle (l : List Attribute) : List Attribute := l.filter fun a => a.known || !skippable a

theorem handle_keeps_others (l : List Attribute) (a : Attribute) (ha : a ∈ l)
    (hk : a.known = true ∨ skippable a = false) : a ∈ handle l := by
  apply List.mem_filter.2
  refine ⟨ha, ?_⟩
  rcases hk with h | h <;> simp [h]

/-! ## Value octets (8.2.1, 8.2.3) -/

/-- The attributes of this clause have length 1 (four octets), a zero reserved octet and a value
octet. -/
@[req "REQ-24302-8.2.1.1-001" "REQ-24302-8.2.1.1-002" "REQ-24302-8.2.1.1-003"]
def valueAttribute (type value : UInt8) : Bytes := [type, 1, 0, value]

/-- AT_IPMS_IND (137), AT_IPMS_RES (138) and AT_TRUST_IND (139). -/
@[req "REQ-24302-8.2.1.2-001" "REQ-24302-8.2.1.2-002" "REQ-24302-8.2.1.2-003"]
def ipmsResult (value : UInt8) : Bytes := valueAttribute 138 value

@[req "REQ-24302-8.2.3.1-001" "REQ-24302-8.2.3.1-002" "REQ-24302-8.2.3.1-003"]
def trustIndication (value : UInt8) : Bytes := valueAttribute 139 value

theorem valueAttribute_shape (t v : UInt8) :
    (valueAttribute t v).length = 4 ∧ (valueAttribute t v)[2]? = some 0 := ⟨rfl, rfl⟩

/-! ## IMEI digits (8.2.8.1, 8.2.9.2) -/

/-- Fifteen digits, two per octet, the last with the end mark `1111` in bits 8 to 5. -/
@[req "REQ-24302-8.2.8.1-001" "REQ-24302-8.2.9.2-001"]
def imeiCode (digits : List (Fin 10)) : Bytes := Bytes.bcdEncode digits

/-- The digits of an IMEI are recovered. -/
theorem imei_roundtrip (d : List (Fin 10)) : Bytes.bcdDecode (imeiCode d) = some d :=
  Bytes.bcdDecode_bcdEncode d

theorem imei_end_mark (d : Fin 10) : imeiCode [d] = [Bytes.ofNibbles 15 (Bytes.digitNibble d)] :=
  rfl

/-! ## The MCC of the emergency numbers payload (8.2.9.8) -/

/-- Octets 5 and 6: digit 1 and 2, then "1111" and digit 3. The response carries the field. -/
@[req "REQ-24302-8.2.9.8-001" "REQ-24302-8.2.9.8-002"]
def mccCode (d1 d2 d3 : Fin 10) : Bytes :=
  [Bytes.ofNibbles (Bytes.digitNibble d2) (Bytes.digitNibble d1),
   Bytes.ofNibbles 15 (Bytes.digitNibble d3)]

/-- The receiver reads bits 1 to 4 of octet 6 only. -/
@[req "REQ-24302-8.2.9.8-003"]
def mccDecode : Bytes → Option (Fin 10 × Fin 10 × Fin 10)
  | [a, b] =>
    match Bytes.nibbleDigit? (Bytes.lo a), Bytes.nibbleDigit? (Bytes.hi a),
      Bytes.nibbleDigit? (Bytes.lo b) with
    | some d1, some d2, some d3 => some (d1, d2, d3)
    | _, _, _ => none
  | _ => none

theorem mcc_roundtrip (d1 d2 d3 : Fin 10) : mccDecode (mccCode d1 d2 d3) = some (d1, d2, d3) := by
  simp [mccDecode, mccCode]

/-- Whatever bits 5 to 8 of octet 6 hold, the MCC read is the same. -/
theorem mcc_ignores_high (a : UInt8) (h x : Fin 16) :
    mccDecode [a, Bytes.ofNibbles h x] = mccDecode [a, Bytes.ofNibbles 15 x] := by
  simp [mccDecode]

/-- The value for a UE without 5GC support. -/
@[req "REQ-24302-8.2.9.22-001"]
def fiveGcValue (supports5gc : Bool) (value : Nat) : Nat := if supports5gc then value else 0

/-! ## PLMN identities (H.2.4.2, H.2.4.7) -/

/-- A mobile network code of two or three digits. -/
inductive Mnc where
  | two (d1 d2 : Fin 10)
  | three (d1 d2 d3 : Fin 10)
  deriving DecidableEq, Repr

/-- Three octets: MCC2 MCC1, MNC3 MCC3, MNC2 MNC1; a two digit MNC has `1111` as MNC3. -/
@[req "REQ-24302-H.2.4.2-001" "REQ-24302-H.2.4.2-002" "REQ-24302-H.2.4.2-005"
  "REQ-24302-H.2.4.7-001"]
def plmnCode (m1 m2 m3 : Fin 10) : Mnc → Bytes
  | .two n1 n2 =>
    [Bytes.ofNibbles (Bytes.digitNibble m2) (Bytes.digitNibble m1),
     Bytes.ofNibbles Bytes.filler (Bytes.digitNibble m3),
     Bytes.ofNibbles (Bytes.digitNibble n2) (Bytes.digitNibble n1)]
  | .three n1 n2 n3 =>
    [Bytes.ofNibbles (Bytes.digitNibble m2) (Bytes.digitNibble m1),
     Bytes.ofNibbles (Bytes.digitNibble n3) (Bytes.digitNibble m3),
     Bytes.ofNibbles (Bytes.digitNibble n2) (Bytes.digitNibble n1)]

/-- A receiver accepts both MNC lengths. -/
@[req "REQ-24302-H.2.4.2-004" "REQ-24302-H.2.4.2-006" "REQ-24302-H.2.4.7-002"
  "REQ-24302-H.2.4.7-003"]
def plmnDecode : Bytes → Option (Fin 10 × Fin 10 × Fin 10 × Mnc)
  | [a, b, c] =>
    match Bytes.nibbleDigit? (Bytes.lo a), Bytes.nibbleDigit? (Bytes.hi a),
      Bytes.nibbleDigit? (Bytes.lo b), Bytes.nibbleDigit? (Bytes.lo c),
      Bytes.nibbleDigit? (Bytes.hi c) with
    | some m1, some m2, some m3, some n1, some n2 =>
      if Bytes.hi b = Bytes.filler then some (m1, m2, m3, .two n1 n2)
      else (Bytes.nibbleDigit? (Bytes.hi b)).map fun n3 => (m1, m2, m3, .three n1 n2 n3)
    | _, _, _, _, _ => none
  | _ => none

theorem plmn_roundtrip (m1 m2 m3 : Fin 10) (n : Mnc) :
    plmnDecode (plmnCode m1 m2 m3 n) = some (m1, m2, m3, n) := by
  cases n with
  | two n1 n2 => simp [plmnCode, plmnDecode]
  | three n1 n2 n3 =>
    have : Bytes.digitNibble n3 ≠ Bytes.filler := fun h =>
      Bytes.filler_ne_digitNibble n3 h.symm
    simp [plmnCode, plmnDecode, this]

end FiveGLean.TS24302.Coding
