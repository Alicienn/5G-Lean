/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Numeric

/-!
# Septet packing and data coding scheme classes

The TP-User-Data is packed as defined by TS 23.038: septets are concatenated least
significant bit first and cut into octets (clause 6.1.2.1.1 of TS 23.038), and the
TP-Data-Coding-Scheme selects the alphabet (clause 4 of TS 23.038). These helpers
serve the TPDU codecs of TS 23.040.
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Little-endian octet strings -/

/-- The `len` low octets of `n`, least significant octet first. -/
def leEncode : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: leEncode k (n / 256)

/-- The value of a little-endian octet string. -/
def leDecode : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leDecode bs

@[simp] theorem length_leEncode (k n : Nat) : (leEncode k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leEncode, ih]

theorem leDecode_leEncode (k n : Nat) : leDecode (leEncode k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [leEncode, leDecode, Nat.mod_one]
  | succ k ih =>
    have h : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      rw [UInt8.toNat_ofNat']; omega
    rw [leEncode, leDecode, ih, h, Nat.pow_succ', Nat.mod_mul]

theorem leDecode_lt (bs : Bytes) : leDecode bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [leDecode]
  | cons b bs ih =>
    have := b.toNat_lt
    rw [leDecode, List.length_cons, Nat.pow_succ]
    omega

/-! ## Septets -/

/-- The bit stream of a septet list, as a number. -/
def septetsValue : List Septet → Nat
  | [] => 0
  | s :: l => s.val + 128 * septetsValue l

/-- The first `n` septets of a bit stream. -/
def septetsOf : Nat → Nat → List Septet
  | 0, _ => []
  | n + 1, v => ⟨v % 128, Nat.mod_lt _ (by decide)⟩ :: septetsOf n (v / 128)

theorem septetsValue_lt (l : List Septet) : septetsValue l < 128 ^ l.length := by
  induction l with
  | nil => simp [septetsValue]
  | cons s l ih =>
    have := s.isLt
    rw [septetsValue, List.length_cons, Nat.pow_succ]
    omega

theorem septetsOf_septetsValue (l : List Septet) :
    septetsOf l.length (septetsValue l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h := s.isLt
    have h1 : (s.val + 128 * septetsValue l) % 128 = s.val := by omega
    have h2 : (s.val + 128 * septetsValue l) / 128 = septetsValue l := by omega
    simp only [septetsValue, List.length_cons, septetsOf, h1, h2, ih, Fin.eta]

/-- Number of octets needed for `n` packed septets. -/
def septetOctets (n : Nat) : Nat := (7 * n + 7) / 8

theorem pow_128_le_256 (n : Nat) : 128 ^ n ≤ 256 ^ septetOctets n := by
  have e1 : 128 ^ n = 2 ^ (7 * n) := by rw [Nat.pow_mul]
  have e2 : 256 ^ septetOctets n = 2 ^ (8 * septetOctets n) := by rw [Nat.pow_mul]
  rw [e1, e2]
  exact Nat.pow_le_pow_right (by decide) (by unfold septetOctets; omega)

/-- Packs septets into octets (TS 23.038 clause 6.1.2.1.1). -/
def packSeptets (l : List Septet) : Bytes := leEncode (septetOctets l.length) (septetsValue l)

/-- Unpacks `n` septets. -/
def unpackSeptets (n : Nat) (bs : Bytes) : List Septet := septetsOf n (leDecode bs)

@[simp] theorem length_packSeptets (l : List Septet) :
    (packSeptets l).length = septetOctets l.length := by simp [packSeptets]

theorem unpack_pack (l : List Septet) : unpackSeptets l.length (packSeptets l) = l := by
  have h : septetsValue l < 256 ^ septetOctets l.length :=
    Nat.lt_of_lt_of_le (septetsValue_lt l) (pow_128_le_256 _)
  simp only [unpackSeptets, packSeptets, leDecode_leEncode, Nat.mod_eq_of_lt h,
    septetsOf_septetsValue]

/-! ## Data coding scheme (TS 23.038 clause 4) -/

/-- The alphabet of the user data. -/
inductive Alphabet where
  | gsm7
  | data8
  | ucs2
  deriving DecidableEq, Repr

/-- The class of a data coding scheme octet: alphabet and compression. Reserved codings
are read as the GSM 7 bit default alphabet. -/
def dcsClass (dcs : UInt8) : Alphabet × Bool :=
  let v := dcs.toNat
  let group := v / 16
  if group < 8 then
    let compressed := v / 32 % 2 == 1
    match v / 4 % 4 with
    | 0 => (.gsm7, compressed)
    | 1 => (.data8, compressed)
    | 2 => (.ucs2, compressed)
    | _ => (.gsm7, false)
  else if group == 12 || group == 13 then (.gsm7, false)
  else if group == 14 then (.ucs2, false)
  else if group == 15 then (if v / 4 % 2 == 1 then .data8 else .gsm7, false)
  else (.gsm7, false)

/-- The message class of a data coding scheme, when it has one. -/
def dcsMessageClass (dcs : UInt8) : Option (Fin 4) :=
  let v := dcs.toNat
  let group := v / 16
  if group < 8 then
    if v / 16 % 2 == 1 then some ⟨v % 4, Nat.mod_lt _ (by decide)⟩ else none
  else if group == 15 then some ⟨v % 4, Nat.mod_lt _ (by decide)⟩
  else none

/-- The unit counted by TP-UDL: septets for uncompressed GSM 7, octets otherwise. -/
def udlInSeptets (dcs : UInt8) : Bool := dcsClass dcs == (.gsm7, false)

/-- Number of octets of a TP-User-Data whose TP-UDL is `udl`. -/
def udOctets (dcs : UInt8) (udl : Nat) : Nat :=
  if udlInSeptets dcs then septetOctets udl else udl

end FiveGLean.TS23040
