/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Octets, bit fields, big-endian integers and BCD digits

Generic byte-level foundations shared by every codec of the library (NAS,
PFCP, GTP, ...).

* Byte strings are `List UInt8` (`Bytes`).
* Bit numbering follows the 3GPP figures: inside an octet, bit 1 is the least
  significant bit and bit 8 the most significant bit. A field of `len` bits
  whose lowest bit is bit `lo` is `field b lo len`.
* Half octets (nibbles) are `Fin 16`: the high nibble is bits 8 to 5, the low
  nibble bits 4 to 1.
* Multi-octet integers are big-endian (the first octet holds the most
  significant bits), as in every 3GPP length indicator and counter.
* BCD digit strings use one digit per half octet, the first digit of each pair
  in bits 4 to 1 and the second in bits 8 to 5, with the filler `1111` in bits
  8 to 5 of the last octet when the number of digits is odd (the layout of MCC,
  MNC, IMSI and SUPI digits).

Every encoder comes with a round-trip theorem, and the encoders and decoders
are computable.
-/

namespace FiveGLean.Core

/-- A byte string. -/
abbrev Bytes := List UInt8

namespace Bytes

/-! ## Octets -/

/-- The octet with value `n % 256`. -/
def octet (n : Nat) : UInt8 := UInt8.ofNat n

theorem toNat_octet {n : Nat} (h : n < 256) : (octet n).toNat = n := by
  simp [octet, Nat.mod_eq_of_lt h]

@[simp] theorem octet_toNat (b : UInt8) : octet b.toNat = b := UInt8.ofNat_toNat

theorem toNat_lt_256 (b : UInt8) : b.toNat < 256 := b.toNat_lt

/-! ## Bits and bit fields (3GPP numbering: bit 1 = LSB, bit 8 = MSB) -/

/-- The value of the field of `len` bits whose lowest bit is bit `lo`
(`1 ≤ lo`, 3GPP numbering). For example the security header type of a 5GS
message is `field octet2 1 4` and a TI flag is `field octet1 8 1`. -/
def field (b : UInt8) (lo len : Nat) : Nat := b.toNat / 2 ^ (lo - 1) % 2 ^ len

/-- Bit `i` of an octet (3GPP numbering, `1 ≤ i ≤ 8`). -/
def bit (b : UInt8) (i : Nat) : Bool := field b i 1 == 1

theorem field_lt (b : UInt8) (lo len : Nat) : field b lo len < 2 ^ len :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## Half octets -/

/-- Bits 8 to 5 of an octet. -/
def hi (b : UInt8) : Fin 16 := ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩

/-- Bits 4 to 1 of an octet. -/
def lo (b : UInt8) : Fin 16 := ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩

/-- The octet whose bits 8 to 5 are `h` and bits 4 to 1 are `l`. -/
def ofNibbles (h l : Fin 16) : UInt8 := octet (h.val * 16 + l.val)

theorem toNat_ofNibbles (h l : Fin 16) : (ofNibbles h l).toNat = h.val * 16 + l.val :=
  toNat_octet (by omega)

@[simp] theorem hi_ofNibbles (h l : Fin 16) : hi (ofNibbles h l) = h := by
  apply Fin.ext; simp only [hi, toNat_ofNibbles]; omega

@[simp] theorem lo_ofNibbles (h l : Fin 16) : lo (ofNibbles h l) = l := by
  apply Fin.ext; simp only [lo, toNat_ofNibbles]; omega

@[simp] theorem ofNibbles_hi_lo (b : UInt8) : ofNibbles (hi b) (lo b) = b := by
  apply UInt8.toNat_inj.mp
  rw [toNat_ofNibbles]; simp only [hi, lo]; omega

theorem hi_eq_field (b : UInt8) : (hi b).val = field b 5 4 := by
  simp only [hi, field]; have := b.toNat_lt; omega

theorem lo_eq_field (b : UInt8) : (lo b).val = field b 1 4 := by
  simp [lo, field]

/-! ## Big-endian unsigned integers -/

/-- `beEncode k n` is the `k`-octet big-endian encoding of `n % 256 ^ k`. -/
def beEncode : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => octet (n / 256 ^ k % 256) :: beEncode k n

/-- The unsigned integer encoded big-endian by a byte string. -/
def beDecode : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + beDecode bs

@[simp] theorem length_beEncode (k n : Nat) : (beEncode k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [beEncode, ih]

theorem beDecode_beEncode (k n : Nat) : beDecode (beEncode k n) = n % 256 ^ k := by
  induction k with
  | zero => simp [beEncode, beDecode, Nat.mod_one]
  | succ k ih =>
    rw [beEncode, beDecode, ih, length_beEncode, toNat_octet (Nat.mod_lt _ (by decide)),
      Nat.pow_succ, Nat.mod_mul]
    rw [Nat.mul_comm]; omega

theorem beDecode_lt (bs : Bytes) : beDecode bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [beDecode]
  | cons b bs ih =>
    rw [beDecode, List.length_cons, Nat.pow_succ]
    have := b.toNat_lt
    have : (b.toNat + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm (256 ^ bs.length)]
    omega

/-- Only `n % 256 ^ k` matters to `beEncode k n`. -/
theorem beEncode_add_mul (k a r : Nat) : beEncode k (a * 256 ^ k + r) = beEncode k r := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have e1 : a * 256 ^ (k + 1) + r = (a * 256) * 256 ^ k + r := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mul_assoc]
    rw [beEncode, beEncode, e1, ih]
    congr 2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right]

theorem beEncode_beDecode (bs : Bytes) : beEncode bs.length (beDecode bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.toNat_lt
    have hd := beDecode_lt bs
    have hp : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    rw [List.length_cons, beEncode, beDecode, beEncode_add_mul, ih]
    congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd, Nat.zero_add,
      Nat.mod_eq_of_lt hb, octet_toNat]

/-- Round trip for values that fit: `beDecode (beEncode k n) = n` when `n < 256 ^ k`. -/
theorem beDecode_beEncode_of_lt {k n : Nat} (h : n < 256 ^ k) : beDecode (beEncode k n) = n := by
  rw [beDecode_beEncode, Nat.mod_eq_of_lt h]

/-! ## BCD digit strings with filler `1111` -/

/-- A decimal digit as a half octet. -/
def digitNibble (d : Fin 10) : Fin 16 := ⟨d.val, by omega⟩

/-- A half octet read as a decimal digit, if it is one. -/
def nibbleDigit? (n : Fin 16) : Option (Fin 10) :=
  if h : n.val < 10 then some ⟨n.val, h⟩ else none

@[simp] theorem nibbleDigit?_digitNibble (d : Fin 10) : nibbleDigit? (digitNibble d) = some d := by
  simp [nibbleDigit?, digitNibble, d.isLt]

/-- The filler half octet `1111` used after an odd number of digits. -/
def filler : Fin 16 := 15

/-- BCD encoding: digit `2i` in bits 4 to 1 and digit `2i+1` in bits 8 to 5 of
octet `i`; an odd count ends with the filler `1111` in bits 8 to 5. -/
def bcdEncode : List (Fin 10) → Bytes
  | [] => []
  | [d] => [ofNibbles filler (digitNibble d)]
  | d₁ :: d₂ :: ds => ofNibbles (digitNibble d₂) (digitNibble d₁) :: bcdEncode ds

/-- BCD decoding of a whole byte string. The filler is accepted only in bits 8
to 5 of the last octet; any other non-digit half octet is rejected. -/
def bcdDecode : Bytes → Option (List (Fin 10))
  | [] => some []
  | [b] =>
    match nibbleDigit? (lo b) with
    | none => none
    | some d₁ =>
      if hi b = filler then some [d₁]
      else (nibbleDigit? (hi b)).map fun d₂ => [d₁, d₂]
  | b :: b' :: bs =>
    match nibbleDigit? (lo b), nibbleDigit? (hi b), bcdDecode (b' :: bs) with
    | some d₁, some d₂, some ds => some (d₁ :: d₂ :: ds)
    | _, _, _ => none

theorem filler_ne_digitNibble (d : Fin 10) : filler ≠ digitNibble d := by
  intro h; have := congrArg Fin.val h; simp [filler, digitNibble] at this; omega

theorem bcdDecode_bcdEncode (ds : List (Fin 10)) : bcdDecode (bcdEncode ds) = some ds := by
  induction ds using bcdEncode.induct with
  | case1 => rfl
  | case2 d => simp [bcdEncode, bcdDecode]
  | case3 d₁ d₂ ds ih =>
    cases ds with
    | nil =>
      simp only [bcdEncode, bcdDecode, lo_ofNibbles, hi_ofNibbles, nibbleDigit?_digitNibble]
      simp [Ne.symm (filler_ne_digitNibble d₂)]
    | cons d₃ ds =>
      cases ds with
      | nil => simp_all [bcdEncode, bcdDecode]
      | cons d₄ ds => simp_all [bcdEncode, bcdDecode]

@[simp] theorem length_bcdEncode (ds : List (Fin 10)) :
    (bcdEncode ds).length = (ds.length + 1) / 2 := by
  induction ds using bcdEncode.induct with
  | case1 => rfl
  | case2 d => simp [bcdEncode]
  | case3 d₁ d₂ ds ih => simp [bcdEncode, ih]; omega

end Bytes
end FiveGLean.Core
