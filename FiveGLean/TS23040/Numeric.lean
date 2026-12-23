/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec

/-!
# TS 23.040: numeric representations (clause 9.1)

Integer representation (big endian), octet representation and semi-octet
representation of the fields of the TPDUs. In the semi-octet representation the
first (most significant) digit of each octet sits in bits 0 to 3, the second one
in bits 4 to 7, and an odd count ends with the fill nibble `1111`.
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Integer representation (clause 9.1.2.1) -/

/-- Integer field of `k` octets: the lowest numbered octet holds the most significant
bits and within an octet the highest numbered bit is the most significant. -/
@[req "REQ-23040-9.1.2.1-001" "REQ-23040-9.1.2.1-002" "REQ-23040-9.1.2.1-003"]
def intEncode (k n : Nat) : Bytes := beEncode k n

/-- The integer represented by the octets of a field. -/
def intDecode (bs : Bytes) : Nat := beDecode bs

theorem intDecode_intEncode {k n : Nat} (h : n < 256 ^ k) : intDecode (intEncode k n) = n :=
  beDecode_beEncode_of_lt h

/-- A field that starts in the middle of an octet: the `w` bits after the `skip`
highest bits of the octet string, read as an integer (figure 8 takes 21 bits out of
octets 5 to 8). -/
@[req "REQ-23040-9.1.2.1-004"]
def bitsAt (bs : Bytes) (skip w : Nat) : Nat :=
  beDecode bs / 2 ^ (8 * bs.length - skip - w) % 2 ^ w

theorem bitsAt_lt (bs : Bytes) (s w : Nat) : bitsAt bs s w < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## Octet representation (clause 9.1.2.2) -/

/-- One octet per decimal digit, the most significant digit in the lowest octet. -/
@[req "REQ-23040-9.1.2.2-001" "REQ-23040-9.1.2.2-002"]
def octetRepr (ds : List (Fin 10)) : Bytes := ds.map fun d => UInt8.ofNat d.val

/-- The number represented by the digits, most significant first. -/
def digitsValue (ds : List (Fin 10)) : Nat := ds.foldl (fun a d => 10 * a + d.val) 0

theorem length_octetRepr (ds : List (Fin 10)) : (octetRepr ds).length = ds.length := by
  simp [octetRepr]

/-! ## Semi-octet representation (clause 9.1.2.3) -/

/-- A half octet of an address value: `0` to `14` are the BCD digits and the symbols
of clause 9.1.2.3, `1111` is the fill nibble. -/
abbrev Semi := Fin 15

/-- A semi-octet value as a half octet. -/
def semiNibble (d : Semi) : Fin 16 := ⟨d.val, by omega⟩

/-- Semi-octet representation: the digit with the higher significance of an octet is
in bits 0 to 3; an odd number of digits is completed with `1111` in bits 4 to 7. -/
@[req "REQ-23040-9.1.2.3-001" "REQ-23040-9.1.2.3-002" "REQ-23040-9.1.2.3-003"
  "REQ-23040-9.1.2.3-004"]
def semiEncode : List Semi → Bytes
  | [] => []
  | [d] => [ofNibbles filler (semiNibble d)]
  | a :: b :: ds => ofNibbles (semiNibble b) (semiNibble a) :: semiEncode ds

/-- The half octets of a field in significance order: bits 0 to 3 of each octet first.
Within a semi-octet the highest numbered bit is the most significant one. -/
@[req "REQ-23040-9.1.2.3-008"]
def nibbles : Bytes → List (Fin 16)
  | [] => []
  | b :: bs => lo b :: hi b :: nibbles bs

/-- A half octet as a semi-octet, unless it is the fill nibble. -/
def semi? (n : Fin 16) : Option Semi :=
  if h : n.val < 15 then some ⟨n.val, h⟩ else none

/-- A receiver of an address field skips any `1111` met before the last semi-octet and
goes on with the next one. -/
@[req "REQ-23040-9.1.2.3-007"]
def semiLenient (bs : Bytes) : List Semi := (nibbles bs).filterMap semi?

/-- The character shown for a semi-octet (called BCD number of TS 24.008). -/
@[req "REQ-23040-9.1.2.3-005" "REQ-23040-9.1.2.3-006"]
def semiChar (d : Semi) : Char :=
  match d.val with
  | 10 => '*'
  | 11 => '#'
  | 12 => 'a'
  | 13 => 'b'
  | 14 => 'c'
  | n => Char.ofNat (48 + n)

theorem length_semiEncode (ds : List Semi) : (semiEncode ds).length = (ds.length + 1) / 2 := by
  induction ds using semiEncode.induct with
  | case1 => rfl
  | case2 => simp [semiEncode]
  | case3 a b ds ih => simp only [semiEncode, List.length_cons, ih]; omega

theorem semi?_semiNibble (d : Semi) : semi? (semiNibble d) = some d := by
  simp [semi?, semiNibble, d.isLt]

theorem semi?_filler : semi? filler = none := by decide

/-- Reading back an encoded semi-octet field gives the digits, the fill nibble being
ignored. -/
theorem semiLenient_semiEncode (ds : List Semi) : semiLenient (semiEncode ds) = ds := by
  induction ds using semiEncode.induct with
  | case1 => rfl
  | case2 d => simp [semiEncode, semiLenient, nibbles, semi?_semiNibble, semi?_filler]
  | case3 a b ds ih =>
    simp only [semiLenient] at ih
    simp [semiEncode, semiLenient, nibbles, semi?_semiNibble, ih]

/-- A 7-bit character field (clause 9.1.2.4) carries default-alphabet codes. -/
@[req "REQ-23040-9.1.2.4-001"]
abbrev Septet := Fin 128

end FiveGLean.TS23040
