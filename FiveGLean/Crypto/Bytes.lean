/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Lean

/-!
# Byte helpers for the cryptographic algorithms

Minimal, dependency-free helpers shared by the algorithms of milestone J3
(hex literals for test vectors, XOR, big-endian words). Byte strings are
`List UInt8`.
-/

namespace FiveGLean.Crypto

/-- Value of one hexadecimal digit (`0` for non-digits). -/
def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Parse a hex string into bytes; whitespace and `_` are ignored, an odd
trailing digit is dropped. Used for test vectors. -/
def hex (s : String) : List UInt8 :=
  let ds := (s.toList.filter fun c => c.isAlphanum).map hexDigit
  let rec go : List Nat → List UInt8
    | a :: b :: r => UInt8.ofNat (a * 16 + b) :: go r
    | _ => []
  go ds

/-- Lower-case hex rendering of a byte string. -/
def toHex (bs : List UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (bs.flatMap fun b => [d (b.toNat / 16), d (b.toNat % 16)])

/-- Bytewise XOR (the result has the length of the shorter input). -/
def xorBytes (a b : List UInt8) : List UInt8 :=
  List.zipWith (· ^^^ ·) a b

/-- Big-endian bytes of a 32-bit word. -/
def u32ToBE (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- Big-endian bytes of a 64-bit word. -/
def u64ToBE (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (w >>> (UInt64.ofNat (8 * (7 - i)))).toUInt8

/-- Little-endian bytes of a 64-bit word. -/
def u64ToLE (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (w >>> (UInt64.ofNat (8 * i))).toUInt8

/-- Big-endian words from bytes (length truncated to a multiple of 4). -/
def beToU32s : List UInt8 → List UInt32
  | a :: b :: c :: d :: r =>
    ((a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32)
      :: beToU32s r
  | _ => []

example : hex "00 ff 10" = [0, 255, 16] := by decide
example : toHex [0, 255, 16] = "00ff10" := by decide
example : u32ToBE 0x01020304 = [1, 2, 3, 4] := by decide
example : beToU32s [1, 2, 3, 4] = [0x01020304] := by decide

end FiveGLean.Crypto
