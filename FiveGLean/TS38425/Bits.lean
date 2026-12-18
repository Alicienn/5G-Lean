/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec

/-!
# Octet-level helpers for the NR user plane protocol frames (TS 38.425 clause 5.5.1)

Bits are numbered 7 (most significant, sent first) to 0, as in the frame
figures. Multi-octet fields are big-endian (most significant bits in the lower
numbered octets).
-/

namespace FiveGLean.TS38425

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Bit `k` (0 = least significant) of an octet. -/
def bitAt (b : UInt8) (k : Nat) : Bool := b.toNat / 2 ^ k % 2 == 1

/-- Octet with the given bits (bit 7 first). -/
def mk8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : UInt8 :=
  octet (b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 +
         b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat)

/-- The type nibble (bits 7 to 4) of an octet. -/
def nibbleHi (b : UInt8) : Nat := b.toNat / 16

/-- Octet made of a type nibble and four flag bits (bit 3 first). -/
def mk4 (t : Fin 16) (b3 b2 b1 b0 : Bool) : UInt8 :=
  octet (t.val * 16 + b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat)

theorem mk8_bits (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) :
    bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 7 = b7 ∧ bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 6 = b6 ∧
    bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 5 = b5 ∧ bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 4 = b4 ∧
    bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 3 = b3 ∧ bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 2 = b2 ∧
    bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 1 = b1 ∧ bitAt (mk8 b7 b6 b5 b4 b3 b2 b1 b0) 0 = b0 := by
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;>
    cases b1 <;> cases b0 <;> decide

theorem mk4_bits (t : Fin 16) (b3 b2 b1 b0 : Bool) :
    nibbleHi (mk4 t b3 b2 b1 b0) = t.val ∧ bitAt (mk4 t b3 b2 b1 b0) 3 = b3 ∧
    bitAt (mk4 t b3 b2 b1 b0) 2 = b2 ∧ bitAt (mk4 t b3 b2 b1 b0) 1 = b1 ∧
    bitAt (mk4 t b3 b2 b1 b0) 0 = b0 := by
  revert t
  cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-- Big-endian field of `k` octets. -/
abbrev be (k n : Nat) : Bytes := beEncode k n

end FiveGLean.TS38425
