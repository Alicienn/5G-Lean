/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Bytes

/-!
# Keccak-f[1600]

The permutation Π used by the Tuak algorithm set (TS 35.231). The state is
25 lanes of 64 bits stored in an `Array UInt64` (lane `x + 5 * y`); bytes are
loaded little-endian into lanes, so that bit `i` of the 1600-bit string
`IN[0..1599]` of TS 35.232 clause 5.2 is bit `i % 64` of lane `i / 64`.
-/

namespace FiveGLean.Crypto

/-- The 24 round constants of Keccak-f[1600]. -/
def keccakRC : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation offsets of the ρ step, indexed by lane `x + 5 * y`. -/
def keccakRot : Array Nat := #[
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

/-- 64-bit left rotation. -/
def rotl64 (x : UInt64) (n : Nat) : UInt64 :=
  (x <<< UInt64.ofNat n) ||| (x >>> UInt64.ofNat (64 - n))

/-- One round (θ, ρ, π, χ, ι) of Keccak-f[1600] with round constant `rc`. -/
def keccakRound (a : Array UInt64) (rc : UInt64) : Array UInt64 :=
  let c : Array UInt64 := (Array.range 5).map fun x =>
    a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!
  let d : Array UInt64 := (Array.range 5).map fun x =>
    c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1
  let th : Array UInt64 := (Array.range 25).map fun i => a[i]! ^^^ d[i % 5]!
  -- ρ and π: lane (x, y) moves to (y, 2x + 3y).
  let b : Array UInt64 := (Array.range 25).foldl (init := Array.replicate 25 0) fun b i =>
    let x := i % 5
    let y := i / 5
    b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rotl64 th[i]! keccakRot[i]!)
  let chi : Array UInt64 := (Array.range 25).map fun i =>
    let x := i % 5
    let y := i / 5
    b[i]! ^^^ ((~~~ b[(x + 1) % 5 + 5 * y]!) &&& b[(x + 2) % 5 + 5 * y]!)
  chi.set! 0 (chi[0]! ^^^ rc)

/-- Keccak-f[1600] on a 25-lane state. -/
def keccakF1600 (a : Array UInt64) : Array UInt64 :=
  keccakRC.foldl keccakRound a

/-- Load 200 bytes (little-endian lanes) into a state. -/
def bytesToState (bs : List UInt8) : Array UInt64 :=
  let arr := bs.toArray
  (Array.range 25).map fun i =>
    (List.range 8).foldl (init := (0 : UInt64)) fun acc j =>
      acc ||| (arr[8 * i + j]!.toUInt64 <<< UInt64.ofNat (8 * j))

/-- Serialize a state into 200 bytes (little-endian lanes). -/
def stateToBytes (a : Array UInt64) : List UInt8 :=
  a.toList.flatMap u64ToLE

/-- The permutation Π of TS 35.231 on 200-byte strings (`IN` to `OUT`, using
the byte convention of TS 35.232 clause 5.2). -/
def keccakPerm (bs : List UInt8) : List UInt8 :=
  stateToBytes (keccakF1600 (bytesToState bs))

/-- Apply Π `n` times. -/
def keccakIter (n : Nat) (bs : List UInt8) : List UInt8 :=
  n.repeat keccakPerm bs

end FiveGLean.Crypto
