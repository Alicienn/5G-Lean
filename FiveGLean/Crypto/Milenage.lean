/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Aes

/-!
# MILENAGE (3GPP TS 35.206)

The example algorithm set for the authentication and key generation functions
`f1`, `f1*`, `f2`, `f3`, `f4`, `f5` and `f5*`, with Rijndael (AES-128) as the
kernel function `E[x]_k` (clause 4.2).

Byte strings are `List UInt8`; the bit numbering of the specification
(`x[0]` is the most significant bit of the first byte, clause 2.2.3 of the
specification) is respected, so `rot` by a multiple of 8 bits is a rotation of
the byte list.

Requirement links: clause 4 of TS 35.206 (the algorithm definitions) carries no
requirement ID in `build/requirements.json`; the declarations below are linked
at clause level to `REQ-35206-2.1-001` (the seven functions are example
algorithms an operator may use) and `REQ-35206-3-001` (`OP` and the block
cipher `E`). The mapping of the `5.x` IDs to sentences is not individually
verified: they are linked at clause level and documented as such.
-/

namespace FiveGLean.Crypto.Milenage

open FiveGLean.Crypto

/-- The kernel function `E[x]_k` of clause 4.2: Rijndael with a 128-bit key and
block. Passed as a parameter by the generic definitions so that an operator
variant (clause 5.2) can replace it. -/
@[req "REQ-35206-3-001" "REQ-35206-5.2-001"]
def kernel (k x : List UInt8) : List UInt8 := Aes.encryptBlock k x

/-- `rot(x, r)`: cyclic left rotation of the 128-bit value `x` by `r` bits
(clause 4.1; all constants of the example set are multiples of 8). -/
@[req "REQ-35206-3-001"]
def rot (x : List UInt8) (r : Nat) : List UInt8 :=
  let n := (r / 8) % 16
  x.drop n ++ x.take n

/-- Rotation constants `r1 .. r5` (clause 4.1), in bits. -/
@[req "REQ-35206-2.1-001"]
def rotConst : Nat → Nat
  | 1 => 64
  | 2 => 0
  | 3 => 32
  | 4 => 64
  | 5 => 96
  | _ => 0

/-- A 128-bit value that is zero except for one bit set in the last byte. -/
private def lastByte (b : UInt8) : List UInt8 := List.replicate 15 0 ++ [b]

/-- Constants `c1 .. c5` (clause 4.1): `c1 = 0`, `c2[127] = 1`, `c3[126] = 1`,
`c4[125] = 1`, `c5[124] = 1` (bit 0 is the most significant bit). -/
@[req "REQ-35206-2.1-001"]
def cConst : Nat → List UInt8
  | 2 => lastByte 0x01
  | 3 => lastByte 0x02
  | 4 => lastByte 0x04
  | 5 => lastByte 0x08
  | _ => List.replicate 16 0

/-- `OPc = OP xor E[OP]_K` (clause 4.1). It is computed off the USIM when
possible (clause 5.1); `opc` is therefore a separate function and every other
function takes `OPc`, not `OP`, as input. -/
@[req "REQ-35206-5.1-001" "REQ-35206-5.1-002" "REQ-35206-5.1-003"]
def opc (k op : List UInt8) : List UInt8 := xorBytes op (kernel k op)

/-- `TEMP = E[RAND xor OPc]_K` (clause 4.1). -/
@[req "REQ-35206-2.1-001"]
def temp (k opc rand : List UInt8) : List UInt8 := kernel k (xorBytes rand opc)

/-- `IN1 = SQN || AMF || SQN || AMF` (clause 4.1). -/
@[req "REQ-35206-2.1-001"]
def in1 (sqn amf : List UInt8) : List UInt8 := sqn ++ amf ++ sqn ++ amf

/-- Input of the second encryption for `OUT1`:
`TEMP xor rot(IN1 xor OPc, r1) xor c1`. -/
@[req "REQ-35206-2.1-001"]
def blockIn1 (k opc rand sqn amf : List UInt8) : List UInt8 :=
  xorBytes (xorBytes (temp k opc rand) (rot (xorBytes (in1 sqn amf) opc) (rotConst 1)))
    (cConst 1)

/-- Input of the second encryption for `OUTi`, `i ∈ {2,3,4,5}`:
`rot(TEMP xor OPc, ri) xor ci`. -/
@[req "REQ-35206-2.1-001"]
def blockIn (i : Nat) (k opc rand : List UInt8) : List UInt8 :=
  xorBytes (rot (xorBytes (temp k opc rand) opc) (rotConst i)) (cConst i)

/-- `OUT1 = E[blockIn1]_K xor OPc`. -/
@[req "REQ-35206-2.1-001"]
def out1 (k opc rand sqn amf : List UInt8) : List UInt8 :=
  xorBytes (kernel k (blockIn1 k opc rand sqn amf)) opc

/-- `OUTi = E[blockIn i]_K xor OPc`, `i ∈ {2,3,4,5}`. -/
@[req "REQ-35206-2.1-001"]
def outN (i : Nat) (k opc rand : List UInt8) : List UInt8 :=
  xorBytes (kernel k (blockIn i k opc rand)) opc

/-- `f1`: `MAC-A = OUT1[0..63]`. -/
@[req "REQ-35206-2.1-001"]
def f1 (k opc rand sqn amf : List UInt8) : List UInt8 :=
  (out1 k opc rand sqn amf).take 8

/-- `f1*`: `MAC-S = OUT1[64..127]`. -/
@[req "REQ-35206-2.1-001"]
def f1star (k opc rand sqn amf : List UInt8) : List UInt8 :=
  (out1 k opc rand sqn amf).drop 8

/-- `f2`: `RES = OUT2[64..127]`. -/
@[req "REQ-35206-2.1-001"]
def f2 (k opc rand : List UInt8) : List UInt8 := (outN 2 k opc rand).drop 8

/-- `f3`: `CK = OUT3`. -/
@[req "REQ-35206-2.1-001"]
def f3 (k opc rand : List UInt8) : List UInt8 := outN 3 k opc rand

/-- `f4`: `IK = OUT4`. -/
@[req "REQ-35206-2.1-001"]
def f4 (k opc rand : List UInt8) : List UInt8 := outN 4 k opc rand

/-- `f5`: `AK = OUT2[0..47]`. -/
@[req "REQ-35206-2.1-001"]
def f5 (k opc rand : List UInt8) : List UInt8 := (outN 2 k opc rand).take 6

/-- `f5*`: `AK = OUT5[0..47]`. -/
@[req "REQ-35206-2.1-001"]
def f5star (k opc rand : List UInt8) : List UInt8 := (outN 5 k opc rand).take 6

/-- Clause 5.3 recommendation for customised constants: the pairs `(ci, ri)`
must be pairwise different. Holds for the example set. -/
def pairsDistinct : Bool :=
  (List.range 5).all fun i => (List.range 5).all fun j =>
    i == j || cConst (i + 1) != cConst (j + 1) || rotConst (i + 1) != rotConst (j + 1)

#guard pairsDistinct
#guard rot (List.range 16 |>.map UInt8.ofNat) 32 =
  [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3]

end FiveGLean.Crypto.Milenage
