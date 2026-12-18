/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Keccak

/-!
# Tuak: the authentication and key generation functions f1, f1*, f2-f5, f5*

Computable model of the Tuak algorithm set (TS 35.231). TS 35.231 is not
available in `raw/` (it is `.doc`-only); the construction below is
reconstructed from the algorithm specification and validated against every
test set of TS 35.232 (implementers' test data) and TS 35.233 (design
conformance test data), see `FiveGLean.Crypto.TuakTests`.

Construction. The 1600-bit input `IN` of Π is a 200-byte string made of

* `TOP` (resp. `TOPc` for the functions proper), 32 bytes,
* an `INSTANCE` byte selecting the function and the parameter lengths,
* the 7-byte algorithm name `"TUAK1.0"` stored reversed,
* `RAND` (16 bytes), `AMF` (2 bytes), `SQN` (6 bytes),
* `K` (16 or 32 bytes) zero-padded to 32 bytes,
* the padding byte `0x1f` at offset 96 and `0x80` at offset 135 (Keccak
  rate 1088 bits, domain separation bits `11111`),

with every input field (TOP, RAND, AMF, SQN, K) written in the byte-reversed
order given by the bit/byte convention of TS 35.232 clause 4.3. Π is applied
`KeccakIterations` times and the outputs are the byte-reversed prefixes of
`OUT` at fixed offsets.
-/

namespace FiveGLean.Crypto.Tuak

open FiveGLean.Spec

/-- Operator configuration and parameter lengths (in bytes). In an
implementation these are fixed in advance (TS 35.232 clause 4.4). -/
@[req "REQ-35232-4.4-006" "REQ-35232-4.4-007" "REQ-35233-4.4-006" "REQ-35233-4.4-007"]
structure Params where
  /-- Length of `K`: 16 or 32. -/
  kLen : Nat
  /-- Length of `MAC-A` and `MAC-S`: 8, 16 or 32. -/
  macLen : Nat
  /-- Length of `RES`: 4, 8, 16 or 32. -/
  resLen : Nat
  /-- Length of `CK`: 16 or 32. -/
  ckLen : Nat
  /-- Length of `IK`: 16 or 32. -/
  ikLen : Nat
  /-- Number of Keccak iterations, at least 1. -/
  iterations : Nat
  deriving Repr, DecidableEq

/-- Admissible parameter lengths. -/
@[req "REQ-35232-4.4-001" "REQ-35232-4.4-002" "REQ-35232-4.4-003" "REQ-35232-4.4-004"
  "REQ-35233-4.4-001" "REQ-35233-4.4-002" "REQ-35233-4.4-003" "REQ-35233-4.4-004"]
def Params.Valid (p : Params) : Prop :=
  (p.kLen = 16 ∨ p.kLen = 32) ∧
  (p.macLen = 8 ∨ p.macLen = 16 ∨ p.macLen = 32) ∧
  (p.resLen = 4 ∨ p.resLen = 8 ∨ p.resLen = 16 ∨ p.resLen = 32) ∧
  (p.ckLen = 16 ∨ p.ckLen = 32) ∧
  (p.ikLen = 16 ∨ p.ikLen = 32) ∧
  1 ≤ p.iterations

instance (p : Params) : Decidable p.Valid := by unfold Params.Valid; infer_instance

/-- The algorithm name `"TUAK1.0"` as stored in `IN` (reversed). -/
def algoName : List UInt8 := [0x30, 0x2e, 0x31, 0x4b, 0x41, 0x55, 0x54]

/-- Convert an input or output field between the specification's bit/byte
order and the order used inside `IN`/`OUT` (a byte reversal; TS 35.232 clause
4.3). -/
@[req "REQ-35232-4.3-001" "REQ-35233-4.3-001"]
def fieldOrder (bs : List UInt8) : List UInt8 := bs.reverse

/-- Zero bytes. -/
def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- Code of a length in the `INSTANCE` byte: 8 → 1, 16 → 2, 32 → 4, else 0. -/
def lenCode (n : Nat) : UInt8 :=
  if n = 8 then 1 else if n = 16 then 2 else if n = 32 then 4 else 0

/-- Bit of the `INSTANCE` byte for a 256-bit key. -/
def kBit (p : Params) : UInt8 := if p.kLen = 32 then 1 else 0

/-- `INSTANCE` byte when computing `TOPc`. -/
def instTopc (p : Params) : UInt8 := kBit p

/-- `INSTANCE` byte of `f1`: `0x08 * code(MAC length)` + key bit. -/
def instF1 (p : Params) : UInt8 := (lenCode p.macLen <<< 3) ||| kBit p

/-- `INSTANCE` byte of `f1*`. -/
def instF1Star (p : Params) : UInt8 := 0x80 ||| instF1 p

/-- `INSTANCE` byte of `f2`-`f5`. -/
def instF2345 (p : Params) : UInt8 :=
  (0x40 : UInt8) ||| (lenCode p.resLen <<< 3) ||| (if p.ckLen = 32 then (4 : UInt8) else 0) |||
    (if p.ikLen = 32 then (2 : UInt8) else 0) ||| kBit p

/-- `INSTANCE` byte of `f5*`. -/
def instF5Star (p : Params) : UInt8 := 0xc0 ||| kBit p

/-- Build the 200-byte permutation input from the 32-byte first block
(`TOP` or `TOPc`, already in internal order), the instance byte and the
specification-order fields. -/
def buildIn (first : List UInt8) (inst : UInt8) (rand amf sqn k : List UInt8) :
    List UInt8 :=
  first ++ [inst] ++ algoName ++ fieldOrder rand ++ fieldOrder amf ++ fieldOrder sqn ++
    fieldOrder k ++ zeros (32 - k.length) ++ [0x1f] ++ zeros 38 ++ [0x80] ++ zeros 64

/-- Run the permutation for the configured number of iterations. -/
def run (p : Params) (inp : List UInt8) : List UInt8 := keccakIter p.iterations inp

/-- Input of Π when computing `TOPc` (clause 4 of TS 35.231). -/
def topcIn (p : Params) (top k : List UInt8) : List UInt8 :=
  buildIn (fieldOrder top) (instTopc p) (zeros 16) (zeros 2) (zeros 6) k

/-- `TOPc`, in the internal order in which it is placed into later inputs of
Π (the specification-order value is its `fieldOrder`). Computed off the UICC
in practice. -/
def topc (p : Params) (top k : List UInt8) : List UInt8 :=
  (run p (topcIn p top k)).take 32

/-- Input of Π for `f1`. -/
def f1In (p : Params) (topc rand sqn amf k : List UInt8) : List UInt8 :=
  buildIn topc (instF1 p) rand amf sqn k

/-- Input of Π for `f1*`. -/
def f1StarIn (p : Params) (topc rand sqn amf k : List UInt8) : List UInt8 :=
  buildIn topc (instF1Star p) rand amf sqn k

/-- Input of Π for `f2`-`f5`. -/
def f2345In (p : Params) (topc rand k : List UInt8) : List UInt8 :=
  buildIn topc (instF2345 p) rand (zeros 2) (zeros 6) k

/-- Input of Π for `f5*`. -/
def f5StarIn (p : Params) (topc rand k : List UInt8) : List UInt8 :=
  buildIn topc (instF5Star p) rand (zeros 2) (zeros 6) k

/-- Output of `f1`: the first `macLen` bytes of `OUT`, reversed. -/
def f1 (p : Params) (top k rand sqn amf : List UInt8) : List UInt8 :=
  fieldOrder ((run p (f1In p (topc p top k) rand sqn amf k)).take p.macLen)

/-- Output of `f1*` (`MAC-S`). -/
def f1Star (p : Params) (top k rand sqn amf : List UInt8) : List UInt8 :=
  fieldOrder ((run p (f1StarIn p (topc p top k) rand sqn amf k)).take p.macLen)

/-- Output block of `f2`-`f5` (the shared permutation output). -/
def f2345Out (p : Params) (top k rand : List UInt8) : List UInt8 :=
  run p (f2345In p (topc p top k) rand k)

/-- `RES`: `OUT[0 .. resLen)`, reversed. -/
def f2 (p : Params) (top k rand : List UInt8) : List UInt8 :=
  fieldOrder ((f2345Out p top k rand).take p.resLen)

/-- `CK`: `OUT[32 .. 32 + ckLen)`, reversed. -/
def f3 (p : Params) (top k rand : List UInt8) : List UInt8 :=
  fieldOrder (((f2345Out p top k rand).drop 32).take p.ckLen)

/-- `IK`: `OUT[64 .. 64 + ikLen)`, reversed. -/
def f4 (p : Params) (top k rand : List UInt8) : List UInt8 :=
  fieldOrder (((f2345Out p top k rand).drop 64).take p.ikLen)

/-- `AK` of `f5`: `OUT[96 .. 102)`, reversed. -/
def f5 (p : Params) (top k rand : List UInt8) : List UInt8 :=
  fieldOrder (((f2345Out p top k rand).drop 96).take 6)

/-- `AK` of `f5*`: `OUT[96 .. 102)` of the permutation of the `f5*` input,
reversed. -/
def f5Star (p : Params) (top k rand : List UInt8) : List UInt8 :=
  fieldOrder (((run p (f5StarIn p (topc p top k) rand k)).drop 96).take 6)

end FiveGLean.Crypto.Tuak
