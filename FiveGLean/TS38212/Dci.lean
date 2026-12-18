/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Polar
import FiveGLean.TS38212.Segmentation

/-!
# TS 38.212 clause 7.3: downlink control information

CRC attachment with all-ones prefix and RNTI scrambling (7.3.2), polar coding
with `n_max = 9`, `I_IL = 1`, `n_PC = n_PC^wm = 0` (7.3.3) and rate matching
with `I_BIL = 0` (7.3.4).
-/

namespace FiveGLean.TS38212

/-- A 16-bit RNTI as bits, most significant bit first. -/
def rntiBits (rnti : Nat) : Bits :=
  (List.range 16).reverse.map fun i => (rnti / 2 ^ i) % 2 == 1

/-- Clause 7.3.2: DCI CRC attachment and RNTI scrambling of the last 16 parity bits. -/
def dciCrcAttach (a : Bits) (rnti : Nat) : Bits :=
  let L := 24
  let ap := List.replicate L true ++ a
  let p := crcParity gCRC24C ap
  let b := a ++ p
  let A := a.length
  let x := rntiBits rnti
  b.zipIdx.map fun (bit, k) =>
    if A + 8 ≤ k ∧ k < A + 24 then xor bit (x.getD (k - A - 8) false) else bit

/-- Clauses 7.3.2 to 7.3.4: the whole DCI chain, with rate matching output length `E`. -/
def dciEncode (a : Bits) (rnti E : Nat) : Bits :=
  let c := dciCrcAttach a rnti
  let p : PolarParams := { K := c.length, E, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 }
  let d := polarEncode p c
  polarRateMatch c.length E false d

end FiveGLean.TS38212
