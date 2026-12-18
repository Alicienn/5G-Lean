/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Polar
import FiveGLean.TS38212.SmallBlock
import FiveGLean.TS38212.RateMatching

/-!
# TS 38.212 clause 6.3.1: uplink control information on PUCCH

Code block segmentation and CRC attachment (6.3.1.2), channel coding (6.3.1.3),
rate matching (6.3.1.4) and code block concatenation (6.3.1.5) for the bit
sequence `a₀ … a_{A-1}` of clause 6.3.1.1.
-/

namespace FiveGLean.TS38212

/-- `I_seg` of clause 6.3.1.2.1. -/
def uciIseg (A E : Nat) : Bool := (A ≥ 360 ∧ E ≥ 1088) ∨ A ≥ 1013

/-- Polar parameters of one UCI code block of `Kr` bits (clause 6.3.1.3.1). -/
def uciPolarParams (Kr Er : Nat) : PolarParams :=
  if Kr ≤ 25 then
    { K := Kr, E := Er, nmax := 10, IIL := false, nPC := 3,
      nPCwm := if Er + 3 > Kr + 192 then 1 else 0 }
  else
    { K := Kr, E := Er, nmax := 10, IIL := false, nPC := 0, nPCwm := 0 }

/-- Clauses 6.3.1.2.1 to 6.3.1.5 for `A ≥ 12`: UCI encoded by the polar code,
`E_UCI` is the total rate matching output length. Returns the concatenated
sequence `g` (with the `E_UCI mod C` trailing zero bits of clause 6.3.1.5). -/
def uciPolarEncode (a : Bits) (Euci : Nat) : Bits :=
  let A := a.length
  let Iseg := uciIseg A Euci
  let g := if A ≤ 19 then gCRC6 else gCRC11
  let blocks := segmentPolar g Iseg a
  let C := blocks.length
  let Er := Euci / C
  let fs := blocks.map fun c =>
    let p := uciPolarParams c.length Er
    polarRateMatch c.length Er true (polarEncode p c)
  concatBlocks fs ++ List.replicate (Euci % C) false

/-- Clauses 6.3.1.2.2, 6.3.1.3.2, 6.3.1.4.2 for `A ≤ 11`: no CRC, small block
code, rate matching to `E_UCI`. `Qm` is the modulation order. -/
def uciSmallEncode (a : Bits) (Qm Euci : Nat) : List SBit :=
  smallRateMatch Euci (smallEncode Qm a)

end FiveGLean.TS38212
