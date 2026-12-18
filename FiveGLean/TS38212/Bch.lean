/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Polar
import FiveGLean.TS38212.Tables

/-!
# TS 38.212 clause 7.1: broadcast channel

PBCH payload generation and interleaving (7.1.1), scrambling (7.1.2),
CRC attachment (7.1.3), polar coding (7.1.4) and rate matching to `E = 864`
(7.1.5).

The scrambling sequence `c(i)` is the length-31 Gold sequence of TS 38.211
clause 5.2.1 (`N_C = 1600`).
-/

namespace FiveGLean.TS38212

open Tables

/-- The Gold sequence `c(0) … c(n-1)` of TS 38.211 clause 5.2.1 for `c_init`. -/
def goldSeq (cinit n : Nat) : Bits := Id.run do
  let total := n + 1600
  let mut x1 : Array Bool := (Array.range 31).map fun i => i == 0
  let mut x2 : Array Bool := (Array.range 31).map fun i => (cinit / 2 ^ i) % 2 == 1
  for i in List.range (total - 31) do
    x1 := x1.push (xor (x1.getD (i + 3) false) (x1.getD i false))
    x2 := x2.push (xor (xor (x2.getD (i + 3) false) (x2.getD (i + 2) false))
      (xor (x2.getD (i + 1) false) (x2.getD i false)))
  return ((List.range n).map fun i => xor (x1.getD (i + 1600) false) (x2.getD (i + 1600) false))

/-- Parameters of the PBCH payload (clauses 7.1.1 and 7.1.2). -/
structure BchParams where
  /-- `L_max`: number of candidate SS/PBCH blocks in a half frame (4, 8, 10, 20 or 64). -/
  Lmax : Nat
  /-- The system frame number, 10 bits. -/
  sfn : Nat
  /-- Half radio frame bit. -/
  hrf : Bool
  /-- `ā_{Ā+5}, ā_{Ā+6}, ā_{Ā+7}`: the three last timing related payload bits
  (their meaning depends on `L_max`, see clause 7.1.1). -/
  extra : Bits
  /-- Physical cell identity `N_ID^cell`. -/
  nid : Nat
  deriving Repr

/-- The BCH transport block `ā` starts with the BCCH-BCH message type bit, then the six
most significant bits of the SFN (TS 38.331 `MIB`); these are the "SFN bits" of
clause 7.1.1. -/
def pbchSfnPos : List Nat := [1, 2, 3, 4, 5, 6]

/-- Clause 7.1.1: payload generation and interleaving, `A = Ā + 8`. -/
def pbchPayload (p : BchParams) (abar : Bits) : Bits :=
  let Abar := abar.length
  let bit := fun (k : Nat) => (p.sfn / 2 ^ k) % 2 == 1
  let full := abar ++ [bit 3, bit 2, bit 1, bit 0, p.hrf] ++ p.extra
  let A := Abar + 8
  let G := fun j => pbchInterleaver.getD j 0
  let step := fun (st : Array Bool × Nat × Nat × Nat) (i : Nat) =>
    let (a, jS, jSSB, jO) := st
    let v := full.getD i false
    if pbchSfnPos.contains i ∨ (Abar ≤ i ∧ i ≤ Abar + 3) then
      (a.set! (G jS) v, jS + 1, jSSB, jO)
    else if i = Abar + 4 then (a.set! (G 10) v, jS, jSSB, jO)
    else if Abar + 5 ≤ i ∧ i ≤ Abar + 7 then (a.set! (G jSSB) v, jS, jSSB + 1, jO)
    else (a.set! (G jO) v, jS, jSSB, jO + 1)
  let (a, _, _, _) := (List.range A).foldl step (Array.replicate 32 false, 0, 11, 14)
  a.toList

/-- Clause 7.1.2: scrambling of the interleaved payload. -/
def pbchScramble (p : BchParams) (a : Bits) : Bits :=
  let A := a.length
  let G := fun j => pbchInterleaver.getD j 0
  let M := match p.Lmax with
    | 10 => A - 4 | 20 => A - 5 | 64 => A - 6 | _ => A - 3
  let v := (if a.getD (G 7) false then 2 else 0) + (if a.getD (G 8) false then 1 else 0)
  let ssbPos : List Nat :=
    match p.Lmax with
    | 64 => [G 11, G 12, G 13]
    | 20 => [G 12, G 13]
    | 10 => [G 13]
    | _ => []
  let zero := [G 7, G 8, G 10] ++ ssbPos
  let c := goldSeq p.nid (v * M + A)
  let rec go (i j : Nat) (fuel : Nat) : Bits :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if i ≥ A then [] else
      if zero.contains i then (a.getD i false) :: go (i + 1) j fuel
      else xor (a.getD i false) (c.getD (j + v * M) false) :: go (i + 1) (j + 1) fuel
  go 0 0 (A + 1)

/-- Clauses 7.1.1 to 7.1.5: the whole BCH chain, output of `E = 864` bits. -/
def bchEncode (p : BchParams) (abar : Bits) : Bits :=
  let a := pbchScramble p (pbchPayload p abar)
  let c := crcAttach gCRC24C a
  let pp : PolarParams := { K := c.length, E := 864, nmax := 9, IIL := true, nPC := 0, nPCwm := 0 }
  polarRateMatch c.length 864 false (polarEncode pp c)

end FiveGLean.TS38212
