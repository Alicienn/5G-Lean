/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Crc

/-!
# TS 38.212 clause 5.2: code block segmentation and CRC attachment

* 5.2.1 (polar coding): `segmentPolar`.
* 5.2.2 (LDPC coding): `segmentLdpc`, including the choice of the lifting size
  `Z_c` among the sets of Table 5.3.2-1 and the insertion of filler bits
  (`none`, standing for `<NULL>`).
-/

namespace FiveGLean.TS38212

inductive BaseGraph where
  | bg1
  | bg2
  deriving DecidableEq, Repr

/-- Table 5.3.2-1: sets of LDPC lifting sizes, indexed by `i_LS`. -/
def liftingSets : List (List Nat) :=
  [ [2, 4, 8, 16, 32, 64, 128, 256],
    [3, 6, 12, 24, 48, 96, 192, 384],
    [5, 10, 20, 40, 80, 160, 320],
    [7, 14, 28, 56, 112, 224],
    [9, 18, 36, 72, 144, 288],
    [11, 22, 44, 88, 176, 352],
    [13, 26, 52, 104, 208],
    [15, 30, 60, 120, 240] ]

/-- All lifting sizes of Table 5.3.2-1, ascending. -/
def allLiftingSizes : List Nat :=
  (liftingSets.flatten).mergeSort (· ≤ ·)

/-- The set index `i_LS` of Table 5.3.2-1 containing `Z`. -/
def liftingSetIndex (Z : Nat) : Option Nat :=
  (List.range liftingSets.length).find? fun i => (liftingSets.getD i []).contains Z

/-- Maximum code block size `K_cb` (clause 5.2.2). -/
def Kcb : BaseGraph → Nat
  | .bg1 => 8448
  | .bg2 => 3840

/-- Number of systematic block columns of the base graph (22 or 10), before
the choice of `K_b` is refined: `K = 22 Z_c` or `10 Z_c` (clause 5.2.2). -/
def kSys : BaseGraph → Nat
  | .bg1 => 22
  | .bg2 => 10

/-- `K_b` of clause 5.2.2, as a function of the transport block size `B`. -/
def Kb (bg : BaseGraph) (B : Nat) : Nat :=
  match bg with
  | .bg1 => 22
  | .bg2 => if B > 640 then 10 else if B > 560 then 9 else if B > 192 then 8 else 6

/-- Result of LDPC code block segmentation. -/
structure LdpcSeg where
  C : Nat
  Kprime : Nat
  K : Nat
  Zc : Nat
  blocks : List NBits
  deriving Repr

/-- Clause 5.2.2. `B > 0` is the length of the input; `none` if `B = 0`. -/
def segmentLdpc (bg : BaseGraph) (b : Bits) : Option LdpcSeg :=
  let B := b.length
  if B = 0 then none else
  let (C, L) : Nat × Nat :=
    if B ≤ Kcb bg then (1, 0) else ((B + (Kcb bg - 24) - 1) / (Kcb bg - 24), 24)
  let B' := B + C * L
  let Kp := B' / C
  let kb := Kb bg B
  let zOpt := allLiftingSizes.find? fun z => kb * z ≥ Kp
  match zOpt with
  | none => none
  | some Zc =>
    let K := kSys bg * Zc
    let blocks := (List.range C).map fun r =>
      let seg := (b.drop (r * (Kp - L))).take (Kp - L)
      let withCrc := if C > 1 then crcAttach gCRC24B seg else seg
      (withCrc.map some) ++ List.replicate (K - Kp) none
    some { C, Kprime := Kp, K, Zc, blocks }

/-- Clause 5.2.1 (polar): `Iseg = 1` gives two code blocks, otherwise one. The
generator polynomial of length `L` is `g`. -/
def segmentPolar (g : Bits) (Iseg : Bool) (a : Bits) : List Bits :=
  let A := a.length
  let C := if Iseg then 2 else 1
  let A' := (A + C - 1) / C * C
  let a' := List.replicate (A' - A) false ++ a
  (List.range C).map fun r =>
    let seg := (a'.drop (r * (A' / C))).take (A' / C)
    crcAttach g seg

end FiveGLean.TS38212
