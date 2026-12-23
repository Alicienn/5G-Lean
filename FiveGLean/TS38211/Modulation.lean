/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 clause 5.1: modulation mapper

The complex constellation points are kept exact: a symbol is a pair of integers
`(re, im)` together with the squared normalisation `d`, so that the transmitted
value is `(re + j·im) / √d`. The equations of clause 5.1 are not present in the
converted text (AMB-3850); the recursive amplitude formulas below are those of
the specification.

* π/2-BPSK, BPSK: `d = 2`; QPSK: `d = 2`; 16QAM: `d = 10`; 64QAM: `d = 42`;
  256QAM: `d = 170`; 1024QAM: `d = 682`.
-/

namespace FiveGLean.TS38211.Modulation

/-- A constellation point `(re + j im) / √d`. -/
structure Pt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

/-- Bit to amplitude sign `1 - 2b`. -/
def sgn (b : Nat) : Int := 1 - 2 * (b : Int)

/-- π/2-BPSK: `d(i) = e^{jπ/2 (i mod 2)} / √2 · ((1 - 2b) + j(1 - 2b))`. -/
def piHalfBpsk (i b : Nat) : Pt :=
  if i % 2 = 0 then ⟨sgn b, sgn b⟩ else ⟨-sgn b, sgn b⟩

/-- BPSK. -/
def bpsk (b : Nat) : Pt := ⟨sgn b, sgn b⟩

/-- QPSK. -/
def qpsk (b0 b1 : Nat) : Pt := ⟨sgn b0, sgn b1⟩

/-- 16QAM. -/
def qam16 (b0 b1 b2 b3 : Nat) : Pt :=
  ⟨sgn b0 * (2 - sgn b2), sgn b1 * (2 - sgn b3)⟩

/-- One axis of 64QAM from the three bits of that axis. -/
def axis64 (a b c : Nat) : Int := sgn a * (4 - sgn b * (2 - sgn c))

/-- 64QAM. -/
def qam64 (b0 b1 b2 b3 b4 b5 : Nat) : Pt := ⟨axis64 b0 b2 b4, axis64 b1 b3 b5⟩

/-- One axis of 256QAM. -/
def axis256 (a b c d : Nat) : Int := sgn a * (8 - sgn b * (4 - sgn c * (2 - sgn d)))

/-- 256QAM. -/
def qam256 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Pt :=
  ⟨axis256 b0 b2 b4 b6, axis256 b1 b3 b5 b7⟩

/-- One axis of 1024QAM. -/
def axis1024 (a b c d e : Nat) : Int :=
  sgn a * (16 - sgn b * (8 - sgn c * (4 - sgn d * (2 - sgn e))))

/-- 1024QAM. -/
def qam1024 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) : Pt :=
  ⟨axis1024 b0 b2 b4 b6 b8, axis1024 b1 b3 b5 b7 b9⟩

/-- Modulation order `Q_m` of each scheme. -/
inductive Scheme | piHalfBpsk | bpsk | qpsk | qam16 | qam64 | qam256 | qam1024
  deriving DecidableEq, Repr

/-- Bits per symbol. -/
def Scheme.bits : Scheme → Nat
  | .piHalfBpsk | .bpsk => 1
  | .qpsk => 2
  | .qam16 => 4
  | .qam64 => 6
  | .qam256 => 8
  | .qam1024 => 10

/-- Squared normalisation `d` of the constellation. -/
def Scheme.norm : Scheme → Nat
  | .piHalfBpsk | .bpsk | .qpsk => 2
  | .qam16 => 10
  | .qam64 => 42
  | .qam256 => 170
  | .qam1024 => 682

/-- Maps binary digits (0 or 1), `Q_m` of them (and the symbol index for π/2-BPSK), to a
complex-valued modulation symbol; other inputs are rejected. -/
@[req "REQ-38211-5.1-001"]
def map (s : Scheme) (i : Nat) : List Nat → Option Pt
  | bs =>
    if bs.any (2 ≤ ·) then none else
    match s, bs with
    | .piHalfBpsk, [a] => some (piHalfBpsk i a)
    | .bpsk, [a] => some (bpsk a)
    | .qpsk, [a, b] => some (qpsk a b)
    | .qam16, [a, b, c, d] => some (qam16 a b c d)
    | .qam64, [a, b, c, d, e, f] => some (qam64 a b c d e f)
    | .qam256, [a, b, c, d, e, f, g, h] => some (qam256 a b c d e f g h)
    | .qam1024, [a, b, c, d, e, f, g, h, k, l] => some (qam1024 a b c d e f g h k l)
    | _, _ => none

/-- All bit lists of a given length. -/
def allBits : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun t => [0 :: t, 1 :: t]

/-- The whole constellation of a scheme. -/
def constellation (s : Scheme) : List Pt :=
  (allBits s.bits).filterMap (map s 0)

/-- Sum of squared magnitudes. -/
def energy (l : List Pt) : Int := (l.map fun p => p.re * p.re + p.im * p.im).sum

/-- All schemes. -/
def Scheme.all : List Scheme :=
  [.piHalfBpsk, .bpsk, .qpsk, .qam16, .qam64, .qam256, .qam1024]

/-- Unit average symbol energy: `Σ |p|² = d · |constellation|` for every scheme. -/
theorem unit_energy : ∀ s ∈ Scheme.all,
    energy (constellation s) = (s.norm : Int) * (constellation s).length := by
  decide +kernel

/-- Every bit pattern of the right length is mapped. -/
theorem map_total : ∀ s ∈ Scheme.all, (constellation s).length = 2 ^ s.bits := by decide +kernel

/-- The mapping is injective for the schemes up to 64QAM. -/
theorem map_injective_64 : ∀ s ∈ [Scheme.piHalfBpsk, .bpsk, .qpsk, .qam16, .qam64],
    (constellation s).Nodup := by decide

/-- Each amplitude axis is injective for the large schemes (hence so is the mapping,
since the two axes use disjoint bits). -/
theorem axis256_injective : ((allBits 4).map fun l =>
    match l with
    | [a, b, c, d] => axis256 a b c d
    | _ => 0).Nodup := by decide

theorem axis1024_injective : ((allBits 5).map fun l =>
    match l with
    | [a, b, c, d, e] => axis1024 a b c d e
    | _ => 0).Nodup := by decide

/-- A wrong number of bits is rejected. -/
theorem map_wrong_len : map .qpsk 0 [1] = none := by decide

/-- Inputs other than the binary digits 0 and 1 are rejected. -/
theorem map_not_binary (s : Scheme) (i : Nat) (bs : List Nat) (h : ∃ b ∈ bs, 2 ≤ b) :
    map s i bs = none := by
  have : bs.any (2 ≤ ·) = true := by simpa using h
  simp [map, this]

/-- π/2-BPSK alternates between two rotated constellations. -/
theorem piHalf_rotation (b : Nat) : piHalfBpsk 1 b = ⟨-(piHalfBpsk 0 b).re, (piHalfBpsk 0 b).im⟩ := by
  simp [piHalfBpsk]

/-- Gray mapping on one axis of 16QAM: amplitudes `a` and `a ± 2` differ in exactly one
of the two bits of that axis. -/
theorem qam16_gray :
    ((allBits 2).all fun l => (allBits 2).all fun l' =>
      match l, l' with
      | [a, c], [a', c'] =>
          let x := (qam16 a 0 c 0).re
          let y := (qam16 a' 0 c' 0).re
          if x - y = 2 ∨ x - y = -2 then
            (if a = a' then 0 else 1) + (if c = c' then 0 else 1) = 1
          else true
      | _, _ => true) = true := by
  decide

example : qpsk 0 1 = ⟨1, -1⟩ := rfl
example : qam16 0 0 0 0 = ⟨1, 1⟩ ∧ qam16 0 0 1 1 = ⟨3, 3⟩ := by decide
example : qam16 1 1 1 1 = ⟨-3, -3⟩ := by decide
example : qam64 0 0 1 1 1 1 = ⟨7, 7⟩ := by decide
example : qam256 0 0 1 1 1 1 1 1 = ⟨15, 15⟩ := by decide
example : qam1024 0 0 1 1 1 1 1 1 1 1 = ⟨31, 31⟩ := by decide
example : (constellation .qam64).length = 64 := by decide

end FiveGLean.TS38211.Modulation
