/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 38.212 clause 5.1: CRC calculation

Bit strings are `List Bool`, first bit first (`a₀` is the head). A generator
polynomial of length `L` is stored as its `L` coefficients below the leading
term, from `D^(L-1)` down to `D^0`. The parity bits are the remainder of
`a(D) · D^L` divided by the generator polynomial, computed by the usual
bitwise division (shift register).
-/

namespace FiveGLean.TS38212

/-- A bit string, first bit first. -/
abbrev Bits := List Bool

/-- A bit that may be `<NULL>` (filler bit) as in clause 5.2.2. -/
abbrev NBits := List (Option Bool)

/-- Coefficients `D^(L-1) … D^0` of the polynomial whose exponents (including
the leading `D^L`) are `es`. -/
def polyOfExps (L : Nat) (es : List Nat) : Bits :=
  (List.range L).reverse.map fun e => es.contains e

/-- Cyclic generator polynomials of clause 5.1. -/
def gCRC24A : Bits := polyOfExps 24 [24, 23, 18, 17, 14, 11, 10, 7, 6, 5, 4, 3, 1, 0]
def gCRC24B : Bits := polyOfExps 24 [24, 23, 6, 5, 1, 0]
def gCRC24C : Bits := polyOfExps 24 [24, 23, 21, 20, 17, 15, 13, 12, 8, 4, 2, 1, 0]
def gCRC16 : Bits := polyOfExps 16 [16, 12, 5, 0]
def gCRC11 : Bits := polyOfExps 11 [11, 10, 9, 5, 0]
def gCRC6 : Bits := polyOfExps 6 [6, 5, 0]

/-- One step of the division: shift in the bit `b`. -/
def crcStep (g : Bits) (reg : Bits) (b : Bool) : Bits :=
  match reg with
  | [] => []
  | x :: xs =>
    let sh := xs ++ [false]
    if xor x b then List.zipWith xor sh g else sh

/-- Parity bits `p₀ … p_{L-1}` of the input `a₀ … a_{A-1}` (clause 5.1). -/
def crcParity (g : Bits) (a : Bits) : Bits :=
  a.foldl (crcStep g) (List.replicate g.length false)

/-- Bits after CRC attachment: `b = a ++ p`. -/
def crcAttach (g : Bits) (a : Bits) : Bits := a ++ crcParity g a

/-! ## Residue theorem -/

theorem crcStep_length (g reg : Bits) (b : Bool) (h : reg.length = g.length) :
    (crcStep g reg b).length = g.length := by
  cases reg with
  | nil => simp [crcStep] at h ⊢; omega
  | cons x xs =>
    simp only [crcStep]
    split <;> simp_all

theorem crcFold_length (g : Bits) (a : Bits) (reg : Bits) (h : reg.length = g.length) :
    (a.foldl (crcStep g) reg).length = g.length := by
  induction a generalizing reg with
  | nil => simpa using h
  | cons b bs ih => exact ih _ (crcStep_length g reg b h)

theorem crcParity_length (g a : Bits) : (crcParity g a).length = g.length := by
  unfold crcParity
  exact crcFold_length g a _ (by simp)

/-- Feeding a register its own content drains it to zero. -/
theorem crc_drain (g : Bits) (xs zs : Bits) :
    xs.foldl (crcStep g) (xs ++ zs) = zs ++ List.replicate xs.length false := by
  induction xs generalizing zs with
  | nil => simp
  | cons x xs ih =>
    have : crcStep g (x :: (xs ++ zs)) x = xs ++ (zs ++ [false]) := by
      simp [crcStep]
    simp only [List.cons_append, List.foldl_cons, this]
    rw [ih (zs ++ [false])]
    have e : ∀ n : Nat, [false] ++ List.replicate n false = List.replicate n false ++ [false] := by
      intro n
      rw [List.singleton_append, ← List.replicate_succ, List.replicate_succ']
    simp [List.append_assoc, e, List.replicate_succ']

/-- After CRC attachment the remainder is zero: the polynomial
`a(D) D^L + p(D)` is divisible by the generator polynomial (clause 5.1). -/
theorem crc_residue_zero (g a : Bits) :
    crcParity g (crcAttach g a) = List.replicate g.length false := by
  unfold crcAttach crcParity
  rw [List.foldl_append]
  have h := crc_drain g (a.foldl (crcStep g) (List.replicate g.length false)) []
  have hl := crcFold_length g a (List.replicate g.length false) (by simp)
  simpa [hl] using h

end FiveGLean.TS38212
