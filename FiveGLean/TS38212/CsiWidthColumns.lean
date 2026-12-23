/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.CsiTypeIIExtBits

/-!
# TS 38.212 clause 6.3.2.1.2: the Type II PMI widths column by column

One list per table and information part, in the column order of the table: a column of a layer
above the rank has width 0, and the columns of the bitmaps `i_{2,4,l}`, `i_{2,5,l}` and
`i_{1,7,l}` hold the totals over the layers. The sums are proved to be the widths of
`CsiTypeIIBits.lean` and `CsiTypeIIExtBits.lean`, which `CsiCells.lean` then compares with the
printed cells.
-/

namespace FiveGLean.TS38212.Csi

open FiveGLean.TS38214.Csi

/-- The four per layer columns of a field of width `w` at rank `v`. -/
def perLayer (v w : Nat) : List Nat :=
  [if 0 < v then w else 0, if 1 < v then w else 0, if 2 < v then w else 0,
   if 3 < v then w else 0]

theorem perLayer_sum (v w : Nat) (h : v ≤ 4) : (perLayer v w).sum = v * w := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [perLayer] <;> omega

/-! ### Tables -1 (`typeII`) and -2 (`typeII-PortSelection`) -/

def r15X1 (p : Panel) (L v : Nat) : List Nat :=
  [t2i11Bits p, t2i12Bits p L, ceilLog2 (2 * L), 3 * (2 * L - 1),
    if 1 < v then ceilLog2 (2 * L) else 0, if 1 < v then 3 * (2 * L - 1) else 0]

def r15PsX1 (ports d L v : Nat) : List Nat :=
  [portSelectionBits ports d, ceilLog2 (2 * L), 3 * (2 * L - 1),
    if 1 < v then ceilLog2 (2 * L) else 0, if 1 < v then 3 * (2 * L - 1) else 0]

/-- `M1` and `M2` are `M_l` of the two layers. -/
def r15X2 (amp : Bool) (nPsk K2 M1 M2 v : Nat) : List Nat :=
  [t2i21Bits amp nPsk K2 M1, if 1 < v then t2i21Bits amp nPsk K2 M2 else 0,
    t2i22Bits amp K2 M1, if 1 < v then t2i22Bits amp K2 M2 else 0]

theorem r15X1_sum (p : Panel) (L v : Nat) (h : v = 1 ∨ v = 2) :
    (r15X1 p L v).sum = t2X1Bits p L v := by
  rcases h with rfl | rfl <;> simp [r15X1, t2X1Bits, t2LayerWidebandBits] <;> omega

theorem r15PsX1_sum (ports d L v : Nat) (h : v = 1 ∨ v = 2) :
    (r15PsX1 ports d L v).sum = psX1Bits ports d L v := by
  rcases h with rfl | rfl <;> simp [r15PsX1, psX1Bits, t2LayerWidebandBits] <;> omega

/-! ### Tables -1A (`typeII-r16`) and -2A (`typeII-PortSelection-r16`) -/

def r16X1 (p : Panel) (L v Knz : Nat) : List Nat :=
  [t2i11Bits p, t2i12Bits p L] ++ perLayer v (t1ai18Bits L v Knz)

def r16X2 (L N3 M v Knz : Nat) : List Nat :=
  perLayer v 4 ++ [t1ai15Bits N3 M] ++ perLayer v (t1ai16Bits N3 M)
    ++ [3 * (Knz - v), 4 * (Knz - v), v * (2 * L * M)]

def r16PsX1 (ports d L v Knz : Nat) : List Nat :=
  [portSelectionBits ports d] ++ perLayer v (t1ai18Bits L v Knz)

theorem r16X1_sum (p : Panel) (L v Knz : Nat) (h : v ≤ 4) :
    (r16X1 p L v Knz).sum = t1aX1Bits p L v Knz := by
  simp only [r16X1, t1aX1Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

theorem r16PsX1_sum (ports d L v Knz : Nat) (h : v ≤ 4) :
    (r16PsX1 ports d L v Knz).sum = t2aX1Bits ports d L v Knz := by
  simp only [r16PsX1, t2aX1Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

theorem r16X2_sum (L N3 M v Knz : Nat) (h : v ≤ 4) :
    (r16X2 L N3 M v Knz).sum = t1aX2Bits L N3 M v Knz := by
  simp only [r16X2, t1aX2Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

/-! ### Table -1C (`typeII-Doppler`) -/

def dopX1 (p : Panel) (L v Knz Q : Nat) : List Nat :=
  [t2i11Bits p, t2i12Bits p L] ++ perLayer v (dopi18Bits L v Knz Q)

def dopX2 (L N3 M v Knz N4 Q : Nat) : List Nat :=
  perLayer v 4 ++ [t1ai15Bits N3 M] ++ perLayer v (t1ai16Bits N3 M)
    ++ perLayer v (dopi110Bits N4 Q) ++ [3 * (Knz - v), 4 * (Knz - v), v * (2 * L * M * Q)]

theorem dopX1_sum (p : Panel) (L v Knz Q : Nat) (h : v ≤ 4) :
    (dopX1 p L v Knz Q).sum = dopX1Bits p L v Knz Q := by
  simp only [dopX1, dopX1Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

theorem dopX2_sum (L N3 M v Knz N4 Q : Nat) (h : v ≤ 4) :
    (dopX2 L N3 M v Knz N4 Q).sum = dopX2Bits L N3 M v Knz N4 Q := by
  simp only [dopX2, dopX2Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

/-! ### Table -1B (`typeII-CJT`) -/

def cjtX1 (p : Panel) (Ls : List Nat) (v Knz : Nat) : List Nat :=
  [Ls.length * t2i11Bits p, (Ls.map (t2i12Bits p)).sum] ++ perLayer v (t1ai18Bits Ls.sum v Knz)

def cjtX2 (Ls : List Nat) (N3 M v Knz O3 : Nat) (mode1 : Bool) : List Nat :=
  perLayer v 4 ++ [t1ai15Bits N3 M] ++ perLayer v (t1ai16Bits N3 M)
    ++ [cjti19Bits mode1 Ls.length N3 O3, 3 * (Knz - v), 4 * (Knz - v), v * (2 * Ls.sum * M)]

theorem cjtX1_sum (p : Panel) (Ls : List Nat) (v Knz : Nat) (h : v ≤ 4) :
    (cjtX1 p Ls v Knz).sum = cjtX1Bits p Ls v Knz := by
  simp only [cjtX1, cjtX1Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

theorem cjtX2_sum (Ls : List Nat) (N3 M v Knz O3 : Nat) (mode1 : Bool) (h : v ≤ 4) :
    (cjtX2 Ls N3 M v Knz O3 mode1).sum = cjtX2Bits Ls N3 M v Knz O3 mode1 := by
  simp only [cjtX2, cjtX2Bits, List.sum_append, List.sum_cons, List.sum_nil, perLayer_sum v _ h]
  omega

/-! ### Tables -2B and -2D (port selection of Rel-17 and Doppler) -/

def psr17X1 (ports K1 N M v : Nat) : List Nat :=
  [ps17i12Bits ports K1, ps17i16Bits N M] ++ perLayer v (ceilLog2 (K1 * M))

def psr17X2 (K1 M v Knz : Nat) : List Nat :=
  perLayer v 4 ++ [3 * (Knz - v), 4 * (Knz - v), psBitmapBits K1 M v Knz]

theorem psr17X1_sum (ports K1 N M v : Nat) (h : v ≤ 4) :
    (psr17X1 ports K1 N M v).sum = psr17X1Bits ports K1 N M v := by
  simp only [psr17X1, psr17X1Bits, List.sum_append, List.sum_cons, List.sum_nil,
    perLayer_sum v _ h]
  omega

theorem psr17X2_sum (K1 M v Knz : Nat) (h : v ≤ 4) :
    (psr17X2 K1 M v Knz).sum = psr17X2Bits K1 M v Knz := by
  simp only [psr17X2, psr17X2Bits, List.sum_append, List.sum_cons, List.sum_nil,
    perLayer_sum v _ h]
  omega

/-! ### Table -2C (`typeII-CJT-PortSelection`) -/

def cjtPsX1 (ports : Nat) (K1s : List Nat) (N M v : Nat) : List Nat :=
  [(K1s.map (ps17i12Bits ports)).sum, ps17i16Bits N M] ++ perLayer v (ceilLog2 (K1s.sum * M))

def cjtPsX2 (K1s : List Nat) (N3 M v Knz O3 : Nat) (mode1 : Bool) : List Nat :=
  perLayer v 4 ++ [3 * (Knz - v), 4 * (Knz - v), cjti19Bits mode1 K1s.length N3 O3,
    psBitmapBits K1s.sum M v Knz]

theorem cjtPsX1_sum (ports : Nat) (K1s : List Nat) (N M v : Nat) (h : v ≤ 4) :
    (cjtPsX1 ports K1s N M v).sum = cjtPsX1Bits ports K1s N M v := by
  simp only [cjtPsX1, cjtPsX1Bits, List.sum_append, List.sum_cons, List.sum_nil,
    perLayer_sum v _ h]
  omega

theorem cjtPsX2_sum (K1s : List Nat) (N3 M v Knz O3 : Nat) (mode1 : Bool) (h : v ≤ 4) :
    (cjtPsX2 K1s N3 M v Knz O3 mode1).sum = cjtPsX2Bits K1s N3 M v Knz O3 mode1 := by
  simp only [cjtPsX2, cjtPsX2Bits, List.sum_append, List.sum_cons, List.sum_nil,
    perLayer_sum v _ h]
  omega

/-- For ranks 1 and 2 the bitmaps take no bits when every coefficient is non-zero. -/
theorem psBitmapBits_low (K M v Knz : Nat) (h : v ≤ 2) :
    psBitmapBits K M v Knz = if Knz = v * K * M then 0 else v * K * M := by
  simp [psBitmapBits, h]

/-! ### The columns when `N₃` is at most 19, or larger -/

theorem t1ai15_short (N3 M : Nat) (h : N3 ≤ 19) : t1ai15Bits N3 M = 0 := by
  simp [t1ai15Bits, Nat.not_lt.mpr h]

theorem t1ai15_long (N3 M : Nat) (h : 19 < N3) : t1ai15Bits N3 M = ceilLog2 (2 * M) := by
  simp [t1ai15Bits, h]

theorem t1ai16_short (N3 M : Nat) (h : N3 ≤ 19) :
    t1ai16Bits N3 M = ceilLog2 (comb (N3 - 1) (M - 1)) := by
  simp [t1ai16Bits, h]

theorem t1ai16_long (N3 M : Nat) (h : 19 < N3) :
    t1ai16Bits N3 M = ceilLog2 (comb (2 * M - 1) (M - 1)) := by
  simp [t1ai16Bits, Nat.not_le.mpr h]

end FiveGLean.TS38212.Csi
