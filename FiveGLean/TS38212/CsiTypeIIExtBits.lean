/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.CsiTypeIIBits

/-!
# TS 38.212 clause 6.3.2.1.2: PMI widths of the Rel-17 and Rel-18 Type II codebooks

Tables 6.3.2.1.2-1B (`typeII-CJT`), -1C (`typeII-Doppler`), -2A (`typeII-PortSelection-r16`),
-2B (`typeII-PortSelection-r17`), -2C (`typeII-CJT-PortSelection`) and -2D
(`typeII-Doppler-PortSelection`). Each table is given by its `X1` and `X2` totals over the layers.

The theorems check the tables against each other: CJT with one CSI-RS resource and Doppler with
`Q = 1` have the widths of the codebooks they extend, and the fields that TS 38.214 says are not
reported have width zero.

The binomials of these tables are clipped on the rendered pages and were read in the converted
text of TS 38.212 V19.4.0.
-/

namespace FiveGLean.TS38212.Csi

open FiveGLean.TS38214.Csi

/-! ### Table 6.3.2.1.2-2A (`typeII-PortSelection-r16`) -/

/-- Information fields `X1` of Table 6.3.2.1.2-2A. Its `X2` fields are those of
Table 6.3.2.1.2-1A, `t1aX2Bits`. -/
@[req "REQ-38212-6.3.2.1.2-1028" "REQ-38212-6.3.2.1.2-1038" "REQ-38212-6.3.2.1.2-1045"]
def t2aX1Bits (ports d L v Knz : Nat) : Nat := portSelectionBits ports d + v * t1ai18Bits L v Knz

/-! ### Table 6.3.2.1.2-2B (`typeII-PortSelection-r17`) -/

/-- Width of `i_{1,2}`: `⌈log₂ C(P/2, K₁/2)⌉`. -/
@[req "REQ-38212-6.3.2.1.2-1257" "REQ-38212-6.3.2.1.2-1266"]
def ps17i12Bits (ports K1 : Nat) : Nat := ceilLog2 (comb (ports / 2) (K1 / 2))

/-- Width of `i_{1,6}`: `⌈log₂(N-1)⌉`, present if `N > M = 2`. -/
def ps17i16Bits (N M : Nat) : Nat := if M < N ∧ M = 2 then ceilLog2 (N - 1) else 0

/-- Width of the bitmaps `i_{1,7,l}` over the layers: for ranks 1 and 2 they are not reported
when every coefficient is non-zero. `K` is the number of port coefficients per layer and basis
vector. -/
@[req "REQ-38212-6.3.2.1.2-1320" "REQ-38212-6.3.2.1.2-1327" "REQ-38212-6.3.2.1.2-1332"
  "REQ-38212-6.3.2.1.2-1336"]
def psBitmapBits (K M v Knz : Nat) : Nat := if v ≤ 2 ∧ Knz = v * K * M then 0 else v * K * M

/-- Information fields `X1` of Table 6.3.2.1.2-2B. -/
@[req "REQ-38212-6.3.2.1.2-1271"]
def psr17X1Bits (ports K1 N M v : Nat) : Nat :=
  ps17i12Bits ports K1 + ps17i16Bits N M + v * ceilLog2 (K1 * M)

/-- Information fields `X2` of Table 6.3.2.1.2-2B. -/
def psr17X2Bits (K1 M v Knz : Nat) : Nat :=
  v * 4 + 3 * (Knz - v) + 4 * (Knz - v) + psBitmapBits K1 M v Knz

/-- With all ports selected (`α = 1`) `i_{1,2}` takes no bits, for every port count of the
codebook: TS 38.214 does not report it. -/
theorem ps17i12Bits_all_ports : ∀ p ∈ [4, 8, 12, 16, 24, 32], ps17i12Bits p p = 0 := by
  decide +kernel

/-- `i_{1,6}` takes no bits when TS 38.214 says it is not reported: `M = 1`, or `M = N = 2`. -/
theorem ps17i16Bits_not_reported (N M : Nat) (h : M = 1 ∨ (M = 2 ∧ N = 2)) :
    ps17i16Bits N M = 0 := by
  unfold ps17i16Bits
  split
  · have hN : N - 1 = 0 ∨ N - 1 = 1 := by omega
    rcases hN with hN | hN <;> rw [hN] <;> decide
  · rfl

/-- The strongest coefficient index `K₁ f + i` of TS 38.214 fits in `i_{1,8,l}`. -/
theorem psr17_strongest_fits (K1 M i f : Nat) (hi : i < K1) (hf : f < M) :
    K1 * f + i < 2 ^ ceilLog2 (K1 * M) := by
  have h : K1 * f + i < K1 * M := by
    have h1 : K1 * (f + 1) ≤ K1 * M := Nat.mul_le_mul_left K1 hf
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have := le_two_pow_ceilLog2 (K1 * M)
  omega

/-! ### Table 6.3.2.1.2-1B (`typeII-CJT`) -/

/-- Width of `i_{1,9}`: `N₀ - 1` offsets of `⌈log₂(O₃N₃)⌉` bits, in `codebookMode` 1 only. -/
def cjti19Bits (mode1 : Bool) (N0 N3 O3 : Nat) : Nat :=
  if mode1 then (N0 - 1) * ceilLog2 (O3 * N3) else 0

/-- Information fields `X1` of Table 6.3.2.1.2-1B; `Ls` lists `L_{σ(n)}` over the `N₀` selected
CSI-RS resources. -/
@[req "REQ-38212-6.3.2.1.2-356" "REQ-38212-6.3.2.1.2-366"]
def cjtX1Bits (p : Panel) (Ls : List Nat) (v Knz : Nat) : Nat :=
  Ls.length * t2i11Bits p + (Ls.map (t2i12Bits p)).sum + v * t1ai18Bits Ls.sum v Knz

/-- Information fields `X2` of Table 6.3.2.1.2-1B. -/
@[req "REQ-38212-6.3.2.1.2-466"]
def cjtX2Bits (Ls : List Nat) (N3 M v Knz O3 : Nat) (mode1 : Bool) : Nat :=
  v * 4 + t1ai15Bits N3 M + v * t1ai16Bits N3 M + cjti19Bits mode1 Ls.length N3 O3
    + 3 * (Knz - v) + 4 * (Knz - v) + v * (2 * Ls.sum * M)

/-- With one selected CSI-RS resource the CJT fields are those of `typeII-r16`. -/
theorem cjt_single_resource (p : Panel) (L N3 M v Knz O3 : Nat) (mode1 : Bool) :
    cjtX1Bits p [L] v Knz = t1aX1Bits p L v Knz ∧
      cjtX2Bits [L] N3 M v Knz O3 mode1 = t1aX2Bits L N3 M v Knz := by
  constructor
  · simp [cjtX1Bits, t1aX1Bits]
  · simp [cjtX2Bits, t1aX2Bits, cjti19Bits]

/-- Every offset below `O₃N₃` fits in its part of `i_{1,9}`. -/
theorem cjt_offset_fits (N3 O3 d : Nat) (h : d < O3 * N3) : d < 2 ^ ceilLog2 (O3 * N3) := by
  have := le_two_pow_ceilLog2 (O3 * N3)
  omega

/-! ### Table 6.3.2.1.2-1C (`typeII-Doppler`) -/

/-- Width of `i_{1,8,l}` with `Q` Doppler-domain basis vectors. -/
@[req "REQ-38212-6.3.2.1.2-670"]
def dopi18Bits (L v Knz Q : Nat) : Nat := if 1 < v then ceilLog2 (2 * L * Q) else ceilLog2 Knz

/-- Width of `i_{1,10,l}`: present if `N₄ > 2` and `Q = 2`. -/
def dopi110Bits (N4 Q : Nat) : Nat := if 2 < N4 ∧ Q = 2 then ceilLog2 (N4 - 1) else 0

/-- Information fields `X1` of Table 6.3.2.1.2-1C. -/
@[req "REQ-38212-6.3.2.1.2-644"]
def dopX1Bits (p : Panel) (L v Knz Q : Nat) : Nat :=
  t2i11Bits p + t2i12Bits p L + v * dopi18Bits L v Knz Q

/-- Information fields `X2` of Table 6.3.2.1.2-1C. -/
@[req "REQ-38212-6.3.2.1.2-894" "REQ-38212-6.3.2.1.2-903" "REQ-38212-6.3.2.1.2-912"
  "REQ-38212-6.3.2.1.2-921"]
def dopX2Bits (L N3 M v Knz N4 Q : Nat) : Nat :=
  v * 4 + t1ai15Bits N3 M + v * t1ai16Bits N3 M + v * dopi110Bits N4 Q
    + 3 * (Knz - v) + 4 * (Knz - v) + v * (2 * L * M * Q)

/-- With one Doppler-domain basis vector the fields are those of `typeII-r16`. -/
theorem dop_single_basis (p : Panel) (L N3 M v Knz N4 : Nat) :
    dopX1Bits p L v Knz 1 = t1aX1Bits p L v Knz ∧
      dopX2Bits L N3 M v Knz N4 1 = t1aX2Bits L N3 M v Knz := by
  constructor
  · simp [dopX1Bits, t1aX1Bits, dopi18Bits, t1ai18Bits]
  · simp [dopX2Bits, t1aX2Bits, dopi110Bits]

/-! ### Table 6.3.2.1.2-2C (`typeII-CJT-PortSelection`) -/

/-- Information fields `X1` of Table 6.3.2.1.2-2C; `K1s` lists `K_{1,σ(n)}` over the selected
CSI-RS resources. -/
@[req "REQ-38212-6.3.2.1.2-1339"]
def cjtPsX1Bits (ports : Nat) (K1s : List Nat) (N M v : Nat) : Nat :=
  (K1s.map (ps17i12Bits ports)).sum + ps17i16Bits N M + v * ceilLog2 (K1s.sum * M)

/-- Information fields `X2` of Table 6.3.2.1.2-2C. -/
def cjtPsX2Bits (K1s : List Nat) (N3 M v Knz O3 : Nat) (mode1 : Bool) : Nat :=
  v * 4 + 3 * (Knz - v) + 4 * (Knz - v) + cjti19Bits mode1 K1s.length N3 O3
    + psBitmapBits K1s.sum M v Knz

/-- With one selected CSI-RS resource the fields are those of `typeII-PortSelection-r17`. -/
theorem cjtPs_single_resource (ports K1 N N3 M v Knz O3 : Nat) (mode1 : Bool) :
    cjtPsX1Bits ports [K1] N M v = psr17X1Bits ports K1 N M v ∧
      cjtPsX2Bits [K1] N3 M v Knz O3 mode1 = psr17X2Bits K1 M v Knz := by
  constructor
  · simp [cjtPsX1Bits, psr17X1Bits]
  · simp [cjtPsX2Bits, psr17X2Bits, cjti19Bits]

/-! ### Table 6.3.2.1.2-2D (`typeII-Doppler-PortSelection`) -/

/-- Table 6.3.2.1.2-2D has the `X1` columns of Table 6.3.2.1.2-2B: TS 38.214 clause 5.2.2.2.11
configures `N₄ = 1`. -/
@[req "REQ-38212-6.3.2.1.2-1425" "REQ-38212-6.3.2.1.2-1439"]
abbrev dopPsX1Bits := psr17X1Bits

/-- Table 6.3.2.1.2-2D has the `X2` columns of Table 6.3.2.1.2-2B. -/
@[req "REQ-38212-6.3.2.1.2-1488" "REQ-38212-6.3.2.1.2-1495" "REQ-38212-6.3.2.1.2-1500"
  "REQ-38212-6.3.2.1.2-1504"]
abbrev dopPsX2Bits := psr17X2Bits

end FiveGLean.TS38212.Csi
