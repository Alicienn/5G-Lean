/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.CsiTypeII
import FiveGLean.Core.Spec

/-!
# TS 38.212 clause 6.3.2.1.2: bit widths of the Type II PMI fields

Tables 6.3.2.1.2-1 (`typeII`), -1A (`typeII-r16`) and -2 (`typeII-PortSelection`), field by
field. The widths are proved to add up to the payload sizes that `FiveGLean.TS38214.CsiTypeII`
derives from TS 38.214, so the two specifications agree on the report size.

The equations of these tables are blank in the converted text; they were read on the rendered
pages of TS 38.212 V19.4.0. The binomial of the `i_{1,6,l}` fields is clipped on the rendered
page and was read in the converted text.
-/

namespace FiveGLean.TS38212.Csi

open FiveGLean.TS38214.Csi

/-! ### Table 6.3.2.1.2-1 (`typeII`) -/

/-- Width of `i_{1,1}`: `⌈log₂(O₁O₂)⌉`. -/
@[req "REQ-38212-6.3.2.1.2-007" "REQ-38212-6.3.2.1.2-023"]
def t2i11Bits (p : Panel) : Nat := ceilLog2 (p.o1 * p.o2)

/-- Width of `i_{1,2}`: `⌈log₂ C(N₁N₂, L)⌉`. -/
@[req "REQ-38212-6.3.2.1.2-024"]
def t2i12Bits (p : Panel) (L : Nat) : Nat := ceilLog2 (comb (p.n1 * p.n2) L)

/-- Widths of `i_{1,3,l}` and `i_{1,4,l}`, for each layer: `⌈log₂ 2L⌉ + 3(2L-1)`. -/
@[req "REQ-38212-6.3.2.1.2-028"]
def t2LayerWidebandBits (L : Nat) : Nat := ceilLog2 (2 * L) + 3 * (2 * L - 1)

/-- Information fields `X1` of Table 6.3.2.1.2-1 for rank `v`. -/
@[req "REQ-38212-6.3.2.1.2-008"]
def t2X1Bits (p : Panel) (L v : Nat) : Nat :=
  t2i11Bits p + t2i12Bits p L + v * t2LayerWidebandBits L

/-- Width of `i_{2,1,l}`; `M` is `M_l` and `K2` is `K⁽²⁾`. -/
@[req "REQ-38212-6.3.2.1.2-063" "REQ-38212-6.3.2.1.2-065"]
def t2i21Bits (subbandAmp : Bool) (nPsk K2 M : Nat) : Nat :=
  if subbandAmp then
    min M K2 * ceilLog2 nPsk - ceilLog2 nPsk + 2 * (M - min M K2)
  else (M - 1) * ceilLog2 nPsk

/-- Width of `i_{2,2,l}`: reported with `subbandAmplitude` only. -/
def t2i22Bits (subbandAmp : Bool) (K2 M : Nat) : Nat :=
  if subbandAmp then min M K2 - 1 else 0

/-- For the supported panels `⌈log₂(O₁O₂)⌉` is the sum of the widths of `q₁` and `q₂`. -/
theorem t2i11Bits_eq : ∀ p ∈ typeIConfigs, t2i11Bits p = ceilLog2 p.o1 + ceilLog2 p.o2 := by
  decide +kernel

/-- The `X1` fields of TS 38.212 have the size of `i₁` of TS 38.214. -/
theorem t2X1Bits_eq (t : TypeIIParams) (v : Nat) (h : t.panel ∈ typeIConfigs) :
    t2X1Bits t.panel t.L v = typeIIWidebandBits t v := by
  unfold t2X1Bits typeIIWidebandBits t2i12Bits t2LayerWidebandBits i12Count
  rw [t2i11Bits_eq _ h, Nat.mul_comm 3]

/-- The `i_{2,1,l}` and `i_{2,2,l}` fields have the size of the subband report of
TS 38.214, for a layer with at least one non-zero amplitude. -/
theorem t2i2Bits_eq (t : TypeIIParams) (M : Nat) (hM : 0 < M)
    (hK : 0 < (typeIIK2 t.L).getD 0) :
    t2i21Bits t.subbandAmp t.nPsk ((typeIIK2 t.L).getD 0) M +
      t2i22Bits t.subbandAmp ((typeIIK2 t.L).getD 0) M = typeIILayerSubbandBits t M := by
  unfold t2i21Bits t2i22Bits typeIILayerSubbandBits typeIILayerSubbandBitsAmp
    typeIIStrongBits typeIIWeakBits typeIILayerSubbandBitsNoAmp
  cases t.subbandAmp
  · simp
  · simp only [ite_true]
    have h1 : 0 < min M ((typeIIK2 t.L).getD 0) := Nat.lt_min.2 ⟨hM, hK⟩
    have h2 : min M ((typeIIK2 t.L).getD 0) * ceilLog2 t.nPsk - ceilLog2 t.nPsk =
        (min M ((typeIIK2 t.L).getD 0) - 1) * ceilLog2 t.nPsk := (Nat.sub_one_mul _ _).symm
    rw [h2, Nat.mul_add, Nat.mul_one]
    omega

/-! ### Table 6.3.2.1.2-2 (`typeII-PortSelection`) -/

/-- Width of `i_{1,1}` with port selection: `⌈log₂ ⌈P_CSI-RS / 2d⌉⌉`. -/
@[req "REQ-38212-6.3.2.1.2-959" "REQ-38212-6.3.2.1.2-973"]
def portSelectionBits (ports d : Nat) : Nat := ceilLog2 (ceilDiv ports (2 * d))

/-- Information fields `X1` of Table 6.3.2.1.2-2 for rank `v`: no `i_{1,2}`. -/
@[req "REQ-38212-6.3.2.1.2-974"]
def psX1Bits (ports d L v : Nat) : Nat := portSelectionBits ports d + v * t2LayerWidebandBits L

/-- Every port selection index fits in the `i_{1,1}` field. -/
theorem portSelection_index_fits (ports d i : Nat) (h : i < ceilDiv ports (2 * d)) :
    i < 2 ^ portSelectionBits ports d :=
  Nat.lt_of_lt_of_le h (le_two_pow_ceilLog2 _)

/-! ### Table 6.3.2.1.2-1A (`typeII-r16`) -/

/-- Width of `i_{1,8,l}`: `⌈log₂ K^NZ⌉` for rank 1, `⌈log₂ 2L⌉` per layer otherwise. -/
@[req "REQ-38212-6.3.2.1.2-109" "REQ-38212-6.3.2.1.2-120" "REQ-38212-6.3.2.1.2-121"]
def t1ai18Bits (L v Knz : Nat) : Nat := if 1 < v then ceilLog2 (2 * L) else ceilLog2 Knz

/-- Information fields `X1` of Table 6.3.2.1.2-1A. -/
@[req "REQ-38212-6.3.2.1.2-094" "REQ-38212-6.3.2.1.2-104" "REQ-38212-6.3.2.1.2-105"]
def t1aX1Bits (p : Panel) (L v Knz : Nat) : Nat :=
  t2i11Bits p + t2i12Bits p L + v * t1ai18Bits L v Knz

/-- Width of `i_{1,5}`: present for `N₃ > 19` only. -/
@[req "REQ-38212-6.3.2.1.2-284"]
def t1ai15Bits (N3 M : Nat) : Nat := if 19 < N3 then ceilLog2 (2 * M) else 0

/-- Width of `i_{1,6,l}`. -/
@[req "REQ-38212-6.3.2.1.2-209" "REQ-38212-6.3.2.1.2-285"]
def t1ai16Bits (N3 M : Nat) : Nat :=
  if N3 ≤ 19 then ceilLog2 (comb (N3 - 1) (M - 1)) else ceilLog2 (comb (2 * M - 1) (M - 1))

/-- Information fields `X2` of Table 6.3.2.1.2-1A: `i_{2,3,l}` (4 bits per layer), `i_{1,5}`,
`i_{1,6,l}`, then the totals over the layers of `i_{2,4,l}`, `i_{2,5,l}` and `i_{1,7,l}`. -/
@[req "REQ-38212-6.3.2.1.2-191" "REQ-38212-6.3.2.1.2-218" "REQ-38212-6.3.2.1.2-294"]
def t1aX2Bits (L N3 M v Knz : Nat) : Nat :=
  v * 4 + t1ai15Bits N3 M + v * t1ai16Bits N3 M + 3 * (Knz - v) + 4 * (Knz - v) + v * (2 * L * M)

/-- The fields of Table 6.3.2.1.2-1A add up to `i₁` and `i₂` of TS 38.214. -/
theorem t1aBits_eq (p : Panel) (L N3 M v Knz : Nat) (h : p ∈ typeIConfigs) :
    t1aX1Bits p L v Knz + t1aX2Bits L N3 M v Knz = eI1Bits p L N3 M v Knz + eI2Bits v Knz := by
  have h15 : t1ai15Bits N3 M = ceilLog2 (eI15Count N3 M) := by
    unfold t1ai15Bits eI15Count
    split
    · rfl
    · rfl
  have h16 : t1ai16Bits N3 M = ceilLog2 (eI16Count N3 M) := by
    unfold t1ai16Bits eI16Count
    split
    · rfl
    · rfl
  have h18 : v * t1ai18Bits L v Knz =
      v * (if 1 < v then ceilLog2 (2 * L) else ceilLog2 Knz) := rfl
  unfold t1aX1Bits t1aX2Bits eI1Bits eI2Bits eI2BitsK1 eI2BitsOthers t2i12Bits
  rw [t2i11Bits_eq p h, h15, h16, h18, Nat.mul_add, Nat.mul_add]
  omega

/-- The rank 1 strongest coefficient is reported as `k - 1`, where `k` counts non-zero
coefficients; it fits in the `⌈log₂ K^NZ⌉` bits of `i_{1,8,1}`. -/
theorem t1a_rank1_strongest_fits (L k Knz : Nat) (hk : 0 < k) (h : k ≤ Knz) :
    k - 1 < 2 ^ t1ai18Bits L 1 Knz := by
  have := le_two_pow_ceilLog2 Knz
  have h18 : t1ai18Bits L 1 Knz = ceilLog2 Knz := rfl
  rw [h18]
  omega

/-- The note of Table 6.3.2.1.2-1A: per layer widths `c(K_l - 1)` add up to `c(K^NZ - υ)`
when every layer has a non-zero coefficient. -/
theorem sum_perLayer_bits (c : Nat) (ks : List Nat) (h : ∀ k ∈ ks, 0 < k) :
    (ks.map fun k => c * (k - 1)).sum = c * (ks.sum - ks.length) := by
  have key : ∀ l : List Nat, (∀ k ∈ l, 0 < k) →
      (l.map fun k => c * (k - 1)).sum + c * l.length = c * l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      have ha : 0 < a := hl a List.mem_cons_self
      have ih' := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
      have e : c * (a - 1) + c = c * a := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  have := key ks h
  rw [Nat.mul_sub]
  omega

/-- Rank 4, `L = 4`, `N₃ = 13`: the report of an 8+8 port panel. -/
example : t1aX1Bits ⟨4, 2, 4, 4⟩ 4 4 40 = 4 + 7 + 12 ∧
    t1aX2Bits 4 13 4 4 40 = 16 + 0 + 4 * 8 + 108 + 144 + 4 * 32 := by decide +kernel

end FiveGLean.TS38212.Csi
