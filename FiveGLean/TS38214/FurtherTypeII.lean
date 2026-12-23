/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.EnhancedTypeII

/-!
# TS 38.214 clause 5.2.2.2.7: further enhanced Type II port selection codebook

`K₁ = α P` of the `P` CSI-RS ports are used, `L = K₁ / 2` per polarisation, and the
`L` ports are free (`i₁,₂`, the combinatorial algorithm) instead of consecutive.

The equations and tables were read on a rendering of the published document
(pages 177 to 182).
-/

namespace FiveGLean.TS38214.Csi

/-! ### Configuration -/

/-- The CSI-RS ports of `typeII-PortSelection-r17`, those of clause 5.2.2.2.4. -/
@[req "REQ-38214-5.2.2.2.7-001" "REQ-38214-5.2.2.2.7-002"]
def r17PortsValid (ports : Nat) : Bool := ePsPortsValid ports

/-- A row of Table 5.2.2.2.7-1; `α` and `β` as fractions `(num, den)`. -/
structure R17Params where
  M : Nat
  alpha : Nat × Nat
  beta : Nat × Nat
  deriving DecidableEq, Repr

/-- Table 5.2.2.2.7-1, rows `paramCombination-r17 ∈ {1,…,4}`. -/
@[req "REQ-38214-5.2.2.2.7-016" "REQ-38214-5.2.2.2.7-017" "REQ-38214-5.2.2.2.7-018"
  "REQ-38214-5.2.2.2.7-019"]
def r17ParamCombLow : Nat → Option R17Params
  | 1 => some ⟨1, (3, 4), (1, 2)⟩
  | 2 => some ⟨1, (1, 1), (1, 2)⟩
  | 3 => some ⟨1, (1, 1), (3, 4)⟩
  | 4 => some ⟨1, (1, 1), (1, 1)⟩
  | _ => none

/-- Table 5.2.2.2.7-1, rows `paramCombination-r17 ∈ {5,…,8}`. -/
@[req "REQ-38214-5.2.2.2.7-020" "REQ-38214-5.2.2.2.7-021" "REQ-38214-5.2.2.2.7-022"
  "REQ-38214-5.2.2.2.7-023"]
def r17ParamCombHigh : Nat → Option R17Params
  | 5 => some ⟨2, (1, 2), (1, 2)⟩
  | 6 => some ⟨2, (3, 4), (1, 2)⟩
  | 7 => some ⟨2, (1, 1), (1, 2)⟩
  | 8 => some ⟨2, (1, 1), (3, 4)⟩
  | _ => none

/-- Table 5.2.2.2.7-1 (`α`, `M` and `β` of `paramCombination-r17`). -/
@[req "REQ-38214-5.2.2.2.7-003" "REQ-38214-5.2.2.2.7-008"]
def r17ParamComb (k : Nat) : Option R17Params := (r17ParamCombLow k).or (r17ParamCombHigh k)

/-- `paramCombination-r17` is not 1 or 6 with 4 or 12 ports, not 7 or 8 with 32
ports, and not 5 with 4 ports when a rank above 2 is allowed. -/
@[req "REQ-38214-5.2.2.2.7-004" "REQ-38214-5.2.2.2.7-005" "REQ-38214-5.2.2.2.7-006"
  "REQ-38214-5.2.2.2.7-007"]
def r17Allowed (ports k : Nat) (r : Fin 16) : Bool :=
  (r17ParamComb k).isSome && !((k = 1 || k = 6) && (ports = 4 || ports = 12)) &&
  !((k = 7 || k = 8) && ports = 32) && !(k = 5 && ports = 4 && rankAbove2 r)

/-- `K₁ = α P_CSI-RS`. -/
def r17K1 (ports : Nat) (e : R17Params) : Nat := e.alpha.1 * ports / e.alpha.2

/-- For every allowed configuration `α P` is an even integer, so `L = K₁ / 2` is
exact and at most `P / 2`. -/
theorem r17K1_even (r : Fin 16) :
    ([4, 8, 12, 16, 24, 32].all fun ports => (List.range' 1 8).all fun k =>
      !r17Allowed ports k r ||
        (r17ParamComb k).all fun e =>
          e.alpha.1 * ports % e.alpha.2 == 0 && r17K1 ports e % 2 == 0 &&
            r17K1 ports e / 2 ≤ ports / 2) = true := by
  revert r
  decide

/-- With `α = 3/4` (rows 1 and 6) the parity condition excludes exactly 4 and 12
ports. -/
theorem r17_threeQuarters :
    ([4, 8, 12, 16, 24, 32].all fun ports =>
      (decide (3 * ports % 4 = 0 ∧ 3 * ports / 4 % 2 = 0)) == !([4, 12].contains ports)) =
      true := by decide

/-- `N ∈ {2,4}` (`valueOfN`) is configured when `M = 2`. -/
@[req "REQ-38214-5.2.2.2.7-024"]
def r17ValidN (M N : Nat) : Bool := M != 2 || N == 2 || N == 4

/-- `R ∈ {1,2}` when `M = 2`, and `R = 1` when `M = 1`. -/
@[req "REQ-38214-5.2.2.2.7-025"]
def r17ValidR (M R : Nat) : Bool := if M = 1 then R == 1 else validR R

/-- `typeII-PortSelectionRI-Restriction-r17`: the bit `r_{υ-1}` allows rank `υ`,
up to 4. -/
@[req "REQ-38214-5.2.2.2.7-026" "REQ-38214-5.2.2.2.7-027" "REQ-38214-5.2.2.2.7-028"
  "REQ-38214-5.2.2.2.7-029"]
def r17RankAllowed (r : Fin 16) (v : Nat) : Bool := eRankAllowed r v

/-! ### Port selection -/

/-- Table 5.2.2.2.7-2: `C(x, y)` for `x = 0..15`, `y = 10..12`. -/
@[req "REQ-38214-5.2.2.2.7-105"]
def combTable17 : List (List Nat) :=
  [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0],
   [0, 0, 0], [0, 0, 0], [0, 0, 0], [1, 0, 0], [11, 1, 0], [66, 12, 1],
   [286, 78, 13], [1001, 364, 91], [3003, 1365, 455]]

/-- Table 5.2.2.2.7-2 is `C(x, y)`. -/
theorem combTable17_eq : (List.range 16).all (fun x => (List.range 3).all fun j =>
    (combTable17.getD x []).getD j 0 == comb x (j + 10)) = true := by decide

/-- The search for the largest `x*` and the running sum `s` of clause 5.2.2.2.7:
the algorithm of clause 5.2.2.2.3 with `N = P/2`. -/
@[req "REQ-38214-5.2.2.2.7-097" "REQ-38214-5.2.2.2.7-098" "REQ-38214-5.2.2.2.7-100"
  "REQ-38214-5.2.2.2.7-101"]
def r17Decode (half L i12 : Nat) : List Nat := combDecode half L i12

/-- The `L` selected ports `m⁽ⁱ⁾`; all of them, in order, when `α = 1`. -/
@[req "REQ-38214-5.2.2.2.7-096" "REQ-38214-5.2.2.2.7-099" "REQ-38214-5.2.2.2.7-102"
  "REQ-38214-5.2.2.2.7-104"]
def r17Ports (half L i12 : Nat) : List Nat :=
  if L = half then List.range half else r17Decode half L i12

/-- `i₁,₂ = ∑ C(P/2 - 1 - m⁽ⁱ⁾, L - i)`. -/
@[req "REQ-38214-5.2.2.2.7-103"]
def r17Encode (half L : Nat) (ms : List Nat) : Nat := combEncode half L ms

/-- Number of values of `i₁,₂`: `C(P/2, L)`. -/
@[req "REQ-38214-5.2.2.2.7-090"]
def r17I12Count (half L : Nat) : Nat := comb half L

/-- For these `(P/2, L)` with `α < 1` the algorithm is a bijection between the
values of `i₁,₂` and the increasing `L`-tuples of ports. The sizes `(12, 6)`,
`(16, 8)` and `(16, 12)` (924 to 12870 values) are left out: enumerating them in
the kernel takes several gigabytes of memory. -/
theorem r17_roundtrip :
    [(2, 1), (4, 2), (4, 3), (6, 3), (8, 4), (8, 6), (12, 9)].all
      (fun c => roundtripOk c.1 c.2) = true := by
  decide +kernel

/-! ### Frequency basis and coefficients -/

/-- `i₁,₆` reports the offset of `n₃⁽¹⁾` from `n₃⁽⁰⁾ = 0` when `M = 2` and `N = 4`:
offset 1 maps to index 0, in increasing order. -/
@[req "REQ-38214-5.2.2.2.7-121" "REQ-38214-5.2.2.2.9-160" "REQ-38214-5.2.2.2.10-105"]
def r17I16 (offset : Nat) : Nat := offset - 1

/-- The three nonzero offsets map bijectively to `i₁,₆ ∈ {0,1,2}`. -/
theorem r17I16_lt : (List.range' 1 3).map r17I16 = [0, 1, 2] := by decide

/-- The amplitude indicators use Tables 5.2.2.2.5-2 and 5.2.2.2.5-3:
`((p⁽¹⁾)⁴, (p⁽²⁾)²)`. -/
@[req "REQ-38214-5.2.2.2.7-153" "REQ-38214-5.2.2.2.10-120" "REQ-38214-5.2.2.2.10-137"]
def r17Amplitudes (k1 k2 : Nat) : Option (Nat × Nat) × Option (Nat × Nat) :=
  (eAmp1Pow4 k1, eAmp2Sq k2)

/-! ### Precoding matrices -/

section Precoder

variable {K : Type*} [CommSemiring K]

/-- Squared norm of a column before normalisation, for the ports `m⁽ⁱ⁾`. -/
def freePortColumnNorm (half L : Nat) (m : Nat → Nat) (coef conj : Nat → K) : K :=
  ∑ pol ∈ Finset.range 2, ∑ k ∈ Finset.range half,
    (∑ i ∈ Finset.range L, conj (pol * L + i) * portVector half (m i) k) *
      (∑ j ∈ Finset.range L, coef (pol * L + j) * portVector half (m j) k)

/-- With distinct ports the squared norm is the sum of the squared coefficient
moduli. -/
theorem freePortColumnNorm_eq {half L : Nat} (m : Nat → Nat) (hm : ∀ i < L, m i < half)
    (hinj : ∀ i < L, ∀ j < L, m i = m j → i = j) (coef conj : Nat → K) :
    freePortColumnNorm half L m coef conj =
      ∑ pol ∈ Finset.range 2, ∑ i ∈ Finset.range L,
        conj (pol * L + i) * coef (pol * L + i) := by
  unfold freePortColumnNorm
  refine Finset.sum_congr rfl fun pol _ => ?_
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (m i)]
    · simp [portVector, Nat.mod_eq_of_lt (hm i hi')]
    · intro k _ hk
      simp [portVector, Nat.mod_eq_of_lt (hm i hi'), hk]
    · exact fun h => absurd (Finset.mem_range.2 (hm i hi')) h
  · intro j hj hji
    have hj' := Finset.mem_range.1 hj
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : m i ≠ m j := fun h => hji (hinj i hi' j hj' h).symm
    by_cases hk : k = m i
    · simp [portVector, Nat.mod_eq_of_lt (hm i hi'), Nat.mod_eq_of_lt (hm j hj'), hk, hne]
    · simp [portVector, Nat.mod_eq_of_lt (hm i hi'), hk]
  · exact fun h => absurd hi h

end Precoder

section Normalisation

variable {K : Type*} [Field K]

/-- A column of the `typeII-PortSelection-r17` codebook has squared norm `γ` before
the division by `√γ`. -/
@[req "REQ-38214-5.2.2.2.7-194" "REQ-38214-5.2.2.2.7-195" "REQ-38214-5.2.2.2.7-196"
  "REQ-38214-5.2.2.2.7-198"]
theorem r17ColumnNorm_eq {half L : Nat} (m : Nat → Nat) (hm : ∀ i < L, m i < half)
    (hinj : ∀ i < L, ∀ j < L, m i = m j → i = j) (p1 s sc : Nat → K) :
    freePortColumnNorm half L m (fun k => p1 (k / L) * s k) (fun k => p1 (k / L) * sc k) =
      eGamma L p1 s sc := by
  rw [freePortColumnNorm_eq m hm hinj, sum_polarisations]

/-- The precoding matrices for `υ` layers have unit total power. -/
@[req "REQ-38214-5.2.2.2.7-191" "REQ-38214-5.2.2.2.7-192" "REQ-38214-5.2.2.2.7-193"]
theorem r17Codebook_power {half L : Nat} (m : Nat → Nat) (hm : ∀ i < L, m i < half)
    (hinj : ∀ i < L, ∀ j < L, m i = m j → i = j) (v : Nat) (hv : (v : K) ≠ 0)
    (p1 s sc : Nat → Nat → K) (hγ : ∀ l < v, eGamma L (p1 l) (s l) (sc l) ≠ 0) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ *
        ((eGamma L (p1 l) (s l) (sc l))⁻¹ *
          freePortColumnNorm half L m (fun k => p1 l (k / L) * s l k)
            (fun k => p1 l (k / L) * sc l k)) = 1 :=
  layers_power v hv _ _ hγ (fun l _ => r17ColumnNorm_eq m hm hinj (p1 l) (s l) (sc l))

end Normalisation

/-! ### Test vectors -/

#guard r17ParamComb 6 == some ⟨2, (3, 4), (1, 2)⟩
#guard r17Allowed 8 1 0 && !r17Allowed 12 1 0 && !r17Allowed 32 7 0
#guard r17Allowed 4 5 3 && !r17Allowed 4 5 4
-- P = 16, α = 1/2: L = 4 ports out of 8.
#guard r17Ports 8 4 0 == [4, 5, 6, 7]
#guard r17Ports 8 4 (comb 8 4 - 1) == [0, 1, 2, 3]
#guard r17Encode 8 4 [0, 2, 4, 6] == 35 + 10 + 3 + 1
#guard r17Ports 4 4 0 == [0, 1, 2, 3]

end FiveGLean.TS38214.Csi
