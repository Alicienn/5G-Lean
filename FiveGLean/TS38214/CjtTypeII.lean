/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.FurtherTypeII

/-!
# TS 38.214 clause 5.2.2.2.8: enhanced Type II codebook for CJT

Up to four CSI-RS resources (one per TRP) are combined coherently. Each selected
resource has its own `L` beams and a phase ramp `e^{j2πtψ/N₃}`; the column is
normalised by `√(N₁ N₂ γ)` where `γ` sums over the selected resources.

The equations and tables were read on a rendering of the published document
(pages 182 to 189).
-/

namespace FiveGLean.TS38214.Csi

/-! ### Configuration -/

/-- A CJT configuration: `N_TRP ∈ {1,…,4}` CSI-RS resources with the same supported
`(N₁, N₂)` and `2 N₁ N₂` ports each. -/
@[req "REQ-38214-5.2.2.2.8-001" "REQ-38214-5.2.2.2.8-002" "REQ-38214-5.2.2.2.8-003"
  "REQ-38214-5.2.2.2.8-004"]
def cjtPanel (ntrp ports n1 n2 : Nat) : Option Panel :=
  if 1 ≤ ntrp ∧ ntrp ≤ 4 then typeIPanel? ports n1 n2 else none

/-- Table 5.2.2.2.8-1: the `(L₁,…,L_{N_TRP})` of `paramCombination-CJT-L-r18`. -/
@[req "REQ-38214-5.2.2.2.8-005"]
def cjtLCombos : Nat → Nat → Option (List Nat)
  | 1, 1 => some [2]
  | 1, 2 => some [4]
  | 1, 3 => some [6]
  | 2, 1 => some [2, 2]
  | 2, 2 => some [2, 4]
  | 2, 3 => some [4, 2]
  | 2, 4 => some [4, 4]
  | 3, 1 => some [2, 2, 2]
  | 3, 2 => some [2, 2, 4]
  | 3, 3 => some [2, 4, 2]
  | 3, 4 => some [4, 2, 2]
  | 3, 5 => some [4, 4, 4]
  | 4, 1 => some [2, 2, 2, 2]
  | 4, 2 => some [2, 2, 2, 4]
  | 4, 3 => some [2, 2, 4, 4]
  | 4, 4 => some [4, 4, 4, 4]
  | _, _ => none

/-- `N_L ∈ {1,2,4}` combinations are configured. -/
def cjtValidNL (nl : Nat) : Bool := nl = 1 || nl = 2 || nl = 4

/-- Table 5.2.2.2.8-2: `p_υ` for `υ ∈ {1,2}` and `{3,4}`, and `β`, of
`paramCombination-CJT-r18`. -/
@[req "REQ-38214-5.2.2.2.8-006" "REQ-38214-5.2.2.2.8-019"]
def cjtParamComb : Nat → Option ((Nat × Nat) × (Nat × Nat) × (Nat × Nat))
  | 1 => some ((1, 8), (1, 16), (1, 4))
  | 2 => some ((1, 8), (1, 16), (1, 2))
  | 3 => some ((1, 4), (1, 8), (1, 4))
  | 4 => some ((1, 4), (1, 8), (1, 2))
  | 5 => some ((1, 4), (1, 4), (3, 4))
  | 6 => some ((1, 2), (1, 4), (1, 2))
  | 7 => some ((1, 2), (1, 2), (1, 2))
  | _ => none

/-- Table 5.2.2.2.8-3: the `paramCombination-CJT-r18` values marked for each
`N_TRP` and `paramCombination-CJT-L-r18`. -/
@[req "REQ-38214-5.2.2.2.8-007"]
def cjtMarked : Nat → Nat → List Nat
  | 1, 1 => [3, 4]
  | 1, 2 => [3, 4, 5, 6]
  | 1, 3 => [4, 5]
  | 2, 1 => [1]
  | 2, 2 => [1]
  | 2, 3 => [1]
  | 2, 4 => [2, 4, 7]
  | 3, 1 => [1, 2]
  | 3, 2 => [1, 2]
  | 3, 3 => [1, 2]
  | 3, 4 => [1, 2]
  | 3, 5 => [1, 2, 3, 4, 5, 7]
  | 4, 1 => [1]
  | 4, 2 => [1]
  | 4, 3 => [4, 5]
  | 4, 4 => [2, 4, 5]
  | _, _ => []

/-- The `(N_TRP, paramCombination-CJT-L-r18)` pairs of Table 5.2.2.2.8-1. -/
def cjtKeys : List (Nat × Nat) :=
  [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3),
   (3, 4), (3, 5), (4, 1), (4, 2), (4, 3), (4, 4)]

/-- Every combination of Table 5.2.2.2.8-1 has one `L` per resource and at least one
marked parameter combination, all of them rows of Table 5.2.2.2.8-2. -/
theorem cjtTables_consistent :
    cjtKeys.all (fun c =>
      (cjtLCombos c.1 c.2).any (·.length == c.1) && !(cjtMarked c.1 c.2).isEmpty &&
        (cjtMarked c.1 c.2).all fun k => (cjtParamComb k).isSome) = true := by decide

/-- `paramCombination-CJT-L-r18` not expected: with 4 ports, 2 or 3 (`N_TRP = 1`),
2 to 4 (2), 2 to 5 (3), 2 to 4 (4); and, for `N_TRP = 1`, value 3 with fewer than 32
ports, with a rank above 2 allowed, or with `R = 2`. -/
@[req "REQ-38214-5.2.2.2.8-008"]
def cjtLAllowed (ntrp kL ports R : Nat) (r : Fin 16) : Bool :=
  (cjtLCombos ntrp kL).isSome && !(ports = 4 && 2 ≤ kL) &&
  !(ntrp = 1 && kL = 3 && (ports < 32 || rankAbove2 r || R = 2))

/-- With 4 ports only the first combination remains, with `L = 2` per resource. -/
theorem cjtLAllowed_four {ntrp kL R : Nat} {r : Fin 16}
    (h : cjtLAllowed ntrp kL 4 R r = true) :
    cjtLCombos ntrp kL = some (List.replicate ntrp 2) := by
  simp only [cjtLAllowed, Bool.and_eq_true, decide_true, Bool.true_and,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨hs, hk⟩, -⟩ := h
  have hkL : kL = 0 ∨ kL = 1 := by omega
  rcases hkL with rfl | rfl
  · rcases ntrp with _ | _ | _ | _ | _ | n <;> simp [cjtLCombos] at hs
  · rcases ntrp with _ | _ | _ | _ | _ | n <;> simp [cjtLCombos, List.replicate] at hs ⊢

/-- `typeII-RI-Restriction-r18`: the bit `r_{υ-1}` allows rank `υ`, up to 4. -/
@[req "REQ-38214-5.2.2.2.8-062" "REQ-38214-5.2.2.2.8-063" "REQ-38214-5.2.2.2.8-064"
  "REQ-38214-5.2.2.2.8-065"]
def cjtRankAllowed (r : Fin 16) (v : Nat) : Bool := eRankAllowed r v

/-- The selected CSI-RS resources (numbered from 1): all of them with
`restrictedCMR-Selection`, else those whose bit `b_n` of the `N_TRP`-bit bitmap is
one. -/
@[req "REQ-38214-5.2.2.2.8-066" "REQ-38214-5.2.2.2.8-067" "REQ-38214-5.2.2.2.8-068"]
def cjtSelected (restricted : Bool) (ntrp bitmap : Nat) : List Nat :=
  if restricted then List.range' 1 ntrp
  else (List.range' 1 ntrp).filter fun n => bitmap.testBit (n - 1)

/-- The selected resources are increasing, distinct and at most `N_TRP`. -/
theorem cjtSelected_sorted (restricted : Bool) (ntrp bitmap : Nat) :
    (cjtSelected restricted ntrp bitmap).Pairwise (· < ·) ∧
      (cjtSelected restricted ntrp bitmap).length ≤ ntrp := by
  unfold cjtSelected
  split
  · exact ⟨List.pairwise_lt_range' .., by simp⟩
  · exact ⟨(List.pairwise_lt_range' ..).filter _,
      (List.length_filter_le ..).trans (by simp)⟩

/-- `numberOfO3`: `O₃ ∈ {1,4}`. -/
@[req "REQ-38214-5.2.2.2.8-184" "REQ-38214-5.2.2.2.9-171"]
def cjtValidO3 (o3 : Nat) : Bool := o3 = 1 || o3 = 4

/-- The amplitude indicators use Tables 5.2.2.2.5-2 and 5.2.2.2.5-3. -/
@[req "REQ-38214-5.2.2.2.8-201" "REQ-38214-5.2.2.2.8-218" "REQ-38214-5.2.2.2.9-188"
  "REQ-38214-5.2.2.2.9-205"]
def cjtAmplitudes (k1 k2 : Nat) : Option (Nat × Nat) × Option (Nat × Nat) :=
  r17Amplitudes k1 k2

/-- `n1-n2-codebookSubsetRestrictionList-r18` only takes the bit values `00` and
`11` of Table 5.2.2.2.5-6. -/
@[req "REQ-38214-5.2.2.2.8-293" "REQ-38214-5.2.2.2.10-204"]
def cjtRestrictionBitsOk (bits : Fin 4) : Bool := bits == 0 || bits == 3

/-- The restriction of the vectors of one resource: none without an element in
`cbsr-list-r18` or with `no-cbsr-r18`. -/
@[req "REQ-38214-5.2.2.2.8-294" "REQ-38214-5.2.2.2.8-295"]
def cjtLimit (noCbsr : Bool) (element : Option (Fin 4)) : Nat × Nat :=
  if noCbsr then (1, 1) else (element.map maxAmplitudeSq).getD (1, 1)

/-- With the permitted bit values a vector is either excluded or unrestricted. -/
theorem cjtLimit_values (noCbsr : Bool) (bits : Fin 4)
    (h : cjtRestrictionBitsOk bits = true) :
    cjtLimit noCbsr (some bits) = (0, 1) ∨ cjtLimit noCbsr (some bits) = (1, 1) := by
  revert bits noCbsr
  decide

/-! ### Coefficient reporting -/

/-- The amplitude and phase coefficients of one layer that are reported: those of the
bitmap `k⁽³⁾` other than the strongest, at position `s`. -/
@[req "REQ-38214-5.2.2.2.8-264" "REQ-38214-5.2.2.2.8-265"]
def cjtReported {α : Type*} [DecidableEq α] (positions : List α) (k3 : α → Bool) (s : α) :
    List α :=
  (positions.filter k3).erase s

/-- With the strongest coefficient in the bitmap, a layer reports `K_l^NZ - 1`
coefficients. -/
theorem cjtReported_length {α : Type*} [DecidableEq α] {positions : List α}
    {k3 : α → Bool} {s : α} (hs : s ∈ positions) (h3 : k3 s = true) :
    (cjtReported positions k3 s).length = (positions.filter k3).length - 1 :=
  List.length_erase_of_mem (List.mem_filter.2 ⟨hs, h3⟩)

/-- Over `υ` layers `K^NZ - υ` coefficients are reported; the `k⁽³⁾ = 0` ones, like
the strongest ones, are not. -/
@[req "REQ-38214-5.2.2.2.8-266" "REQ-38214-5.2.2.2.8-267"]
theorem cjtReported_total {α : Type*} [DecidableEq α] (positions : List α)
    (k3 : Nat → α → Bool) (s : Nat → α) (v : Nat)
    (h : ∀ l < v, s l ∈ positions ∧ k3 l (s l) = true) :
    ∑ l ∈ Finset.range v, (cjtReported positions (k3 l) (s l)).length + v =
      ∑ l ∈ Finset.range v, (positions.filter (k3 l)).length := by
  induction v with
  | zero => simp
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have e := ih fun l hl => h l (Nat.lt_succ_of_lt hl)
    have pos : 0 < (positions.filter (k3 n)).length :=
      List.length_pos_of_mem (List.mem_filter.2 hn)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, cjtReported_length hn.1 hn.2]
    omega

/-! ### Precoding matrices -/

section Precoder

variable {K : Type*} [Field K] {ζ : K}

/-- Squared norm of a column: the blocks of the selected resources, each with its
phase `χ` (and conjugate `χc`). -/
def cjtColumnNorm (p : Panel) (ζ : K) (n0 q1 q2 : Nat) (L : Nat → Nat)
    (n : Nat → Nat → Nat) (coef conj : Nat → Nat → K) (χ χc : Nat → K) : K :=
  ∑ j ∈ Finset.range n0, χc j * χ j *
    typeIIColumnNorm p ζ (L j) q1 q2 (n j) (coef j) (conj j)

/-- The phases have unit modulus, so with distinct beams per resource the squared
norm is `N₁ N₂ γ`, `γ` summed over the selected resources. -/
@[req "REQ-38214-5.2.2.2.8-278" "REQ-38214-5.2.2.2.8-279" "REQ-38214-5.2.2.2.8-282"
  "REQ-38214-5.2.2.2.8-291"]
theorem cjtColumnNorm_eq (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (n0 q1 q2 : Nat)
    (L : Nat → Nat) (n : Nat → Nat → Nat) (p1 s sc : Nat → Nat → K) (χ χc : Nat → K)
    (hχ : ∀ j < n0, χc j * χ j = 1) (hn : ∀ j < n0, ∀ i < L j, n j i < p.n1 * p.n2)
    (hinj : ∀ j < n0, ∀ i < L j, ∀ i' < L j, n j i = n j i' → i = i') :
    cjtColumnNorm p ζ n0 q1 q2 L n (fun j k => p1 j (k / L j) * s j k)
        (fun j k => p1 j (k / L j) * sc j k) χ χc =
      (p.n1 : K) * p.n2 * ∑ j ∈ Finset.range n0, eGamma (L j) (p1 j) (s j) (sc j) := by
  unfold cjtColumnNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [hχ j hj', one_mul,
    eColumnNorm_eq p hζ ho1 ho2 hq (L j) q1 q2 (n j) (p1 j) (s j) (sc j) (hn j hj')
      (hinj j hj')]

/-- The precoding matrices for `υ` layers have unit total power. -/
@[req "REQ-38214-5.2.2.2.8-273" "REQ-38214-5.2.2.2.8-274" "REQ-38214-5.2.2.2.8-275"]
theorem cjtCodebook_power (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (n0 q1 q2 v : Nat)
    (hv : (v : K) ≠ 0) (hN : (p.n1 : K) * p.n2 ≠ 0) (L : Nat → Nat)
    (n : Nat → Nat → Nat) (p1 s sc : Nat → Nat → Nat → K) (χ χc : Nat → K)
    (hχ : ∀ j < n0, χc j * χ j = 1) (hn : ∀ j < n0, ∀ i < L j, n j i < p.n1 * p.n2)
    (hinj : ∀ j < n0, ∀ i < L j, ∀ i' < L j, n j i = n j i' → i = i')
    (hγ : ∀ l < v, ∑ j ∈ Finset.range n0, eGamma (L j) (p1 l j) (s l j) (sc l j) ≠ 0) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ *
        (((p.n1 : K) * p.n2 *
            ∑ j ∈ Finset.range n0, eGamma (L j) (p1 l j) (s l j) (sc l j))⁻¹ *
          cjtColumnNorm p ζ n0 q1 q2 L n (fun j k => p1 l j (k / L j) * s l j k)
            (fun j k => p1 l j (k / L j) * sc l j k) χ χc) = 1 :=
  layers_power v hv _ _ (fun l hl => mul_ne_zero hN (hγ l hl))
    (fun l _ => cjtColumnNorm_eq p hζ ho1 ho2 hq n0 q1 q2 L n (p1 l) (s l) (sc l) χ χc
      hχ hn hinj)

end Precoder

/-! ### Test vectors -/

#guard cjtLCombos 3 3 == some [2, 4, 2]
#guard cjtLAllowed 2 1 4 1 0 && !cjtLAllowed 2 2 4 1 0 && !cjtLAllowed 1 3 24 1 0
#guard cjtLAllowed 1 3 32 1 0 && !cjtLAllowed 1 3 32 2 0 && !cjtLAllowed 1 3 32 1 4
#guard cjtSelected false 4 0b1010 == [2, 4]
#guard cjtSelected true 3 0 == [1, 2, 3]

end FiveGLean.TS38214.Csi
