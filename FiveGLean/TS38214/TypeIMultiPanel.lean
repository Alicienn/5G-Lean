/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.TypeIPrecoder

/-!
# TS 38.214 clause 5.2.2.2.2: Type I multi-panel precoding matrices

The vectors `W^{1,N_g}` and `W^{2,N_g}` and the matrices of Tables 5.2.2.2.2-3 to
5.2.2.2.2-6 (one to four layers, both codebook modes). A vector is a stack of
`2 N_g` blocks, one per panel and polarisation, each equal to the beam `v_{l,m}`
times a phase that is a number of quarter turns. The common normalisation is left
out, as in clause 5.2.2.2.1. The equations were read on a rendering of the
published document (pages 152 to 154).

The column patterns of the tables are those of the single-panel codebook:
`W^{1,N_g}` plays the part of `[v ; φ_n v]` and `W^{2,N_g}` that of
`[v ; -φ_n v]`. The layers are therefore orthogonal under the same condition.
-/

namespace FiveGLean.TS38214.Csi

/-! ### The vectors `W^{1,N_g}` and `W^{2,N_g}` -/

/-- Quarter turns of block `k` in codebook mode 1. Block `k` is polarisation
`k % 2` of panel `k / 2`; `ps = [p₁, …]` holds the inter-panel indices (panel 0
has none) and `second` selects `W^{2,N_g}`. -/
@[req "REQ-38214-5.2.2.2.2-026" "REQ-38214-5.2.2.2.2-027"]
def mp1Quarter (second : Bool) (ps : List Nat) (n k : Nat) : Nat :=
  (if k / 2 = 0 then 0 else ps.getD (k / 2 - 1) 0) +
    (if k % 2 = 1 then n + (if second then 2 else 0) else 0)

/-- Quarter turns of block `k` in codebook mode 2 (`N_g = 2`). The products
`a_p b_n` of the specification equal `e^{jπ(p+n)/2}`, because the factors
`e^{jπ/4}` and `e^{-jπ/4}` cancel. -/
@[req "REQ-38214-5.2.2.2.2-025" "REQ-38214-5.2.2.2.2-028" "REQ-38214-5.2.2.2.2-029"]
def mp2Quarter (second : Bool) (n0 n1 n2 p1 p2 k : Nat) : Nat :=
  (match k with
    | 0 => 0
    | 1 => n0
    | 2 => p1 + n1
    | _ => p2 + n2) +
  (if k % 2 = 1 then (if second then 2 else 0) else 0)

/-- `W^{2,N_g}` is `W^{1,N_g}` with a minus sign on every second polarisation
(mode 1). -/
theorem mp1Quarter_second (ps : List Nat) (n k : Nat) :
    mp1Quarter true ps n k = mp1Quarter false ps n k + 2 * (k % 2) := by
  unfold mp1Quarter
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h]
  · simp only [h, ite_true, Bool.false_eq_true, ite_false]
    omega

/-- The same relation in mode 2. -/
theorem mp2Quarter_second (n0 n1 n2 p1 p2 k : Nat) :
    mp2Quarter true n0 n1 n2 p1 p2 k = mp2Quarter false n0 n1 n2 p1 p2 k + 2 * (k % 2) := by
  unfold mp2Quarter
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-! ### Codebook tables -/

/-- Columns of `W^(2)` (Table 5.2.2.2.2-4): `negated` selects `W^{2,N_g}`. -/
@[req "REQ-38214-5.2.2.2.2-041" "REQ-38214-5.2.2.2.2-045"]
def mpColumns2 : List Column := w2Columns

/-- Columns of `W^(3)` (Table 5.2.2.2.2-5). -/
@[req "REQ-38214-5.2.2.2.2-050" "REQ-38214-5.2.2.2.2-054"]
def mpColumns3 : List Column := w3Columns

/-- Columns of `W^(4)` (Table 5.2.2.2.2-6). -/
@[req "REQ-38214-5.2.2.2.2-059" "REQ-38214-5.2.2.2.2-063"]
def mpColumns4 : List Column := w4Columns

/-- The multi-panel codebook table for `υ` layers. -/
@[req "REQ-38214-5.2.2.2.2-030" "REQ-38214-5.2.2.2.2-034" "REQ-38214-5.2.2.2.2-037"]
def mpColumns : Nat → List Column
  | 1 => w1Columns
  | 2 => mpColumns2
  | 3 => mpColumns3
  | 4 => mpColumns4
  | _ => []

theorem mpColumns_eq_layerColumns :
    (List.range 5).all (fun v => mpColumns v == layerColumns v) = true := by decide

/-! ### Inner products -/

section Inner

variable {K : Type*} [Field K] {ζ : K}

/-- Hermitian inner product of two stacks of `blocks` phased copies of a beam. -/
def blockInner (p : Panel) (ζ : K) (blocks : Nat) (q₁ q₂ : Nat → Nat)
    (l₁ m₁ l₂ m₂ : Nat) : K :=
  ∑ k ∈ Finset.range blocks, ∑ a ∈ Finset.range p.n1, ∑ b ∈ Finset.range p.n2,
    ζ⁻¹ ^ (quarterTurn p * q₁ k + beamExp p l₁ m₁ a b) *
      ζ ^ (quarterTurn p * q₂ k + beamExp p l₂ m₂ a b)

/-- The inner product factorises into a block term and one geometric sum per
antenna dimension. -/
theorem blockInner_factor (p : Panel) (ζ : K) (blocks : Nat) (q₁ q₂ : Nat → Nat)
    (l₁ m₁ l₂ m₂ : Nat) :
    blockInner p ζ blocks q₁ q₂ l₁ m₁ l₂ m₂ =
      (∑ k ∈ Finset.range blocks,
          ζ⁻¹ ^ (quarterTurn p * q₁ k) * ζ ^ (quarterTurn p * q₂ k)) *
        ((∑ a ∈ Finset.range p.n1,
            (ζ⁻¹ ^ (4 * (p.n2 * p.o2) * l₁) * ζ ^ (4 * (p.n2 * p.o2) * l₂)) ^ a) *
         (∑ b ∈ Finset.range p.n2,
            (ζ⁻¹ ^ (4 * (p.n1 * p.o1) * m₁) * ζ ^ (4 * (p.n1 * p.o1) * m₂)) ^ b)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [beamExp, pow_add, mul_pow, ← pow_mul]
  ring

/-- The block term vanishes between `W^{1,N_g}` and `W^{2,N_g}` built with the
same indices. -/
theorem block_sum_cancel (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (hq : 0 < quarterTurn p) (ng : Nat) (q₁ q₂ : Nat → Nat)
    (h : (∀ k, q₂ k = q₁ k + 2 * (k % 2)) ∨ (∀ k, q₁ k = q₂ k + 2 * (k % 2))) :
    ∑ k ∈ Finset.range (2 * ng),
      ζ⁻¹ ^ (quarterTurn p * q₁ k) * ζ ^ (quarterTurn p * q₂ k) = 0 := by
  have hL : phaseOrder p ≠ 0 := by
    have h4 : phaseOrder p = quarterTurn p * 4 := by
      simp only [phaseOrder, quarterTurn]
      ring
    omega
  have hz : ζ ≠ 0 := hζ.ne_zero hL
  have half := pow_two_quarterTurn p hζ hq
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  have split : ∀ x k : Nat, quarterTurn p * (x + 2 * (k % 2)) =
      quarterTurn p * x + quarterTurn p * 2 * (k % 2) := by
    intro x k
    ring
  have sign : ∀ k : Nat, ((-1 : K)) ^ (k % 2) = (-1) ^ k := by
    intro k
    rw [neg_one_pow_eq_pow_mod_two (R := K) k]
  have term : ∀ k,
      ζ⁻¹ ^ (quarterTurn p * q₁ k) * ζ ^ (quarterTurn p * q₂ k) = (-1) ^ k := by
    intro k
    rcases h with h | h
    · rw [h k, split, pow_add, ← mul_assoc, cancel, one_mul, pow_mul, half, sign]
    · rw [h k, split, pow_add, mul_right_comm, cancel, one_mul, inv_pow, pow_mul, half,
        ← inv_pow, inv_neg_one, sign]
  simp only [term]
  rw [neg_one_geom_sum]
  simp

/-- Two layers of a multi-panel precoder are orthogonal if one uses `W^{1,N_g}`
and the other `W^{2,N_g}`, or if their beams are separated. `q` gives the quarter
turns of the two kinds of vector, in either codebook mode. -/
theorem mp_layers_orthogonal (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (hq : 0 < quarterTurn p) (ng : Nat) (q : Bool → Nat → Nat)
    (hsecond : ∀ k, q true k = q false k + 2 * (k % 2))
    {v : Nat} {beams : List (Nat × Nat)} (h : rankOrthogonal p v beams = true)
    {i j : Nat} {c₁ c₂ : Column} (hij : i ≠ j) (hi : (layerColumns v)[i]? = some c₁)
    (hj : (layerColumns v)[j]? = some c₂) (i11 i12 : Nat) :
    blockInner p ζ (2 * ng) (q c₁.negated) (q c₂.negated)
      (i11 + (beams.getD c₁.beam (0, 0)).1) (i12 + (beams.getD c₁.beam (0, 0)).2)
      (i11 + (beams.getD c₂.beam (0, 0)).1) (i12 + (beams.getD c₂.beam (0, 0)).2) = 0 := by
  have hil : i < (layerColumns v).length := (List.getElem?_eq_some_iff.1 hi).1
  have hjl : j < (layerColumns v).length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [rankOrthogonal, List.all_eq_true, List.mem_range] at h
  have := h i hil j hjl
  rw [hi, hj] at this
  simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, Bool.and_eq_true, bne_iff_ne]
    at this
  rw [blockInner_factor]
  rcases this with ⟨_, hn⟩ | hs
  · have hopp : (∀ k, q c₂.negated k = q c₁.negated k + 2 * (k % 2)) ∨
        (∀ k, q c₁.negated k = q c₂.negated k + 2 * (k % 2)) := by
      cases h₁ : c₁.negated <;> cases h₂ : c₂.negated
      · exact absurd (h₁.trans h₂.symm) hn
      · exact Or.inl hsecond
      · exact Or.inr hsecond
      · exact absurd (h₁.trans h₂.symm) hn
    rw [block_sum_cancel p hζ hq ng _ _ hopp, zero_mul]
  · have hL : 0 < phaseOrder p := by
      have h4 : phaseOrder p = quarterTurn p * 4 := by
        simp only [phaseOrder, quarterTurn]
        ring
      omega
    simp only [separated, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · rw [sum_of_dimSeparated (c := 4 * (p.n2 * p.o2)) hζ hL
        (by simp only [phaseOrder]; ring) hs, zero_mul, mul_zero]
    · rw [mul_comm (∑ a ∈ Finset.range p.n1, _),
        sum_of_dimSeparated (c := 4 * (p.n1 * p.o1)) hζ hL
          (by simp only [phaseOrder]; ring) hs, zero_mul, mul_zero]

/-- A vector over all panels has squared norm `P_CSI-RS = 2 N_g N₁ N₂`. -/
theorem mp_column_norm (m : MpPanel) {L : Nat} (hζ : IsPrimitiveRoot ζ L) (hL : L ≠ 0)
    (q : Nat → Nat) (l₁ m₁ : Nat) :
    blockInner m.panel ζ (2 * m.ng) q q l₁ m₁ l₁ m₁ = (m.ports : K) := by
  have hz : ζ ≠ 0 := hζ.ne_zero hL
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  rw [blockInner_factor]
  simp only [cancel, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    MpPanel.ports, MpPanel.panel]
  push_cast
  ring

end Inner

/-- Two layers: every row of Table 5.2.2.2.1-3 gives orthogonal layers on every
multi-panel configuration. -/
@[req "REQ-38214-5.2.2.2.2-020" "REQ-38214-5.2.2.2.2-042" "REQ-38214-5.2.2.2.2-046"]
theorem mpRank2_orthogonal :
    typeIMpConfigs.all (fun m => (List.range 4).all fun i =>
      (k12Rank2 m.panel i).all fun k => rankOrthogonal m.panel 2 [(0, 0), k]) = true := by
  decide

/-- Three and four layers: every row of Table 5.2.2.2.2-2 gives orthogonal
layers on every multi-panel configuration. -/
@[req "REQ-38214-5.2.2.2.2-051" "REQ-38214-5.2.2.2.2-055" "REQ-38214-5.2.2.2.2-060"
  "REQ-38214-5.2.2.2.2-064"]
theorem mpRank34_orthogonal :
    typeIMpConfigs.all (fun m => (List.range 4).all fun i =>
      (k12Rank34 m.panel i).all fun k =>
        rankOrthogonal m.panel 3 [(0, 0), k] && rankOrthogonal m.panel 4 [(0, 0), k]) = true := by
  decide

/-! ### Codebook indices -/

/-- `i₁` has the fields `i₁,₁`, `i₁,₂`, `i₁,₃` (two or more layers) and the
inter-panel indices `i₁,₄`. -/
@[req "REQ-38214-5.2.2.2.2-016"]
theorem mpRange_i1_length :
    typeIMpConfigs.all (fun m => [CodebookMode.mode1, .mode2].all fun mode =>
      [1, 2, 3, 4].all fun v => (mpRange m mode v).all fun r =>
        r.i1.length == 2 + (if v = 1 then 0 else 1) +
          (if mode = .mode1 then m.ng - 1 else 2)) = true := by decide

/-- `i₂` is a single index in mode 1 and `[i₂,₀, i₂,₁, i₂,₂]` in mode 2. -/
@[req "REQ-38214-5.2.2.2.2-018" "REQ-38214-5.2.2.2.2-019"]
theorem mpRange_i2_length :
    typeIMpConfigs.all (fun m => [CodebookMode.mode1, .mode2].all fun mode =>
      [1, 2, 3, 4].all fun v => (mpRange m mode v).all fun r =>
        r.i2.length == (if mode = .mode1 then 1 else 3)) = true := by decide

/-- With `N₂ = 1` the only value of `i₁,₂` is `0`. -/
@[req "REQ-38214-5.2.2.2.2-022"]
theorem mpRange_i12_zero :
    typeIMpConfigs.all (fun m => m.n2 != 1 ||
      [CodebookMode.mode1, .mode2].all fun mode =>
        [1, 2, 3, 4].all fun v => (mpRange m mode v).all fun r => r.i1[1]? == some 1) = true := by
  decide

/-! ### Test vectors -/

-- Mode 1, four panels, `p = [1, 2, 3]`, `n = 1`: the eight blocks of `W^{2,4}`.
example : (List.range 8).map (mp1Quarter true [1, 2, 3] 1) = [0, 3, 1, 4, 2, 5, 3, 6] := by
  decide

-- Mode 2: `[v, -φ_{n₀} v, a_{p₁} b_{n₁} v, -a_{p₂} b_{n₂} v]`.
example : (List.range 4).map (mp2Quarter true 1 0 1 1 0) = [0, 3, 1, 3] := by decide

end FiveGLean.TS38214.Csi
