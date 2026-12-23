/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiTypeI
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# TS 38.214 clause 5.2.2.2.1: Type I single-panel precoding matrices

The precoding matrices of Tables 5.2.2.2.1-5 to 5.2.2.2.1-12, for one to eight
layers. Every entry is a root of unity, stored as an exponent of a primitive root
`ζ` of order `L = 4 (N₁O₁)(N₂O₂)` (the common normalisation `1/√(υ P_CSI-RS)` is
left out):

* `v_{l,m}` at antenna element `(a, b)` is `ζ^(4 (N₂O₂) l a + 4 (N₁O₁) m b)`;
* `φ_n = e^{jπn/2}` is `ζ^(n L/4)`, and `θ_p = e^{jπp/4}` is `ζ^(p L/8)`.

The equations are not part of the converted text; they were read on a rendering of
the published document (pages 137 to 143). In the matrices for three and four
layers with `P_CSI-RS ≥ 16`, the rendering shows the tilde of `ṽ_{l,m}` only on
the first column. All columns are read as using `ṽ_{l,m}`, because a column built
on `v_{l,m}` would have more than `P_CSI-RS` entries.

Main results: the columns of every matrix are pairwise orthogonal for the beam
offsets that the specification allows, and every column has squared norm
`P_CSI-RS`, so that the normalised precoder has unit total power.
-/

namespace FiveGLean.TS38214.Csi

/-! ### Phases -/

/-- Order of the root of unity `ζ` in which all entries of a panel are written. -/
def phaseOrder (p : Panel) : Nat := 4 * (p.n1 * p.o1) * (p.n2 * p.o2)

/-- Exponent of `ζ` for a quarter turn (`j`). -/
def quarterTurn (p : Panel) : Nat := (p.n1 * p.o1) * (p.n2 * p.o2)

/-- Exponent of the entry `(a, b)` of the beam `v_{l,m}`. -/
def beamExp (p : Panel) (l m a b : Nat) : Nat :=
  4 * (p.n2 * p.o2) * l * a + 4 * (p.n1 * p.o1) * m * b

/-! ### Column patterns -/

/-- A column of a precoding matrix with two polarisations: the beam used (`0` for
`v_{l,m}`, `1` for `v_{l',m'}`, `2` and `3` for the next ones), whether the
second polarisation is co-phased by `φ_n`, and whether it carries a minus sign. -/
structure Column where
  beam : Nat
  cophased : Bool
  negated : Bool
  deriving DecidableEq, Repr

/-- `[v ; φ_n v]`. -/
def Column.plus (b : Nat) : Column := ⟨b, true, false⟩

/-- `[v ; -φ_n v]`. -/
def Column.minus (b : Nat) : Column := ⟨b, true, true⟩

/-- `[v ; v]`. -/
def Column.flat (b : Nat) : Column := ⟨b, false, false⟩

/-- `[v ; -v]`. -/
def Column.flatNeg (b : Nat) : Column := ⟨b, false, true⟩

/-- `W^(1)`, used by every codebook mode (Table 5.2.2.2.1-5). -/
@[req "REQ-38214-5.2.2.2.1-051" "REQ-38214-5.2.2.2.1-085" "REQ-38214-5.2.2.2.1-099"]
def w1Columns : List Column := [.plus 0]

/-- `W^(2)` (Table 5.2.2.2.1-6). -/
@[req "REQ-38214-5.2.2.2.1-104" "REQ-38214-5.2.2.2.1-111" "REQ-38214-5.2.2.2.1-116"]
def w2Columns : List Column := [.plus 0, .minus 1]

/-- `W^(3)` for `P_CSI-RS < 16` (Table 5.2.2.2.1-7). -/
@[req "REQ-38214-5.2.2.2.1-121"]
def w3Columns : List Column := [.plus 0, .plus 1, .minus 0]

/-- `W^(4)` for `P_CSI-RS < 16` (Table 5.2.2.2.1-8). -/
@[req "REQ-38214-5.2.2.2.1-129"]
def w4Columns : List Column := [.plus 0, .plus 1, .minus 0, .minus 1]

/-- `W^(5)` (Table 5.2.2.2.1-9). -/
@[req "REQ-38214-5.2.2.2.1-137"]
def w5Columns : List Column := [.plus 0, .minus 0, .flat 1, .flatNeg 1, .flat 2]

/-- `W^(6)` (Table 5.2.2.2.1-10). -/
@[req "REQ-38214-5.2.2.2.1-141"]
def w6Columns : List Column := [.plus 0, .minus 0, .plus 1, .minus 1, .flat 2, .flatNeg 2]

/-- `W^(7)` (Table 5.2.2.2.1-11). -/
@[req "REQ-38214-5.2.2.2.1-145"]
def w7Columns : List Column :=
  [.plus 0, .minus 0, .plus 1, .flat 2, .flatNeg 2, .flat 3, .flatNeg 3]

/-- `W^(8)` (Table 5.2.2.2.1-12). -/
@[req "REQ-38214-5.2.2.2.1-149"]
def w8Columns : List Column :=
  [.plus 0, .minus 0, .plus 1, .minus 1, .flat 2, .flatNeg 2, .flat 3, .flatNeg 3]

/-- The codebook table used for `υ` layers. -/
@[req "REQ-38214-5.2.2.2.1-021"]
def layerColumns : Nat → List Column
  | 1 => w1Columns
  | 2 => w2Columns
  | 3 => w3Columns
  | 4 => w4Columns
  | 5 => w5Columns
  | 6 => w6Columns
  | 7 => w7Columns
  | 8 => w8Columns
  | _ => []

/-- There is one column per layer. -/
theorem layerColumns_length :
    (List.range 9).all (fun v => (layerColumns v).length == v) = true := by decide

/-- Exponent applied to the second polarisation of a column. -/
def cophaseExp (p : Panel) (c : Column) (n : Nat) : Nat :=
  quarterTurn p * ((if c.cophased then n else 0) + (if c.negated then 2 else 0))

/-- Exponent of the entry of column `c` at polarisation `pol` and antenna element
`(a, b)`, for the beam `(l, m)` and the co-phasing index `n`. -/
def entryExp (p : Panel) (c : Column) (l m n pol a b : Nat) : Nat :=
  beamExp p l m a b + (if pol = 0 then 0 else cophaseExp p c n)

/-! ### Inner products -/

section Inner

variable {K : Type*} [Field K] {ζ : K}

/-- Hermitian inner product of two columns. The conjugate of a root of unity is
its inverse. -/
def columnInner (p : Panel) (ζ : K) (c₁ c₂ : Column) (l₁ m₁ l₂ m₂ n : Nat) : K :=
  ∑ pol ∈ Finset.range 2, ∑ a ∈ Finset.range p.n1, ∑ b ∈ Finset.range p.n2,
    ζ⁻¹ ^ entryExp p c₁ l₁ m₁ n pol a b * ζ ^ entryExp p c₂ l₂ m₂ n pol a b

/-- The inner product factorises into a polarisation term and one geometric sum
per antenna dimension. -/
theorem columnInner_factor (p : Panel) (ζ : K) (c₁ c₂ : Column) (l₁ m₁ l₂ m₂ n : Nat) :
    columnInner p ζ c₁ c₂ l₁ m₁ l₂ m₂ n =
      (1 + ζ⁻¹ ^ cophaseExp p c₁ n * ζ ^ cophaseExp p c₂ n) *
        ((∑ a ∈ Finset.range p.n1,
            (ζ⁻¹ ^ (4 * (p.n2 * p.o2) * l₁) * ζ ^ (4 * (p.n2 * p.o2) * l₂)) ^ a) *
         (∑ b ∈ Finset.range p.n2,
            (ζ⁻¹ ^ (4 * (p.n1 * p.o1) * m₁) * ζ ^ (4 * (p.n1 * p.o1) * m₂)) ^ b)) := by
  have term : ∀ a b : Nat,
      ζ⁻¹ ^ beamExp p l₁ m₁ a b * ζ ^ beamExp p l₂ m₂ a b =
        (ζ⁻¹ ^ (4 * (p.n2 * p.o2) * l₁) * ζ ^ (4 * (p.n2 * p.o2) * l₂)) ^ a *
        (ζ⁻¹ ^ (4 * (p.n1 * p.o1) * m₁) * ζ ^ (4 * (p.n1 * p.o1) * m₂)) ^ b := by
    intro a b
    simp only [beamExp, pow_add, mul_pow, ← pow_mul]
    ring
  rw [Finset.sum_mul_sum, add_mul, one_mul, Finset.mul_sum]
  simp only [columnInner, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.mul_sum, entryExp, ite_true, one_ne_zero, ite_false, add_zero]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => term a b
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← term a b, pow_add, pow_add]
    ring

/-- A geometric sum over all powers of a non-trivial power of a primitive root
vanishes. -/
theorem sum_pow_primitive_eq_zero {ω : K} {N d : Nat} (hω : IsPrimitiveRoot ω N)
    (hd : ¬N ∣ d) : ∑ a ∈ Finset.range N, (ω ^ d) ^ a = 0 := by
  have h1 : ω ^ d ≠ 1 := fun h => hd ((hω.pow_eq_one_iff_dvd d).1 h)
  have hN : (ω ^ d) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  rw [geom_sum_eq h1, hN, sub_self, zero_div]

/-- Whether two beam offsets along one antenna dimension differ by a multiple of
the oversampling factor `o` that is not a multiple of `o N`. -/
def dimSeparated (o N x y : Nat) : Bool :=
  let diff := if x ≤ y then y - x else x - y
  diff % o == 0 && (diff / o) % N != 0

/-- Beams separated in this sense give a vanishing geometric sum. -/
theorem sum_of_dimSeparated {ζ : K} {L c o N x y i : Nat} (hζ : IsPrimitiveRoot ζ L)
    (hL : 0 < L) (hprod : L = c * o * N) (h : dimSeparated o N x y = true) :
    ∑ a ∈ Finset.range N, (ζ⁻¹ ^ (c * (i + x)) * ζ ^ (c * (i + y))) ^ a = 0 := by
  have hω : IsPrimitiveRoot (ζ ^ (c * o)) N := hζ.pow hL hprod
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  simp only [dimSeparated, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hmod, hdiv⟩ := h
  have hnd : ¬N ∣ (if x ≤ y then y - x else x - y) / o :=
    fun hn => hdiv (Nat.mod_eq_zero_of_dvd hn)
  have hdiff : o * ((if x ≤ y then y - x else x - y) / o) =
      (if x ≤ y then y - x else x - y) :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  by_cases hxy : x ≤ y
  · simp only [hxy, ite_true] at hnd hdiff
    have hX : ζ⁻¹ ^ (c * (i + x)) * ζ ^ (c * (i + y)) =
        (ζ ^ (c * o)) ^ ((y - x) / o) := by
      have hy : c * (i + y) = c * (i + x) + c * o * ((y - x) / o) := by
        rw [Nat.mul_assoc, hdiff, ← Nat.mul_add]
        congr 1
        omega
      rw [hy, pow_add, ← mul_assoc, cancel, one_mul, pow_mul]
    rw [hX]
    exact sum_pow_primitive_eq_zero hω hnd
  · simp only [hxy, ite_false] at hnd hdiff
    have hX : ζ⁻¹ ^ (c * (i + x)) * ζ ^ (c * (i + y)) =
        ((ζ ^ (c * o))⁻¹) ^ ((x - y) / o) := by
      have hx : c * (i + x) = c * (i + y) + c * o * ((x - y) / o) := by
        rw [Nat.mul_assoc, hdiff, ← Nat.mul_add]
        congr 1
        omega
      rw [hx, pow_add, mul_right_comm, cancel, one_mul, pow_mul, inv_pow]
    rw [hX]
    exact sum_pow_primitive_eq_zero hω.inv hnd

/-- A half turn is `-1`. -/
theorem pow_two_quarterTurn (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (hq : 0 < quarterTurn p) : ζ ^ (quarterTurn p * 2) = -1 := by
  have hL : phaseOrder p = quarterTurn p * 2 * 2 := by
    simp only [phaseOrder, quarterTurn]
    ring
  have hsq : (ζ ^ (quarterTurn p * 2)) ^ 2 = 1 := by
    rw [← pow_mul, ← hL, hζ.pow_eq_one]
  refine (sq_eq_one_iff.1 hsq).resolve_left fun h => ?_
  have := (hζ.pow_eq_one_iff_dvd _).1 h
  have := Nat.le_of_dvd (by omega) this
  omega

/-- Two columns that differ only in the sign of the second polarisation have a
vanishing polarisation term, whatever their beams. -/
theorem polarisation_cancel (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (hq : 0 < quarterTurn p) {c₁ c₂ : Column} (hc : c₁.cophased = c₂.cophased)
    (hn : c₁.negated ≠ c₂.negated) (n : Nat) :
    1 + ζ⁻¹ ^ cophaseExp p c₁ n * ζ ^ cophaseExp p c₂ n = 0 := by
  have hL : phaseOrder p ≠ 0 := by
    have h : phaseOrder p = quarterTurn p * 4 := by
      simp only [phaseOrder, quarterTurn]
      ring
    omega
  have hz : ζ ≠ 0 := hζ.ne_zero hL
  have half := pow_two_quarterTurn p hζ hq
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  set k := if c₂.cophased then n else 0 with hk
  cases h₁ : c₁.negated <;> cases h₂ : c₂.negated <;> simp only [h₁, h₂, ne_eq,
    not_true_eq_false] at hn
  · have e₁ : cophaseExp p c₁ n = quarterTurn p * k := by
      simp [cophaseExp, h₁, hc, hk]
    have e₂ : cophaseExp p c₂ n = quarterTurn p * k + quarterTurn p * 2 := by
      simp [cophaseExp, h₂, hk, Nat.mul_add]
    rw [e₁, e₂, pow_add, ← mul_assoc, cancel, one_mul, half, add_neg_cancel]
  · have e₁ : cophaseExp p c₁ n = quarterTurn p * k + quarterTurn p * 2 := by
      simp [cophaseExp, h₁, hc, hk, Nat.mul_add]
    have e₂ : cophaseExp p c₂ n = quarterTurn p * k := by
      simp [cophaseExp, h₂, hk]
    rw [e₁, e₂, pow_add, mul_right_comm, cancel, one_mul, inv_pow, half, inv_neg_one,
      add_neg_cancel]

/-- Whether two beams, given by their offsets from `(i₁,₁, i₁,₂)`, are separated
in at least one dimension. -/
def separated (p : Panel) (x y : Nat × Nat) : Bool :=
  dimSeparated p.o1 p.n1 x.1 y.1 || dimSeparated p.o2 p.n2 x.2 y.2

/-- Two columns are orthogonal if their second polarisations have opposite signs,
or if their beams are separated. -/
theorem columns_orthogonal (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (hq : 0 < quarterTurn p) (c₁ c₂ : Column) (x y : Nat × Nat) (i11 i12 n : Nat)
    (h : (c₁.cophased = c₂.cophased ∧ c₁.negated ≠ c₂.negated) ∨ separated p x y = true) :
    columnInner p ζ c₁ c₂ (i11 + x.1) (i12 + x.2) (i11 + y.1) (i12 + y.2) n = 0 := by
  rw [columnInner_factor]
  rcases h with ⟨hc, hn⟩ | h
  · rw [polarisation_cancel p hζ hq hc hn, zero_mul]
  · have hL : 0 < phaseOrder p := by
      have h4 : phaseOrder p = quarterTurn p * 4 := by
        simp only [phaseOrder, quarterTurn]
        ring
      omega
    simp only [separated, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [sum_of_dimSeparated (c := 4 * (p.n2 * p.o2)) hζ hL
        (by simp only [phaseOrder]; ring) h, zero_mul, mul_zero]
    · rw [mul_comm (∑ a ∈ Finset.range p.n1, _),
        sum_of_dimSeparated (c := 4 * (p.n1 * p.o1)) hζ hL
          (by simp only [phaseOrder]; ring) h, zero_mul, mul_zero]

/-- Every column has squared norm `P_CSI-RS = 2 N₁ N₂`. With the normalisation
`1/√(υ P_CSI-RS)` each of the `υ` layers carries `1/υ` of the power. -/
theorem column_norm (p : Panel) {L : Nat} (hζ : IsPrimitiveRoot ζ L) (hL : L ≠ 0)
    (c : Column) (l m n : Nat) :
    columnInner p ζ c c l m l m n = (p.ports : K) := by
  have hz : ζ ≠ 0 := hζ.ne_zero hL
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  rw [columnInner_factor]
  simp only [cancel, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Panel.ports]
  push_cast
  ring

/-! ### Orthogonality of the codebooks -/

/-- Every pair of distinct columns of the `υ`-layer table is orthogonal for one of
the two reasons of `columns_orthogonal`, when beam `k` has offset `beams[k]`. -/
def rankOrthogonal (p : Panel) (v : Nat) (beams : List (Nat × Nat)) : Bool :=
  (List.range (layerColumns v).length).all fun i =>
    (List.range (layerColumns v).length).all fun j =>
      i == j ||
        match (layerColumns v)[i]?, (layerColumns v)[j]? with
        | some c₁, some c₂ =>
          (c₁.cophased == c₂.cophased && c₁.negated != c₂.negated) ||
            separated p (beams.getD c₁.beam (0, 0)) (beams.getD c₂.beam (0, 0))
        | _, _ => true

/-- The precoder of a table that passes `rankOrthogonal` has orthogonal layers. -/
theorem layers_orthogonal (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (hq : 0 < quarterTurn p) {v : Nat} {beams : List (Nat × Nat)}
    (h : rankOrthogonal p v beams = true) {i j : Nat} {c₁ c₂ : Column} (hij : i ≠ j)
    (hi : (layerColumns v)[i]? = some c₁) (hj : (layerColumns v)[j]? = some c₂)
    (i11 i12 n : Nat) :
    columnInner p ζ c₁ c₂
      (i11 + (beams.getD c₁.beam (0, 0)).1) (i12 + (beams.getD c₁.beam (0, 0)).2)
      (i11 + (beams.getD c₂.beam (0, 0)).1) (i12 + (beams.getD c₂.beam (0, 0)).2) n = 0 := by
  have hil : i < (layerColumns v).length := (List.getElem?_eq_some_iff.1 hi).1
  have hjl : j < (layerColumns v).length := (List.getElem?_eq_some_iff.1 hj).1
  simp only [rankOrthogonal, List.all_eq_true, List.mem_range] at h
  have := h i hil j hjl
  rw [hi, hj] at this
  simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, Bool.and_eq_true, bne_iff_ne]
    at this
  exact columns_orthogonal p hζ hq c₁ c₂ _ _ i11 i12 n this

end Inner

/-- Two-layer reporting: every row of Table 5.2.2.2.1-3, on every supported
panel, gives orthogonal layers. -/
theorem rank2_orthogonal :
    typeIConfigs.all (fun p => (List.range 4).all fun i =>
      (k12Rank2 p i).all fun k => rankOrthogonal p 2 [(0, 0), k]) = true := by decide

/-- Three and four layers with fewer than 16 ports: every row of
Table 5.2.2.2.1-4 gives orthogonal layers. -/
theorem rank34_orthogonal :
    (typeIConfigs.filter (·.ports < 16)).all (fun p => (List.range 4).all fun i =>
      (k12Rank34 p i).all fun k =>
        rankOrthogonal p 3 [(0, 0), k] && rankOrthogonal p 4 [(0, 0), k]) = true := by
  decide

/-- Beam offsets of Tables 5.2.2.2.1-9 to 5.2.2.2.1-12 (five to eight layers). -/
def highRankBeams (p : Panel) (v : Nat) : List (Nat × Nat) :=
  if p.n2 = 1 then [(0, 0), (p.o1, 0), (2 * p.o1, 0), (3 * p.o1, 0)]
  else if v ≤ 6 then [(0, 0), (p.o1, 0), (p.o1, p.o2)]
  else [(0, 0), (p.o1, 0), (0, p.o2), (p.o1, p.o2)]

/-- Five to eight layers: on every panel for which the rank is defined, the layers
are orthogonal. -/
theorem highRank_orthogonal :
    typeIConfigs.all (fun p => [5, 6, 7, 8].all fun v =>
      (spRange p .mode1 v).isNone || rankOrthogonal p v (highRankBeams p v)) = true := by
  decide

/-! ### Three and four layers with 16 ports or more

These matrices use one beam `ṽ_{l,m}` of half length in the first dimension, four
port blocks `[ṽ, θ_p ṽ, φ_n ṽ, φ_n θ_p ṽ]`, and one sign per block and column. -/

/-- Minus signs of the four blocks of each column of `W^(3)`
(Table 5.2.2.2.1-7). -/
@[req "REQ-38214-5.2.2.2.1-125"]
def w3HighSigns : List (List Bool) :=
  [[false, false, false, false], [false, true, false, true], [false, false, true, true]]

/-- Minus signs of the four blocks of each column of `W^(4)`
(Table 5.2.2.2.1-8). -/
@[req "REQ-38214-5.2.2.2.1-133"]
def w4HighSigns : List (List Bool) := w3HighSigns ++ [[false, true, true, false]]

/-- Exponent of the common phase of block `k`: `1`, `θ_p`, `φ_n` or `φ_n θ_p`. -/
def blockExp (p : Panel) (k θ n : Nat) : Nat :=
  (if k % 2 = 1 then θ * (quarterTurn p / 2) else 0) +
    (if 2 ≤ k then n * quarterTurn p else 0)

/-- `-1` if the block carries a minus sign, `1` otherwise. -/
def blockSign (s : List Bool) (k : Nat) : Int := if s.getD k false then -1 else 1

/-- Inner product of two columns given by their block signs. -/
def highInner {K : Type*} [Field K] (p : Panel) (ζ : K) (s₁ s₂ : List Bool)
    (l m θ n : Nat) : K :=
  ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range (p.n1 / 2), ∑ b ∈ Finset.range p.n2,
    ((blockSign s₁ k * blockSign s₂ k : Int) : K) *
      (ζ⁻¹ ^ (blockExp p k θ n + beamExp p l m (2 * a) b) *
        ζ ^ (blockExp p k θ n + beamExp p l m (2 * a) b))

/-- The phases cancel, so the inner product only depends on the signs. -/
theorem highInner_eq {K : Type*} [Field K] {ζ : K} {L : Nat} (hζ : IsPrimitiveRoot ζ L)
    (hL : L ≠ 0) (p : Panel) (s₁ s₂ : List Bool) (l m θ n : Nat) :
    highInner p ζ s₁ s₂ l m θ n =
      ((∑ k ∈ Finset.range 4, blockSign s₁ k * blockSign s₂ k : Int) : K) *
        ((p.n1 / 2 : Nat) * (p.n2 : K)) := by
  have hz : ζ ≠ 0 := hζ.ne_zero hL
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  unfold highInner
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [cancel, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The sign patterns of different columns are orthogonal. -/
theorem w4HighSigns_orthogonal :
    (List.range 4).all (fun i => (List.range 4).all fun j => i == j ||
      ((List.range 4).map fun k =>
        blockSign (w4HighSigns.getD i []) k * blockSign (w4HighSigns.getD j []) k).sum
          == 0) = true := by decide

/-- On every supported panel with 16 ports or more, `N₁` is even, so that four
blocks of `ṽ_{l,m}` fill the `P_CSI-RS` ports. -/
theorem highPort_blocks :
    (typeIConfigs.filter (16 ≤ ·.ports)).all
      (fun p => 4 * (p.n1 / 2) * p.n2 == p.ports) = true := by decide

/-! ### Codebook indices -/

/-- Number of codebook indices of one PMI value: `i₁,₁`, `i₁,₂`, `i₂`, plus
`i₁,₃` for two to four layers. -/
@[req "REQ-38214-5.2.2.2.1-018" "REQ-38214-5.2.2.2.1-019" "REQ-38214-5.2.2.2.1-020"]
def pmiIndexCount (v : Nat) : Nat := if 2 ≤ v ∧ v ≤ 4 then 4 else 3

/-- The composite codebook index `i₁`: `[i₁,₁, i₁,₂, i₁,₃]` for two to four layers, otherwise
`[i₁,₁, i₁,₂]`. -/
@[req "REQ-38214-5.2.2.2.1-020"]
def compositeI1 (v i11 i12 i13 : Nat) : List Nat :=
  if 2 ≤ v ∧ v ≤ 4 then [i11, i12, i13] else [i11, i12]

/-- Outside two to four layers `i₁,₃` takes a single value. -/
theorem spRange_i13_absent :
    typeIConfigs.all (fun p => [CodebookMode.mode1, .mode2].all fun mode =>
      (List.range 9).all fun v =>
        pmiIndexCount v == 4 || (spRange p mode v).all (·.c13 == 1)) = true := by decide

/-- With `N₂ = 1` the only value of `i₁,₂` is `0`. -/
@[req "REQ-38214-5.2.2.2.1-028"]
theorem spRange_i12_zero :
    typeIConfigs.all (fun p => p.n2 != 1 ||
      [CodebookMode.mode1, .mode2].all fun mode =>
        (List.range 9).all fun v => (spRange p mode v).all (·.c12 == 1)) = true := by decide

/-! ### Test vectors -/

-- (N1, N2) = (2, 1): L = 32; the second antenna element of `v_{1,0}` is `ζ^4 = e^{jπ/4}`.
example : phaseOrder ⟨2, 1, 4, 1⟩ = 32 ∧ beamExp ⟨2, 1, 4, 1⟩ 1 0 1 0 = 4 := by decide

-- `-φ_1 = -j` on the second polarisation is `ζ^24`.
example : entryExp ⟨2, 1, 4, 1⟩ (.minus 0) 0 0 1 1 0 0 = 24 := by decide

-- `θ_1 φ_1 = e^{j3π/4}` for a 16-port panel: `L = 512`, exponent 192.
example : phaseOrder ⟨4, 2, 4, 4⟩ = 512 ∧ blockExp ⟨4, 2, 4, 4⟩ 3 1 1 = 192 := by decide

end FiveGLean.TS38214.Csi
