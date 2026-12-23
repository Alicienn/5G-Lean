/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiTypeII
import FiveGLean.TS38214.TypeIPrecoder

/-!
# TS 38.214 clause 5.2.2.2.3: Type II precoding matrices and vector group restriction

A column of the Type II precoder combines `L` beams `v_{m₁⁽ⁱ⁾,m₂⁽ⁱ⁾}` per
polarisation, each with a coefficient `p⁽¹⁾ p⁽²⁾ φ`. The main result is that the
selected beams are orthogonal, so the squared norm of a column is `N₁ N₂` times
the sum of the squared coefficient moduli: the normalisation of Table
5.2.2.2.3-5 gives each column unit norm.

The second part is the codebook subset restriction: the four restricted vector
groups encoded in `B₁` and the amplitude limits encoded in `B₂`. The equations
were read on a rendering of the published document (pages 157 to 163).
-/

namespace FiveGLean.TS38214.Csi

/-! ### Beams -/

/-- `n₁⁽ⁱ⁾ = n⁽ⁱ⁾ mod N₁` and `n₂⁽ⁱ⁾ = (n⁽ⁱ⁾ - n₁⁽ⁱ⁾)/N₁`. -/
def splitBeam (n1 n : Nat) : Nat × Nat := (n % n1, (n - n % n1) / n1)

/-- The indices `m₁⁽ⁱ⁾ = O₁ n₁⁽ⁱ⁾ + q₁` and `m₂⁽ⁱ⁾ = O₂ n₂⁽ⁱ⁾ + q₂`. -/
@[req "REQ-38214-5.2.2.2.3-055"]
def typeIIBeam (p : Panel) (q1 q2 n : Nat) : Nat × Nat :=
  (p.o1 * (splitBeam p.n1 n).1 + q1, p.o2 * (splitBeam p.n1 n).2 + q2)

/-- Size of the phase alphabet of `φ_{l,i}`: `1` when the wideband amplitude is
zero, `N_PSK` for all coefficients without subband amplitude, and with subband
amplitude `N_PSK` for the strongest coefficients and `4` for the weakest. -/
def phaseAlphabet (nPsk : Nat) (nonzero subbandAmplitude strong : Bool) : Nat :=
  if !nonzero then 1 else if !subbandAmplitude || strong then nPsk else 4

/-! ### Norm of a column -/

section Norm

variable {K : Type*} [Field K] {ζ : K}

/-- Hermitian inner product of two beams over the antenna elements of one
polarisation. -/
def beamInner (p : Panel) (ζ : K) (x y : Nat × Nat) : K :=
  ∑ a ∈ Finset.range p.n1, ∑ b ∈ Finset.range p.n2,
    ζ⁻¹ ^ beamExp p x.1 x.2 a b * ζ ^ beamExp p y.1 y.2 a b

theorem beamInner_factor (p : Panel) (ζ : K) (x y : Nat × Nat) :
    beamInner p ζ x y =
      (∑ a ∈ Finset.range p.n1,
          (ζ⁻¹ ^ (4 * (p.n2 * p.o2) * x.1) * ζ ^ (4 * (p.n2 * p.o2) * y.1)) ^ a) *
       (∑ b ∈ Finset.range p.n2,
          (ζ⁻¹ ^ (4 * (p.n1 * p.o1) * x.2) * ζ ^ (4 * (p.n1 * p.o1) * y.2)) ^ b) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [beamExp, pow_add, mul_pow, ← pow_mul]
  ring

/-- A beam has squared norm `N₁ N₂`. -/
theorem beamInner_self (p : Panel) {L : Nat} (hζ : IsPrimitiveRoot ζ L) (hL : L ≠ 0)
    (x : Nat × Nat) : beamInner p ζ x x = (p.n1 : K) * p.n2 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hL
  have cancel : ∀ e : Nat, ζ⁻¹ ^ e * ζ ^ e = 1 := by
    intro e
    rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
  rw [beamInner_factor]
  simp only [cancel, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Offsets `o n + q` with different `n < N` are separated. -/
theorem dimSeparated_of_ne {o N n n' q : Nat} (ho : 0 < o) (hn : n < N) (hn' : n' < N)
    (h : n ≠ n') : dimSeparated o N (o * n + q) (o * n' + q) = true := by
  have key : ∀ a b : Nat, a < b → b < N →
      o * b + q - (o * a + q) = o * (b - a) ∧ (b - a) % N = b - a := by
    intro a b hab hb
    refine ⟨?_, Nat.mod_eq_of_lt (by omega)⟩
    rw [Nat.mul_sub]
    omega
  simp only [dimSeparated, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  rcases Nat.lt_or_ge n n' with hlt | hge
  · have hle : o * n + q ≤ o * n' + q :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    obtain ⟨hd, hm⟩ := key n n' hlt hn'
    simp only [hle, ite_true, hd, Nat.mul_mod_right, Nat.mul_div_cancel_left _ ho, hm,
      true_and]
    omega
  · have hlt : n' < n := by omega
    have hle : ¬o * n + q ≤ o * n' + q := by
      have : o * n' < o * n := Nat.mul_lt_mul_of_pos_left hlt ho
      omega
    obtain ⟨hd, hm⟩ := key n' n hlt hn
    simp only [hle, ite_false, hd, Nat.mul_mod_right, Nat.mul_div_cancel_left _ ho, hm,
      true_and]
    omega

/-- Two different selected beams are orthogonal. -/
theorem typeIIBeam_orthogonal (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (q1 q2 : Nat) {n n' : Nat}
    (hn : n < p.n1 * p.n2) (hn' : n' < p.n1 * p.n2) (h : n ≠ n') :
    beamInner p ζ (typeIIBeam p q1 q2 n) (typeIIBeam p q1 q2 n') = 0 := by
  have hn1 : 0 < p.n1 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
  have hL : 0 < phaseOrder p := by
    have h4 : phaseOrder p = quarterTurn p * 4 := by
      simp only [phaseOrder, quarterTurn]
      ring
    omega
  have second : ∀ m : Nat, (m - m % p.n1) / p.n1 = m / p.n1 := by
    intro m
    have : m - m % p.n1 = p.n1 * (m / p.n1) := by
      have := Nat.div_add_mod m p.n1
      omega
    rw [this, Nat.mul_div_cancel_left _ hn1]
  rw [beamInner_factor]
  by_cases h1 : n % p.n1 = n' % p.n1
  · have h2 : n / p.n1 ≠ n' / p.n1 := by
      intro h2
      apply h
      rw [← Nat.div_add_mod n p.n1, ← Nat.div_add_mod n' p.n1, h1, h2]
    have sep := dimSeparated_of_ne (q := q2) ho2
      (Nat.div_lt_of_lt_mul hn) (Nat.div_lt_of_lt_mul hn') h2
    have zero := sum_of_dimSeparated (c := 4 * (p.n1 * p.o1)) (i := 0) hζ hL
      (by simp only [phaseOrder]; ring) sep
    simp only [Nat.zero_add] at zero
    simp only [typeIIBeam, splitBeam, second]
    rw [zero, mul_zero]
  · have sep := dimSeparated_of_ne (q := q1) ho1
      (Nat.mod_lt n hn1) (Nat.mod_lt n' hn1) h1
    have zero := sum_of_dimSeparated (c := 4 * (p.n2 * p.o2)) (i := 0) hζ hL
      (by simp only [phaseOrder]; ring) sep
    simp only [Nat.zero_add] at zero
    simp only [typeIIBeam, splitBeam, second]
    rw [zero, zero_mul]

/-- Squared norm of one column of Table 5.2.2.2.3-5 before normalisation. The
coefficient of beam `i` in polarisation `pol` is `coef (pol * L + i)`, standing
for `p⁽¹⁾ p⁽²⁾ φ`, and `conj` gives its complex conjugate. -/
def typeIIColumnNorm (p : Panel) (ζ : K) (L q1 q2 : Nat) (n : Nat → Nat)
    (coef conj : Nat → K) : K :=
  ∑ pol ∈ Finset.range 2, ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
    conj (pol * L + i) * coef (pol * L + j) *
      beamInner p ζ (typeIIBeam p q1 q2 (n i)) (typeIIBeam p q1 q2 (n j))

/-- With distinct beams the squared norm is `N₁ N₂` times the sum of the squared
moduli of the `2 L` coefficients, so dividing by the square root of this value
normalises the column. -/
theorem typeIIColumnNorm_eq (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (L q1 q2 : Nat)
    (n : Nat → Nat) (coef conj : Nat → K) (hn : ∀ i < L, n i < p.n1 * p.n2)
    (hinj : ∀ i < L, ∀ j < L, n i = n j → i = j) :
    typeIIColumnNorm p ζ L q1 q2 n coef conj =
      (p.n1 : K) * p.n2 *
        ∑ pol ∈ Finset.range 2, ∑ i ∈ Finset.range L,
          conj (pol * L + i) * coef (pol * L + i) := by
  have hL : phaseOrder p ≠ 0 := by
    have h4 : phaseOrder p = quarterTurn p * 4 := by
      simp only [phaseOrder, quarterTurn]
      ring
    omega
  unfold typeIIColumnNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pol _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [Finset.sum_eq_single i]
  · rw [beamInner_self p hζ hL]
    ring
  · intro j hj hji
    have hj' := Finset.mem_range.1 hj
    have hne : n i ≠ n j := fun e => hji (hinj i hi' j hj' e).symm
    rw [typeIIBeam_orthogonal p hζ ho1 ho2 hq q1 q2 (hn i hi') (hn j hj') hne, mul_zero]
  · exact fun h => absurd hi h

end Norm

/-- Table 5.2.2.2.3-5 is defined for one and two layers; the two columns of
`W^(2)` are independent columns `W¹` and `W²`, scaled by `1/√2`. -/
def typeIILayers (v : Nat) : Option (List Nat) :=
  if v = 1 then some [1] else if v = 2 then some [1, 2] else none

/-! ### Vector group restriction -/

/-- The four restricted group indices `g⁽ᵏ⁾`: `0` to `3` when `N₂ = 1`, else
decoded from `β₁` with the combinatorial algorithm over the `O₁ O₂` groups. -/
def restrictedGroups (p : Panel) (beta1 : Nat) : List Nat :=
  if p.n2 = 1 then [0, 1, 2, 3] else combDecode (p.o1 * p.o2) 4 beta1

/-- `(r₁, r₂)` of a group index `g = O₁ r₂ + r₁`. -/
def groupCoords (o1 g : Nat) : Nat × Nat := (g % o1, g / o1)

theorem groupCoords_index (o1 g : Nat) :
    o1 * (groupCoords o1 g).2 + (groupCoords o1 g).1 = g := by
  simp only [groupCoords, Nat.div_add_mod]

/-- The group indices increase with `k` for every value of `β₁`, when `N₂ > 1`
(`O₁ = O₂ = 4`). -/
@[req "REQ-38214-5.2.2.2.3-067"]
theorem restrictedGroups_increasing (p : Panel) (h2 : p.n2 ≠ 1) (ho1 : p.o1 = 4)
    (ho2 : p.o2 = 4) (beta1 : Nat) (h : beta1 < comb 16 4) :
    incrBelow 16 (restrictedGroups p beta1) = true := by
  have all := combDecode_encode_typeII
  rw [List.all_eq_true] at all
  have h16 := all 16 (by simp)
  rw [List.all_eq_true] at h16
  have h4 := h16 4 (by simp)
  simp only [decide_eq_true_eq] at h4
  have rt := h4 (by omega)
  rw [roundtripOk, List.all_eq_true] at rt
  have := rt beta1 (List.mem_range.2 h)
  simp only [Bool.and_eq_true] at this
  rw [restrictedGroups]
  simp only [h2, ite_false, ho1, ho2]
  exact this.1.2

/-- The `O₁ O₂ = 16` choose 4 values of `β₁` fit in the 11 bits of `B₁`. -/
theorem beta1_bits : comb 16 4 = 1820 ∧ comb 16 4 ≤ 2 ^ 11 := by decide

/-- Vector group `G(r₁, r₂)`: the `(l, m)` of the vectors
`v_{N₁r₁+x₁, N₂r₂+x₂}`. -/
@[req "REQ-38214-5.2.2.2.3-064"]
def vectorGroup (p : Panel) (r1 r2 : Nat) : List (Nat × Nat) :=
  (List.range p.n1).flatMap fun x1 =>
    (List.range p.n2).map fun x2 => (p.n1 * r1 + x1, p.n2 * r2 + x2)

/-- A vector `(l, m)` lies in the group `(l / N₁, m / N₂)`. -/
theorem mem_vectorGroup (p : Panel) (h1 : 0 < p.n1) (h2 : 0 < p.n2) (l m : Nat) :
    (l, m) ∈ vectorGroup p (l / p.n1) (m / p.n2) := by
  simp only [vectorGroup, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨l % p.n1, Nat.mod_lt _ h1, m % p.n2, Nat.mod_lt _ h2, Nat.div_add_mod _ _,
    Nat.div_add_mod _ _⟩

/-- The bitmap `B = B₁ B₂`: `B₁` has 11 bits, or none when `N₂ = 1`; `B₂`
concatenates four sequences of `2 N₁ N₂` bits, one per restricted group. -/
def typeIIRestrictionLength (p : Panel) : Nat :=
  (if p.n2 = 1 then 0 else 11) + 4 * (2 * p.n1 * p.n2)

/-- Maximum squared amplitude `(p⁽¹⁾)²`, as `(numerator, denominator)`, of a
vector with the two restriction bits `bits` (Table 5.2.2.2.3-6). -/
def maxAmplitudeSq : Fin 4 → Nat × Nat
  | 0 => (0, 1)
  | 1 => (1, 4)
  | 2 => (1, 2)
  | 3 => (1, 1)

/-- Vectors outside the four groups are not restricted. -/
@[req "REQ-38214-5.2.2.2.3-068"]
def vectorLimitSq (restricted : List Nat) (g : Nat) (bits : Fin 4) : Nat × Nat :=
  if restricted.contains g then maxAmplitudeSq bits else (1, 1)

theorem vectorLimitSq_unrestricted (r : List Nat) (g : Nat) (b : Fin 4) (h : g ∉ r) :
    vectorLimitSq r g b = (1, 1) := by
  simp [vectorLimitSq, h]

/-- Without `amplitudeSubsetRestriction = 'supported'` the bit pairs `01` and
`10` are not configured. -/
@[req "REQ-38214-5.2.2.2.3-078" "REQ-38214-5.2.2.2.5-283"]
def amplitudeBitsOk (supported : Bool) (bits : Fin 4) : Bool :=
  supported || bits == 0 || bits == 3

/-! ### Test vectors -/

-- (N1, N2) = (4, 2), n = 6: n1 = 2, n2 = 1, so m1 = 4·2 + 1 and m2 = 4·1 + 3.
example : typeIIBeam ⟨4, 2, 4, 4⟩ 1 3 6 = (9, 7) := by decide

-- β1 = 0 restricts the groups 12 to 15; the largest β1 restricts the groups 0 to 3.
example : restrictedGroups ⟨4, 2, 4, 4⟩ 0 = [12, 13, 14, 15] ∧
    restrictedGroups ⟨4, 2, 4, 4⟩ 1819 = [0, 1, 2, 3] := by decide +kernel

/-- The elements of `n₁` and `n₂` found from `i₁,₂`, as pairs `(n₁⁽ⁱ⁾, n₂⁽ⁱ⁾)`: the indices
`n⁽ⁱ⁾` of the combinatorial algorithm split into the two antenna dimensions. -/
@[req "REQ-38214-5.2.2.2.3-018" "REQ-38214-5.2.2.2.5-218"]
def typeIIBeamsOfI12 (p : Panel) (L i12 : Nat) : List (Nat × Nat) :=
  (combDecode (p.n1 * p.n2) L i12).map (splitBeam p.n1)

/-- `i₁,₂` found from known `n₁` and `n₂`: with `n⁽ⁱ⁾ = N₁ n₂⁽ⁱ⁾ + n₁⁽ⁱ⁾` increasing in `i`
(`none` for another order). -/
@[req "REQ-38214-5.2.2.2.3-021" "REQ-38214-5.2.2.2.3-022"]
def typeIIi12 (p : Panel) (beams : List (Nat × Nat)) : Option Nat :=
  let ns := beams.map fun b => p.n1 * b.2 + b.1
  if ns.Pairwise (· < ·) then some (combEncode (p.n1 * p.n2) ns.length ns) else none

/-- Every index of the combinatorial algorithm is below `N`. -/
theorem combDecode_le (N L idx : Nat) : ∀ n ∈ combDecode N L idx, n ≤ N - 1 := by
  unfold combDecode
  suffices h : ∀ (is : List Nat) (acc : List Nat × Nat), (∀ n ∈ acc.1, n ≤ N - 1) →
      ∀ n ∈ (is.foldl (fun (acc : List Nat × Nat) i =>
        let x := largestX (L - 1 - i) (N - 1 - i) (L - i) (idx - acc.2)
        (acc.1 ++ [N - 1 - x], acc.2 + comb x (L - i))) acc).1, n ≤ N - 1 from
    h _ ([], 0) (by simp)
  intro is
  induction is with
  | nil => intro acc h; simpa using h
  | cons i is ih =>
    intro acc h
    apply ih
    intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact h n hn
    · rw [List.mem_singleton.1 hn]
      exact Nat.sub_le _ _

/-- With `N₂ = 1`, `q₂` has the single value `0` and every `n₂⁽ⁱ⁾` is `0`, so neither is
reported. -/
@[req "REQ-38214-5.2.2.2.3-024"]
theorem typeII_n2_one (p : Panel) (hp : p ∈ typeIConfigs) (h : p.n2 = 1) (hn : 0 < p.n1)
    (L i12 : Nat) : p.o2 = 1 ∧ ∀ b ∈ typeIIBeamsOfI12 p L i12, b.2 = 0 := by
  constructor
  · have all := typeIConfigs_o2
    rw [List.all_eq_true] at all
    have := all p hp
    simp [h] at this
    exact this.2
  · intro b hb
    obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hb
    have hle := combDecode_le (p.n1 * p.n2) L i12 n hn'
    rw [h, Nat.mul_one] at hle
    have hlt : n < p.n1 := by omega
    simp [splitBeam, Nat.mod_eq_of_lt hlt]

/-- `(N₁, N₂) = (2, 1)`: `n₁ = [0, 1]`, `n₂ = [0, 0]` and `i₁,₂` has a single value. -/
@[req "REQ-38214-5.2.2.2.3-025"]
theorem typeII_forced_two_one : i12Count ⟨2, 1, 4, 1⟩ 2 = 1 ∧
    typeIIBeamsOfI12 ⟨2, 1, 4, 1⟩ 2 0 = [(0, 0), (1, 0)] := by decide

/-- `(N₁, N₂) = (4, 1)`, `L = 4`: `n₁ = [0, 1, 2, 3]`, `n₂ = [0, 0, 0, 0]` and `i₁,₂` has a
single value. -/
@[req "REQ-38214-5.2.2.2.3-026"]
theorem typeII_forced_four_one : i12Count ⟨4, 1, 4, 1⟩ 4 = 1 ∧
    typeIIBeamsOfI12 ⟨4, 1, 4, 1⟩ 4 0 = [(0, 0), (1, 0), (2, 0), (3, 0)] := by decide

/-- `(N₁, N₂) = (2, 2)`, `L = 4`: `n₁ = [0, 1, 0, 1]`, `n₂ = [0, 0, 1, 1]` and `i₁,₂` has a
single value. -/
@[req "REQ-38214-5.2.2.2.3-027"]
theorem typeII_forced_two_two : i12Count ⟨2, 2, 4, 4⟩ 4 = 1 ∧
    typeIIBeamsOfI12 ⟨2, 2, 4, 4⟩ 4 0 = [(0, 0), (1, 0), (0, 1), (1, 1)] := by decide

/-- The four restricted vector groups of `β₁` with their coordinates: the group indices
`g⁽ᵏ⁾ = O₁ r₂⁽ᵏ⁾ + r₁⁽ᵏ⁾` and the indicators `(r₁⁽ᵏ⁾, r₂⁽ᵏ⁾)`. -/
@[req "REQ-38214-5.2.2.2.3-066" "REQ-38214-5.2.2.2.3-072"]
def restrictedGroupCoords (p : Panel) (beta1 : Nat) : List (Nat × Nat × Nat) :=
  (restrictedGroups p beta1).map fun g => (g, groupCoords p.o1 g)

/-- The `w` low bits of `n`, most significant first. -/
def bitsMsbFirst (w n : Nat) : List Bool := (List.range w).reverse.map n.testBit

/-- The group indices and the bits `B₁` for the restricted groups `g⁽ᵏ⁾`: with `N₂ = 1` the
groups are `0..3` and `B₁` is empty, otherwise `B₁` holds the 11 bits of
`β₁ = Σₖ C(O₁O₂-1-g⁽ᵏ⁾, 4-k)`. -/
@[req "REQ-38214-5.2.2.2.3-069" "REQ-38214-5.2.2.2.3-070"]
def restrictionGroupsAndB1 (p : Panel) (groups : List Nat) : List Nat × List Bool :=
  if p.n2 = 1 then ([0, 1, 2, 3], [])
  else (groups, bitsMsbFirst 11 (combEncode (p.o1 * p.o2) 4 groups))

/-- `B₂ = B₂⁽⁰⁾ B₂⁽¹⁾ B₂⁽²⁾ B₂⁽³⁾`. -/
@[req "REQ-38214-5.2.2.2.3-075"]
def typeIIB2 (blocks : Fin 4 → List Bool) : List Bool :=
  blocks 0 ++ blocks 1 ++ blocks 2 ++ blocks 3

/-- The bitmap `n1-n2-codebookSubsetRestriction`: `B = B₁ B₂`. -/
@[req "REQ-38214-5.2.2.2.3-063" "REQ-38214-5.2.2.2.5-279"]
def typeIIRestrictionBitmap (p : Panel) (groups : List Nat) (blocks : Fin 4 → List Bool) :
    List Bool :=
  (restrictionGroupsAndB1 p groups).2 ++ typeIIB2 blocks

/-- `B₂⁽ᵏ⁾ = b₂⁽ᵏ,²ᴺ¹ᴺ²⁻¹⁾ … b₂⁽ᵏ,⁰⁾`, from the bits `b i` of group `k`. -/
@[req "REQ-38214-5.2.2.2.3-076"]
def typeIIB2Block (p : Panel) (b : Nat → Bool) : List Bool :=
  (List.range (2 * p.n1 * p.n2)).reverse.map b

/-- The maximum amplitude (squared) of the vector `(x₁, x₂)` of a restricted group, read from the
bits `2(N₁x₂+x₁)+1` and `2(N₁x₂+x₁)` of the group. -/
@[req "REQ-38214-5.2.2.2.3-077"]
def vectorMaxAmplitudeSq (p : Panel) (b : Nat → Bool) (x1 x2 : Nat) : Nat × Nat :=
  let i := 2 * (p.n1 * x2 + x1)
  maxAmplitudeSq ⟨(2 * (b (i + 1)).toNat + (b i).toNat) % 4, Nat.mod_lt _ (by decide)⟩

end FiveGLean.TS38214.Csi
