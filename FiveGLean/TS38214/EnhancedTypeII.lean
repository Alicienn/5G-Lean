/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.TypeIIPortSelection

/-!
# TS 38.214 clauses 5.2.2.2.5, 5.2.2.2.5a and 5.2.2.2.6: enhanced Type II codebooks

* the two index windows of the frequency basis for `N₃ > 19`;
* the columns of the precoding matrices, whose division by `√(N₁ N₂ γ)` (or
  `√γ` for port selection) and by `√υ` gives unit total power;
* the average amplitude restriction;
* the configurations of the refined codebook for 48, 64 and 128 ports;
* the enhanced port selection parameters.

The equations and tables were read on a rendering of the published document
(pages 143 and 171 to 176).
-/

namespace FiveGLean.TS38214.Csi

/-! ### Supported configurations -/

/-- The panel of `typeII-r16`: a supported `(N₁, N₂)` with `2 N₁ N₂` CSI-RS
ports. -/
@[req "REQ-38214-5.2.2.2.5-001" "REQ-38214-5.2.2.2.5-002" "REQ-38214-5.2.2.2.5-003"
  "REQ-38214-5.2.2.2.5-004"]
def eSupportedPanel (ports n1 n2 : Nat) : Option Panel := typeIPanel? ports n1 n2

theorem eSupportedPanel_ports {ports n1 n2 : Nat} {p : Panel}
    (h : eSupportedPanel ports n1 n2 = some p) : ports = 2 * p.n1 * p.n2 := by
  have := List.find?_some h
  simp only [Panel.ports, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.symm

/-- `typeII-RI-Restriction`: rank `υ ≤ 4` may be reported only if the bit
`r_{υ-1}` is one. -/
@[req "REQ-38214-5.2.2.2.5-026" "REQ-38214-5.2.2.2.5-027" "REQ-38214-5.2.2.2.5-301"
  "REQ-38214-5.2.2.2.5-302"]
def eRankAllowed (r : Fin 16) (v : Nat) : Bool :=
  decide (1 ≤ v ∧ v ≤ 4) && r.val.testBit (v - 1)

theorem eRankAllowed_le {r : Fin 16} {v : Nat} (h : eRankAllowed r v = true) : v ≤ 4 := by
  simp only [eRankAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-! ### Frequency basis for `N₃ > 19` -/

/-- Index `n₃` of the reported value `n` in `{0,…,2M-1}`: the part of the window
that starts at `M_initial < 0` wraps to the end of the `N₃` indices. -/
@[req "REQ-38214-5.2.2.2.5-232" "REQ-38214-5.2.2.2.5-233" "REQ-38214-5.2.2.2.5-235"]
def n3Offset (N3 M : Nat) (minit : Int) (n : Nat) : Nat :=
  if (n : Int) ≤ minit + 2 * M - 1 then n else n + (N3 - 2 * M)

/-- The inverse map used by the UE to build `i₁,₆,l`; `none` outside the window. -/
def n3Reported (N3 M : Nat) (minit : Int) (n3 : Nat) : Option Nat :=
  if (n3 : Int) ≤ minit + 2 * M - 1 then some n3
  else if minit + N3 - 1 < (n3 : Int) then some (n3 - (N3 - 2 * M))
  else none

@[req "REQ-38214-5.2.2.2.5-251" "REQ-38214-5.2.2.2.5-252"]
theorem n3Reported_offset {N3 M n : Nat} {minit : Int} (hN : 2 * M ≤ N3) :
    n3Reported N3 M minit (n3Offset N3 M minit n) = some n := by
  unfold n3Offset n3Reported
  by_cases h : (n : Int) ≤ minit + 2 * M - 1
  · simp [h]
  · have h1 : ¬ ((n + (N3 - 2 * M) : Nat) : Int) ≤ minit + 2 * M - 1 := by omega
    have h2 : minit + N3 - 1 < ((n + (N3 - 2 * M) : Nat) : Int) := by omega
    simp only [h, ite_false, h1, h2, ite_true, Nat.add_sub_cancel]

/-- The decoded index lies in the window `(M_initial + i) mod N₃`, `i < 2M`. -/
theorem n3Offset_window {N3 M n : Nat} {minit : Int} (hN : 2 * M ≤ N3) (hn : n < 2 * M)
    (h0 : minit ≤ 0) (h1 : -(2 * (M : Int)) + 1 ≤ minit) :
    ∃ i : Nat, i < 2 * M ∧ (n3Offset N3 M minit n : Int) = (minit + i) % N3 := by
  unfold n3Offset
  by_cases h : (n : Int) ≤ minit + 2 * M - 1
  · refine ⟨((n : Int) - minit).toNat, by omega, ?_⟩
    have e : minit + (((n : Int) - minit).toNat : Int) = n := by omega
    rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
    simp [h]
  · refine ⟨((n : Int) - 2 * M - minit).toNat, by omega, ?_⟩
    have e : minit + (((n : Int) - 2 * M - minit).toNat : Int) = (n : Int) - 2 * M := by
      omega
    rw [e, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [h, ite_false]
    omega

/-- The map keeps the order, so `n₃⁽ᶠ⁾` still increases with `f`. -/
theorem n3Offset_strictMono (N3 M : Nat) (minit : Int) :
    StrictMono (n3Offset N3 M minit) := by
  intro a b hab
  unfold n3Offset
  split <;> split <;> omega

/-! ### Precoding matrices -/

section Precoder

variable {K : Type*} [Field K] {ζ : K}

/-- The frequency domain sum of coefficient `k` (beam and polarisation) at one
precoding index: coefficients with `k⁽³⁾ = 0` contribute zero. -/
@[req "REQ-38214-5.2.2.2.5-276" "REQ-38214-5.2.2.2.6-105" "REQ-38214-5.2.2.2.7-200"]
def eSum (M : Nat) (k3 : Nat → Nat → Bool) (y : Nat → K) (p2 φ : Nat → Nat → K)
    (k : Nat) : K :=
  ∑ f ∈ Finset.range M, y f * (if k3 k f then p2 k f * φ k f else 0)

/-- `γ = ∑_{i<2L} (p⁽¹⁾_{⌊i/L⌋})² |∑_f y p⁽²⁾ φ|²`, where `s` is the frequency
sum and `sc` its complex conjugate. -/
def eGamma (L : Nat) (p1 s sc : Nat → K) : K :=
  ∑ k ∈ Finset.range (2 * L), p1 (k / L) ^ 2 * (sc k * s k)

/-- The sum over both polarisations and `L` beams is the sum over `2 L`
coefficients. -/
theorem sum_polarisations (L : Nat) (p1 s sc : Nat → K) :
    ∑ pol ∈ Finset.range 2, ∑ i ∈ Finset.range L,
        (p1 ((pol * L + i) / L) * sc (pol * L + i)) *
          (p1 ((pol * L + i) / L) * s (pol * L + i)) =
      eGamma L p1 s sc := by
  unfold eGamma
  rw [two_mul, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.zero_mul, Nat.zero_add]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.one_mul]
    ring

/-- With distinct beams a column of `typeII-r16` has squared norm `N₁ N₂ γ`
before the division by `√(N₁ N₂ γ)`. -/
@[req "REQ-38214-5.2.2.2.5-270" "REQ-38214-5.2.2.2.5-271" "REQ-38214-5.2.2.2.5-272"
  "REQ-38214-5.2.2.2.5-274"]
theorem eColumnNorm_eq (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (L q1 q2 : Nat)
    (n : Nat → Nat) (p1 s sc : Nat → K) (hn : ∀ i < L, n i < p.n1 * p.n2)
    (hinj : ∀ i < L, ∀ j < L, n i = n j → i = j) :
    typeIIColumnNorm p ζ L q1 q2 n (fun k => p1 (k / L) * s k)
        (fun k => p1 (k / L) * sc k) =
      (p.n1 : K) * p.n2 * eGamma L p1 s sc := by
  rw [typeIIColumnNorm_eq p hζ ho1 ho2 hq L q1 q2 n _ _ hn hinj, sum_polarisations]

/-- `υ` columns of unit norm, each scaled by `1/√υ`, carry unit total power. -/
theorem layers_power (v : Nat) (hv : (v : K) ≠ 0) (norm γ : Nat → K)
    (hγ : ∀ l < v, γ l ≠ 0) (h : ∀ l < v, norm l = γ l) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ * ((γ l)⁻¹ * norm l) = 1 := by
  have e : ∀ l ∈ Finset.range v, (v : K)⁻¹ * ((γ l)⁻¹ * norm l) = (v : K)⁻¹ := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    rw [h l hl', inv_mul_cancel₀ (hγ l hl'), mul_one]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_inv_cancel₀ hv]

/-- The precoding matrices of `typeII-r16` for `υ` layers have unit total power. -/
@[req "REQ-38214-5.2.2.2.5-267" "REQ-38214-5.2.2.2.5-268" "REQ-38214-5.2.2.2.5-269"]
theorem eCodebook_power (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (L q1 q2 v : Nat)
    (hv : (v : K) ≠ 0) (hN : (p.n1 : K) * p.n2 ≠ 0)
    (n : Nat → Nat) (p1 s sc : Nat → Nat → K) (hn : ∀ i < L, n i < p.n1 * p.n2)
    (hinj : ∀ i < L, ∀ j < L, n i = n j → i = j)
    (hγ : ∀ l < v, eGamma L (p1 l) (s l) (sc l) ≠ 0) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ *
        (((p.n1 : K) * p.n2 * eGamma L (p1 l) (s l) (sc l))⁻¹ *
          typeIIColumnNorm p ζ L q1 q2 n (fun k => p1 l (k / L) * s l k)
            (fun k => p1 l (k / L) * sc l k)) = 1 :=
  layers_power v hv _ _ (fun l hl => mul_ne_zero hN (hγ l hl))
    (fun l _ => eColumnNorm_eq p hζ ho1 ho2 hq L q1 q2 n (p1 l) (s l) (sc l) hn hinj)

/-- A column of the enhanced port selection codebook has squared norm `γ` before
the division by `√γ`. -/
@[req "REQ-38214-5.2.2.2.6-099" "REQ-38214-5.2.2.2.6-100" "REQ-38214-5.2.2.2.6-101"
  "REQ-38214-5.2.2.2.6-103"]
theorem ePsColumnNorm_eq {half L : Nat} (hL : L ≤ half) (d i11 : Nat)
    (p1 s sc : Nat → K) :
    portColumnNorm half L d i11 (fun k => p1 (k / L) * s k) (fun k => p1 (k / L) * sc k) =
      eGamma L p1 s sc := by
  rw [portColumnNorm_eq hL, sum_polarisations]

/-- The precoding matrices of the enhanced port selection codebook for `υ` layers
have unit total power. -/
@[req "REQ-38214-5.2.2.2.6-096" "REQ-38214-5.2.2.2.6-097" "REQ-38214-5.2.2.2.6-098"]
theorem ePsCodebook_power {half L : Nat} (hL : L ≤ half) (d i11 v : Nat)
    (hv : (v : K) ≠ 0) (p1 s sc : Nat → Nat → K)
    (hγ : ∀ l < v, eGamma L (p1 l) (s l) (sc l) ≠ 0) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ *
        ((eGamma L (p1 l) (s l) (sc l))⁻¹ *
          portColumnNorm half L d i11 (fun k => p1 l (k / L) * s l k)
            (fun k => p1 l (k / L) * sc l k)) = 1 :=
  layers_power v hv _ _ hγ (fun l _ => ePsColumnNorm_eq hL d i11 (p1 l) (s l) (sc l))

end Precoder

/-! ### Codebook subset restriction of `typeII-r16` -/

/-- The bitmap `B = B₁ B₂` and the groups `g⁽ᵏ⁾` are those of clause 5.2.2.2.3. -/
@[req "REQ-38214-5.2.2.2.5-279"]
def eRestrictionLength (p : Panel) : Nat := typeIIRestrictionLength p

/-- Position of the two bits of the vector `(x₁, x₂)` of a group. -/
def eRestrictionIndex (n1 x1 x2 : Nat) : Nat := 2 * (n1 * x2 + x1)

/-- The bit pair `b₂^(k, 2(N₁x₂+x₁)+1) b₂^(k, 2(N₁x₂+x₁))` of a vector. -/
@[req "REQ-38214-5.2.2.2.5-280" "REQ-38214-5.2.2.2.5-286"]
def eRestrictionPair (b : Nat → Bool) (n1 x1 x2 : Nat) : Fin 4 :=
  ⟨2 * (b (eRestrictionIndex n1 x1 x2 + 1)).toNat + (b (eRestrictionIndex n1 x1 x2)).toNat, by
    have h1 := Bool.toNat_le (b (eRestrictionIndex n1 x1 x2 + 1))
    have h0 := Bool.toNat_le (b (eRestrictionIndex n1 x1 x2))
    omega⟩

/-- Both bits of every vector lie within the `2 N₁ N₂` bits of the group. -/
theorem eRestrictionIndex_lt {n1 n2 x1 x2 : Nat} (h1 : x1 < n1) (h2 : x2 < n2) :
    eRestrictionIndex n1 x1 x2 + 1 < 2 * n1 * n2 := by
  have h : n1 * (x2 + 1) ≤ n1 * n2 := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [eRestrictionIndex, Nat.mul_assoc]
  omega

/-- Different vectors use different bits. -/
theorem eRestrictionIndex_inj {n1 x1 x2 y1 y2 : Nat} (hx : x1 < n1) (hy : y1 < n1)
    (h : eRestrictionIndex n1 x1 x2 = eRestrictionIndex n1 y1 y2) : x1 = y1 ∧ x2 = y2 := by
  have e : x1 + n1 * x2 = y1 + n1 * y2 := by
    unfold eRestrictionIndex at h
    omega
  have hm := congrArg (· % n1) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
  subst hm
  have : n1 * x2 = n1 * y2 := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) this⟩

/-- Table 5.2.2.2.5-6: the squared maximum average amplitudes. -/
@[req "REQ-38214-5.2.2.2.5-284" "REQ-38214-5.2.2.2.5-289" "REQ-38214-5.2.2.2.5-290"]
theorem eAmplitudeTable :
    [maxAmplitudeSq 0, maxAmplitudeSq 1, maxAmplitudeSq 2, maxAmplitudeSq 3] =
      [(0, 1), (1, 4), (1, 2), (1, 1)] := rfl

/-- `√(∑ k⁽³⁾ (p⁽¹⁾ p⁽²⁾)² / ∑ k⁽³⁾) ≤ γ`, squared: `p2sq` lists `(p⁽²⁾)²` of the
coefficients with `k⁽³⁾ = 1`. -/
@[req "REQ-38214-5.2.2.2.5-281" "REQ-38214-5.2.2.2.5-282"]
def eAvgAmplitudeOk (gsq p1sq : ℚ) (p2sq : List ℚ) : Bool :=
  decide ((p2sq.map (p1sq * ·)).sum ≤ gsq * p2sq.length)

/-- It suffices that every coefficient respects the limit. -/
theorem eAvgAmplitudeOk_of_forall (gsq p1sq : ℚ) (p2sq : List ℚ)
    (h : ∀ x ∈ p2sq, p1sq * x ≤ gsq) : eAvgAmplitudeOk gsq p1sq p2sq = true := by
  unfold eAvgAmplitudeOk
  rw [decide_eq_true_eq]
  induction p2sq with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    linarith

/-- With the limit zero (bits `00`) no coefficient of the vector may be reported. -/
theorem eAvgAmplitudeOk_zero (p1sq : ℚ) (p2sq : List ℚ) (h1 : 0 < p1sq)
    (h2 : ∀ x ∈ p2sq, 0 < x) (h : eAvgAmplitudeOk 0 p1sq p2sq = true) : p2sq = [] := by
  unfold eAvgAmplitudeOk at h
  rw [decide_eq_true_eq, zero_mul] at h
  cases p2sq with
  | nil => rfl
  | cons a l =>
    have ha : 0 < p1sq * a := mul_pos h1 (h2 a (List.mem_cons_self ..))
    have hl : 0 ≤ (l.map (p1sq * ·)).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (mul_pos h1 (h2 x (List.mem_cons_of_mem _ hx))).le
    simp only [List.map_cons, List.sum_cons] at h
    linarith

/-- Without `amplitudeSubsetRestriction-r16 = 'supported'` the pairs `01` and `10`
are not configured. -/
@[req "REQ-38214-5.2.2.2.5-283"]
def eAmplitudeBitsOk (supported : Bool) (bits : Fin 4) : Bool :=
  amplitudeBitsOk supported bits

/-! ### Refined codebooks for 48, 64 and 128 ports -/

/-- Table 5.2.2.2.1a-1: the supported `(N₁, N₂)`, with `O₁ = O₂ = 4`. -/
@[req "REQ-38214-5.2.2.2.5-292" "REQ-38214-5.2.2.2.5-293" "REQ-38214-5.2.2.2.1-151"
  "REQ-38214-5.2.2.2.1-152"]
def r19Configs : List (Nat × Panel) :=
  [(48, ⟨8, 3, 4, 4⟩), (48, ⟨6, 4, 4, 4⟩), (64, ⟨16, 2, 4, 4⟩), (64, ⟨8, 4, 4, 4⟩),
   (128, ⟨16, 4, 4, 4⟩), (128, ⟨8, 8, 4, 4⟩)]

/-- The number of CSI-RS ports is `2 N₁ N₂`. -/
@[req "REQ-38214-5.2.2.2.5-294" "REQ-38214-5.2.2.2.1-153" "REQ-38214-5.2.2.2.1-154"]
theorem r19Configs_ports : r19Configs.all (fun c => c.1 == c.2.ports) = true := by decide

/-- The refined codebooks apply to 48, 64 and 128 ports. -/
@[req "REQ-38214-5.2.2.2.1-150" "REQ-38214-5.2.2.2.5-291"]
theorem r19Configs_portCounts :
    r19Configs.all (fun c => [48, 64, 128].contains c.1) = true := by decide

/-- `paramCombination-r19` uses the mapping of Table 5.2.2.2.5-1. -/
@[req "REQ-38214-5.2.2.2.5-296"]
def paramCombR19 (k : Nat) : Option EParams := paramCombR16 k

/-- Some `r_i = 1` with `i > 1`: a rank above 2 is allowed. -/
def rankAbove2 (r : Fin 16) : Bool := r.val.testBit 2 || r.val.testBit 3

/-- `paramCombination-r19` is not 7 or 8 when a rank above 2 is allowed, nor when
`R = 2`. -/
@[req "REQ-38214-5.2.2.2.5-297" "REQ-38214-5.2.2.2.5-298" "REQ-38214-5.2.2.2.5-299"]
def paramCombR19Allowed (k R : Nat) (r : Fin 16) : Bool :=
  (paramCombR19 k).isSome && paramCombRankOk k R (rankAbove2 r)

/-- Table 5.2.2.2.5a-1: the supported `(X₁, X₂)` of the codebook subset
restriction. -/
@[req "REQ-38214-5.2.2.2.5-305" "REQ-38214-5.2.2.2.5-309"]
def cbsrGroupSizes (n1 n2 : Nat) : List (Nat × Nat) :=
  if n1 = 8 ∧ n2 = 3 then [(1, 1), (2, 1), (4, 1)]
  else if n1 = 6 ∧ n2 = 4 then [(1, 1), (2, 1), (2, 2)]
  else if (n1 = 16 ∧ n2 = 2) ∨ (n1 = 8 ∧ n2 = 4) ∨ (n1 = 16 ∧ n2 = 4) ∨ (n1 = 8 ∧ n2 = 8)
    then [(1, 1), (2, 1), (2, 2), (4, 1), (4, 2)]
  else []

/-- Every supported group size divides the panel, so the groups tile it. -/
theorem cbsrGroupSizes_dvd :
    r19Configs.all (fun c => (cbsrGroupSizes c.2.n1 c.2.n2).all fun x =>
      c.2.n1 % x.1 == 0 && c.2.n2 % x.2 == 0) = true := by decide

/-- `A_c = N₁ N₂ / (X₁ X₂)` bits in `typeII-CodebookSubsetRestriction-r19`. -/
@[req "REQ-38214-5.2.2.2.5-304"]
def r19CbsrLength (n1 n2 x1 x2 : Nat) : Nat := n1 * n2 / (x1 * x2)

/-- The bit of vector group `G_a(a₁, a₂)` is `a_{(N₂/X₂) a₁ + a₂}`; it lies within
the `A_c` bits. -/
theorem r19CbsrBit_lt {n1 n2 x1 x2 a1 a2 : Nat} (hx1 : 0 < x1) (hx2 : 0 < x2)
    (h1 : x1 ∣ n1) (h2 : x2 ∣ n2) (ha1 : a1 < n1 / x1) (ha2 : a2 < n2 / x2) :
    n2 / x2 * a1 + a2 < r19CbsrLength n1 n2 x1 x2 := by
  obtain ⟨c1, rfl⟩ := h1
  obtain ⟨c2, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left _ hx1] at ha1
  rw [Nat.mul_div_cancel_left _ hx2] at ha2 ⊢
  have e : r19CbsrLength (x1 * c1) (x2 * c2) x1 x2 = c2 * c1 := by
    unfold r19CbsrLength
    rw [Nat.mul_mul_mul_comm, Nat.mul_div_cancel_left _ (Nat.mul_pos hx1 hx2), Nat.mul_comm]
  rw [e]
  have h : c2 * (a1 + 1) ≤ c2 * c1 := Nat.mul_le_mul_left _ ha1
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-! ### Enhanced port selection -/

/-- The ports of `typeII-PortSelection-r16`, those of clause 5.2.2.2.4. -/
@[req "REQ-38214-5.2.2.2.6-001" "REQ-38214-5.2.2.2.6-002"]
def ePsPortsValid (ports : Nat) : Bool := [4, 8, 12, 16, 24, 32].contains ports

/-- `portSelectionSamplingSize-r16`: `d ∈ {1,2,3,4}` and `d ≤ L`. -/
@[req "REQ-38214-5.2.2.2.6-003"]
def ePsSamplingValid (d L : Nat) : Bool := decide (1 ≤ d ∧ d ≤ 4 ∧ d ≤ L)

/-- Table 5.2.2.2.6-1: `paramCombination-r16 ∈ {1,…,6}`. -/
@[req "REQ-38214-5.2.2.2.6-004" "REQ-38214-5.2.2.2.6-005"]
def paramCombPs (k : Nat) : Option EParams := if k ≤ 6 then paramCombR16 k else none

/-- `typeII-PortSelectionRI-Restriction-r16`: the bit `r_{υ-1}` allows rank `υ`,
up to 4. -/
@[req "REQ-38214-5.2.2.2.6-009" "REQ-38214-5.2.2.2.6-010" "REQ-38214-5.2.2.2.6-012"
  "REQ-38214-5.2.2.2.6-013"]
def ePsRankAllowed (r : Fin 16) (v : Nat) : Bool := eRankAllowed r v

/-- The `L` ports selected by `i₁,₁` in each polarisation are distinct, so the
`2 L` ports are. -/
@[req "REQ-38214-5.2.2.2.6-084" "REQ-38214-5.2.2.2.6-091"]
theorem ePsPorts_nodup {half L : Nat} (hL : L ≤ half) (d i11 : Nat) :
    ((List.range L).map (selectedPort half d i11)).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
  exact selectedPort_injective (lt_of_lt_of_le (List.mem_range.1 hi) hL)
    (lt_of_lt_of_le (List.mem_range.1 hj) hL) h

/-! ### Test vectors -/

-- N₃ = 24, M = 4, M_initial = -3: the window is {21, 22, 23, 0, 1, 2, 3, 4}.
#guard (List.range 8).map (n3Offset 24 4 (-3)) == [0, 1, 2, 3, 4, 21, 22, 23]
#guard (List.range 8).all fun n => n3Reported 24 4 (-3) (n3Offset 24 4 (-3) n) == some n
#guard n3Reported 24 4 (-3) 10 == none
#guard paramCombPs 5 == some ⟨4, (1, 4), some (1, 4), (3, 4)⟩
#guard paramCombPs 7 == none
#guard r19CbsrLength 16 4 4 2 == 8

end FiveGLean.TS38214.Csi
