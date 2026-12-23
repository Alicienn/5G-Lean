/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.TypeIIPrecoder

/-!
# TS 38.214 clause 5.2.2.2.4: Type II port selection codebook

The precoder selects `L` CSI-RS ports per polarisation with the vectors `v_m`
(a single one in element `m mod P/2`) and combines them with the Type II
coefficients. The main result is that the selected ports are distinct, so the
squared norm of a column is the sum of the squared coefficient moduli and the
normalisation of Table 5.2.2.2.4-1 gives each column unit norm.

The equations were read on a rendering of the published document (pages 163 to
166).
-/

namespace FiveGLean.TS38214.Csi

/-! ### Configuration -/

/-- Parameters of `codebookType = 'typeII-PortSelection'`. -/
structure PortSelectionParams where
  /-- `nrofPorts`. -/
  ports : Nat
  /-- `numberOfBeams`. -/
  L : Nat
  /-- `portSelectionSamplingSize`. -/
  d : Nat
  /-- `phaseAlphabetSize`. -/
  nPsk : Nat
  /-- `subbandAmplitude`. -/
  subbandAmp : Bool
  deriving DecidableEq, Repr

/-- The codebook is defined for 4, 8, 12, 16, 24 and 32 CSI-RS ports. -/
@[req "REQ-38214-5.2.2.2.4-001" "REQ-38214-5.2.2.2.4-002"]
def PortSelectionParams.portsValid (t : PortSelectionParams) : Bool :=
  [4, 8, 12, 16, 24, 32].contains t.ports

/-- `L = 2` for 4 ports and `L ∈ {2,3,4}` for more. -/
@[req "REQ-38214-5.2.2.2.4-003"]
def PortSelectionParams.beamsValid (t : PortSelectionParams) : Bool :=
  if t.ports = 4 then t.L = 2 else 2 ≤ t.L && t.L ≤ 4

/-- `d ∈ {1,2,3,4}` and `d ≤ min(P/2, L)`. -/
@[req "REQ-38214-5.2.2.2.4-004"]
def PortSelectionParams.samplingValid (t : PortSelectionParams) : Bool :=
  decide (1 ≤ t.d ∧ t.d ≤ 4 ∧ t.d ≤ min (t.ports / 2) t.L)

/-- `N_PSK ∈ {4,8}`; `subbandAmplitude` is a Boolean. -/
@[req "REQ-38214-5.2.2.2.4-005"]
def PortSelectionParams.pskValid (t : PortSelectionParams) : Bool := t.nPsk = 4 || t.nPsk = 8

def PortSelectionParams.valid (t : PortSelectionParams) : Bool :=
  t.portsValid && t.beamsValid && t.samplingValid && t.pskValid

/-- In every valid configuration `L ≤ P/2`, so the `L` ports can be distinct. -/
theorem PortSelectionParams.L_le_half (t : PortSelectionParams) (h : t.valid = true) :
    t.L ≤ t.ports / 2 := by
  simp only [PortSelectionParams.valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hp, hl⟩, _⟩, _⟩ := h
  simp only [PortSelectionParams.portsValid, List.contains_eq_mem, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq] at hp
  unfold PortSelectionParams.beamsValid at hl
  split at hl
  · simp only [decide_eq_true_eq] at hl
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    omega

/-- At most two layers are reported. -/
def portSelectionMaxRank : Nat := 2

/-- `typeII-PortSelectionRI-Restriction` is the bit pair `r₁ r₀`; rank `υ` may be
reported only if `r_{υ-1}` is one. -/
@[req "REQ-38214-5.2.2.2.4-007" "REQ-38214-5.2.2.2.4-009" "REQ-38214-5.2.2.2.4-010"]
def portSelectionRankAllowed (bitmap : Fin 4) (v : Nat) : Bool :=
  decide (1 ≤ v ∧ v ≤ portSelectionMaxRank) && bitmap.val.testBit (v - 1)

/-! ### Codebook indices -/

/-- Number of fields of `i₁` (`i₁,₁`, then `i₁,₃,l` and `i₁,₄,l` per layer) and
of `i₂` (phases, plus amplitudes per layer with subband amplitude). -/
@[req "REQ-38214-5.2.2.2.4-011"]
def portSelectionFields (v : Nat) (subbandAmp : Bool) : Nat × Nat :=
  (1 + 2 * v, if subbandAmp then 2 * v else v)

/-- Number of values of `i₁,₁`: `⌈P/(2d)⌉`. -/
@[req "REQ-38214-5.2.2.2.4-012"]
def portSelectionI11Count (ports d : Nat) : Nat := ceilDiv ports (2 * d)

/-- The strongest coefficient of a layer is one of the `2 L`. -/
@[req "REQ-38214-5.2.2.2.4-013" "REQ-38214-5.2.2.2.3-029"]
def strongestValid (L i13 : Nat) : Bool := decide (i13 < 2 * L)

/-- Squared amplitude `(p⁽¹⁾ p⁽²⁾)²` of a coefficient with indicators `k⁽¹⁾`
(Table 5.2.2.2.3-2) and `k⁽²⁾` (Table 5.2.2.2.3-3). -/
@[req "REQ-38214-5.2.2.2.4-016" "REQ-38214-5.2.2.2.3-032"]
def coefficientAmpSq (k1 k2 : Nat) : Option (Nat × Nat) :=
  match typeIIAmp1Sq k1, typeIIAmp2Sq k2 with
  | some (a, b), some (c, d) => some (a * c, b * d)
  | _, _ => none

/-- The strongest coefficient is not reported: it has `k⁽¹⁾ = 7`, `k⁽²⁾ = 1` and
phase index `0`, which is amplitude one. -/
theorem coefficientAmpSq_strongest : coefficientAmpSq 7 1 = some (1, 1) := by decide

/-- The indicators `(k⁽¹⁾, k⁽²⁾, c)` of element `i`: those of the strongest coefficient are
`(7, 1, 0)` and are not reported, the others are the reported ones. -/
@[req "REQ-38214-5.2.2.2.4-022"]
def elementIndicators (reported : Nat → Nat × Nat × Nat) (strongest i : Nat) : Nat × Nat × Nat :=
  if i = strongest then (7, 1, 0) else reported i

/-- The other `2 L - 1` wideband amplitude indicators are reported; `M_l` counts
the positive ones, the strongest included. -/
@[req "REQ-38214-5.2.2.2.4-024"]
def portSelectionNonzero (k1 : List Nat) : Nat := numNonzero k1

/-- Without subband amplitude every `k⁽²⁾` is one, `i₂,₂` is not reported, and the
`M_l - 1` non-strongest coefficients with `k⁽¹⁾ > 0` report a phase. -/
def phasesReportedWideband (k1 : List Nat) (strongest : Nat) : List Nat :=
  (List.range k1.length).filter fun i => i != strongest && 0 < k1.getD i 0

/-- With subband amplitude, the coefficients that report amplitude and phase: the
`min(M_l, K⁽²⁾) - 1` largest `k⁽¹⁾`, the strongest coefficient excluded. Equal
indicators are taken in increasing index order. -/
@[req "REQ-38214-5.2.2.2.4-035" "REQ-38214-5.2.2.2.3-053"]
def strongSet (k1 : List Nat) (strongest K2 : Nat) : List Nat :=
  ((phasesReportedWideband k1 strongest).mergeSort
      fun i j => decide (k1.getD j 0 ≤ k1.getD i 0)).take
    (min (numNonzero k1) K2 - 1)

theorem strongSet_length (k1 : List Nat) (s K2 : Nat) :
    (strongSet k1 s K2).length ≤ K2 - 1 := by
  simp only [strongSet, List.length_take]
  omega

/-- The strongest coefficient is never in the reported set. -/
theorem strongest_not_mem (k1 : List Nat) (s K2 : Nat) : s ∉ strongSet k1 s K2 := by
  intro h
  have := List.mem_mergeSort.1 (List.mem_of_mem_take h)
  simp [phasesReportedWideband] at this

/-! ### Precoder -/

/-- Element `k` of `v_m`, a vector of `half = P/2` elements with a one in element
`m mod half`. -/
@[req "REQ-38214-5.2.2.2.4-037" "REQ-38214-5.2.2.2.6-091"]
def portVector {K : Type*} [Zero K] [One K] (half m k : Nat) : K :=
  if k = m % half then 1 else 0

/-- The port of beam `i`: element `(i₁,₁ d + i) mod P/2`. -/
@[req "REQ-38214-5.2.2.2.6-084"]
def selectedPort (half d i11 i : Nat) : Nat := (i11 * d + i) % half

/-- The `L ≤ P/2` selected ports are distinct. -/
theorem selectedPort_injective {half d i11 i j : Nat} (hi : i < half) (hj : j < half)
    (h : selectedPort half d i11 i = selectedPort half d i11 j) : i = j := by
  unfold selectedPort at h
  have : i ≡ j [MOD half] := Nat.ModEq.add_left_cancel' (i11 * d) h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- Squared norm of a column of Table 5.2.2.2.4-1 before normalisation: the
coefficient of beam `i` in polarisation `pol` is `coef (pol * L + i)`, standing
for `p⁽¹⁾ p⁽²⁾ φ`, and `conj` gives its complex conjugate. -/
def portColumnNorm {K : Type*} [CommSemiring K] (half L d i11 : Nat)
    (coef conj : Nat → K) : K :=
  ∑ pol ∈ Finset.range 2, ∑ k ∈ Finset.range half,
    (∑ i ∈ Finset.range L, conj (pol * L + i) * portVector half (i11 * d + i) k) *
      (∑ j ∈ Finset.range L, coef (pol * L + j) * portVector half (i11 * d + j) k)

/-- The squared norm is the sum of the squared moduli of the `2 L` coefficients,
so the division by its square root normalises the column. -/
theorem portColumnNorm_eq {K : Type*} [CommSemiring K] {half L : Nat} (hL : L ≤ half)
    (d i11 : Nat) (coef conj : Nat → K) :
    portColumnNorm half L d i11 coef conj =
      ∑ pol ∈ Finset.range 2, ∑ i ∈ Finset.range L,
        conj (pol * L + i) * coef (pol * L + i) := by
  unfold portColumnNorm
  refine Finset.sum_congr rfl fun pol _ => ?_
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < half := lt_of_lt_of_le (Finset.mem_range.1 hi) hL
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single ((i11 * d + i) % half)]
    · simp [portVector]
    · intro k _ hk
      simp [portVector, hk]
    · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt _ (by omega))) h
  · intro j hj hji
    have hj' : j < half := lt_of_lt_of_le (Finset.mem_range.1 hj) hL
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (i11 * d + i) % half ≠ (i11 * d + j) % half := fun h =>
      hji (selectedPort_injective hi' hj' h).symm
    by_cases hk : k = (i11 * d + i) % half
    · simp [portVector, hk, hne]
    · simp [portVector, hk]
  · exact fun h => absurd hi h

/-! ### Test vectors -/

-- `P = 8`, `d = 2`, `i₁,₁ = 1`: beams 0 to 2 use the ports 2, 3 and 0.
example : (List.range 3).map (selectedPort 4 2 1) = [2, 3, 0] := by decide

-- Ties are broken towards the smaller index.
#guard strongSet [3, 7, 5, 5] 1 3 == [2, 3]
#guard strongSet [5, 7, 3, 5] 1 3 == [0, 3]

/-- The numbers of values that the second amplitude `k⁽²⁾` and the phase indicator `c` of one
element can take in the report; a single value means that the element is not reported (`k⁽²⁾ = 1`,
`c = 0`). -/
structure ElementAlphabet where
  k2Values : Nat
  cValues : Nat
  deriving DecidableEq, Repr

/-- `subbandAmplitude = 'false'`: `k⁽²⁾` is never reported; `c` is reported, with `N_PSK` values,
for the elements with `k⁽¹⁾ > 0` other than the strongest one. -/
def widebandElement (nPsk : Nat) (k1 : List Nat) (strongest i : Nat) : ElementAlphabet :=
  ⟨1, if i ∈ phasesReportedWideband k1 strongest then nPsk else 1⟩

/-- `subbandAmplitude = 'true'`: the `min(M, K⁽²⁾) - 1` strongest elements report `k⁽²⁾ ∈ {0,1}`
and `c` with `N_PSK` values, the weaker non-zero ones report `c ∈ {0,…,3}` only, and the others
nothing. -/
@[req "REQ-38214-5.2.2.2.3-048" "REQ-38214-5.2.2.2.4-030" "REQ-38214-5.2.2.2.3-051"]
def subbandElement (nPsk K2 : Nat) (k1 : List Nat) (strongest i : Nat) : ElementAlphabet :=
  if i ∈ strongSet k1 strongest K2 then ⟨2, nPsk⟩
  else if i ∈ phasesReportedWideband k1 strongest then ⟨1, 4⟩
  else ⟨1, 1⟩

/-- Outside the strongest elements, `k⁽²⁾` is not reported and is 1. -/
theorem subbandElement_k2 (nPsk K2 : Nat) (k1 : List Nat) (strongest i : Nat)
    (h : i ∉ strongSet k1 strongest K2) : (subbandElement nPsk K2 k1 strongest i).k2Values = 1 := by
  unfold subbandElement
  rw [ite_eq_right h]
  split <;> rfl

/-- The values `(k⁽²⁾, c)` of element `i` with `subbandAmplitude = 'false'`, where `c` is the
phase value in the report: `k⁽²⁾` is 1, and an element without reported phase has `c = 0`. -/
@[req "REQ-38214-5.2.2.2.3-045" "REQ-38214-5.2.2.2.3-046" "REQ-38214-5.2.2.2.4-027"
  "REQ-38214-5.2.2.2.4-028"]
def widebandValues (nPsk : Nat) (k1 : List Nat) (strongest i c : Nat) : Option (Nat × Nat) :=
  if i ∈ phasesReportedWideband k1 strongest then
    if c < nPsk then some (1, c) else none
  else some (1, 0)

/-- The values `(k⁽²⁾, c)` of element `i` with `subbandAmplitude = 'true'`, where `k2` and `c`
are the values in the report: an element outside the strongest ones has `k⁽²⁾ = 1`, and one
without reported phase has `c = 0`. -/
@[req "REQ-38214-5.2.2.2.3-050" "REQ-38214-5.2.2.2.3-052"]
def subbandValues (nPsk K2 : Nat) (k1 : List Nat) (strongest i k2 c : Nat) : Option (Nat × Nat) :=
  if i ∈ strongSet k1 strongest K2 then
    if k2 < 2 ∧ c < nPsk then some (k2, c) else none
  else if i ∈ phasesReportedWideband k1 strongest then
    if c < 4 then some (1, c) else none
  else some (1, 0)

end FiveGLean.TS38214.Csi
