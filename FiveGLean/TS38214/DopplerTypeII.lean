/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CjtTypeII

/-!
# TS 38.214 clauses 5.2.2.2.9 to 5.2.2.2.11a: CJT port selection and predicted PMI

* the CJT port selection codebook and its refined variant for 48 and 64 ports;
* the codebooks for predicted PMI, whose coefficients are combined over a second
  time domain (Doppler) basis, and their remapping around the strongest
  coefficient.

The equations and tables were read on a rendering of the published document
(pages 189 to 202).
-/

namespace FiveGLean.TS38214.Csi

/-! ### CJT port selection -/

/-- `N_TRP ∈ {1,…,4}` resources, each with the CSI-RS ports of clause 5.2.2.2.4. -/
@[req "REQ-38214-5.2.2.2.9-001" "REQ-38214-5.2.2.2.9-002"]
def cjtPsPortsValid (ntrp ports : Nat) : Bool :=
  decide (1 ≤ ntrp ∧ ntrp ≤ 4) && ePsPortsValid ports

/-- Table 5.2.2.2.9-1: the `(α₁,…,α_{N_TRP})` of
`paramCombination-CJT-PS-alpha-r18`, as fractions. -/
def cjtAlphas : Nat → Nat → Option (List (Nat × Nat))
  | 1, 1 => some [(1, 2)]
  | 1, 2 => some [(3, 4)]
  | 1, 3 => some [(1, 1)]
  | 2, 1 => some [(1, 2), (1, 2)]
  | 2, 2 => some [(1, 2), (1, 1)]
  | 2, 3 => some [(1, 1), (1, 2)]
  | 2, 4 => some [(3, 4), (3, 4)]
  | 2, 5 => some [(1, 1), (1, 1)]
  | 3, 1 => some [(1, 2), (1, 2), (1, 2)]
  | 3, 2 => some [(1, 2), (1, 2), (3, 4)]
  | 3, 3 => some [(1, 2), (3, 4), (1, 2)]
  | 3, 4 => some [(3, 4), (1, 2), (1, 2)]
  | 3, 5 => some [(1, 2), (1, 2), (1, 1)]
  | 3, 6 => some [(1, 2), (1, 1), (1, 2)]
  | 3, 7 => some [(1, 1), (1, 2), (1, 2)]
  | 3, 8 => some [(1, 1), (1, 1), (1, 1)]
  | 4, 1 => some [(1, 2), (1, 2), (1, 2), (1, 2)]
  | 4, 2 => some [(1, 2), (1, 2), (1, 2), (1, 1)]
  | 4, 3 => some [(1, 2), (1, 2), (1, 1), (1, 1)]
  | 4, 4 => some [(1, 1), (1, 1), (1, 1), (1, 1)]
  | _, _ => none

/-- The combinations configured by `paramCombination-CJT-PS-alpha-r18`: its `N_L ∈ {1,2,4}`
elements each give `(α₁,…,α_{N_TRP})` through Table 5.2.2.2.9-1, `αₙ` being that of resource
`n`. -/
@[req "REQ-38214-5.2.2.2.9-003"]
def cjtPsConfiguredCombos (ntrp : Nat) (elements : List Nat) :
    Option (List (List (Nat × Nat))) :=
  if CsiCodebookReport.combinationCountValid elements.length then elements.mapM (cjtAlphas ntrp)
  else none

/-- Table 5.2.2.2.9-2: `(M, β)` of `paramCombination-CJT-PS-r18`. -/
@[req "REQ-38214-5.2.2.2.9-022" "REQ-38214-5.2.2.2.9-023" "REQ-38214-5.2.2.2.9-024"
  "REQ-38214-5.2.2.2.9-025"]
def cjtPsMBetaLow : Nat → Option (Nat × (Nat × Nat))
  | 1 => some (1, (1, 2))
  | 2 => some (1, (3, 4))
  | 3 => some (1, (1, 1))
  | 4 => some (2, (1, 2))
  | _ => none

/-- Table 5.2.2.2.9-2, all rows. -/
@[req "REQ-38214-5.2.2.2.9-004" "REQ-38214-5.2.2.2.9-026"]
def cjtPsMBeta (k : Nat) : Option (Nat × (Nat × Nat)) :=
  if k = 5 then some (2, (3, 4)) else cjtPsMBetaLow k

/-- Table 5.2.2.2.9-3: the marked `paramCombination-CJT-PS-r18` values. -/
@[req "REQ-38214-5.2.2.2.9-005"]
def cjtPsMarked : Nat → Nat → List Nat
  | 1, 1 => [4]
  | 1, 2 => [1, 4]
  | 1, 3 => [1, 2, 3, 4, 5]
  | 2, 1 => [1, 4]
  | 2, 2 => [1]
  | 2, 3 => [1]
  | 2, 4 => [2]
  | 2, 5 => [2, 4]
  | 3, 1 => [1, 4]
  | 3, 2 => [1]
  | 3, 3 => [1]
  | 3, 4 => [1]
  | 3, 5 => [2, 4]
  | 3, 6 => [2, 4]
  | 3, 7 => [2, 4]
  | 3, 8 => [2, 5]
  | 4, 1 => [1]
  | 4, 2 => [1]
  | 4, 3 => [2, 3, 4]
  | 4, 4 => [3]
  | _, _ => []

/-- `paramCombination-CJT-PS-alpha-r18` not expected: with 4 or 12 ports, with 32
ports and `paramCombination-CJT-PS-r18` 4 or 5, and with 4 ports and a rank above 2
allowed. -/
@[req "REQ-38214-5.2.2.2.9-006"]
def cjtPsAllowed (ntrp kA kMB ports : Nat) (r : Fin 16) : Bool :=
  (cjtAlphas ntrp kA).isSome &&
  !((ports = 4 || ports = 12) &&
    ((ntrp, kA) ∈ [(1, 2), (2, 4), (3, 2), (3, 3), (3, 4)])) &&
  !(ports = 32 && (kMB = 4 || kMB = 5) && ((ntrp, kA) ∈ [(1, 3), (2, 5), (3, 8), (4, 4)])) &&
  !(ports = 4 && rankAbove2 r &&
    ((ntrp = 1 && kA = 1) || (ntrp = 2 && decide (kA ≤ 3)) || (ntrp = 3 && decide (kA ≤ 7)) ||
      (ntrp = 4 && decide (kA ≤ 3))))

/-- The keys of Table 5.2.2.2.9-1. -/
def cjtPsKeys : List (Nat × Nat) :=
  [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2),
   (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 1), (4, 2), (4, 3), (4, 4)]

/-- The excluded combinations for 4 and 12 ports are exactly those containing
`α = 3/4`, for which `α P` would be odd. -/
theorem cjtPs_parity :
    cjtPsKeys.all (fun c => (cjtAlphas c.1 c.2).any fun as =>
      as.length == c.1 &&
      (cjtPsAllowed c.1 c.2 1 4 0 == as.all fun a => a.1 * 4 % a.2 == 0 && a.1 * 4 / a.2 % 2 == 0) &&
      (cjtPsAllowed c.1 c.2 1 12 0 ==
        as.all fun a => a.1 * 12 % a.2 == 0 && a.1 * 12 / a.2 % 2 == 0)) = true := by
  decide

/-- `typeII-PortSelectionRI-Restriction-r18`: the bit `r_{υ-1}` allows rank `υ`,
up to 4. -/
@[req "REQ-38214-5.2.2.2.9-067" "REQ-38214-5.2.2.2.9-068" "REQ-38214-5.2.2.2.9-069"
  "REQ-38214-5.2.2.2.9-070"]
def cjtPsRankAllowed (r : Fin 16) (v : Nat) : Bool := eRankAllowed r v

/-- The CSI-RS resource selection of the CJT port selection codebook. -/
@[req "REQ-38214-5.2.2.2.9-072"]
def cjtPsSelected (restricted : Bool) (ntrp bitmap : Nat) : List Nat :=
  cjtSelected restricted ntrp bitmap

/-- Reported amplitude and phase coefficients of one layer of the CJT port
selection codebook. -/
@[req "REQ-38214-5.2.2.2.9-249" "REQ-38214-5.2.2.2.9-250"]
def cjtPsReported {α : Type*} [DecidableEq α] (positions : List α) (k3 : α → Bool) (s : α) :
    List α :=
  cjtReported positions k3 s

/-- Over `υ` layers `K^NZ - υ` coefficients are reported. -/
theorem cjtPsReported_total {α : Type*} [DecidableEq α] (positions : List α)
    (k3 : Nat → α → Bool) (s : Nat → α) (v : Nat)
    (h : ∀ l < v, s l ∈ positions ∧ k3 l (s l) = true) :
    ∑ l ∈ Finset.range v, (cjtPsReported positions (k3 l) (s l)).length + v =
      ∑ l ∈ Finset.range v, (positions.filter (k3 l)).length :=
  cjtReported_total positions k3 s v h

section Precoder

variable {K : Type*} [Field K]

/-- With unit modulus phases and distinct ports per resource a column has squared
norm `γ`, summed over the selected resources. -/
theorem cjtPsColumnNorm_eq (n0 : Nat) (half L : Nat → Nat) (m : Nat → Nat → Nat)
    (p1 s sc : Nat → Nat → K) (χ χc : Nat → K) (hχ : ∀ j < n0, χc j * χ j = 1)
    (hm : ∀ j < n0, ∀ i < L j, m j i < half j)
    (hinj : ∀ j < n0, ∀ i < L j, ∀ i' < L j, m j i = m j i' → i = i') :
    ∑ j ∈ Finset.range n0, χc j * χ j *
        freePortColumnNorm (half j) (L j) (m j) (fun k => p1 j (k / L j) * s j k)
          (fun k => p1 j (k / L j) * sc j k) =
      ∑ j ∈ Finset.range n0, eGamma (L j) (p1 j) (s j) (sc j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [hχ j hj', one_mul, r17ColumnNorm_eq (m j) (hm j hj') (hinj j hj')]

/-- The precoding matrices for `υ` layers have unit total power. -/
theorem cjtPsCodebook_power (n0 v : Nat) (hv : (v : K) ≠ 0) (half L : Nat → Nat)
    (m : Nat → Nat → Nat) (p1 s sc : Nat → Nat → Nat → K) (χ χc : Nat → K)
    (hχ : ∀ j < n0, χc j * χ j = 1) (hm : ∀ j < n0, ∀ i < L j, m j i < half j)
    (hinj : ∀ j < n0, ∀ i < L j, ∀ i' < L j, m j i = m j i' → i = i')
    (hγ : ∀ l < v, ∑ j ∈ Finset.range n0, eGamma (L j) (p1 l j) (s l j) (sc l j) ≠ 0) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ *
        ((∑ j ∈ Finset.range n0, eGamma (L j) (p1 l j) (s l j) (sc l j))⁻¹ *
          ∑ j ∈ Finset.range n0, χc j * χ j *
            freePortColumnNorm (half j) (L j) (m j) (fun k => p1 l j (k / L j) * s l j k)
              (fun k => p1 l j (k / L j) * sc l j k)) = 1 :=
  layers_power v hv _ _ hγ
    (fun l _ => cjtPsColumnNorm_eq n0 half L m (p1 l) (s l) (sc l) χ χc hχ hm hinj)

/-- The precoding matrix of `υ` layers: the columns `[W¹ … W^υ]`, with the square of the number
by whose root it is divided. -/
@[req "REQ-38214-5.2.2.2.9-258" "REQ-38214-5.2.2.2.9-259" "REQ-38214-5.2.2.2.9-260"]
def cjtPsColumns {α : Type*} (columns : List α) : Option (List α × Nat) :=
  if 1 ≤ columns.length ∧ columns.length ≤ 4 then some (columns, columns.length) else none

/-- The column of one layer: for each selected resource the block of its first polarisation and
then of its second, with the square `γ` of the number by whose root the column is divided. -/
@[req "REQ-38214-5.2.2.2.9-261" "REQ-38214-5.2.2.2.9-263" "REQ-38214-5.2.2.2.9-264" "REQ-38214-5.2.2.2.9-267"]
def cjtPsColumn {V : Type*} (ω : K) (t : Nat) (d : Nat → Nat) (beam : Nat → Nat → V)
    (n0 : Nat) (L : Nat → Nat) (M : Nat) (p1 : Nat → K) (k3 : Nat → Nat → Nat → Bool)
    (y : Nat → K) (p2 φ : Nat → Nat → Nat → K) (s sc : Nat → Nat → K) : List (V × K) × K :=
  ((List.range n0).flatMap fun j =>
      cjtPolarisationEntries ω t d beam L M p1 k3 y p2 φ j 0 ++
        cjtPolarisationEntries ω t d beam L M p1 k3 y p2 φ j 1,
    cjtGamma n0 L p1 s sc)

end Precoder

/-! ### Refined CJT port selection for 48 and 64 ports -/

/-- `P_CSI-RS = K · P` ports aggregated over `K` resources, 48 or 64 in all. -/
@[req "REQ-38214-5.2.2.2.9-278" "REQ-38214-5.2.2.2.9-279"]
def r19PsPorts (k p : Nat) : Option Nat :=
  if k * p = 48 ∨ k * p = 64 then some (k * p) else none

/-- `paramCombination-r19` maps as Table 5.2.2.2.7-1 and is not 8. -/
@[req "REQ-38214-5.2.2.2.9-281" "REQ-38214-5.2.2.2.9-282"]
def r19PsParamComb (k : Nat) : Option R17Params := if k = 8 then none else r17ParamComb k

/-- `valueOfN` and `R`, as in clause 5.2.2.2.7. -/
@[req "REQ-38214-5.2.2.2.9-283" "REQ-38214-5.2.2.2.9-284"]
def r19PsValid (M N R : Nat) : Bool := r17ValidN M N && r17ValidR M R

/-- `typeII-PortSelectionRI-Restriction-r19`; the codebook is that of clause
5.2.2.2.7. -/
@[req "REQ-38214-5.2.2.2.9-285" "REQ-38214-5.2.2.2.9-286"]
def r19PsRankAllowed (r : Fin 16) (v : Nat) : Bool := r17RankAllowed r v

/-! ### Predicted PMI: configuration -/

/-- `K ∈ {4,8,12}` aperiodic resources, or one periodic or semi-persistent one,
with the ports and panels of clause 5.2.2.2.5. -/
@[req "REQ-38214-5.2.2.2.10-001" "REQ-38214-5.2.2.2.10-003"
  "REQ-38214-5.2.2.2.10-004"]
def dopplerPanel (aperiodic : Bool) (k ports n1 n2 : Nat) : Option Panel :=
  if (if aperiodic then [4, 8, 12].contains k else k == 1) then typeIPanel? ports n1 n2
  else none

/-- Table 5.2.2.2.10-1: `paramCombination-Doppler-r18`. -/
@[req "REQ-38214-5.2.2.2.10-005"]
def paramCombDoppler : Nat → Option EParams
  | 1 => some ⟨2, (1, 8), some (1, 16), (1, 4)⟩
  | 2 => some ⟨2, (1, 4), some (1, 8), (1, 2)⟩
  | 3 => some ⟨4, (1, 4), some (1, 8), (1, 4)⟩
  | 4 => some ⟨4, (1, 4), some (1, 4), (1, 4)⟩
  | 5 => some ⟨4, (1, 4), some (1, 4), (1, 2)⟩
  | 6 => some ⟨4, (1, 4), some (1, 4), (3, 4)⟩
  | 7 => some ⟨4, (1, 2), some (1, 4), (1, 2)⟩
  | 8 => some ⟨6, (1, 4), none, (1, 2)⟩
  | 9 => some ⟨6, (1, 4), none, (3, 4)⟩
  | _ => none

/-- `paramCombination-Doppler-r18` is not 4 to 9 with 4 ports, nor 8 or 9 with fewer
than 32 ports, with a rank above 2 allowed or with `R = 2`. -/
@[req "REQ-38214-5.2.2.2.10-006"]
def paramCombDopplerAllowed (ports k R : Nat) (r : Fin 16) : Bool :=
  (paramCombDoppler k).isSome && !(ports = 4 && 4 ≤ k) &&
  !((k = 8 || k = 9) && (ports < 32 || rankAbove2 r || R = 2))

/-- The combinations without a `p_υ` for ranks 3 and 4 are never allowed with a
rank above 2. -/
theorem paramCombDoppler_rank {ports k R : Nat} {r : Fin 16} {e : EParams}
    (h : paramCombDopplerAllowed ports k R r = true) (hr : rankAbove2 r = true)
    (he : paramCombDoppler k = some e) : e.p34.isSome := by
  simp only [paramCombDopplerAllowed, hr, Bool.or_true, Bool.true_or, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨_, h8, h9⟩ := h
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp [paramCombDoppler] at he h8 h9 <;> subst he <;> rfl

/-- `R`, the rank restriction `typeII-RI-Restriction-r18` and `N₄`
(`vectorLengthDD`). -/
@[req "REQ-38214-5.2.2.2.10-015" "REQ-38214-5.2.2.2.10-016" "REQ-38214-5.2.2.2.10-017"]
def dopplerRankValid (r : Fin 16) (R v : Nat) : Bool := validR R && eRankAllowed r v

/-- The bits `r_i` of `typeII-RI-Restriction-r18`. -/
@[req "REQ-38214-5.2.2.2.10-018" "REQ-38214-5.2.2.2.10-019"]
def dopplerRankAllowed (r : Fin 16) (v : Nat) : Bool := eRankAllowed r v

/-- The values `N₄ ∈ {1,2,4,8}` of `vectorLengthDD`. -/
def dopplerN4Valid (n4 : Nat) : Bool := [1, 2, 4, 8].contains n4

/-- What the PMI indicates for a configured `N₄`: for each of the `N₄` consecutive intervals of
`d` slots, its first slot, the slot after its last one and the number `N₃` of precoding
matrices. -/
@[req "REQ-38214-5.2.2.2.10-020" "REQ-38214-5.2.2.2.11-024"]
def dopplerPmiIntervals (N3 N4 d : Nat) : Option (List (Nat × Nat × Nat)) :=
  if dopplerN4Valid N4 then some ((List.range N4).map fun ι => (ι * d, (ι + 1) * d, N3))
  else none

/-! ### Remapping around the strongest coefficient -/

/-- `n₃⁽ᶠ⁾` relative to the frequency index of the strongest coefficient. -/
@[req "REQ-38214-5.2.2.2.10-170" "REQ-38214-5.2.2.2.5-167"]
def remapN3 (N3 n3 n3star : Nat) : Nat := (n3 + N3 - n3star % N3) % N3

/-- The codebook index `f` relative to the strongest one. -/
@[req "REQ-38214-5.2.2.2.10-171" "REQ-38214-5.2.2.2.5-168"]
def remapF (M f fstar : Nat) : Nat := (f + M - fstar % M) % M

/-- After remapping the strongest coefficient has index zero. -/
theorem remap_strongest (N x : Nat) (hN : 0 < N) : remapN3 N x x = 0 ∧ remapF N x x = 0 := by
  have h : (x + N - x % N) % N = 0 := by
    have e : x + N - x % N = N * (x / N) + N := by
      have := Nat.div_add_mod x N
      have := Nat.mod_lt x hN
      omega
    rw [e, Nat.add_mod_right, Nat.mul_mod_right]
  exact ⟨h, h⟩

/-- Remapping is a rotation: it does not merge two indices. -/
theorem remapF_injective {M a b fstar : Nat} (ha : a < M) (hb : b < M)
    (h : remapF M a fstar = remapF M b fstar) : a = b := by
  have hs : fstar % M ≤ M := (Nat.mod_lt _ (by omega)).le
  unfold remapF at h
  rw [Nat.add_sub_assoc hs, Nat.add_sub_assoc hs] at h
  have : a ≡ b [MOD M] := Nat.ModEq.add_right_cancel' (M - fstar % M) h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- `i₁,₈,l`: for one layer the number of nonzero coefficients before the strongest,
at position `2Lτ* + i*`; for more layers that position. -/
@[req "REQ-38214-5.2.2.2.10-173" "REQ-38214-5.2.2.2.10-175"]
def dopplerI18 (L v tau istar : Nat) (κ : Nat → Bool) : Nat :=
  if v = 1 then ((List.range (2 * L * tau + istar + 1)).filter κ).length - 1
  else 2 * L * tau + istar

/-- With more than one layer `i₁,₈` lies in `{0,…,2LQ-1}`. -/
theorem dopplerI18_lt {L Q v tau istar : Nat} (κ : Nat → Bool) (hv : v ≠ 1)
    (ht : tau < Q) (hi : istar < 2 * L) : dopplerI18 L v tau istar κ < 2 * L * Q := by
  have h : 2 * L * (tau + 1) ≤ 2 * L * Q := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_add, Nat.mul_one] at h
  simp only [dopplerI18, hv, ite_false]
  omega

/-! ### Reporting and precoding matrices -/

/-- Reported amplitude and phase coefficients of one layer. -/
@[req "REQ-38214-5.2.2.2.10-182" "REQ-38214-5.2.2.2.10-183"]
def dopplerReported {α : Type*} [DecidableEq α] (positions : List α) (k3 : α → Bool) (s : α) :
    List α :=
  cjtReported positions k3 s

/-- Over `υ` layers `K^NZ - υ` coefficients are reported. -/
theorem dopplerReported_total {α : Type*} [DecidableEq α] (positions : List α)
    (k3 : Nat → α → Bool) (s : Nat → α) (v : Nat)
    (h : ∀ l < v, s l ∈ positions ∧ k3 l (s l) = true) :
    ∑ l ∈ Finset.range v, (dopplerReported positions (k3 l) (s l)).length + v =
      ∑ l ∈ Finset.range v, (positions.filter (k3 l)).length :=
  cjtReported_total positions k3 s v h

/-- The coefficients of a layer of the predicted PMI codebook that are not reported because their
`k⁽³⁾` is zero: the remaining `2 L M_υ Q - K_l^NZ`. -/
@[req "REQ-38214-5.2.2.2.10-184" "REQ-38214-5.2.2.2.10-185"]
def dopplerNotReported {α : Type*} (positions : List α) (k3 : α → Bool) : List α :=
  cjtNotReported positions k3

/-- The precoding matrix of `υ` layers of the predicted PMI codebook: the columns `[W¹ … W^υ]`,
with the square of the number by whose root it is divided. -/
@[req "REQ-38214-5.2.2.2.10-191" "REQ-38214-5.2.2.2.10-192" "REQ-38214-5.2.2.2.10-193"]
def dopplerColumns {α : Type*} (columns : List α) : Option (List α × Nat) := cjtPsColumns columns

section Doppler

variable {K : Type*} [Field K] {ζ : K}

/-- The frequency and Doppler sum `∑_f y ∑_τ z p⁽²⁾ φ` of coefficient `k`. -/
def dopplerSum (M Q : Nat) (k3 : Nat → Nat → Nat → Bool) (y : Nat → K) (z : Nat → K)
    (p2 φ : Nat → Nat → Nat → K) (k : Nat) : K :=
  ∑ f ∈ Finset.range M, y f *
    ∑ τ ∈ Finset.range Q, z τ * (if k3 k f τ then p2 k f τ * φ k f τ else 0)

/-- `γ_{t,ι,l} = ∑_{i<2L} (p⁽¹⁾_{⌊i/L⌋})² |∑_f y ∑_τ z p⁽²⁾ φ|²`, the modulus squared taken with
the conjugate values `yc`, `zc`, `p2c` and `φc`. -/
@[req "REQ-38214-5.2.2.2.10-202"]
def dopplerGamma (L M Q : Nat) (p1 : Nat → K) (k3 : Nat → Nat → Nat → Bool) (y z yc zc : Nat → K)
    (p2 φ p2c φc : Nat → Nat → Nat → K) : K :=
  eGamma L p1 (dopplerSum M Q k3 y z p2 φ) (dopplerSum M Q k3 yc zc p2c φc)

/-- A column `Wˡ` of the predicted PMI codebook: beam `i` of the first polarisation and then of the
second, with the square `N₁ N₂ γ` of the number by whose root the column is divided. -/
@[req "REQ-38214-5.2.2.2.10-198" "REQ-38214-5.2.2.2.10-199" "REQ-38214-5.2.2.2.10-200"]
def dopplerColumn {V : Type*} (n1 n2 : Nat) (beam : Nat → V) (L M Q : Nat) (p1 : Nat → K)
    (k3 : Nat → Nat → Nat → Bool) (y z yc zc : Nat → K) (p2 φ p2c φc : Nat → Nat → Nat → K) :
    List (V × K) × K :=
  ((List.range L).map (fun i => (beam i, p1 0 * dopplerSum M Q k3 y z p2 φ i)) ++
      (List.range L).map (fun i => (beam i, p1 1 * dopplerSum M Q k3 y z p2 φ (i + L))),
    (n1 : K) * n2 * dopplerGamma L M Q p1 k3 y z yc zc p2 φ p2c φc)

/-- With distinct beams a column of the predicted PMI codebook has squared norm
`N₁ N₂ γ`, at every precoding index and Doppler instant. -/
theorem dopplerColumnNorm_eq (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (L q1 q2 M Q : Nat)
    (n : Nat → Nat) (p1 : Nat → K) (k3 : Nat → Nat → Nat → Bool) (y z yc zc : Nat → K)
    (p2 φ p2c φc : Nat → Nat → Nat → K) (hn : ∀ i < L, n i < p.n1 * p.n2)
    (hinj : ∀ i < L, ∀ j < L, n i = n j → i = j) :
    typeIIColumnNorm p ζ L q1 q2 n
        (fun k => p1 (k / L) * dopplerSum M Q k3 y z p2 φ k)
        (fun k => p1 (k / L) * dopplerSum M Q k3 yc zc p2c φc k) =
      (p.n1 : K) * p.n2 *
        eGamma L p1 (dopplerSum M Q k3 y z p2 φ) (dopplerSum M Q k3 yc zc p2c φc) :=
  eColumnNorm_eq p hζ ho1 ho2 hq L q1 q2 n p1 _ _ hn hinj

/-- The precoding matrices for `υ` layers have unit total power. -/
theorem dopplerCodebook_power (p : Panel) (hζ : IsPrimitiveRoot ζ (phaseOrder p))
    (ho1 : 0 < p.o1) (ho2 : 0 < p.o2) (hq : 0 < quarterTurn p) (L q1 q2 v : Nat)
    (hv : (v : K) ≠ 0) (hN : (p.n1 : K) * p.n2 ≠ 0) (n : Nat → Nat)
    (p1 s sc : Nat → Nat → K) (hn : ∀ i < L, n i < p.n1 * p.n2)
    (hinj : ∀ i < L, ∀ j < L, n i = n j → i = j)
    (hγ : ∀ l < v, eGamma L (p1 l) (s l) (sc l) ≠ 0) :
    ∑ l ∈ Finset.range v, (v : K)⁻¹ *
        (((p.n1 : K) * p.n2 * eGamma L (p1 l) (s l) (sc l))⁻¹ *
          typeIIColumnNorm p ζ L q1 q2 n (fun k => p1 l (k / L) * s l k)
            (fun k => p1 l (k / L) * sc l k)) = 1 :=
  eCodebook_power p hζ ho1 ho2 hq L q1 q2 v hv hN n p1 s sc hn hinj hγ

end Doppler

/-! ### Predicted PMI port selection and the refined codebook -/

/-- The port selection codebook for predicted PMI takes its ports from clause
5.2.2.2.4 and `(α, M, β)` with their restrictions from clause 5.2.2.2.7. -/
@[req "REQ-38214-5.2.2.2.11-002"]
def dopplerPsAllowed (ports k : Nat) (r : Fin 16) : Bool :=
  ePsPortsValid ports && r17Allowed ports k r

/-- The CSI-RS resources of the port selection codebook for predicted PMI: `K ∈ {4,8,12}`
aperiodic ones or a single periodic or semi-persistent one, each with the ports of clause
5.2.2.2.4. -/
@[req "REQ-38214-5.2.2.2.11-001"]
def dopplerPsResourcesValid (aperiodic : Bool) (k ports : Nat) : Bool :=
  (if aperiodic then [4, 8, 12].contains k else k == 1) && ePsPortsValid ports

/-- `(α, M, β)` of `paramCombinationDoppler-PS-r18`: the mapping of Table 5.2.2.2.7-1 with the
restrictions of clause 5.2.2.2.7. -/
@[req "REQ-38214-5.2.2.2.11-003"]
def dopplerPsParamComb (ports k : Nat) (r : Fin 16) : Option R17Params :=
  if dopplerPsAllowed ports k r then r17ParamComb k else none

/-- `valueOfN-Doppler-r18` and `R`, as in clause 5.2.2.2.7. -/
@[req "REQ-38214-5.2.2.2.11-004" "REQ-38214-5.2.2.2.11-005"]
def dopplerPsValid (M N R : Nat) : Bool := r17ValidN M N && r17ValidR M R

/-- `typeII-PortSelectionRI-Restriction-r18`. -/
@[req "REQ-38214-5.2.2.2.11-006" "REQ-38214-5.2.2.2.11-007" "REQ-38214-5.2.2.2.11-008"
  "REQ-38214-5.2.2.2.11-009"]
def dopplerPsRankAllowed (r : Fin 16) (v : Nat) : Bool := r17RankAllowed r v

/-- Only `N₄ = 1`: the PMI and the codebook are those of clause 5.2.2.2.7. -/
def dopplerPsN4Valid (n4 : Nat) : Bool := n4 = 1

/-- The port selection codebook indicates `N₃` precoding matrices for one slot interval of `d`
slots, `vectorLengthDD` giving `N₄ = 1`. -/
@[req "REQ-38214-5.2.2.2.11-010"]
def dopplerPsIntervals (N3 N4 d : Nat) : Option (List (Nat × Nat × Nat)) :=
  if dopplerPsN4Valid N4 then dopplerPmiIntervals N3 N4 d else none

/-- The refined codebook for 48, 64 and 128 ports uses the panels of Table
5.2.2.2.1a-1. -/
@[req "REQ-38214-5.2.2.2.11-012" "REQ-38214-5.2.2.2.11-014" "REQ-38214-5.2.2.2.11-015"]
def dopplerR19Panel (ports n1 n2 : Nat) : Option Panel :=
  (r19Configs.find? fun c => c.1 == ports && c.2.n1 == n1 && c.2.n2 == n2).map (·.2)

/-- `paramCombination-Doppler-r19` maps as Table 5.2.2.2.10-1 and is not 8 or 9 with
a rank above 2 allowed or with `R = 2`. -/
@[req "REQ-38214-5.2.2.2.11-017" "REQ-38214-5.2.2.2.11-018" "REQ-38214-5.2.2.2.11-019"
  "REQ-38214-5.2.2.2.11-020"]
def paramCombDopplerR19 (k R : Nat) (r : Fin 16) : Option EParams :=
  if (k = 8 || k = 9) && (rankAbove2 r || R = 2) then none else paramCombDoppler k

/-- `R`, the rank restriction and `N₄` of the refined codebook. -/
@[req "REQ-38214-5.2.2.2.11-021" "REQ-38214-5.2.2.2.11-022" "REQ-38214-5.2.2.2.11-023"]
def dopplerR19Valid (r : Fin 16) (R v n4 : Nat) : Bool :=
  validR R && eRankAllowed r v && dopplerN4Valid n4

/-! ### Test vectors -/

#guard cjtPsAllowed 2 1 1 4 0 && !cjtPsAllowed 2 4 2 4 0 && !cjtPsAllowed 2 5 4 32 0
#guard paramCombDopplerAllowed 32 9 1 0 && !paramCombDopplerAllowed 32 9 2 0
#guard (List.range 4).map (fun f => remapF 4 f 2) == [2, 3, 0, 1]
#guard dopplerI18 2 1 1 1 (fun i => i % 2 == 0) == 2
#guard r19PsPorts 4 16 == some 64 && r19PsPorts 2 16 == none

end FiveGLean.TS38214.Csi
