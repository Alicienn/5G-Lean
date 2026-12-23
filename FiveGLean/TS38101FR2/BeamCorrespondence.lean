/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.PowerClass

/-!
# TS 38.101-2 clause 6.6: beam correspondence

Beam correspondence is the ability of a UE to choose its uplink beam from what
it receives on the downlink, without trying beams one after the other on the
uplink. The requirement combines the peak and spherical coverage limits of the
power class with, for UEs that need uplink beam sweeping, a tolerance on how
much worse the self-chosen beam is than the best one.
-/

namespace FiveGLean.TS38101FR2

/-- Beam correspondence capabilities of a UE: `beamCorrespondenceWithoutUL-BeamSweeping`,
`beamCorrespondenceSSB-based-r16` and `beamCorrespondenceCSI-RS-based-r16`. -/
structure BcCaps where
  withoutSweeping : Bool
  ssbBased : Bool
  csiRsBased : Bool
  deriving DecidableEq, Repr

/-- The capabilities a UE of the class, possibly of FR2-2, is allowed to report:
FR2-2 UEs and power class 7 UEs support correspondence without sweeping, power
class 6 UEs also support the SSB based one. -/
@[req "REQ-38101-2-6.6.4.1-001" "REQ-38101-2-6.6.7.1-001" "REQ-38101-2-6.6.8.1-001"]
def bcCapsValid (pc : PowerClass) (fr22 : Bool) (c : BcCaps) : Bool :=
  (!fr22 || c.withoutSweeping) &&
  (decide (pc ≠ .pc6) || (c.withoutSweeping && c.ssbBased)) &&
  (decide (pc ≠ .pc7) || c.withoutSweeping)

/-- Side conditions under which the peak and spherical coverage requirements are
verified. -/
inductive BcCondition
  | basic | ssbBased | csiRsBased | initialAccess
  deriving DecidableEq, Repr

/-- What a UE has to show to meet the beam correspondence requirement. -/
structure BcObligation where
  /-- Whether the measurement uses uplink beam sweeping. -/
  sweeping : Bool
  /-- Side conditions under which the limits are verified. -/
  conditions : List BcCondition
  /-- Whether the tolerance requirement has to be verified. -/
  tolerance : Bool
  /-- Whether the UE has to support uplink beam management. -/
  ulBeamManagement : Bool
  deriving DecidableEq, Repr

/-- Side conditions of a UE's capabilities: the enhanced ones it supports, the
basic ones otherwise. -/
def bcConditions (c : BcCaps) : List BcCondition :=
  match c.ssbBased, c.csiRsBased with
  | false, false => [.basic]
  | ssb, csi =>
    (if ssb then [.ssbBased] else []) ++ (if csi then [.csiRsBased] else [])

/-- The obligation of a power class 3 UE in `RRC_CONNECTED`: without the
capability for correspondence without sweeping it is measured with sweeping and
also has to meet the tolerance and support uplink beam management. -/
@[req "REQ-38101-2-6.6.4.1-002" "REQ-38101-2-6.6.4.1-005" "REQ-38101-2-6.6.4.1-006"]
def bcObligation (c : BcCaps) : BcObligation where
  sweeping := !c.withoutSweeping
  conditions := bcConditions c
  tolerance := !c.withoutSweeping
  ulBeamManagement := !c.withoutSweeping

/-- A UE that supports correspondence without sweeping is measured with its own
beams and is taken to meet the tolerance. -/
@[req "REQ-38101-2-6.6.4.1-003" "REQ-38101-2-6.6.4.1-004"]
theorem bcObligation_withoutSweeping (c : BcCaps) (h : c.withoutSweeping = true) :
    (bcObligation c).sweeping = false ∧ (bcObligation c).tolerance = false ∧
      (c.ssbBased = true → .ssbBased ∈ (bcObligation c).conditions) ∧
      (c.csiRsBased = true → .csiRsBased ∈ (bcObligation c).conditions) := by
  refine ⟨by simp [bcObligation, h], by simp [bcObligation, h], ?_, ?_⟩
  · intro hs
    cases hc : c.csiRsBased <;> simp [bcObligation, bcConditions, hs, hc]
  · intro hc
    cases hs : c.ssbBased <;> simp [bcObligation, bcConditions, hs, hc]

/-- Without the capability, the enhanced side conditions still apply, with beam
sweeping, the tolerance and uplink beam management on top. -/
@[req "REQ-38101-2-6.6.4.1-007" "REQ-38101-2-6.6.4.1-008" "REQ-38101-2-6.6.4.1-009"
  "REQ-38101-2-6.6.4.1-010"]
theorem bcObligation_sweeping (c : BcCaps) (h : c.withoutSweeping = false) :
    (bcObligation c).sweeping = true ∧ (bcObligation c).tolerance = true ∧
      (bcObligation c).ulBeamManagement = true ∧
      (c.ssbBased = true → .ssbBased ∈ (bcObligation c).conditions) ∧
      (c.csiRsBased = true → .csiRsBased ∈ (bcObligation c).conditions) := by
  refine ⟨by simp [bcObligation, h], by simp [bcObligation, h],
    by simp [bcObligation, h], ?_, ?_⟩
  · intro hs
    cases hc : c.csiRsBased <;> simp [bcObligation, bcConditions, hs, hc]
  · intro hc
    cases hs : c.ssbBased <;> simp [bcObligation, bcConditions, hs, hc]

/-- Power class 3 without simultaneous multi-direction operation states the
requirement only with the SSB based side conditions, without sweeping. -/
@[req "REQ-38101-2-6.6N.4-001"]
def bcObligationNonSimultaneous (c : BcCaps) : Option BcObligation :=
  if c.withoutSweeping && c.ssbBased then
    some ⟨false, [.ssbBased], false, false⟩
  else none

/-! ## Measurements and verdict -/

/-- Result of one spherical measurement: peak EIRP and grid samples. -/
structure BcMeasurement where
  peak : Db
  grid : List GridSample
  deriving Repr

/-- The peak and spherical coverage limits of the class are met in the given
mode. -/
def limitsMet (pc : PowerClass) (supported : List Band) (b : Band) (mode : RrcMode)
    (m : BcMeasurement) : Bool :=
  peakCompliant pc supported b mode m.peak &&
    sphericalCompliant pc supported b mode m.grid

/-- In `RRC_CONNECTED`, every side condition of the obligation is verified with
the measurement taken under it. -/
@[req "REQ-38101-2-6.6.6.1-001" "REQ-38101-2-6.6.6.1-002" "REQ-38101-2-6.6.6.1-003"]
def bcLimitsMet (pc : PowerClass) (supported : List Band) (b : Band)
    (c : BcCaps) (measure : BcCondition → BcMeasurement) : Bool :=
  (bcConditions c).all fun k => limitsMet pc supported b .connected (measure k)

/-- Power class 6 verifies the SSB based side conditions, and the CSI-RS based
ones when supported. -/
@[req "REQ-38101-2-6.6.7.1-002" "REQ-38101-2-6.6.7.1-003"]
theorem bcLimitsMet_pc6 (supported : List Band) (b : Band) (c : BcCaps)
    (measure : BcCondition → BcMeasurement) (h : bcCapsValid .pc6 false c = true) :
    bcLimitsMet .pc6 supported b c measure = true ↔
      limitsMet .pc6 supported b .connected (measure .ssbBased) = true ∧
      (c.csiRsBased = true →
        limitsMet .pc6 supported b .connected (measure .csiRsBased) = true) := by
  have hs : c.ssbBased = true := by
    simp [bcCapsValid] at h
    exact h.2
  cases hc : c.csiRsBased <;> simp [bcLimitsMet, bcConditions, hs, hc]

/-- Power class 7 verifies the basic limits, or the supported enhanced ones. -/
@[req "REQ-38101-2-6.6.8.1-002" "REQ-38101-2-6.6.8.1-003" "REQ-38101-2-6.6.8.1-004"]
theorem bcLimitsMet_pc7 (supported : List Band) (b : Band) (c : BcCaps)
    (measure : BcCondition → BcMeasurement) :
    bcLimitsMet .pc7 supported b c measure = true ↔
      (c.ssbBased = false → c.csiRsBased = false →
        limitsMet .pc7 supported b .connected (measure .basic) = true) ∧
      (c.ssbBased = true →
        limitsMet .pc7 supported b .connected (measure .ssbBased) = true) ∧
      (c.csiRsBased = true →
        limitsMet .pc7 supported b .connected (measure .csiRsBased) = true) := by
  cases hs : c.ssbBased <;> cases hc : c.csiRsBased <;>
    simp [bcLimitsMet, bcConditions, hs, hc]

/-- In initial access and `RRC_INACTIVE` the requirement is spherical coverage
alone, with the UE's own beams and the initial access side conditions. -/
@[req "REQ-38101-2-6.6.4.1-011" "REQ-38101-2-6.6.2.1-001" "REQ-38101-2-6.6.6.1-004"
  "REQ-38101-2-6.6.7.1-004"]
def bcIdleMet (pc : PowerClass) (supported : List Band) (b : Band) (mode : RrcMode)
    (measure : BcCondition → BcMeasurement) : Bool :=
  sphericalCompliant pc supported b mode (measure .initialAccess).grid

/-- For power class 7 as for the others, the peak limit does not take part in the
initial access verdict. -/
@[req "REQ-38101-2-6.6.8.1-005"]
theorem bcIdleMet_ignores_peak (pc : PowerClass) (supported : List Band) (b : Band)
    (mode : RrcMode) (hm : mode ≠ .connected)
    (measure : BcCondition → BcMeasurement) :
    limitsMet pc supported b mode (measure .initialAccess) =
      bcIdleMet pc supported b mode measure := by
  have : requiredPeak pc supported b mode = none := by
    cases mode with
    | connected => exact absurd rfl hm
    | initialAccess | inactive => rfl
  simp [limitsMet, peakCompliant, bcIdleMet, this]

/-! ## Side conditions -/

/-- Downlink reference signals provided during a beam correspondence test. -/
structure BcSetup where
  ssb : Bool
  csiRs : Bool
  /-- SSB and CSI-RS are quasi co-located of Type D. -/
  typeDQcl : Bool
  deriving DecidableEq, Repr

/-- A test setup is usable when both reference signals are provided and they stay
quasi co-located of Type D. -/
@[req "REQ-38101-2-6.6.4.3.1-001" "REQ-38101-2-6.6.6.3.1-001"
  "REQ-38101-2-6.6.8.3.1-001"]
def bcSetupValid (s : BcSetup) : Bool := s.ssb && s.csiRs && s.typeDQcl

/-! ## Tolerance -/

/-- Maximum beam correspondence tolerance `∆EIRP_BC` of power class 3
(Table 6.6.4.2-1). -/
def bcToleranceLimit : Band → Option Db
  | .n257 => some 30
  | .n258 => some 30
  | .n259 => some 32
  | .n260 => some 32
  | .n261 => some 30
  | .n262 => some 32
  | .n263 => none

/-- A grid point of the tolerance test: the EIRP of the beam the UE chooses by
itself (`EIRP1`) and of the best beam found by uplink sweeping (`EIRP2`). -/
structure BcPoint where
  autonomous : Db
  best : Db
  deriving DecidableEq, Repr

/-- The link angles over which the tolerance is taken: those in the upper half of
the distribution of `EIRP2`. -/
def bcLinkAngles (grid : List BcPoint) : List BcPoint :=
  match percentile 50 (grid.map (·.best)) with
  | some m => grid.filter fun p => decide (m ≤ p.best)
  | none => []

/-- `∆EIRP_BC = EIRP2 − EIRP1` over the link angles. -/
def bcLosses (grid : List BcPoint) : List Int :=
  (bcLinkAngles grid).map fun p => p.best - p.autonomous

/-- The tolerance requirement: the 85th percentile of `∆EIRP_BC` does not exceed
the limit of the band. -/
def bcToleranceMet (b : Band) (grid : List BcPoint) : Bool :=
  match bcToleranceLimit b with
  | some l => percentileAtMost 85 l (bcLosses grid)
  | none => false

/-- A grid with points always has link angles to assess. -/
theorem bcLinkAngles_ne_nil (grid : List BcPoint) (h : grid ≠ []) :
    bcLinkAngles grid ≠ [] := by
  unfold bcLinkAngles percentile
  have hlen : 0 < grid.length := List.length_pos_iff.2 h
  have hi : percentileIndex 50 (grid.map (·.best)).length <
      (ascending (grid.map (·.best))).length := by
    rw [ascending_length, List.length_map]
    unfold percentileIndex
    omega
  rw [List.getElem?_eq_getElem hi]
  have hmem := (ascending_perm (grid.map (·.best))).mem_iff.1 (List.getElem_mem hi)
  obtain ⟨p, hp, heq⟩ := List.mem_map.1 hmem
  intro hnil
  have : p ∈ grid.filter fun q =>
      decide ((ascending (grid.map (·.best)))[percentileIndex 50
        (grid.map (·.best)).length] ≤ q.best) := by
    rw [List.mem_filter, decide_eq_true_eq, heq]
    exact ⟨hp, Int.le_refl _⟩
  simp only at hnil
  rw [hnil] at this
  exact absurd this List.not_mem_nil

/-- A UE whose own beam is never more than the limit below the best one meets the
tolerance. -/
theorem bcToleranceMet_of_bounded (b : Band) (l : Int) (hl : bcToleranceLimit b = some l)
    (grid : List BcPoint) (hne : grid ≠ [])
    (h : ∀ p ∈ grid, p.best - p.autonomous ≤ l) : bcToleranceMet b grid = true := by
  unfold bcToleranceMet
  rw [hl]
  simp only [percentileAtMost, decide_eq_true_eq]
  have hlen : (bcLosses grid).length = (bcLinkAngles grid).length := List.length_map _
  have hne' : bcLosses grid ≠ [] := by
    intro hnil
    apply bcLinkAngles_ne_nil grid hne
    unfold bcLosses at hnil
    exact List.map_eq_nil_iff.1 hnil
  have all : countAtMost l (bcLosses grid) = (bcLosses grid).length := by
    unfold countAtMost
    rw [List.countP_eq_length]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [decide_eq_true_eq]
    apply h
    unfold bcLinkAngles at hp
    split at hp
    · exact (List.mem_filter.1 hp).1
    · exact absurd hp List.not_mem_nil
  refine ⟨hne', ?_⟩
  rw [all]
  exact Nat.mul_le_mul_right _ (by decide)

/-- Spherical coverage reached with the UE's own beams is also reached with beam
sweeping, whose beams are at least as strong in every direction. -/
theorem coverage_with_sweeping (p : Nat) (limit : Int) (grid : List BcPoint)
    (hbest : ∀ q ∈ grid, q.autonomous ≤ q.best)
    (h : percentileAtLeast p limit (grid.map (·.autonomous)) = true) :
    percentileAtLeast p limit (grid.map (·.best)) = true := by
  refine percentileAtLeast_mono p limit (by simp) (fun i hi => ?_) h
  have hi' : i < grid.length := by simpa using hi
  rw [List.getElem_map, List.getElem_map]
  exact hbest _ (List.getElem_mem hi')

/-! ## Applicability of the enhanced requirements -/

/-- Outcomes of the enhanced tests: the SSB based one, the minimum peak EIRP
under CSI-RS based side conditions in the direction found by the SSB based test,
and the full CSI-RS based one. -/
structure EnhancedResults where
  ssbPass : Bool
  csiPeakOnSsbDirection : Bool
  csiPass : Bool
  deriving DecidableEq, Repr

/-- Whether the enhanced beam correspondence requirements are met (clauses
6.6.4.4, 6.6.6.4, 6.6.7.4 and 6.6.8.4). -/
def enhancedMet (c : BcCaps) (r : EnhancedResults) : Bool :=
  match c.ssbBased, c.csiRsBased with
  | true, true => r.ssbPass && (r.csiPeakOnSsbDirection || r.csiPass)
  | true, false => r.ssbPass
  | false, true => r.csiPass
  | false, false => true

/-- A UE supporting one of the two enhanced types has to meet that one. -/
@[req "REQ-38101-2-6.6.4.4-001" "REQ-38101-2-6.6.6.4-001" "REQ-38101-2-6.6.7.4-001"
  "REQ-38101-2-6.6.8.4-001"]
theorem enhancedMet_single (c : BcCaps) (r : EnhancedResults)
    (h : c.ssbBased ≠ c.csiRsBased) :
    enhancedMet c r = true ↔
      (c.ssbBased = true → r.ssbPass = true) ∧
      (c.csiRsBased = true → r.csiPass = true) := by
  unfold enhancedMet
  cases hs : c.ssbBased <;> cases hc : c.csiRsBased <;> simp [hs, hc] at h ⊢

/-- A UE supporting both has to meet both, where a CSI-RS peak EIRP met in the
SSB direction stands for the CSI-RS based test. -/
@[req "REQ-38101-2-6.6.4.4-002" "REQ-38101-2-6.6.6.4-002" "REQ-38101-2-6.6.7.4-002"
  "REQ-38101-2-6.6.8.4-002"]
theorem enhancedMet_both (c : BcCaps) (r : EnhancedResults) (hs : c.ssbBased = true)
    (hc : c.csiRsBased = true) :
    enhancedMet c r = true ↔
      r.ssbPass = true ∧ (r.csiPeakOnSsbDirection = true ∨ r.csiPass = true) := by
  simp [enhancedMet, hs, hc]

/-- Verification starts with the SSB based side conditions: failing them fails
the whole requirement. -/
@[req "REQ-38101-2-6.6.4.4-003" "REQ-38101-2-6.6.6.4-003" "REQ-38101-2-6.6.7.4-003"
  "REQ-38101-2-6.6.8.4-003"]
theorem enhancedMet_ssb_fail (c : BcCaps) (r : EnhancedResults) (hs : c.ssbBased = true)
    (h : r.ssbPass = false) : enhancedMet c r = false := by
  unfold enhancedMet
  cases hc : c.csiRsBased <;> simp [hs, h]

/-- If the CSI-RS peak EIRP is not met in the SSB direction, the CSI-RS based
test is needed. -/
@[req "REQ-38101-2-6.6.4.4-004" "REQ-38101-2-6.6.6.4-004" "REQ-38101-2-6.6.7.4-004"
  "REQ-38101-2-6.6.8.4-004"]
theorem enhancedMet_fallback (c : BcCaps) (r : EnhancedResults) (hs : c.ssbBased = true)
    (hc : c.csiRsBased = true) (h : r.csiPeakOnSsbDirection = false) :
    enhancedMet c r = true ↔ r.ssbPass = true ∧ r.csiPass = true := by
  simp [enhancedMet, hs, hc, h]

end FiveGLean.TS38101FR2
