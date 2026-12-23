/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CellGroups

/-!
# TS 36.213: sharing the uplink power budget (clauses 5.1.1.1 and 5.1.4)

Powers here are linear (natural numbers of a fixed power unit), because these rules add and
scale powers. A transmission that must be reduced is scaled by a factor common to all
reduced serving cells, and a factor of zero is allowed for some cells.

* Common scaling into a budget, and the rules of multiple timing advance groups: PUSCH/PUCCH
  overlapping portions, SRS dropping, PRACH in parallel with SRS or PUSCH/PUCCH, the dropping
  of transmissions of different durations and the LAA scaling assumption.
* E-UTRA dual connectivity: which mode applies, PRACH of the two cell groups, the power
  available to PUSCH without UCI in Mode 1 and the cell group power of Mode 2.
-/

namespace FiveGLean.TS36213.Power

/-! ### Scaling into a budget -/

/-- The powers scaled by the common factor `budget / total`, rounded down, when their sum
exceeds the budget; unchanged otherwise. -/
def scaleInto (budget : Nat) (powers : List Nat) : List Nat :=
  if powers.sum ≤ budget then powers
  else powers.map (fun p => p * budget / powers.sum)

private theorem sum_floor_mul_le (budget s : Nat) (l : List Nat) :
    (l.map (fun p => p * budget / s)).sum * s ≤ l.sum * budget := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

/-- The scaled powers never exceed the budget. -/
theorem scaleInto_sum_le (budget : Nat) (powers : List Nat) :
    (scaleInto budget powers).sum ≤ budget := by
  unfold scaleInto
  split
  · assumption
  · rename_i h
    have hs : 0 < powers.sum := by omega
    have h1 := sum_floor_mul_le budget powers.sum powers
    have h2 : powers.sum * budget = budget * powers.sum := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right (h2 ▸ h1) hs

/-- Scaling never increases a power. -/
theorem scaleInto_le (budget : Nat) (powers : List Nat) (h : budget < powers.sum) :
    scaleInto budget powers = powers.map (fun p => p * budget / powers.sum) := by
  unfold scaleInto
  rw [ite_eq_right (by omega)]

/-- With multiple TAGs, when PUCCH/PUSCH of one cell overlaps the first symbol of PUSCH or
PUCCH of a cell of another TAG, the UE scales its transmissions so that the total on the
overlapped portion does not exceed `P_CMAX`. -/
@[req "REQ-36213-5.1.1.1-021" "REQ-36213-5.1.1.1-022"]
def overlapScaling (pcmax : Nat) (onPortion : List Nat) : List Nat := scaleInto pcmax onPortion

/-- The serving cells that are scaled use one common factor, some of which may be zero. -/
@[req "REQ-36213-5.1.1.1-020" "REQ-36213-5.1.4.1-002"]
def commonFactorScaling (budget total power : Nat) : Nat := power * budget / total

/-- The common factor applied to every power is what `scaleInto` does. -/
theorem scaleInto_eq_commonFactor (budget : Nat) (powers : List Nat) (h : budget < powers.sum) :
    scaleInto budget powers = powers.map (commonFactorScaling budget powers.sum) :=
  scaleInto_le budget powers h

/-- Whether the SRS is transmitted in an overlapped symbol: it is dropped when the total power
on the symbol would exceed the budget. -/
@[req "REQ-36213-5.1.1.1-023" "REQ-36213-5.1.1.1-024" "REQ-36213-5.1.1.1-025" "REQ-36213-5.1.1.1-026"]
def srsKept (pcmax otherPower srsPower : Nat) : Bool := decide (otherPower + srsPower ≤ pcmax)

/-- A kept SRS fits in the budget together with the other transmissions of the symbol. -/
theorem srsKept_fits (pcmax other srs : Nat) (h : srsKept pcmax other srs = true) :
    other + srs ≤ pcmax := by simpa [srsKept] using h

/-- PRACH in a secondary cell in parallel with SRS of another TAG: the SRS is dropped when the
total would exceed the budget. -/
@[req "REQ-36213-5.1.1.1-027"]
def srsKeptWithPrach (pcmax prach srs : Nat) : Bool := srsKept pcmax prach srs

/-- PRACH in a secondary cell in parallel with PUSCH/PUCCH of another TAG: the PUSCH/PUCCH
powers are reduced to what the PRACH leaves. -/
@[req "REQ-36213-5.1.1.1-028"]
def scaleAroundPrach (pcmax prach : Nat) (others : List Nat) : List Nat :=
  scaleInto (pcmax - prach) others

/-- With the PRACH within the budget, the reduced transmissions and the PRACH fit together. -/
theorem scaleAroundPrach_fits (pcmax prach : Nat) (others : List Nat) (h : prach ≤ pcmax) :
    prach + (scaleAroundPrach pcmax prach others).sum ≤ pcmax := by
  have := scaleInto_sum_le (pcmax - prach) others
  unfold scaleAroundPrach; omega

/-! ### Transmissions of different durations -/

/-- An uplink transmission of some serving cell, with its duration class (subframe, slot or
subslot) and linear power. -/
structure Tx where
  duration : Nat
  power : Nat
deriving DecidableEq, Repr

/-- The total power of a list of transmissions. -/
def totalPower (l : List Tx) : Nat := (l.map Tx.power).sum

/-- Whether all transmissions have the same duration. -/
def sameDuration (l : List Tx) : Bool :=
  match l with
  | [] => true
  | t :: r => r.all (fun x => x.duration == t.duration)

/-- The UE drops the transmissions one by one, in the dropping order of clause 5.1.5 given by
the list (first dropped first), while the total exceeds `P_CMAX` and there are still
transmissions of different durations. -/
@[req "REQ-36213-5.1.1.1-019"]
def dropByDuration (pcmax : Nat) : List Tx → List Tx
  | [] => []
  | t :: r =>
    if totalPower (t :: r) ≤ pcmax ∨ sameDuration (t :: r) then t :: r
    else dropByDuration pcmax r

/-- Dropping ends with the total within the budget or with one duration only. -/
theorem dropByDuration_spec (pcmax : Nat) (l : List Tx) :
    totalPower (dropByDuration pcmax l) ≤ pcmax ∨ sameDuration (dropByDuration pcmax l) = true := by
  induction l with
  | nil => right; rfl
  | cons t r ih =>
    unfold dropByDuration
    split
    · assumption
    · exact ih

/-- A LAA SCell UE may compute the scaling factor assuming it transmits PUSCH (or SRS) on the
LAA SCell, whether or not the channel access lets it: the scaling input does not depend on the
access outcome. -/
@[req "REQ-36213-5.1.1.1-029" "REQ-36213-5.1.3.1-002"]
def laaScalingInput (others : List Nat) (laaPower : Nat) (_channelAccessOk : Bool) : List Nat :=
  laaPower :: others

/-- The assumption is the same with and without channel access. -/
theorem laaScalingInput_indep (others : List Nat) (p : Nat) (a b : Bool) :
    laaScalingInput others p a = laaScalingInput others p b := rfl

/-! ### Dual connectivity: which procedure (clause 5.1.4) -/

/-- The dual connectivity power control mode. -/
inductive DcMode where
  | mode1
  | mode2
deriving DecidableEq, Repr

/-- The mode a UE with several cell groups uses: Mode 1 for a UE that supports synchronous but
not asynchronous dual connectivity, or supports both and `powerControlMode` indicates Mode 1,
when the uplink timing difference is within the synchronous requirement; Mode 2 when both are
supported and `powerControlMode` does not indicate Mode 1. -/
@[req "REQ-36213-5.1.4-001" "REQ-36213-5.1.4-005"]
def dcMode (supportsSync supportsAsync indicatesMode1 timingWithinSync : Bool) : Option DcMode :=
  if supportsSync && supportsAsync && !indicatesMode1 then some .mode2
  else if ((supportsSync && !supportsAsync) || (supportsSync && supportsAsync && indicatesMode1))
      && timingWithinSync then some .mode1
  else none

/-! ### PRACH of the two cell groups -/

/-- When the SCG PRACH conflicts with the PCell PRACH (Mode 1: the subframes overlap by more
than one symbol), the PCell PRACH keeps its power and the SCG PRACH is dropped (`none`) or
reduced so that the total fits. -/
@[req "REQ-36213-5.1.4-002" "REQ-36213-5.1.4-003"]
def AllowedScgPrach (pcmax pcell scg : Nat) (result : Option Nat) : Prop :=
  match result with
  | none => True
  | some p => p ≤ scg ∧ pcell + p ≤ pcmax

/-- Every allowed result keeps the total within the budget when the PCell PRACH fits. -/
theorem allowedScgPrach_fits (pcmax pcell scg : Nat) (r : Option Nat)
    (h : AllowedScgPrach pcmax pcell scg r) (hp : pcell ≤ pcmax) : pcell + r.getD 0 ≤ pcmax := by
  cases r with
  | none => simpa using hp
  | some p => exact h.2

/-- The UE may send a power ramping suspension indicator to higher layers if, and only if, it
adjusted the SCG PRACH power. -/
@[req "REQ-36213-5.1.4-004" "REQ-36213-5.1.4-008"]
def mayIndicateSuspension (scg : Nat) (result : Option Nat) : Bool :=
  match result with
  | some p => decide (p < scg)
  | none => false

/-- Mode 2: the conflict exists when the two PRACH starts differ by less than the threshold,
the PCell PRACH was ready at least one subframe before, and the total exceeds the budget. -/
@[req "REQ-36213-5.1.4-006" "REQ-36213-5.1.4-007"]
def mode2PrachConflict (startDiff threshold pcmax pcell scg : Nat) (pcellReady : Bool) : Bool :=
  decide (startDiff < threshold) && pcellReady && decide (pcmax < pcell + scg)

/-! ### Mode 1: power for PUSCH without UCI -/

/-- Table 5.1.4.2-1: the guaranteed share `γ` in percent for `p-MeNB` and `p-SeNB`. -/
def gammaPct : Fin 16 → Nat :=
  fun p => [0, 5, 10, 15, 20, 30, 37, 44, 50, 56, 63, 70, 80, 90, 95, 100].getD p.val 0

/-- The shares of Table 5.1.4.2-1 are percentages in increasing order. -/
theorem gammaPct_mono : ∀ p q : Fin 16, p ≤ q → gammaPct p ≤ gammaPct q ∧ gammaPct q ≤ 100 := by
  decide

/-- The share of a cell group of the budget `pcmax`. -/
def share (pcmax gamma : Nat) : Nat := pcmax * gamma / 100

/-- The power left to the PUSCH without UCI of CG1:
`S3 = P_CMAX − P_u3 − P_q3 − min(max(0, P_CMAX γ_CG2/100 − P_q3), P'_q3)`,
where `P_u3` is what CG1 already uses with higher priority, `P_q3` what CG2 uses with higher
priority and `P'_q3` the remaining demand of CG2. -/
@[req "REQ-36213-5.1.4.1-001"]
def mode1Residual (pcmax gamma2 pu3 pq3 pq3' : Nat) : Nat :=
  pcmax - pu3 - pq3 - min (share pcmax gamma2 - pq3) pq3'

/-- The residual never exceeds the budget. -/
theorem mode1Residual_le (pcmax g u q q' : Nat) : mode1Residual pcmax g u q q' ≤ pcmax - u := by
  unfold mode1Residual; omega

/-- When CG2 asks for at least its guaranteed share, that share is kept for it. -/
theorem mode1Residual_keeps_share (pcmax g u q q' : Nat) (hq : q ≤ share pcmax g)
    (hd : share pcmax g ≤ q + q') (hfit : u + share pcmax g ≤ pcmax) :
    mode1Residual pcmax g u q q' + u + share pcmax g = pcmax := by
  unfold mode1Residual; omega

/-! ### Mode 2: the power of one cell group -/

/-- When the transmissions of subframe `i1` of CG1 cannot overlap subframe `i2` of CG2:
`min(P_q1, P_CMAX − P_PRACH_CG1 − P_CG2(i2 − 1) − P_PRACH_CG2(i2 − 1))`. -/
@[req "REQ-36213-5.1.4.2-001"]
def mode2NoOverlap (pq1 pcmax prach1 cg2Prev prach2Prev : Nat) : Nat :=
  min pq1 (pcmax - prach1 - cg2Prev - prach2Prev)

/-- Otherwise: `min(P_q1, P_CMAX − P_PRACH_CG1 − max(P_CMAX γ_CG2/100,
P_CG2(i2 − 1) + P_PRACH_CG2(i2 − 1), P_PRACH_CG2(i2)))`. -/
@[req "REQ-36213-5.1.4.2-002"]
def mode2Overlap (pq1 pcmax gamma2 prach1 cg2Prev prach2Prev prach2 : Nat) : Nat :=
  min pq1 (pcmax - prach1 - max (share pcmax gamma2) (max (cg2Prev + prach2Prev) prach2))

/-- Overlap can only lower the power of the cell group. -/
theorem mode2Overlap_le_noOverlap (pq1 pcmax g prach1 prev prevPrach prach2 : Nat) :
    mode2Overlap pq1 pcmax g prach1 prev prevPrach prach2 ≤
      mode2NoOverlap pq1 pcmax prach1 prev prevPrach := by
  unfold mode2Overlap mode2NoOverlap; omega

/-- With overlap the guaranteed share of CG2 is never taken. -/
theorem mode2Overlap_keeps_share (pq1 pcmax g prach1 prev prevPrach prach2 : Nat)
    (h : prach1 + share pcmax g ≤ pcmax) :
    mode2Overlap pq1 pcmax g prach1 prev prevPrach prach2 + share pcmax g ≤ pcmax := by
  unfold mode2Overlap; omega

/-! ### Overlapping portions with two cell groups -/

/-- The budget of the adjustments across timing advance groups of CG1: in Mode 1 the total
across all cell groups is bounded by `P_CMAX`; in Mode 2 the total of CG1 by `P_CG1`. -/
def cg1Budget (mode : DcMode) (pcmax otherGroups cg1 : Nat) : Nat :=
  match mode with
  | .mode1 => pcmax - otherGroups
  | .mode2 => cg1

/-- Mode 1: overlapping PUCCH/PUSCH of CG1 are adjusted so that the total across all cell
groups does not exceed `P_CMAX`. -/
@[req "REQ-36213-5.1.4.1-003" "REQ-36213-5.1.4.1-004"]
def mode1Overlap (pcmax cg2 : Nat) (cg1Powers : List Nat) : List Nat :=
  scaleInto (pcmax - cg2) cg1Powers

/-- The total of the two groups then fits. -/
theorem mode1Overlap_fits (pcmax cg2 : Nat) (l : List Nat) (h : cg2 ≤ pcmax) :
    cg2 + (mode1Overlap pcmax cg2 l).sum ≤ pcmax := by
  have := scaleInto_sum_le (pcmax - cg2) l
  unfold mode1Overlap; omega

/-- Mode 1: SRS of CG1 is dropped when the total across all cell groups exceeds `P_CMAX`, also
with PRACH of either group in parallel. -/
@[req "REQ-36213-5.1.4.1-005" "REQ-36213-5.1.4.1-006" "REQ-36213-5.1.4.1-007"]
def mode1SrsKept (pcmax otherPower srs : Nat) : Bool := srsKept pcmax otherPower srs

/-- Mode 1: PRACH in parallel with PUSCH/PUCCH of CG1 reduces the latter. -/
@[req "REQ-36213-5.1.4.1-008"]
def mode1AroundPrach (pcmax prach cg2 : Nat) (cg1Powers : List Nat) : List Nat :=
  scaleInto (pcmax - prach - cg2) cg1Powers

/-- Mode 2 with multiple TAGs in CG1: overlapping PUCCH/PUSCH of CG1 are bounded by the CG1
power `P_CG1`. -/
@[req "REQ-36213-5.1.4.2-003" "REQ-36213-5.1.4.2-004"]
def mode2TagOverlap (pcg1 : Nat) (cg1Powers : List Nat) : List Nat := scaleInto pcg1 cg1Powers

/-- Mode 2: SRS of CG1 is dropped when the CG1 total exceeds `P_CG1`. -/
@[req "REQ-36213-5.1.4.2-005" "REQ-36213-5.1.4.2-006" "REQ-36213-5.1.4.2-007"]
def mode2SrsKept (pcg1 otherPower srs : Nat) : Bool := srsKept pcg1 otherPower srs

/-- Mode 2: PRACH in a secondary cell of CG1 reduces the other CG1 transmissions. -/
@[req "REQ-36213-5.1.4.2-008"]
def mode2AroundPrach (pcg1 prach : Nat) (others : List Nat) : List Nat :=
  scaleInto (pcg1 - prach) others

/-- The role of a cell group when the dual connectivity procedures are applied to a DAPS
handover with `DAPS-PowerCoordinationInfo`: the target MCG plays the MCG and the source MCG the
SCG. -/
@[req "REQ-36213-5.1.4.2-009"]
def dapsGroup (isTarget : Bool) : CellGroup := if isTarget then .mcg else .scg

end FiveGLean.TS36213.Power
