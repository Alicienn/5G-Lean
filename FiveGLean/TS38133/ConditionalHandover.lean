/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 6.1.4 to 6.1.7 and 6.3: conditional handover, handover with PSCell and CLTM

The delay and interruption requirements are sums of terms. Each term given "up to" a value is an
input bounded by that value; terms defined in other clauses (RRC procedure delay, identification
and measurement times, TS 36.133 values) are inputs. Times are in ms unless stated otherwise.
-/

namespace FiveGLean.TS38133.ConditionalHandover

/-! ## Conditional handover (clause 6.1.4) -/

/-- `D_CHO = T_RRC + T_Event_DU + T_measure + T_CHO_execution + T_interrupt`. -/
def dCho (tRrc tEvent tMeasure tExec tInterrupt : Nat) : Nat :=
  tRrc + tEvent + tMeasure + tExec + tInterrupt

@[req "REQ-38133-6.1.4.2-001" "REQ-38133-6.1.4.4.1-001"]
theorem dCho_exec_bound (r e m x i : Nat) (h : x ≤ 10) :
    dCho r e m x i ≤ r + e + m + 10 + i := by
  unfold dCho; omega

/-- The NES-based requirements apply when the RRC message comes before the DCI 2-9
indication; without an indication no requirement applies. -/
def nesRequirementApplies (rrcAt : Nat) (dciAt : Option Nat) : Bool :=
  match dciAt with
  | some d => rrcAt < d
  | none => false

@[req "REQ-38133-6.1.4.2-002" "REQ-38133-6.1.4.4.1-002"]
theorem nesRequirementApplies_iff (r : Nat) (d : Option Nat) :
    nesRequirementApplies r d = true ↔ ∃ t, d = some t ∧ r < t := by
  cases d <;> simp [nesRequirementApplies]

/-- The measurement delay of intra- and inter-frequency conditional handover, measured without
TTT and L3 filtering, is below the identification time of clauses 9.2 and 9.3. -/
def measureDelayOk (measured tIdentify : Nat) : Bool := measured < tIdentify

@[req "REQ-38133-6.1.4.2.2-001" "REQ-38133-6.1.4.4.2-001"]
theorem measureDelayOk_intra (m t : Nat) : measureDelayOk m t = true ↔ m < t := by
  simp [measureDelayOk]

@[req "REQ-38133-6.1.4.2.2-002" "REQ-38133-6.1.4.4.2-002"]
theorem measureDelayOk_inter (m t : Nat) (h : t ≤ m) : measureDelayOk m t = false := by
  simp [measureDelayOk]; omega

/-- A cell that was lost and found again keeps the shorter `T_SSB_measurement_period` bound
when the timing moved by at most `3200 / 2^µ` T_c, without gap and without L3 filtering. -/
def redetectionBoundApplies (timingChangeTc mu : Nat) (gapAvailable l3Filter : Bool) : Bool :=
  timingChangeTc * 2 ^ mu ≤ 3200 && !gapAvailable && !l3Filter

@[req "REQ-38133-6.1.4.2.2-003" "REQ-38133-6.1.4.4.2-003"]
theorem redetectionBound_timing (c mu : Nat) (g f : Bool)
    (h : redetectionBoundApplies c mu g f = true) : c * 2 ^ mu ≤ 3200 ∧ g = false ∧ f = false := by
  simpa [redetectionBoundApplies, and_assoc] using h

/-- UE processing time of the CHO interruption: 40 ms when the frequency range changes. -/
def choProcessingMax (frChanges : Bool) : Nat := if frChanges then 40 else 20

/-- `T_IU` bound: SSB to PRACH occasion association period plus 10 ms. -/
def iuMax (associationPeriod : Nat) : Nat := associationPeriod + 10

/-- `T_processing + T_IU + T_Δ + T_margin` with `T_Δ = T_rs` and `T_margin` up to 2 ms. -/
def choInterruptMax (frChanges : Bool) (associationPeriod trs : Nat) : Nat :=
  choProcessingMax frChanges + iuMax associationPeriod + trs + 2

@[req "REQ-38133-6.1.4.2.2-004" "REQ-38133-6.1.4.4.4-001"]
theorem choInterruptMax_same_fr (a t : Nat) : choInterruptMax false a t = 32 + a + t := by
  simp [choInterruptMax, choProcessingMax, iuMax]; omega

/-! ## Handover with PSCell (clauses 6.1.5) -/

/-- Frequency range of a PSCell. -/
inductive Fr | fr1 | fr2
  deriving DecidableEq, Repr

/-- Processing time of a handover with PSCell towards EN-DC. -/
def endcProcessing (unknownWithSmtc : Bool) : Fr → Nat
  | .fr1 => if unknownWithSmtc then 30 else 25
  | .fr2 => if unknownWithSmtc then 50 else 45

/-- PCell part: 50 ms RRC delay plus the interruption `T_search + T_IU + T_processing`. -/
def endcPCellDelay (tSearch tIu tProc : Nat) : Nat := 50 + (tSearch + tIu + tProc)

@[req "REQ-38133-6.1.5.2-001" "REQ-38133-6.1.5.2.1-001"]
theorem endcPCellDelay_eq (s i p : Nat) : endcPCellDelay s i p = 50 + s + i + p := by
  unfold endcPCellDelay; omega

/-- `T_RRC + T_processing + T_search_PCell + T_search_PSCell + T_Δ + T_PSCell_DU + 2`. -/
def pscellDelay (tRrc tProc tSearchP tSearchPs tDelta tDu : Nat) : Nat :=
  tRrc + tProc + tSearchP + tSearchPs + tDelta + tDu + 2

@[req "REQ-38133-6.1.5.2.2-001" "REQ-38133-6.1.5.2.2-002" "REQ-38133-6.1.5.2.2-003"]
def endcPSCellDelay (tProc tSearchP tSearchPs tDelta tDu : Nat) : Nat :=
  pscellDelay 50 tProc tSearchP tSearchPs tDelta tDu

theorem endcPSCellDelay_ge (p a b d u : Nat) : 52 + p ≤ endcPSCellDelay p a b d u := by
  unfold endcPSCellDelay pscellDelay; omega

/-- NR PCell handover with E-UTRA PSCell: RRC delay plus
`T_search + T_Δ + T_margin + T_IU + T_processing` (processing up to 25 ms). -/
@[req "REQ-38133-6.1.5.3.1-001" "REQ-38133-6.1.5.3.2-001"]
def nrEutraPCellDelay (tRrc tSearch tDelta tMargin tIu tProc : Nat) : Nat :=
  tRrc + (tSearch + tDelta + tMargin + tIu + tProc)

/-- `T_config_EUTRAN-PSCell` (clause 8.8.2) plus a 5 ms margin. -/
@[req "REQ-38133-6.1.5.3.3-001"]
def nrEutraPSCellDelay (tConfig : Nat) : Nat := tConfig + 5

/-- Processing time of NR-DC handover: depends on whether the frequency range combination
changes and on whether the SMTC is only in `targetcellSMTC-SCG`. -/
def nrdcProcessing (comboChanges smtcOnlyScg : Bool) : Nat :=
  match comboChanges, smtcOnlyScg with
  | false, false => 25
  | false, true => 30
  | true, false => 45
  | true, true => 50

@[req "REQ-38133-6.1.5.4-001" "REQ-38133-6.1.5.4-002"]
def nrdcPCellDelay (tRrc tSearch tIu tProc tDelta tMargin : Nat) : Nat :=
  tRrc + (tSearch + tIu + tProc + tDelta + tMargin)

/-- The interruption of the PCell, without the RRC delay. -/
@[req "REQ-38133-6.1.5.4-004" "REQ-38133-6.1.5.4-005"]
theorem nrdcPCellDelay_interrupt (r s i p d m : Nat) :
    nrdcPCellDelay r s i p d m - r = s + i + p + d + m := by
  unfold nrdcPCellDelay; omega

/-- `T_search_PCell`: `T_search + T_Δ + T_margin` only when the SMTC is in
`targetcellSMTC-SCG` and not in `reconfigurationWithSync`. -/
def nrdcSearchPCell (smtcOnlyScg : Bool) (tSearch tDelta tMargin : Nat) : Nat :=
  if smtcOnlyScg then tSearch + tDelta + tMargin else 0

/-- PSCell change delay of NR-DC (also the preamble deadline towards the target PSCell; with a
12 PRB SSB the delay of clause 8.9.2 enters through `tDelta`). -/
@[req "REQ-38133-6.1.5.4-003" "REQ-38133-6.1.5.4-006" "REQ-38133-6.1.5.4-007"
  "REQ-38133-6.1.5.4-008"]
def nrdcPSCellDelay (tRrc tProc tSearchP tSearchPs tDelta tDu : Nat) : Nat :=
  pscellDelay tRrc tProc tSearchP tSearchPs tDelta tDu

/-! ## Handover with PSCell on a carrier with CCA (clause 6.1.5.5) -/

/-- E-UTRA PCell delay: RRC delay of TS 36.331 plus `T_search + T_IU + T_processing`. -/
@[req "REQ-38133-6.1.5.5.1-001" "REQ-38133-6.1.5.5.2-001"]
def ccaPCellDelay (tRrc tSearch tIu : Nat) (unknownWithSmtc : Bool) : Nat :=
  tRrc + (tSearch + tIu + if unknownWithSmtc then 30 else 25)

/-- `T_search_PSCell`: 0 for a known cell, else `(3 + L1) · T_rs` (when `Es/Iot ≥ -2 dB`).
DRX does not change the search time. -/
@[req "REQ-38133-6.1.5.5.3-002" "REQ-38133-6.1.5.5.3-003"]
def ccaSearchPSCell (known : Bool) (l1 trs : Nat) : Nat := if known then 0 else (3 + l1) * trs

/-- `T_IU_PSCell` can be up to `(1 + L3) · T_SSB,RO + 10`; it depends on the PRACH
configuration of the target cell. -/
@[req "REQ-38133-6.1.5.5.3-004"]
def ccaIuMax (l3 tSsbRo : Nat) : Nat := (1 + l3) * tSsbRo + 10

@[req "REQ-38133-6.1.5.5.3-001"]
def ccaPSCellDelay (tRrc tProc tSearchP tSearchPs tDelta tIu tMargin : Nat) : Nat :=
  tRrc + tProc + tSearchP + tSearchPs + tDelta + tIu + tMargin

/-! ## Conditional handover with PSCell (clause 6.1.6) -/

@[req "REQ-38133-6.1.6.1-001" "REQ-38133-6.1.6.1-002"]
def choPscellPCellDelay (tRrc tEvent tMeasure tExec tInterrupt : Nat) : Nat :=
  dCho tRrc tEvent tMeasure tExec tInterrupt

/-- `T_interrupt = T_IU + T_processing + T_Δ + T_margin`. -/
@[req "REQ-38133-6.1.6.1.1-001"]
def choPscellInterrupt (tIu tProc tDelta tMargin : Nat) : Nat := tIu + tProc + tDelta + tMargin

/-- `T_search_PCell_Conditional`. -/
def searchPCellConditional (smtcOnlyScg : Bool) (tDelta tMargin : Nat) : Nat :=
  if smtcOnlyScg then tDelta + tMargin else 0

/-- `T_Δ_PSCell`: three SMTC periods for a 12 PRB SSB, else one. -/
def deltaPSCell (ssb12Prb : Bool) (trs : Nat) : Nat := if ssb12Prb then 3 * trs else trs

/-- PSCell delay of conditional handover with PSCell change, and the preamble deadline
towards the target PSCell. -/
@[req "REQ-38133-6.1.6.1-003" "REQ-38133-6.1.6.1.2-001" "REQ-38133-6.1.6.1.2-002"
  "REQ-38133-6.1.6.1.2-003"]
def choPscellPSCellDelay (tRrc tEvent tMeasure tExec tProc tSearchP tSearchPs tDelta tDu : Nat) :
    Nat :=
  tRrc + tEvent + tMeasure + tExec + tProc + tSearchP + tSearchPs + tDelta + tDu + 2

/-- Clause 6.1.6.2: `T_RRC + T_Event_DU + T_measure + T_CHO_execution + T_processing + T_IU
+ T_Δ + T_margin`. -/
@[req "REQ-38133-6.1.6.2-001" "REQ-38133-6.1.6.2-002" "REQ-38133-6.1.6.2-004"]
def choPscellPCellDelay2 (tRrc tEvent tMeasure tExec tProc tIu tDelta tMargin : Nat) : Nat :=
  tRrc + tEvent + tMeasure + tExec + tProc + tIu + tDelta + tMargin

@[req "REQ-38133-6.1.6.2-003" "REQ-38133-6.1.6.2.2-001" "REQ-38133-6.1.6.2.2-002"
  "REQ-38133-6.1.6.2.2-003"]
def choPscellPSCellDelay2 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  choPscellPSCellDelay

/-! ## Conditional handover with conditional PSCell change (clause 6.1.7) -/

/-- `T_processing` of CHO with CPC: 25 ms when the frequency range combination is unchanged,
45 ms otherwise. -/
def cpcProcessing (comboChanges : Bool) : Nat := if comboChanges then 45 else 25

/-- `T_RRC + T_Event_DU + max(T_measure_PCell, T_measure_PSCell) + T_UE_preparation
+ T_processing + T_Δ + T_DU + 2`. -/
def cpcDelay (tRrc tEvent mPCell mPsCell tPrep tProc tDelta tDu : Nat) : Nat :=
  tRrc + tEvent + max mPCell mPsCell + tPrep + tProc + tDelta + tDu + 2

@[req "REQ-38133-6.1.7.1-001" "REQ-38133-6.1.7.2-001"]
def cpcPCellDelay : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat := cpcDelay

@[req "REQ-38133-6.1.7.1-002" "REQ-38133-6.1.7.2-002"]
def cpcPSCellDelay (tRrc tEvent mPCell mPsCell tPrep tProc trs : Nat) (ssb12Prb : Bool)
    (tDu : Nat) : Nat :=
  cpcDelay tRrc tEvent mPCell mPsCell tPrep tProc (deltaPSCell ssb12Prb trs) tDu

/-- The slower of the two measurements governs both cells. -/
theorem cpcDelay_ge_measure (r e a b p q d u : Nat) :
    a ≤ cpcDelay r e a b p q d u ∧ b ≤ cpcDelay r e a b p q d u := by
  unfold cpcDelay; omega

@[req "REQ-38133-6.1.7.1.1.1-001" "REQ-38133-6.1.7.1.2.1-001" "REQ-38133-6.1.7.2.1.1-001"
  "REQ-38133-6.1.7.2.2.1-001"]
def cpcMeasureIntraOk : Nat → Nat → Bool := measureDelayOk

@[req "REQ-38133-6.1.7.1.1.1-002" "REQ-38133-6.1.7.1.2.1-002" "REQ-38133-6.1.7.2.1.1-002"
  "REQ-38133-6.1.7.2.2.1-002"]
def cpcMeasureInterOk : Nat → Nat → Bool := measureDelayOk

@[req "REQ-38133-6.1.7.1.1.1-003" "REQ-38133-6.1.7.1.2.1-003" "REQ-38133-6.1.7.2.1.1-003"
  "REQ-38133-6.1.7.2.2.1-003"]
def cpcRedetectionBoundApplies : Nat → Nat → Bool → Bool → Bool := redetectionBoundApplies

/-! ## Conditional LTM (clause 6.3) -/

/-- `D_CLTM = T_RRC + T_Event_DU + T_measure + T_CLTM-RRC-processing + T_CLTM-interrupt`. -/
@[req "REQ-38133-6.3.2.2-001"]
def dCltm (tRrc tEvent tMeasure tRrcProc tInterrupt : Nat) : Nat :=
  tRrc + tEvent + tMeasure + tRrcProc + tInterrupt

/-- A subsequent CLTM starts from the `RRCReconfigurationComplete`: no RRC delay. -/
@[req "REQ-38133-6.3.2.3-001"]
def dSubsequentCltm (tEvent tMeasure tRrcProc tInterrupt : Nat) : Nat :=
  dCltm 0 tEvent tMeasure tRrcProc tInterrupt

theorem dSubsequentCltm_le (r e m p i : Nat) : dSubsequentCltm e m p i ≤ dCltm r e m p i := by
  unfold dSubsequentCltm dCltm; omega

/-- `T_measure` with L1-RSRP is at most the larger of the serving and target measurement
periods (SSB or CSI-RS based). -/
def cltmMeasureMax (servingPeriod targetPeriod : Nat) : Nat := max servingPeriod targetPeriod

@[req "REQ-38133-6.3.2.2.1-001" "REQ-38133-6.3.2.2.1-002"]
theorem cltmMeasureMax_ge (s t : Nat) : s ≤ cltmMeasureMax s t ∧ t ≤ cltmMeasureMax s t := by
  unfold cltmMeasureMax; omega

/-- After a TCI state activation a longer L3 measurement delay may be expected for 480 ms. -/
@[req "REQ-38133-6.3.1.3-001" "REQ-38133-6.3.2.2.3-001"]
def longerL3DelayExpected (msAfterActivation : Nat) : Bool := msAfterActivation < 480

/-! ## Examples -/

example : choInterruptMax false 10 20 = 62 := by decide
example : redetectionBoundApplies 1600 1 false false = true := by decide
example : endcPCellDelay 24 20 (endcProcessing true .fr2) = 144 := by decide

end FiveGLean.TS38133.ConditionalHandover
