/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.RxOtherVariants

/-!
# TS 38.101-1 annexes A.3, E, F, G and M

Reference channel parameters for carrier aggregation, environmental conditions,
the EVM and phase offset measurement procedures, and the transmitter tightening
of the railway cab radio.
-/

namespace FiveGLean.TS38101

/-! ## Annex A.3.1: HARQ adaptation for carrier aggregation -/

/-- Duplex mode and subcarrier spacing of a component carrier. -/
structure HarqCarrier where
  tdd : Bool
  scs : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Table A.3.1-3: the number of HARQ processes for the pair of carrier kinds of
a two carrier CA configuration, by PCell kind and whether the CC differs from the
PCell in duplex mode or spacing. -/
def caHarqTable : List (HarqCarrier × HarqCarrier × HarqCarrier × Nat × Option Nat) :=
  let f15 : HarqCarrier := ⟨false, 15⟩
  let f30 : HarqCarrier := ⟨false, 30⟩
  let t15 : HarqCarrier := ⟨true, 15⟩
  let t30 : HarqCarrier := ⟨true, 30⟩
  [(f15, f15, f15, 4, none), (f15, f30, f15, 8, some 8), (f15, f30, f30, 8, some 8),
    (f15, t15, f15, 4, some 8), (f15, t15, t15, 8, some 8), (f15, t30, f15, 4, some 8),
    (f15, t30, t30, 10, some 8), (t15, t15, t15, 8, none), (t15, t30, t15, 8, some 12),
    (t15, t30, t30, 8, some 8), (f30, f30, f30, 8, none), (f30, t15, f30, 8, some 8),
    (f30, t15, t15, 8, some 16), (f30, t30, f30, 8, some 8), (f30, t30, t30, 8, some 16),
    (t30, t30, t30, 8, none)]

/-- The HARQ process number of the CCs of the same kind as the PCell, and of the
other ones. -/
@[req "REQ-38101-1-A.3.1-001"]
def caHarqProcesses (a b pcell : HarqCarrier) (sameAsPCell : Bool) : Option Nat :=
  (caHarqTable.find? fun r => r.1 = a && r.2.1 = b && r.2.2.1 = pcell).bind fun r =>
    if sameAsPCell then some r.2.2.2.1 else r.2.2.2.2

/-- At least 4 HARQ processes are used in every configuration of the table. -/
theorem caHarq_ge_four :
    caHarqTable.all (fun r => 4 ≤ r.2.2.2.1 && r.2.2.2.2.all (4 ≤ ·)) = true := by
  decide

/-! ## Annex E: environmental conditions -/

/-- Table E.2.1-1 (°C). -/
def temperatureRange (extreme : Bool) : Int × Int := if extreme then (-10, 55) else (15, 35)

theorem normal_temperature_in_extreme :
    (temperatureRange true).1 < (temperatureRange false).1 ∧
      (temperatureRange false).2 < (temperatureRange true).2 := by
  decide

/-- Every requirement is fulfilled in the temperature range. -/
@[req "REQ-38101-1-E.1-001" "REQ-38101-1-E.2.1-001"]
def environmentMet (extreme : Bool) (temperature : Int) (requirementsMet : Bool) : Bool :=
  !(decide ((temperatureRange extreme).1 ≤ temperature) &&
    decide (temperature ≤ (temperatureRange extreme).2)) || requirementsMet

/-- A UE powered on outside the ranges does not use the spectrum ineffectively,
and never exceeds the transmitted levels of clause 6.2 for extreme operation. -/
@[req "REQ-38101-1-E.2.1-002" "REQ-38101-1-E.2.1-003" "REQ-38101-1-E.2.2-004"
  "REQ-38101-1-E.2.2-005"]
def outsideRangeOk (inRange effectiveUse : Bool) (power extremeLimit : Db) : Bool :=
  (inRange || effectiveUse) && decide (power ≤ extremeLimit)

/-- The power sources of Table E.2.2-1. -/
inductive PowerSource where
  | acMains | leadAcid | leclanche | lithium | mercuryNickelCadmium
  deriving DecidableEq, Repr, Inhabited

/-- Lower extreme, higher extreme and normal voltage in percent of the nominal
one. -/
def voltageConditions : PowerSource → Nat × Nat × Nat
  | .acMains => (90, 110, 100)
  | .leadAcid => (90, 130, 110)
  | .leclanche => (85, 100, 100)
  | .lithium => (95, 110, 110)
  | .mercuryNickelCadmium => (90, 100, 100)

/-- The normal voltage is within the extreme voltages for every source. -/
theorem voltage_normal_in_extreme (s : PowerSource) :
    (voltageConditions s).1 ≤ (voltageConditions s).2.2 ∧
      (voltageConditions s).2.2 ≤ (voltageConditions s).2.1 := by
  cases s <;> decide

/-- The declared extreme voltages cover those of the source of Table E.2.2-1. -/
@[req "REQ-38101-1-E.2.2-002" "REQ-38101-1-E.2.2-003"]
def declaredVoltagesOk (s : PowerSource) (low high : Nat) : Bool :=
  decide (low ≤ (voltageConditions s).1) && decide ((voltageConditions s).2.1 ≤ high)

/-- The requirements hold over the declared voltage range, and no RF is sent below
the declared shutdown voltage. -/
@[req "REQ-38101-1-E.2.2-001" "REQ-38101-1-E.2.2-006"]
def voltageBehaviourOk (low high shutdown supply : Nat) (requirementsMet transmitting : Bool) :
    Bool :=
  (!(decide (low ≤ supply) && decide (supply ≤ high)) || requirementsMet) &&
    (!decide (supply < shutdown) || !transmitting)

/-- Table E.2.3-1: the random vibration frequencies (Hz). -/
def vibrationCovered (f : Nat) : Bool := decide (5 ≤ f) && decide (f ≤ 500)

/-- Requirements are met under vibration in the range, and outside it the UE does
not use the spectrum ineffectively or exceed the extreme levels. -/
@[req "REQ-38101-1-E.2.3-001" "REQ-38101-1-E.2.3-002" "REQ-38101-1-E.2.3-003"]
def vibrationOk (f : Nat) (requirementsMet effectiveUse : Bool) (power extremeLimit : Db) : Bool :=
  if vibrationCovered f then requirementsMet else outsideRangeOk false effectiveUse power extremeLimit

/-! ## Annex F: EVM measurement -/

/-- The two timing extremities of an EVM window of `w` samples centred on `c`:
`c + α - ⌊w/2⌋` and `c + ⌊w/2⌋`, with `α = 1` for an even `w`. -/
@[req "REQ-38101-1-F.4-011"]
def evmWindowExtremities (c w : Int) : Int × Int :=
  (c + (if w % 2 = 0 then 1 else 0) - w / 2, c + w / 2)

/-- The extremities span exactly `w` samples. -/
theorem evmWindow_samples (c w : Int) :
    (evmWindowExtremities c w).2 - (evmWindowExtremities c w).1 + 1 = w := by
  unfold evmWindowExtremities
  split <;> omega

/-- The samples left out of the cyclic prefix, in units of `κ` (64 samples of
`T_c`): 16 for the first symbol of the two half subframes of normal CP, none
otherwise. -/
@[req "REQ-38101-1-F.4-003"]
def evmExcludedKappa (normalCp : Bool) (mu l : Nat) : Nat :=
  if normalCp && (l = 0 || l = 7 * 2 ^ mu) then 16 else 0

/-- A first order approximation: the range of timing offsets with the smallest
error vector is the cyclic prefix. -/
@[req "REQ-38101-1-F.5.1-001"]
def timingRangeApprox (cpSamples : Nat) : Nat := cpSamples

/-- A parameter set of the signal under test is corrected before the EVM is
computed, with a slot timing and frequency offset detected first and an FFT large
enough to have no inter-subcarrier interference for an ideal signal. -/
@[req "REQ-38101-1-F.4-001" "REQ-38101-1-F.4-002" "REQ-38101-1-F.4-004"
  "REQ-38101-1-F.4-005"]
def evmPreprocessingOk (timingDetected freqCorrected : Bool) (nfft nrb : Nat) : Bool :=
  timingDetected && freqCorrected && decide (12 * nrb ≤ nfft)

/-- Carrier leakage is removed before the EVM and the in-band emissions, and the
removed leakage itself meets its requirement. -/
@[req "REQ-38101-1-F.4-006"]
def evmAfterLeakage (leakageWithinLimit evmWithinLimit : Bool) : Bool :=
  leakageWithinLimit && evmWithinLimit

/-- The allocated resource blocks go to the EVM, the other ones to the in-band
emissions. -/
@[req "REQ-38101-1-F.4-007"]
def splitAllocated (nrb start len : Nat) : List Nat × List Nat :=
  ((List.range nrb).filter fun r => decide (start ≤ r) && decide (r < start + len),
    (List.range nrb).filter fun r => !(decide (start ≤ r) && decide (r < start + len)))

/-- Filtering by a predicate and by its negation keeps every element once. -/
theorem length_filter_partition {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : p a <;> simp [h] <;> omega

/-- The split is a partition. -/
theorem splitAllocated_partition (nrb start len : Nat) :
    (splitAllocated nrb start len).1.length + (splitAllocated nrb start len).2.length = nrb := by
  unfold splitAllocated
  simpa only [List.length_range] using
    length_filter_partition (fun r => decide (start ≤ r) && decide (r < start + len))
      (List.range nrb)

/-- The PUCCH and PUSCH equalizer coefficients are the average over the slot of
the values of the reference and data symbols; PRACH uses one coefficient for all
subcarriers. -/
@[req "REQ-38101-1-F.4-008" "REQ-38101-1-F.4-009" "REQ-38101-1-F.4-010"]
def equalizerCoefficient (prach : Bool) (perSymbol : List Int) (prachValue : Int) : Int :=
  if prach then prachValue else perSymbol.sum / perSymbol.length

/-- The number of slots averaged by subcarrier spacing. -/
def evmAverageSlots (scs : Nat) : Option Nat :=
  if scs = 15 then some 10 else if scs = 30 then some 20 else if scs = 60 then some 40 else none

/-- The mean of the squared EVM values (the square of the RMS average). -/
def meanSquare (squares : List Nat) : Nat := squares.sum / squares.length

/-- The EVM requirement is tested against the larger of the RMS averages at the
two window extremities; here on squares. -/
@[req "REQ-38101-1-F.6-001" "REQ-38101-1-F.6-003"]
def evmMet (limitSquared : Nat) (low high : List Nat) : Bool :=
  decide (max (meanSquare low) (meanSquare high) ≤ limitSquared)

/-- Passing means passing at both extremities. -/
theorem evmMet_both (limit : Nat) (low high : List Nat) (h : evmMet limit low high = true) :
    meanSquare low ≤ limit ∧ meanSquare high ≤ limit := by
  unfold evmMet at h
  rw [decide_eq_true_eq] at h
  omega

/-- The demodulation reference signal EVM uses the timing of the extremity with
the larger general EVM (which may be computed only for this choice). -/
@[req "REQ-38101-1-F.6-002"]
def dmrsTimingIsLow (low high : List Nat) : Bool := decide (meanSquare high < meanSquare low)

/-- The spectral flatness data are the data and DMRS symbols of the allocation. -/
@[req "REQ-38101-1-F.7-001"]
def flatnessSymbols (data dmrs : List Nat) : List Nat := data ++ dmrs

/-- The phase offset is the largest absolute phase difference over the measured
subcarriers, with the carrier leakage subcarrier excluded. -/
@[req "REQ-38101-1-F.9.4-001"]
def phaseOffset (leakage : Nat) (phaseDiff : List (Nat × Int)) : Nat :=
  ((phaseDiff.filter (·.1 ≠ leakage)).map (·.2.natAbs)).max?.getD 0

/-- The UL MIMO equalization uses all available DMRS symbols. -/
@[req "REQ-38101-1-F.10-001"]
def mimoEqualizationSymbols (dmrs : List Nat) : List Nat := dmrs

/-! ## Annex G: relative phase error -/

/-- The relative phase error of a slot: the difference between the phases at the
two antenna connectors, ideally zero. -/
@[req "REQ-38101-1-G.0-001" "REQ-38101-1-G.0-002" "REQ-38101-1-G.0-003"]
def relativePhaseError (phase1 phase2 : Int) : Int := phase1 - phase2

theorem relativePhaseError_same (p : Int) : relativePhaseError p p = 0 := by
  simp [relativePhaseError]

/-- The difference of relative phase error of each slot to the one measured from
the last SRS, its maximum over the 20 ms window compared with 40° (in tenths of
a degree). -/
@[req "REQ-38101-1-G.2-001" "REQ-38101-1-G.2.3-001"]
def phaseDifferenceMet (srsReference : Int) (slots : List Int) : Bool :=
  slots.all fun s => decide ((s - srsReference).natAbs ≤ 400)

/-- A window whose slots match the SRS reference complies. -/
theorem phaseDifference_stable (ref : Int) (n : Nat) :
    phaseDifferenceMet ref (List.replicate n ref) = true := by
  simp [phaseDifferenceMet]

/-! ## Annex M: cab radio with an external antenna -/

/-- `P_EIRP`: the maximum conducted output power plus the declared gain after the
chipset connector (tenths of dB). -/
@[req "REQ-38101-1-M.1-001"]
def cabRadioEirp (maxPower gain : Int) : Int := maxPower + gain

/-- Above 33 dBm the transmitter requirements are tightened by the excess. -/
@[req "REQ-38101-1-M.1-002"]
def cabRadioTightening (eirp : Int) : Int := if 330 < eirp then eirp - 330 else 0

/-- After tightening, the radiated power never exceeds 33 dBm. -/
theorem cabRadio_eirp_le (eirp : Int) : eirp - cabRadioTightening eirp ≤ 330 := by
  unfold cabRadioTightening
  split <;> omega

end FiveGLean.TS38101
