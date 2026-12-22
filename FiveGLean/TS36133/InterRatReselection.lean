/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36133.IdleReselection

/-!
# TS 36.133 clause 4.2.2.5: inter-RAT measurements for cell reselection in idle mode

Detection, measurement and evaluation times for UTRA FDD and TDD, GSM, HRPD, cdma2000 1X and NR
neighbours of an E-UTRA serving cell. Times are in ms and DRX cycles are 320, 640, 1280 and
2560 ms. The reselection timer behaviour is `mayReselect` of the E-UTRA case.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-! ## Common rules -/

/-- Scaled time of a requirement for `nCarriers` carriers of a performance group:
`N * T` in the normal group, `6 * N * T` in the reduced group. -/
@[req "REQ-36133-4.2.2.5.1-004" "REQ-36133-4.2.2.5.1-006" "REQ-36133-4.2.2.5.2-006"
  "REQ-36133-4.2.2.5.2-008"]
def carrierScaledMs (reduced : Bool) (nCarriers tMs : Nat) : Nat :=
  interReselectionScale reduced nCarriers * tMs

/-- With an `eDRX_IDLE` cycle longer than 20.48 s the reduced group is only required below 3 dB. -/
@[req "REQ-36133-4.2.2.5.1-005" "REQ-36133-4.2.2.5.1-007" "REQ-36133-4.2.2.5.2-007"
  "REQ-36133-4.2.2.5.2-009"]
def interRatReducedRequired (edrxMs : Option Nat) (srxlevDb squalDb : Int) : Bool :=
  reducedGroupRequired edrxMs srxlevDb squalDb

/-- The optional shorter measurement period for higher priority cells may not be less than
`max(0.64 s, one DRX cycle)`. -/
@[req "REQ-36133-4.2.2.5.1-014" "REQ-36133-4.2.2.5.2-016"]
def higherPriorityMeasureValid (drxMs periodMs : Nat) : Bool := decide (max 640 drxMs ≤ periodMs)

/-- A time computed from a number `n` of DRX cycles spread over paging time windows:
`eDRX_cycle * ceil(n / ceil(PTW / DRX))` (NOTE 3 of the `eDRX_IDLE` tables). -/
def edrxSpreadMs (n edrxMs ptwMs drxMs : Nat) : Nat :=
  let perPtw := (ptwMs + drxMs - 1) / drxMs
  edrxMs * ((n + perPtw - 1) / perPtw)

/-- The E-UTRA detection time is the case of 23 cycles. -/
theorem edrxSpreadMs_23 (e p d : Nat) : edrxSpreadMs 23 e p d = intraDetectEdrxMs e p d := rfl

/-- Smallest paging time window, in periods of 1.28 s, of the inter-RAT `eDRX_IDLE` tables. -/
def interRatMinPtwPeriods (drxMs : Nat) : Nat :=
  if drxMs ≤ 320 then 1 else if drxMs ≤ 640 then 2 else if drxMs ≤ 1280 then 3 else 6

/-! ## UTRA, HRPD and cdma2000 1X -/

/-- Measurement and evaluation times of UTRA, HRPD and cdma2000 1X in DRX cycles, without
`eDRX_IDLE` (tables 4.2.2.5.1-1, 4.2.2.5.2-1, 4.2.2.5.4-1 and 4.2.2.5.5-1). -/
@[req "REQ-36133-4.2.2.5.4-005" "REQ-36133-4.2.2.5.5-005" "REQ-36133-4.2.2.5.1-010"
  "REQ-36133-4.2.2.5.2-012"]
def legacyMeasureCycles (drxMs : Nat) : Option (Nat × Nat) :=
  if drxMs = 320 then some (16, 48)
  else if drxMs = 640 then some (8, 24)
  else if drxMs = 1280 then some (5, 15)
  else if drxMs = 2560 then some (3, 9)
  else none

/-- `T_detectUTRA` without `eDRX_IDLE`: 30 s up to a 1.28 s DRX cycle, 60 s at 2.56 s. -/
@[req "REQ-36133-4.2.2.5.1-001" "REQ-36133-4.2.2.5.2-001"]
def utraDetectMs (drxMs : Nat) : Option Nat :=
  (legacyMeasureCycles drxMs).map fun _ => if drxMs ≤ 1280 then 30000 else 60000

/-- The evaluation time is always three measurement periods. -/
theorem legacyEvaluate_eq (d m e : Nat) (h : legacyMeasureCycles d = some (m, e)) :
    e = 3 * m := by
  unfold legacyMeasureCycles at h
  repeat' split at h
  all_goals cases h <;> rfl

/-- UTRA reselection margins in dB: RSCP and Ec/Io for FDD, RSCP for TDD. -/
def utraMarginDb (fdd rscp : Bool) : Nat := if fdd && !rscp then 3 else 6

/-- HRPD and cdma2000 1X cells are measured every `number of frequencies * T_measure`. -/
@[req "REQ-36133-4.2.2.5.4-004" "REQ-36133-4.2.2.5.5-004"]
def cdmaMeasurePeriodMs (nFrequencies drxMs : Nat) : Option Nat :=
  (legacyMeasureCycles drxMs).map fun c => nFrequencies * (c.1 * drxMs)

/-! ## GSM -/

/-- `T_measure,GSM` in DRX cycles without `eDRX_IDLE` (table 4.2.2.5.3-1). -/
@[req "REQ-36133-4.2.2.5.3-002" "REQ-36133-4.2.2.5.3-003"]
def gsmMeasureMs (drxMs : Nat) : Option Nat :=
  (legacyMeasureCycles drxMs).map fun c => c.1 * drxMs

/-- The level of a GSM carrier is the average of the last 4 samples (in dBm, as a sum to avoid
rounding). -/
@[req "REQ-36133-4.2.2.5.3-005"]
def gsmLevelSum (samples : List Int) : Option Int :=
  if 4 ≤ samples.length then some ((samples.reverse.take 4).sum) else none

/-- BSIC verification happens at least every 30 s for each of the 4 strongest BCCH carriers.
`ageMs` is the time since the last verification of a carrier of strength rank `rank` (0 is the
strongest). -/
@[req "REQ-36133-4.2.2.5.3-007"]
def gsmBsicFresh (rank ageMs : Nat) : Bool := decide (4 ≤ rank) || decide (ageMs ≤ 30000)

/-- A GSM carrier is a reselection candidate only if its BSIC can be demodulated and the cell is
allowed; a changed BSIC makes it a new cell. -/
@[req "REQ-36133-4.2.2.5.3-009" "REQ-36133-4.2.2.5.3-010"]
def gsmCandidate (bsicDecodable allowed : Bool) : Bool := bsicDecodable && allowed

/-- A changed BSIC means a new neighbour cell. -/
@[req "REQ-36133-4.2.2.5.3-008"]
def gsmIsNewCell (oldBsic newBsic : Nat) : Bool := oldBsic != newBsic

/-! ## NR -/

/-- NR frequency range of a neighbour carrier and UE power class for `N1`. -/
inductive NrIdleRange
  | fr1
  /-- FR2 for power classes 2, 3 and 4. -/
  | fr2
  /-- FR2 for power classes 1 and 5. -/
  | fr2HighPower

/-- The scaling factor `N1` of table 4.2.2.5.6-1. -/
def nrN1 (r : NrIdleRange) (drxMs : Nat) : Nat :=
  match r with
  | .fr1 => 1
  | .fr2HighPower => 8
  | .fr2 => if drxMs ≤ 320 then 8 else if drxMs ≤ 640 then 5 else if drxMs ≤ 1280 then 4 else 3

/-- NR detection, measurement and evaluation times in ms without `eDRX_IDLE` (table
4.2.2.5.6-1); at 0.32 s the FR1 and FR2 values carry a factor 1.5. -/
@[req "REQ-36133-4.2.2.5.6-007" "REQ-36133-4.2.2.5.6-012"]
def nrIdleTimesMs (r : NrIdleRange) (drxMs : Nat) : Option (Nat × Nat × Nat) :=
  let n := nrN1 r drxMs
  if drxMs = 320 then some (36 * 3 * n * 320 / 2, 4 * 3 * n * 320 / 2, 16 * 3 * n * 320 / 2)
  else if drxMs = 640 then some (28 * n * 640, 2 * n * 640, 8 * n * 640)
  else if drxMs = 1280 then some (25 * n * 1280, 1 * n * 1280, 5 * n * 1280)
  else if drxMs = 2560 then some (23 * n * 2560, 1 * n * 2560, 3 * n * 2560)
  else none

/-- NR times of a high speed carrier (table 4.2.2.5.6-2, FR1 only); `longSmtc` is an SMTC
period of more than 40 ms, which scales the 0.32 s row by `M2 = 1.5`, `M3 = M4 = 2`. -/
def nrIdleHstTimesMs (longSmtc : Bool) (drxMs : Nat) : Option (Nat × Nat × Nat) :=
  if drxMs = 320 then
    some (if longSmtc then 13 * 320 * 3 / 2 else 13 * 320,
      if longSmtc then 2 * 320 * 2 else 2 * 320,
      if longSmtc then 3 * 320 * 2 else 3 * 320)
  else if drxMs = 640 then some (12 * 640, 2 * 640, 3 * 640)
  else if drxMs = 1280 then some (10 * 1280, 1 * 1280, 3 * 1280)
  else if drxMs = 2560 then some (23 * 2560, 1 * 2560, 3 * 2560)
  else none

/-- A time for several NR carriers: `N_HST * T_HST + N * T` (detection, measurement and
evaluation alike). -/
@[req "REQ-36133-4.2.2.5.6-007" "REQ-36133-4.2.2.5.6-011"]
def nrCarriersMs (nHst tHstMs n tMs : Nat) : Nat := nHst * tHstMs + n * tMs

/-- Without high speed carriers only the ordinary term remains. -/
theorem nrCarriersMs_noHst (t n u : Nat) : nrCarriersMs 0 t n u = n * u := by
  simp [nrCarriersMs]

/-- Margins in tenths of dB for NR reselection by absolute priority: SS-RSRP 6 dB in FR1 and
7.5 dB in FR2, SS-RSRQ 4 dB. -/
@[req "REQ-36133-4.2.2.5.6-007"]
def nrIdleMarginDeci (fr2 rsrp : Bool) : Nat :=
  if !rsrp then 40 else if fr2 then 75 else 60

end FiveGLean.TS36133
