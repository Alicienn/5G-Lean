/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 10.1 and 10.1A: measurement accuracy requirements

Reporting ranges, the requirements RedCap UEs take over, total error bounds and the conditions
under which the positioning accuracy requirements apply. The accuracy tables themselves carry
no requirement sentence and are not transcribed.
-/

namespace FiveGLean.TS38133.MeasurementAccuracy

/-! ## Reporting ranges -/

/-- A signalled range may be wider than the range for which accuracy is guaranteed. -/
def reportable (lo hi v : Int) : Bool := decide (lo ≤ v ∧ v ≤ hi)

@[req "REQ-38133-10.1.6-001" "REQ-38133-10.1.6-002"
  "REQ-38133-10.1.11-001" "REQ-38133-10.1.16.1-001"]
def signalledRangeOk1 (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.1.16.1-002" "REQ-38133-10.1.22.1.2-001"
  "REQ-38133-10.1.22.2.2-001" "REQ-38133-10.1.24.3.1-001"]
def signalledRangeOk2 (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.1.24.3.2-001" "REQ-38133-10.1.38.3.1-001"
  "REQ-38133-10.1.38.3.2-001" "REQ-38133-10.1.42-001"]
def signalledRangeOk3 (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.1.46.1-001" "REQ-38133-10.1.46.2-001"
  "REQ-38133-10.1.46.3-001" "REQ-38133-10.1.47.1.2-001"]
def signalledRangeOk4 (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.1.47.1.2-002" "REQ-38133-10.1.47.2.2-001"
  "REQ-38133-10.1.47.2.2-003" "REQ-38133-10.4A.3.1.1-001"]
def signalledRangeOk5 (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.4A.5.1.1-001"]
def signalledRangeOk6 (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.1.24.3.2-002"]
def differentialRangeOk (signalRange guaranteed receiver : Nat) : Bool :=
  decide (guaranteed ≤ signalRange) || decide (receiver ≤ signalRange)

@[req "REQ-38133-10.1.34.3-001"]
def rssiRangeMayExceed (measuredBandwidthIsChannelBandwidth : Bool) : Bool :=
  measuredBandwidthIsChannelBandwidth

/-! ## RedCap accuracy requirements taken over from other clauses -/

@[req "REQ-38133-10.1A.2.1.1-001"]
def apply10_1_2_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.2.1.1" else none

@[req "REQ-38133-10.1A.2.1.2-001"]
def apply10_1_2_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.2.1.2" else none

@[req "REQ-38133-10.1.2D.1.1-001"]
def apply10_1_2C_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.2C.1.1" else none

@[req "REQ-38133-10.1.2D.1.2-001"]
def apply10_1_2C_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.2C.1.2" else none

@[req "REQ-38133-10.1A.3.1.1-001"]
def apply10_1_3_1_1 : String :=
  "10.1.3.1.1"

@[req "REQ-38133-10.1A.3.1.2-001"]
def apply10_1_3_1_2 : String :=
  "10.1.3.1.2"

@[req "REQ-38133-10.1A.4.1.1-001"]
def apply10_1_4_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.4.1.1" else none

@[req "REQ-38133-10.1A.4.1.2-001"]
def apply10_1_4_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.4.1.2" else none

@[req "REQ-38133-10.1.4D.1.1-001"]
def apply10_1_4C_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.4C.1.1" else none

@[req "REQ-38133-10.1.4D.1.2-001"]
def apply10_1_4C_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.4C.1.2" else none

@[req "REQ-38133-10.1A.5.1.1-001"]
def apply10_1_5_1_1 : String :=
  "10.1.5.1.1"

@[req "REQ-38133-10.1A.5.1.2-001"]
def apply10_1_5_1_2 : String :=
  "10.1.5.1.2"

@[req "REQ-38133-10.1A.6.1.1-001"]
def apply10_1_7_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.7.1.1" else none

@[req "REQ-38133-10.1.7D.1.1-001"]
def apply10_1_7C_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.7C.1.1" else none

@[req "REQ-38133-10.1A.7.1.1-001"]
def apply10_1_8_1_1 : String :=
  "10.1.8.1.1"

@[req "REQ-38133-10.1A.8.1.1-001"]
def apply10_1_9_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.9.1.1" else none

@[req "REQ-38133-10.1A.8.1.2-001"]
def apply10_1_9_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.9.1.2" else none

@[req "REQ-38133-10.1.9D.1.1-001"]
def apply10_1_9C_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.9C.1.1" else none

@[req "REQ-38133-10.1.9D.1.2-001"]
def apply10_1_9C_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.9C.1.2" else none

@[req "REQ-38133-10.1A.9.1.1-001"]
def apply10_1_10_1_1 : String :=
  "10.1.10.1.1"

@[req "REQ-38133-10.1A.9.1.2-001"]
def apply10_1_10_1_2 : String :=
  "10.1.10.1.2"

@[req "REQ-38133-10.1A.10.1.1-001"]
def apply10_1_12_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.12.1.1" else none

@[req "REQ-38133-10.1.12D.1.1-001"]
def apply10_1_12D_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.12D.1.1" else none

@[req "REQ-38133-10.1A.11.1.1-001"]
def apply10_1_13_1_1 : String :=
  "10.1.13.1.1"

@[req "REQ-38133-10.1A.12.1.1-001"]
def apply10_1_14_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.14.1.1" else none

@[req "REQ-38133-10.1A.12.1.2-001"]
def apply10_1_14_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.14.1.2" else none

@[req "REQ-38133-10.1.14D.1.1-001"]
def apply10_1_14C_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.14C.1.1" else none

@[req "REQ-38133-10.1.14D.1.2-001"]
def apply10_1_14C_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.14C.1.2" else none

@[req "REQ-38133-10.1A.13.1.1-001" "REQ-38133-10.1A.13.1.2-001"]
def apply10_1_15_1_1 : String :=
  "10.1.15.1.1"

@[req "REQ-38133-10.1A.14.1.1-001"]
def apply10_1_19_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19.1.1" else none

@[req "REQ-38133-10.1A.14.1.2-001"]
def apply10_1_19_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19.1.2" else none

@[req "REQ-38133-10.1A.14.2.1-001" "REQ-38133-10.1A.14.2.2-001"]
def apply10_1_19_2_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19.2.2" else none

@[req "REQ-38133-10.1.19F.1.1-001"]
def apply10_1_19C_1_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19C.1.1" else none

@[req "REQ-38133-10.1.19F.1.2-001"]
def apply10_1_19C_1_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19C.1.2" else none

@[req "REQ-38133-10.1.19F.2.1-001"]
def apply10_1_19C_2_1TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19C.2.1" else none

@[req "REQ-38133-10.1.19F.2.2-001"]
def apply10_1_19F_2_2TwoRx (twoRx : Bool) : Option String :=
  if twoRx then some "10.1.19F.2.2" else none

@[req "REQ-38133-10.1A.15.1.1-001" "REQ-38133-10.1A.15.1.2-001"
  "REQ-38133-10.1A.15.2.1-001" "REQ-38133-10.1A.15.2.2-001"]
def apply10_1_20_1_1 : String :=
  "10.1.20.1.1"

/-! ## Accuracy bounds -/

/-- The error `err` lies within `± (x + y + z + delta)`, all in `T_c`. -/

@[req "REQ-38133-10.1.23.2-001" "REQ-38133-10.1.23A.1-003"
  "REQ-38133-10.1A.16.2-001"]
def withinSum4 (err : Int) (x y z delta : Nat) : Bool := decide (err.natAbs ≤ x + y + z + delta)

@[req "REQ-38133-10.4A.2.2-001"]
def withinSum3 (err : Int) (x y z : Nat) : Bool := decide (err.natAbs ≤ x + y + z)

@[req "REQ-38133-10.1.43.1-003" "REQ-38133-10.1.44.2-006"
  "REQ-38133-10.4A.4.2-001"]
def withinSum2 (err : Int) (x y : Nat) : Bool := decide (err.natAbs ≤ x + y)

/-! ## Applicability of the positioning accuracy clauses -/

@[req "REQ-38133-10.1.23.1-001" "REQ-38133-10.1.23.1-002"
  "REQ-38133-10.1.23A.1-001" "REQ-38133-10.1.23A.1-002"]
def rstdClauseApplies (requestReceived conditionsMet : Bool) : Bool := requestReceived && conditionsMet

@[req "REQ-38133-10.1.24.1-001" "REQ-38133-10.1.24A.1-001"
  "REQ-38133-10.1.24A.1-002"]
def prsRsrpClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

@[req "REQ-38133-10.1.25.1-001" "REQ-38133-10.1.25.1-002"
  "REQ-38133-10.1.25C.1-001" "REQ-38133-10.1.25C.1-002"]
def rxTxClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

@[req "REQ-38133-10.1.25D.1-001" "REQ-38133-10.1.25D.1-002"
  "REQ-38133-10.1A.18.1-001" "REQ-38133-10.1A.18.1-002"]
def redCapRxTxClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

@[req "REQ-38133-10.1.38.1-001" "REQ-38133-10.1.38.1-002"
  "REQ-38133-10.1.38A-001" "REQ-38133-10.1.38A-002"]
def rsrppClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

@[req "REQ-38133-10.1.43.1-001" "REQ-38133-10.1.43.1-002"
  "REQ-38133-10.1.44.1-001" "REQ-38133-10.1.44.1-002"]
def carrierPhaseClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

@[req "REQ-38133-10.1A.16.1-001" "REQ-38133-10.1A.16.1-002"
  "REQ-38133-10.1A.17.1-001" "REQ-38133-10.1A.17.1-002"]
def redCapDlClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

@[req "REQ-38133-10.1A.19.1-001" "REQ-38133-10.1A.19.1-002"]
def redCapRsrppClauseApplies (requestReceived conditionsMet : Bool) : Bool :=
  requestReceived && conditionsMet

/-! ## Aggregated PRS and report mappings taken over -/

@[req "REQ-38133-10.1.23A.3.1-001" "REQ-38133-10.1.23A.3.2-001"
  "REQ-38133-10.1.23A.3.3-001"]
def aggregatedRstdMappingClauses : List String := ["10.1.23.3.1", "10.1.23.3.2", "10.1.23.3.3"]

@[req "REQ-38133-10.1.24A.2.1-001" "REQ-38133-10.1.24A.2.2-001"]
def aggregatedRsrpAccuracyClauses : List String := ["10.1.24.2.1", "10.1.24.2.2"]

@[req "REQ-38133-10.1.24A.3.1-001" "REQ-38133-10.1.24A.3.2-001"]
def aggregatedRsrpMappingClauses : List String := ["10.1.24.3.1", "10.1.24.3.2"]

@[req "REQ-38133-10.1.38A.2.1-001" "REQ-38133-10.1.38A.3.1-001"
  "REQ-38133-10.1.38A.3.2-001"]
def aggregatedRsrppClauses : List String := ["10.1.38.2.1", "10.1.38.3.1", "10.1.38.3.2"]

@[req "REQ-38133-10.1A.18.3.1-001" "REQ-38133-10.1A.18.3.2-001"
  "REQ-38133-10.1A.18.3.3-001"]
def redCapRxTxMappingClauses : List String := ["10.1.25.3.1", "10.1.25.3.2", "10.1.25.3.3"]

/-- Without receive frequency hopping a RedCap UE uses the accuracy requirements of the PRS
bandwidth it supports. -/

@[req "REQ-38133-10.1.25D.2.1-001" "REQ-38133-10.1.25D.2.2-001"
  "REQ-38133-10.1A.18.2.1-001"]
def accuracyBandwidthMhz (supportedPrsBandwidthMhz : Nat) : Nat := supportedPrsBandwidthMhz

/-! ## UE Rx-Tx time difference and DL RSCP: when the accuracy requirements apply -/

structure RxTxConditions where
  /-- `N_TA_offset` changes during the measurement period. -/
  taOffsetChanges : Bool
  /-- The uplink timing changes because of a network configured timing advance. -/
  networkTimingChange : Bool
  /-- The uplink timing changes because of the autonomous adjustment. -/
  autonomousTimingChange : Bool
  /-- The measured cell is the downlink reference cell of the SRS transmission. -/
  downlinkReferenceCell : Bool
  /-- A serving cell change during the period modifies the SRS configuration. -/
  srsConfigurationImpacted : Bool
  /-- SRS sent within 160 ms of at least one DL PRS resource of each TRP. -/
  srsDistancesMs : List Int

def srsCloseEnough (distancesMs : List Int) : Bool :=
  distancesMs.all fun d => decide (d.natAbs ≤ 160)

def accuracyApplies (c : RxTxConditions) : Bool :=
  !c.taOffsetChanges && !c.networkTimingChange &&
    (!c.autonomousTimingChange || c.downlinkReferenceCell) && !c.srsConfigurationImpacted &&
    srsCloseEnough c.srsDistancesMs

@[req "REQ-38133-10.1.25.2-001" "REQ-38133-10.1.25.2-002"
  "REQ-38133-10.1.25.2-003" "REQ-38133-10.1.25.2-004"]
def rxTxAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.25.2-005" "REQ-38133-10.1.25.2-006"]
def rxTxAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.25A.2-001" "REQ-38133-10.1.25A.2-002"
  "REQ-38133-10.1.25A.2-003" "REQ-38133-10.1.25A.2-006"]
def rxTxAggregatedAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.25A.2-007" "REQ-38133-10.1.25A.2-008"]
def rxTxAggregatedAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.25C.2-001" "REQ-38133-10.1.25C.2-002"
  "REQ-38133-10.1.25C.2-003" "REQ-38133-10.1.25C.2-004"]
def ntnRxTxAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.25C.2-005"]
def ntnRxTxAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.39.2-001" "REQ-38133-10.1.39.2-002"
  "REQ-38133-10.1.39.2-003" "REQ-38133-10.1.39.2-004"]
def rxTxPdcPrsAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.39.2-005" "REQ-38133-10.1.39.2-006"]
def rxTxPdcPrsAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.39.3-001" "REQ-38133-10.1.39.3-002"
  "REQ-38133-10.1.39.3-003" "REQ-38133-10.1.39.3-004"]
def rxTxPdcTrsAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.39.3-005" "REQ-38133-10.1.39.3-006"]
def rxTxPdcTrsAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1A.18.2-001" "REQ-38133-10.1A.18.2-002"
  "REQ-38133-10.1A.18.2-003" "REQ-38133-10.1A.18.2-004"]
def redCapRxTxAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1A.18.2-005" "REQ-38133-10.1A.18.2-006"
  "REQ-38133-10.1A.18.2-007"]
def redCapRxTxAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.44.2-001" "REQ-38133-10.1.44.2-002"
  "REQ-38133-10.1.44.2-003" "REQ-38133-10.1.44.2-004"]
def rscpAccuracyApplies (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.44.2-005" "REQ-38133-10.1.44.2-007"]
def rscpAccuracyAppliesToCell (c : RxTxConditions) : Bool := accuracyApplies c

@[req "REQ-38133-10.1.25A.2-004" "REQ-38133-10.1.25A.2-005"]
def aggregationLinkOk (conditions38214 : Bool) (centreSpacingKhz nominalSpacingKhz : Nat) : Bool :=
  conditions38214 && decide (centreSpacingKhz ≤ nominalSpacingKhz)

@[req "REQ-38133-10.1.39.2-001" "REQ-38133-10.1.39.3-001"]
def totalErrorOk (measurementError quantisationError : Int) (bound : Nat) : Bool :=
  decide ((measurementError + quantisationError).natAbs ≤ bound)

/-! ## RSCPD conditions -/

structure RscpdConditions where
  fr1Sensitivity : Bool
  fr2Sensitivity : Bool
  annexB214 : Bool
  sameSymbolSet : Bool
  combSize : Nat

@[req "REQ-38133-10.1.43.1-004" "REQ-38133-10.1.43.1-005"
  "REQ-38133-10.1.43.1-006" "REQ-38133-10.1.43.1-007"]
def rscpdConditionsMet (fr2 : Bool) (c : RscpdConditions) : Bool :=
  (if fr2 then c.fr2Sensitivity else c.fr1Sensitivity) && c.annexB214 && c.sameSymbolSet

@[req "REQ-38133-10.1.43.1-008"]
def rscpdCombSizeOk (combSize : Nat) : Bool := combSize != 12

/-! ## Sidelink relays, CLI and channel occupancy -/

@[req "REQ-38133-10.1.4.3.2-001" "REQ-38133-10.1.15.2.1-001"]
def referenceTimingIsTargetCell (cell : Nat) (targets : List Nat) : Bool := targets.contains cell

@[req "REQ-38133-10.1.22.1.1-001" "REQ-38133-10.1.22.2.1-001"]
def cliAccuracyTable (rssi fr2 : Bool) : String :=
  (if rssi then "10.1.22.2.1" else "10.1.22.1.1") ++ (if fr2 then "-2" else "-1")

@[req "REQ-38133-10.1.47.1.1-001" "REQ-38133-10.1.47.2.1-001"]
def l1CliAccuracyTable (rssi fr2 : Bool) : String :=
  (if rssi then "10.1.47.2.1" else "10.1.47.1.1") ++ (if fr2 then "-2" else "-1")

/-- The measured CLI-RSSI is scaled to the nominal RSSI of 6 RBs at 15 kHz, that is 72
subcarriers. `measuredSubcarriers` is the number of measured resource elements in frequency. -/

@[req "REQ-38133-10.1.22.2.2-002" "REQ-38133-10.1.47.2.2-002"]
def nominalRssi (measuredPower measuredSubcarriers : Nat) : Nat :=
  measuredPower * (6 * 12) / measuredSubcarriers

/-- Channel occupancy is evaluated correctly when every RSSI sample symbol is available and the
RSSI is further than the accuracy from the threshold. -/

@[req "REQ-38133-10.1.35.1-001" "REQ-38133-10.1.35.1-002"
  "REQ-38133-10.1.35.1-003" "REQ-38133-10.1.35.1-004"]
def intraOccupancyEvaluable (allSymbolsAvailable : Bool) (rssi threshold : Int) (delta : Nat) :
    Bool :=
  allSymbolsAvailable && decide (delta < (rssi - threshold).natAbs)

@[req "REQ-38133-10.1.35.2-001" "REQ-38133-10.1.35.2-002"
  "REQ-38133-10.1.35.2-003" "REQ-38133-10.1.35.2-004"]
def interOccupancyEvaluable (allSymbolsAvailable : Bool) (rssi threshold : Int) (delta : Nat) :
    Bool :=
  intraOccupancyEvaluable allSymbolsAvailable rssi threshold delta

@[req "REQ-38133-10.1.35.1-005" "REQ-38133-10.1.35.2-005"]
def occupancyDeltaClause (inter : Bool) : String :=
  if inter then "10.1.34.2" else "10.1.34.1"

end FiveGLean.TS38133.MeasurementAccuracy
