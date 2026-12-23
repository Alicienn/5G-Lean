/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection
import FiveGLean.TS38133.IdlePositioning

/-!
# TS 38.133 clauses 5.6, 5.6A and 5.6B: positioning measurements in RRC_INACTIVE

The measurement period formulas are inputs; accuracy and report mapping requirements are the
clause numbers of clause 10 that are cited.
-/

namespace FiveGLean.TS38133.InactivePositioning

open IdlePositioning CellReselection

/-! ## Common rules -/

@[req "REQ-38133-5.6.1-001" "REQ-38133-5.6A.1-001"]
def appliesInConfiguration (drx edrx : Bool) : Bool := IdlePositioning.appliesInConfiguration drx edrx

@[req "REQ-38133-5.6.1-002" "REQ-38133-5.6A.1-002"]
def periodBoundInactive (nRequests single extension : Nat) : Nat :=
  periodBound nRequests single extension

/-! ## Serving and intra-frequency cells with `eDRX_INACTIVE > T_POS` (clauses 5.6.1A, 5.6A.2) -/

/-- The special clauses apply with both eDRX cycles configured and a long inactive cycle. -/
def longInactiveEdrx (idle inactive : Bool) (inactiveCycleMs tPosMs : Nat) : Bool :=
  idle && inactive && decide (tPosMs < inactiveCycleMs)

@[req "REQ-38133-5.6.1A-001" "REQ-38133-5.6.1A-002"]
def servingClause (longEdrx : Bool) : String := if longEdrx then "5.6.1A.1" else "5.1.2.2"

@[req "REQ-38133-5.6A.2-001" "REQ-38133-5.6A.2-002"]
def redCapServingClause (longEdrx : Bool) : String := if longEdrx then "5.6A.2.1" else "5.1B.2.2"

/-- `T_serv = max(T_DRX, T_POS)`. -/
def tServMs (tDrx tPos : Nat) : Nat := max tDrx tPos

/-- `M1 = 2` when the SMTC period exceeds 20 ms and `T_serv ≤ 0.64 s`. -/
def m1Serv (smtcMs tServ : Nat) : Nat := if 20 < smtcMs ∧ tServ ≤ 640 then 2 else 1

/-- Evaluation at least once every `M1 · T_serv` (FR1) or `M1 · N1 · T_serv` (FR2). -/
@[req "REQ-38133-5.6.1A.1-001"]
def servingPeriodMs (fr2 : Bool) (n1v smtcMs tServ : Nat) : Nat :=
  m1Serv smtcMs tServ * (if fr2 then n1v else 1) * tServ

/-- For RedCap the FR2 formula is printed without `M1`. -/
@[req "REQ-38133-5.6A.2.1-001"]
def redCapServingPeriodMs (fr2 : Bool) (n1v smtcMs tServ : Nat) : Nat :=
  if fr2 then n1v * tServ else m1Serv smtcMs tServ * tServ

@[req "REQ-38133-5.6.1A.1-002" "REQ-38133-5.6.1A.1-003" "REQ-38133-5.6A.2.1-002"
  "REQ-38133-5.6A.2.1-003"]
def servingFilterOk (samplesMs : List Nat) (tServ : Nat) : Bool := spacedOk samplesMs tServ

@[req "REQ-38133-5.6.1A.1-004" "REQ-38133-5.6A.2.1-004"]
def mustMeasureNeighbours (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureAllNeighbours failedCycles nServCycles

/-- `T'`: at least 10 s, or one inactive eDRX cycle (`N1` cycles in FR2). -/
@[req "REQ-38133-5.6.1A.1-005" "REQ-38133-5.6A.2.1-005"]
def selectionTimeMs (fr2 : Bool) (n1v edrxMs : Nat) : Nat :=
  max 10000 (if fr2 then n1v * edrxMs else edrxMs)

/-! ## Definitions used with a long inactive eDRX cycle -/

/-- `T_DRX`: the cycle `T` when both eDRX cycles are at most 10.24 s; the larger of `T` inside
and outside the CN PTW when only the CN cycle is longer (the comparison sign is lost in the
converted text); the larger of the PTW cycles when the RAN eDRX cycle exceeds 10.24 s. -/
@[req "REQ-38133-5.6.1A.1-007" "REQ-38133-5.6.1A.1-008" "REQ-38133-5.6.1A.1-009"]
def tDrxMs (ranMs cnMs t inPtw outPtw cnCycle ranCycle : Nat) : Nat :=
  if 10240 < ranMs then max cnCycle ranCycle
  else if 10240 < cnMs then max inPtw outPtw
  else t

@[req "REQ-38133-5.6A.2.1-007" "REQ-38133-5.6A.2.1-008" "REQ-38133-5.6A.2.1-009"]
def redCapTDrxMs (ranMs cnMs t inPtw outPtw cnCycle ranCycle : Nat) : Nat :=
  tDrxMs ranMs cnMs t inPtw outPtw cnCycle ranCycle

@[req "REQ-38133-5.6.1A.1-006" "REQ-38133-5.6.1A.1-010" "REQ-38133-5.6A.2.1-006"
  "REQ-38133-5.6A.2.1-010"]
theorem m1Serv_tServ (smtc tDrx tPos : Nat) :
    m1Serv smtc (tServMs tDrx tPos) = 2 ↔ 20 < smtc ∧ tDrx ≤ 640 ∧ tPos ≤ 640 := by
  unfold m1Serv tServMs
  split <;> omega

/-- The serving cell is measured whether or not the UE is inside a PTW. -/
@[req "REQ-38133-5.6.1A.1-011" "REQ-38133-5.6A.2.1-011"]
def servingMeasurementAllowed (_insidePtw : Bool) : Bool := true

/-- Intra-frequency period tables with a long inactive eDRX cycle (FR1, FR2-1). -/
@[req "REQ-38133-5.6.1A.2-001"]
def intraTables : List String := ["5.6.1A.2-1", "5.6.1A.2-2"]

@[req "REQ-38133-5.6A.2.2-001"]
def redCapIntraTables : List String := ["5.6A.2.2-1", "5.6A.2.2-2"]

/-! ## Triggers -/

@[req "REQ-38133-5.6.2.1-001" "REQ-38133-5.6.4.1-001" "REQ-38133-5.6.5.1-001"
  "REQ-38133-5.6.7.1-001"]
def applies (requestReceived : Bool) : Bool := requestReceived

@[req "REQ-38133-5.6.3.1-001"]
def appliesRsrp (requestReceived capable : Bool) : Bool := requestReceived && capable

@[req "REQ-38133-5.6.8.1-001"]
def appliesRscp (requestReceived : Bool) : Bool := applies requestReceived

/-- RedCap: the clause without frequency hopping (`.5`) or with it (`.6`). -/
def redCapVariant (base : String) (hopping : Bool) : String :=
  base ++ (if hopping then ".6" else ".5")

@[req "REQ-38133-5.6A.4.1-001" "REQ-38133-5.6A.4.1-002"]
def rstdClauseRedCap (hopping : Bool) : String := redCapVariant "5.6A.4" hopping

@[req "REQ-38133-5.6A.5.1-001" "REQ-38133-5.6A.5.1-002"]
def rsrpClauseRedCap (hopping : Bool) : String := redCapVariant "5.6A.5" hopping

@[req "REQ-38133-5.6A.6.1-001" "REQ-38133-5.6A.6.1-002"]
def rxTxClauseRedCap (hopping : Bool) : String := redCapVariant "5.6A.6" hopping

@[req "REQ-38133-5.6A.7.1-001" "REQ-38133-5.6A.7.1-002"]
def rsrppClauseRedCap (hopping : Bool) : String := redCapVariant "5.6A.7" hopping

/-- DL AI/ML positioning needs the capability and the request. -/
@[req "REQ-38133-5.6B.1-001" "REQ-38133-5.6B.1-002"]
def aimlResponseOk (capability request : Bool) (elapsed limit : Nat) : Bool :=
  IdlePositioning.aimlResponseOk capability request elapsed limit

/-! ## Reporting state -/

/-- Reports are sent in RRC_INACTIVE only with SDT support; else after entering RRC_CONNECTED. -/
inductive ReportState | inactive | connected
  deriving DecidableEq, Repr

def reportState (sdtSupported : Bool) : ReportState :=
  if sdtSupported then .inactive else .connected

@[req "REQ-38133-5.6.2.3-001" "REQ-38133-5.6.3.4-001" "REQ-38133-5.6.5.4-001"
  "REQ-38133-5.6B.1-003"]
theorem reportState_without_sdt : reportState false = .connected := rfl

@[req "REQ-38133-5.6A.4.4-001" "REQ-38133-5.6A.5.4-001" "REQ-38133-5.6A.7.4-001"]
def reportStateRedCap (sdtSupported : Bool) : ReportState := reportState sdtSupported

/-! ## Measurement capability and period -/

@[req "REQ-38133-5.6.2.5-001" "REQ-38133-5.6.2.6-001" "REQ-38133-5.6.3.5-001"
  "REQ-38133-5.6.4.5-001"]
def measurementDone (assistance request : Bool) (measured capability elapsed period : Nat) :
    Bool :=
  measurementOk assistance request measured capability elapsed period

@[req "REQ-38133-5.6.4.6-001" "REQ-38133-5.6.7.5-001" "REQ-38133-5.6.8.5-001"
  "REQ-38133-5.6B.2-001"]
def measurementDoneMeasurements (assistance request : Bool)
    (measured capability elapsed period : Nat) : Bool :=
  measurementOk assistance request measured capability elapsed period

@[req "REQ-38133-5.6A.4.5-001" "REQ-38133-5.6A.4.6-001" "REQ-38133-5.6A.5.5-001"
  "REQ-38133-5.6A.5.6-001"]
def measurementDoneRedCap (assistance request : Bool)
    (measured capability elapsed period : Nat) : Bool :=
  measurementOk assistance request measured capability elapsed period

@[req "REQ-38133-5.6A.6.5-001" "REQ-38133-5.6A.6.6-001" "REQ-38133-5.6B.3-001"]
def measurementDoneRxTx (assistance request : Bool) (measured capability elapsed period : Nat) :
    Bool :=
  measurementOk assistance request measured capability elapsed period

/-- A one-shot window, else a periodic window, defines its own period. -/
@[req "REQ-38133-5.6.7.5-002" "REQ-38133-5.6.7.5-003" "REQ-38133-5.6.7.5-004"]
def windowPeriodRscpd (oneShot periodic : Option Nat) (normal : Nat) : Nat :=
  windowPeriod oneShot periodic normal

@[req "REQ-38133-5.6.8.5-002" "REQ-38133-5.6.8.5-003" "REQ-38133-5.6.8.5-004"]
def windowPeriodRscp (oneShot periodic : Option Nat) (normal : Nat) : Nat :=
  windowPeriod oneShot periodic normal

/-- With hopping the PRS are measured at least over the total bandwidth. -/
@[req "REQ-38133-5.6A.4.6-002" "REQ-38133-5.6A.5.6-002" "REQ-38133-5.6A.6.6-002"]
def hoppingBandwidthOkRedCap (measuredBw totalBw : Nat) : Bool :=
  hoppingBandwidthOk measuredBw totalBw

/-- PRS-RSRP configured with RSTD or UE Rx-Tx meets the requirements of that measurement. -/
@[req "REQ-38133-5.6.3.5-002" "REQ-38133-5.6.3.5-003"]
def rsrpRequirementClause (withRstd withRxTx : Bool) : String :=
  if withRstd then "5.6.2" else if withRxTx then "5.6.4" else "5.6.3"

@[req "REQ-38133-5.6A.5.5-002" "REQ-38133-5.6A.5.5-003"]
def rsrpRequirementClauseRedCap (withRstd withRxTx : Bool) : String :=
  if withRstd then "5.6A.4.5" else if withRxTx then "5.6A.6.5" else "5.6A.5.5"

/-! ## Events during a measurement -/

@[req "REQ-38133-5.6.2.5-002" "REQ-38133-5.6.2.6-002" "REQ-38133-5.6.3.5-004"
  "REQ-38133-5.6.7.5-005"]
theorem reselection_completes : onEvent .cellReselection = .completeAfterSelection := rfl

@[req "REQ-38133-5.6.2.5-003" "REQ-38133-5.6.2.6-003" "REQ-38133-5.6.3.5-005"
  "REQ-38133-5.6.7.5-006"]
theorem transition_continues : onEvent .toConnected = .continueInConnected := rfl

@[req "REQ-38133-5.6A.4.5-002" "REQ-38133-5.6A.5.5-004" "REQ-38133-5.6B.2-002"
  "REQ-38133-5.6B.3-002"]
def onReselectionRedCap : Outcome := onEvent .cellReselection

@[req "REQ-38133-5.6A.4.5-003" "REQ-38133-5.6A.5.5-005" "REQ-38133-5.6B.2-003"
  "REQ-38133-5.6B.3-003"]
def onTransitionRedCap : Outcome := onEvent .toConnected

/-- Events that restart a UE Rx-Tx time difference measurement, which needs SRS and timing
advance. -/
inductive RxTxEvent
  | toConnected
  | reselection
  | reselectionOutsideArea
  | autonomousTaAdjustment
  | taCommand
  | nTaOffsetChange
  deriving DecidableEq, Repr

/-- The period requirements stop applying after a network-induced timing change. -/
structure Restart where
  restart : Bool
  periodRequirementsApply : Bool
  deriving DecidableEq, Repr

def onRxTxEvent : RxTxEvent → Restart
  | .taCommand | .nTaOffsetChange => ⟨true, false⟩
  | _ => ⟨true, true⟩

@[req "REQ-38133-5.6.4.5-002" "REQ-38133-5.6.4.5-003" "REQ-38133-5.6.4.6-002"
  "REQ-38133-5.6.4.6-003"]
theorem restarts_on_mobility :
    (onRxTxEvent .toConnected).restart = true ∧ (onRxTxEvent .reselection).restart = true :=
  ⟨rfl, rfl⟩

@[req "REQ-38133-5.6.4.5-004"]
theorem restarts_outside_area :
    (onRxTxEvent .reselectionOutsideArea).restart = true ∧
      (onRxTxEvent .autonomousTaAdjustment).restart = true := ⟨rfl, rfl⟩

@[req "REQ-38133-5.6.4.5-005" "REQ-38133-5.6.4.5-006" "REQ-38133-5.6.4.6-004"
  "REQ-38133-5.6.4.6-005"]
theorem timing_change_voids_period :
    onRxTxEvent .taCommand = ⟨true, false⟩ ∧ onRxTxEvent .nTaOffsetChange = ⟨true, false⟩ :=
  ⟨rfl, rfl⟩

@[req "REQ-38133-5.6A.6.5-002" "REQ-38133-5.6A.6.5-003" "REQ-38133-5.6A.6.5-004"
  "REQ-38133-5.6A.6.5-005"]
def onRxTxEventRedCap (e : RxTxEvent) : Restart := onRxTxEvent e

/-- DL RSCP with UE Rx-Tx: on connection the RSCP continues and the Rx-Tx part restarts; on
re-selection both restart. -/
@[req "REQ-38133-5.6.8.5-005" "REQ-38133-5.6.8.5-006"]
def rscpRestarts (e : RxTxEvent) : Bool × Bool :=
  match e with
  | .toConnected => (false, true)
  | _ => (true, true)

@[req "REQ-38133-5.6.8.5-007" "REQ-38133-5.6.8.5-008"]
def onRscpTimingChange (e : RxTxEvent) : Restart := onRxTxEvent e

/-- The DL RSCP period requirements apply to the downlink reference cell of the SRS only;
otherwise the measurement may be restarted. -/
@[req "REQ-38133-5.6.8.5-009" "REQ-38133-5.6.8.5-010" "REQ-38133-5.6.8.5-011"]
def rscpPeriodApplies (isDownlinkReferenceCell : Bool) : Bool := isDownlinkReferenceCell

/-! ## Report mapping and accuracy -/

/-- Report mapping of UE Rx-Tx time difference and of DL RSCP. -/
def rxTxMapping : String := "10.1.25.3"

def rscpMapping : String := "10.1.44.3"

@[req "REQ-38133-5.6.2.3-002" "REQ-38133-5.6.7.4-002"]
theorem rstd_mapping : mappingClause .rstd = "10.1.23.3" := rfl

@[req "REQ-38133-5.6.2.3-003" "REQ-38133-5.6.2.5-004" "REQ-38133-5.6.7.4-004"]
theorem rstd_accuracy : accuracyClause .rstd = "10.1.23.2" := rfl

@[req "REQ-38133-5.6.2.6-004"]
def rstdAggregatedAccuracy : String := "10.1.23A.2"

@[req "REQ-38133-5.6.3.4-002" "REQ-38133-5.6.3.4-003" "REQ-38133-5.6.5.4-002"
  "REQ-38133-5.6.5.4-003"]
theorem prs_clauses :
    mappingClause .prsRsrp = "10.1.24.3" ∧ accuracyClause .prsRsrp = "10.1.24.2" ∧
      mappingClause .prsRsrpp = "10.1.38.3" ∧ accuracyClause .prsRsrpp = "10.1.38.2" :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38133-5.6.7.4-001"]
def rscpdReportingClause : String := "5.6.2.4"

@[req "REQ-38133-5.6.7.4-003" "REQ-38133-5.6.7.4-005"]
theorem rscpd_clauses : mappingClause .rscpd = "10.1.43.3" ∧ accuracyClause .rscpd = "10.1.43.2" :=
  ⟨rfl, rfl⟩

@[req "REQ-38133-5.6.4.4-001" "REQ-38133-5.6.4.4-002" "REQ-38133-5.6A.6.5-006"]
def rxTxClauses : String × String := (rxTxMapping, "10.1.25.2")

@[req "REQ-38133-5.6.4.6-006"]
def rxTxAggregatedAccuracy : String := "10.1.25A.2"

@[req "REQ-38133-5.6.8.4-001" "REQ-38133-5.6.8.4-002" "REQ-38133-5.6.8.4-003"
  "REQ-38133-5.6.8.4-004"]
def rscpClauses : List String := [rxTxMapping, rscpMapping, "10.1.25.2", "10.1.44.2"]

/-! ### RedCap -/

@[req "REQ-38133-5.6A.4.4-002"]
def redCapRstdMapping : String := mappingClause .rstd

/-- DL RSTD accuracy of RedCap UEs: the hopping clause or the other one, for 1 and 2 Rx. -/
def redCapRstdAccuracy (_rx : Nat) (hopping : Bool) : String :=
  if hopping then "10.1A.16.2.2" else "10.1A.16.2.1"

@[req "REQ-38133-5.6A.4.4-003" "REQ-38133-5.6A.4.4-004" "REQ-38133-5.6A.4.4-005"
  "REQ-38133-5.6A.4.4-006"]
theorem redCapRstdAccuracy_table :
    redCapRstdAccuracy 1 false = "10.1A.16.2.1" ∧ redCapRstdAccuracy 1 true = "10.1A.16.2.2" ∧
      redCapRstdAccuracy 2 false = "10.1A.16.2.1" ∧ redCapRstdAccuracy 2 true = "10.1A.16.2.2" := by
  decide

@[req "REQ-38133-5.6A.5.4-002"]
def redCapRsrpMapping : String := mappingClause .prsRsrp

/-- PRS-RSRP accuracy of RedCap UEs, the same for 1 and 2 Rx, with and without hopping. -/
@[req "REQ-38133-5.6A.5.4-003" "REQ-38133-5.6A.5.4-004" "REQ-38133-5.6A.5.4-005"
  "REQ-38133-5.6A.5.4-006"]
def redCapRsrpAccuracy (_rx : Nat) (_hopping : Bool) : String := "10.1A.17.2"

@[req "REQ-38133-5.6A.6.4-001"]
def redCapRxTxMapping : String := "10.1A.18.2.2"

/-- UE Rx-Tx accuracy of RedCap UEs. The 2 Rx hopping clause is a placeholder in the
specification (AMB-3813305). -/
def redCapRxTxAccuracy (rx : Nat) (hopping : Bool) : Option String :=
  if hopping then (if rx = 1 then some "10.1A.18.2.3" else none)
  else some (if rx = 1 then "10.1A.18.2.1" else "10.1A.18.2.4")

@[req "REQ-38133-5.6A.6.4-002" "REQ-38133-5.6A.6.4-003" "REQ-38133-5.6A.6.4-004"
  "REQ-38133-5.6A.6.4-005"]
theorem redCapRxTxAccuracy_table :
    redCapRxTxAccuracy 1 false = some "10.1A.18.2.1" ∧
      redCapRxTxAccuracy 2 false = some "10.1A.18.2.4" ∧
      redCapRxTxAccuracy 1 true = some "10.1A.18.2.3" ∧ redCapRxTxAccuracy 2 true = none := by
  decide

@[req "REQ-38133-5.6A.7.4-002"]
def redCapRsrppMapping : String := mappingClause .prsRsrpp

/-- PRS-RSRPP accuracy of RedCap: 1 Rx in FR1, 2 Rx in FR1 and FR2. -/
@[req "REQ-38133-5.6A.7.4-003" "REQ-38133-5.6A.7.4-004"]
def redCapRsrppDefined (rx : Nat) (fr2 : Bool) : Bool := redCapAccuracyDefined rx fr2

/-! ## SRS transmission in RRC_INACTIVE (clauses 5.6.6 and 5.6A.3) -/

@[req "REQ-38133-5.6.6.1-001" "REQ-38133-5.6A.3.1-001"]
def srsTaRequirementsApply (srsConfigured thresholdConfigured : Bool) : Bool :=
  srsConfigured && thresholdConfigured

/-- Both the validity area threshold and configuration are needed for the area case. -/
@[req "REQ-38133-5.6.6.3-001" "REQ-38133-5.6.6.3-002" "REQ-38133-5.6.6.3-003"]
def srsAreaRequirementsApply (areaThreshold areaConfig : Bool) : Bool :=
  areaThreshold && areaConfig

/-- RedCap applies clauses 5.6.6.2 and 5.6.6.3. -/
@[req "REQ-38133-5.6A.3.2-001" "REQ-38133-5.6A.3.3-001" "REQ-38133-5.6A.3.3-002"]
def redCapSrsClause (area : Bool) : String := if area then "5.6.6.3" else "5.6.6.2"

/-- Tolerance of the RSRP measurement times: `min(640 ms, M1 · T_DRX)` in FR1,
`max(480 ms, 8 · SMTC)` in FR2-1. -/
def validityWindowMs (fr2 : Bool) (m1v tDrxMs smtcMs : Nat) : Nat :=
  if fr2 then max 480 (8 * smtcMs) else min 640 (m1v * tDrxMs)

/-- `RSRP1` is taken around `T1`. -/
def rsrp1Valid (window t1 t1' : Nat) : Bool := t1 ≤ t1' + window && t1' ≤ t1 + window

/-- `RSRP2` is taken before `T2`. -/
def rsrp2Valid (window t2 t2' : Nat) : Bool := t2 ≤ t2' + window && t2' ≤ t2

/-- With an invalid RSRP the SRS is neither validated nor transmitted. -/
@[req "REQ-38133-5.6.6.2-001" "REQ-38133-5.6.6.3-004"]
def mayValidateSrs (valid1 valid2 : Bool) : Bool := valid1 && valid2

/-- No SRS resource later than 640 ms after `T2` is used. -/
@[req "REQ-38133-5.6.6.2-002" "REQ-38133-5.6.6.3-005"]
def mayTransmitSrs (t2Ms occasionMs : Nat) : Bool := occasionMs ≤ t2Ms + 640

/-! ## Examples -/

example : servingPeriodMs true 8 40 320 = 5120 := by decide
example : rsrp2Valid (validityWindowMs false 1 1280 20) 1000 400 = true := by decide

end FiveGLean.TS38133.InactivePositioning
