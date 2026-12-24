/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.CsiRsTable
import FiveGLean.TS38314.Basic
import FiveGLean.TS38314.Loss

/-!
# TS 38.331 clause 6.3.2: measurement related fields

Fields of the measurement objects, reporting configurations, CSI reporting,
high speed operation and measurement results: how the UE uses them, what
replaces what, and in which messages a result may appear.
-/

namespace FiveGLean.TS38331.FieldMeas

open FiveGLean.Spec

/-! ## Measurement objects -/

@[req "REQ-38331-6.3.2-195"]
def cliBandwidth (configured activeBwp : Nat) : Nat := min configured activeBwp

theorem cli_within_bwp (c b : Nat) : cliBandwidth c b ≤ b := Nat.min_le_right ..

/-- The number of cell specific antenna ports that the UE may assume at least
in the neighbouring cells. -/
@[req "REQ-38331-6.3.2-196"]
def assumedEutraNeighbourCellPorts (presenceAntennaPort1 : Bool) : Nat :=
  if presenceAntennaPort1 then 2 else 1

/-- A wider RSRQ bandwidth may be used only from 50 resource blocks. -/
@[req "REQ-38331-6.3.2-198"]
def widebandAllowed (flag : Bool) (allowedBandwidthRb : Nat) : Bool :=
  !flag || decide (50 ≤ allowedBandwidthRb)

/-- The RMTC subframe offset of a frequency. For an inter-frequency measurement
without `rmtc-SubframeOffset` the UE takes a random offset below the periodicity;
`draw` is the uniformly random choice. `none`: the field is absent for another
measurement, which this rule does not cover. -/
@[req "REQ-38331-6.3.2-202"]
def rmtcOffset (interFrequency : Bool) (configured : Option Nat) {period : Nat}
    (draw : Fin period) : Option Nat :=
  configured <|> if interFrequency then some draw.val else none

theorem drawn_offset_in_period {period : Nat} (draw : Fin period) (o : Nat)
    (h : rmtcOffset true none draw = some o) : o < period := by
  simp [rmtcOffset] at h
  exact h ▸ draw.isLt

/-- The cells whose timing the UE may use to derive the SSB index of all
neighbour cells on a frequency (`deriveSSB-IndexFromCell`). -/
@[req "REQ-38331-6.3.2-191" "REQ-38331-6.3.1-006"]
def ssbIndexTimingCells (deriveSsbIndexFromCell : Bool) (own : Nat) (detected : List Nat) :
    List Nat :=
  if deriveSsbIndexFromCell then detected else [own]

/-- The same for a `MeasObjectNR`: with a serving cell on its SSB frequency and
subcarrier spacing the timing is that of this serving cell, without one that of
any detected cell. -/
@[req "REQ-38331-6.3.2-203"]
def measObjectTimingCells (deriveSsbIndexFromCell : Bool) (own : Nat)
    (servingCell : Option Nat) (detected : List Nat) : List Nat :=
  if deriveSsbIndexFromCell then
    match servingCell with
    | some serving => [serving]
    | none => detected
  else [own]

/-- Whether the network follows the recommendation to set
`deriveSSB-IndexFromCell` to true when `deriveSSB-IndexFromCellInter` is
included. A configuration that does not follow it is still valid. -/
@[req "REQ-38331-6.3.2-204"]
def interDerivationAsRecommended (interIncluded deriveSsbIndexFromCell : Bool) : Bool :=
  !interIncluded || deriveSsbIndexFromCell

/-! ## Reporting configurations -/

/-- The best neighbour cell of each serving frequency is included with
`reportAddNeighMeas`. -/
@[req "REQ-38331-6.3.2-388" "REQ-38331-6.3.2-395"]
def addedNeighbours (reportAddNeighMeas : Bool) (servingFrequencies : List Nat)
    (bestNeighbour : Nat → Option Nat) : List (Nat × Nat) :=
  if reportAddNeighMeas then
    servingFrequencies.filterMap fun f => (bestNeighbour f).map (f, ·)
  else []

/-- With `reportOnBestCellChange` set to `n`, report only when the `n` best
cells changed; with a single cell in `best`, only that one is compared. -/
@[req "REQ-38331-6.3.2-389"]
def shouldReport (onBestCellChange : Option Nat) (previousBest best : List Nat) : Bool :=
  match onBestCellChange with
  | some n =>
    let compared := min n best.length
    previousBest.take compared != best.take compared
  | none => true

theorem unchanged_best_not_reported (n : Nat) (l : List Nat) :
    shouldReport (some n) l l = false := by
  simp [shouldReport]

#guard !shouldReport (some 2) [1, 2] [1]
#guard shouldReport (some 2) [1, 2] [2, 1]

/-- A cell or a L2 U2N Relay UE for which a leaving condition is met. -/
inductive LeavingNeighbour where
  | cell (identity : Nat)
  | relayUe (identity : Nat)
  deriving Repr, DecidableEq

/-- With `reportOnLeave`, meeting the leaving condition initiates measurement
reporting for a cell of `cellsTriggeredList` and for a L2 U2N Relay UE of
`relaysTriggeredList`. -/
@[req "REQ-38331-6.3.2-390" "REQ-38331-6.3.2-384"]
def reportsOnLeaveOfCellOrRelay (reportOnLeave : Bool)
    (cellsTriggeredList relaysTriggeredList : List Nat) : LeavingNeighbour → Bool
  | .cell c => reportOnLeave && cellsTriggeredList.contains c
  | .relayUe u => reportOnLeave && relaysTriggeredList.contains u

#guard reportsOnLeaveOfCellOrRelay true [1] [2] (.relayUe 2)
#guard !reportsOnLeaveOfCellOrRelay true [1] [2] (.cell 2)

/-- A CLI measurement resource for which a leaving condition is met. -/
inductive LeavingCliResource where
  | srs (identity : Nat)
  | rssi (identity : Nat)
  deriving Repr, DecidableEq

/-- With `reportOnLeave`, meeting the leaving condition initiates measurement
reporting for a CLI measurement resource of `srsTriggeredList` or
`rssiTriggeredList`. -/
@[req "REQ-38331-6.3.2-394"]
def reportsOnLeaveOfCliResource (reportOnLeave : Bool)
    (srsTriggeredList rssiTriggeredList : List Nat) : LeavingCliResource → Bool
  | .srs r => reportOnLeave && srsTriggeredList.contains r
  | .rssi r => reportOnLeave && rssiTriggeredList.contains r

#guard reportsOnLeaveOfCliResource true [3] [] (.srs 3)
#guard !reportsOnLeaveOfCliResource true [3] [] (.rssi 3)

/-- The location and altitude events whose configuration has its own
`reportOnLeave`. -/
inductive LocationEvent where
  | d1
  | d2
  | h1
  | h2
  deriving Repr, DecidableEq

/-- Leaving a location or altitude event starts reporting when `reportOnLeave` is
set in `eventD1`, `eventD2`, `eventH1` or `eventH2`, whichever is configured;
`reportOnLeave` gives the value of that field per event. -/
@[req "REQ-38331-6.3.2-391"]
def reportsOnLeaveOfEvent (reportOnLeave : LocationEvent → Bool) (configured : LocationEvent)
    (leavingConditionMet : Bool) : Bool :=
  reportOnLeave configured && leavingConditionMet

#guard reportsOnLeaveOfEvent (· == .d1) .d1 true
#guard !reportsOnLeaveOfEvent (· == .d1) .h2 true

/-- `MeasReportQuantity`. -/
structure Quantities where
  rsrp : Bool
  rsrq : Bool
  sinr : Bool
  deriving Repr, DecidableEq

structure Measured where
  rsrp : Int
  rsrq : Int
  sinr : Int
  deriving Repr, DecidableEq

structure IndexResult where
  index : Nat
  rsrp : Option Int
  rsrq : Option Int
  sinr : Option Int
  deriving Repr, DecidableEq

/-- Per reference signal or beam index, exactly the configured quantities are
included. -/
@[req "REQ-38331-6.3.2-392" "REQ-38331-6.3.2-396"]
def indexResults (q : Quantities) (measured : List (Nat × Measured)) : List IndexResult :=
  measured.map fun (i, m) =>
    { index := i,
      rsrp := if q.rsrp then some m.rsrp else none,
      rsrq := if q.rsrq then some m.rsrq else none,
      sinr := if q.sinr then some m.sinr else none }

/-- With `useT312` the UE uses T312 with the value of the measurement object. -/
@[req "REQ-38331-6.3.2-393"]
def t312For (useT312 : Bool) (t312OfObject : Option Nat) : Option Nat :=
  if useT312 then t312OfObject else none

inductive DelayMeasurement where
  /-- `ul-DelayValueConfig`: actual UL PDCP packet average delay per DRB. -/
  | averageDelay
  /-- `ul-ExcessDelayConfig`: actual UL PDCP excess packet delay per DRB. -/
  | excessDelay
  deriving Repr, DecidableEq

structure PeriodicalContent where
  delay : Option DelayMeasurement
  reportQuantityCell : Option Quantities
  maxReportCells : Option Nat
  deriving Repr, DecidableEq

/-- A delay configuration makes the UE perform that measurement and ignore
`reportQuantityCell` and `maxReportCells`. -/
def periodicalContent (delay : Option DelayMeasurement) (quantity : Quantities)
    (maxCells : Nat) : PeriodicalContent :=
  match delay with
  | some d => ⟨some d, none, none⟩
  | none => ⟨none, some quantity, some maxCells⟩

/-- A periodical report with its delay results: with a delay configuration the UE performs,
for each DRB (identity and measured intervals of its SDUs), the actual UL PDCP packet average
delay (TS 38.314 clause 4.3.1.1) or excess delay (clause 4.3.1.2, above `delayThreshold`)
measurement, and `reportQuantityCell` and `maxReportCells` are ignored. -/
@[req "REQ-38331-6.3.2-397" "REQ-38331-6.3.2-398"]
def periodicalDelayReport (delay : Option DelayMeasurement) (quantity : Quantities)
    (maxCells delayThreshold : Nat) (drbs : List (Nat × List TS38314.Interval)) :
    PeriodicalContent × List (Nat × Option Nat) :=
  (periodicalContent delay quantity maxCells,
    match delay with
    | some .averageDelay => drbs.map fun d => (d.1, TS38314.ulPdcpAvgDelay d.2)
    | some .excessDelay => drbs.map fun d => (d.1, TS38314.ulPdcpExcessReport delayThreshold d.2)
    | none => [])

#guard (periodicalDelayReport (some .averageDelay) ⟨true, false, false⟩ 8 0 [(1, [⟨0, 25⟩])]).2
  = [(1, some 25)]

/-- With `drx-SFTD-NeighMeas` the SFTD measurement uses the DRX off periods. -/
@[req "REQ-38331-6.3.2-399"]
def sftdOccasions (drxSftdNeighMeas : Bool) (drxOffPeriods other : List Nat) : List Nat :=
  if drxSftdNeighMeas then drxOffPeriods else other

/-- Whether the network follows the recommendation to include
`ssb-ConfigMobility` in the measurement object of the NR PSCell or neighbour
cells when `reportRSRP` is true. A configuration that does not is still valid. -/
@[req "REQ-38331-6.3.2-400"]
def sftdRsrpAsRecommended (reportRsrp ssbConfigMobilityIncluded : Bool) : Bool :=
  !reportRsrp || ssbConfigMobilityIncluded

/-- Cell individual offsets of the reporting configuration replace those of the
measurement object. -/
@[req "REQ-38331-6.3.2-401" "REQ-38331-6.3.2-387"]
def cellOffset (fromObject : Int) (fromReport : Option Int) : Int := fromReport.getD fromObject

/-- With event B1 or B2 for UTRA-FDD `reportQuantity` is ignored. -/
@[req "REQ-38331-6.3.2-385"]
def eventReportQuantity {α : Type} (utraEvent : Bool) (reportQuantity : α) : Option α :=
  if utraEvent then none else some reportQuantity

/-- `reportQuantityUTRA-FDD` of a periodical report replaces
`reportQuantity`. -/
@[req "REQ-38331-6.3.2-386"]
def periodicalReportQuantity {α : Type} (reportQuantity : α) (utra : Option α) : α :=
  utra.getD reportQuantity

/-! ## CSI reporting -/

/-- The CSI quantities to report: `reportQuantity` is ignored when one of
`reportQuantity-r16`, `-r17`, `-r18` or `-r19` is present (the network
configures at most one of them). -/
@[req "REQ-38331-6.3.2-098"]
def usedReportQuantity {α : Type} (reportQuantity : α)
    (reportQuantityR16 reportQuantityR17 reportQuantityR18 reportQuantityR19 : Option α) : α :=
  (reportQuantityR16 <|> reportQuantityR17 <|> reportQuantityR18 <|> reportQuantityR19).getD
    reportQuantity

#guard usedReportQuantity 1 none none none none = 1
#guard usedReportQuantity 1 none (some 2) none none = 2

/-- Periodicity and slot offset of the report: the value of `reportSlotConfig`
is ignored when `reportSlotConfig-v1530` is present. -/
@[req "REQ-38331-6.3.2-099"]
def usedReportSlotConfig {α : Type} (reportSlotConfig : α) (reportSlotConfigV1530 : Option α) : α :=
  reportSlotConfigV1530.getD reportSlotConfig

inductive Granularity where
  | wideband
  | subband
  deriving Repr, DecidableEq

/-- The CQI values reported, as `cqi-FormatIndicator` says: one for the whole
band (`none`), or one per reported subband. -/
@[req "REQ-38331-6.3.2-094"]
def cqiReported (cqiFormatIndicator : Granularity) (subbands : List Nat) : List (Option Nat) :=
  match cqiFormatIndicator with
  | .wideband => [none]
  | .subband => subbands.map some

/-- The PMI values reported, as `pmi-FormatIndicator` says: one for the whole
band (`none`), or one per reported subband. -/
@[req "REQ-38331-6.3.2-097"]
def pmiReported (pmiFormatIndicator : Granularity) (subbands : List Nat) : List (Option Nat) :=
  match pmiFormatIndicator with
  | .wideband => [none]
  | .subband => subbands.map some

/-- The subbands to report, from `csi-ReportingBand`; bit `k` stands for the
`k`-th lowest subband of the bandwidth part. -/
@[req "REQ-38331-6.3.2-095"]
def reportedSubbands (lowestFirst : List Bool) : List Nat :=
  (lowestFirst.zipIdx.filter (·.1)).map (·.2)

#guard reportedSubbands [true, false, true] = [0, 2]

/-- Without `csi-ReportingBand` the UE ignores `subbandSize`. -/
@[req "REQ-38331-6.3.2-103"]
def usedSubbandSize {β : Type} (csiReportingBand : Option β) (subbandSize : Nat) : Option Nat :=
  csiReportingBand.map fun _ => subbandSize

/-- `non-PMI-PortIndication` comes only with `portSubsetIndicator`. -/
@[req "REQ-38331-6.3.2-104"]
def nonPmiValid (nonPmiPortIndication portSubsetIndicator : Bool) : Bool :=
  !nonPmiPortIndication || portSubsetIndicator

/-- The report slot offset is the one the DCI selects from the configured
list; for 480 and 960 kHz the extended lists replace the others. -/
@[req "REQ-38331-6.3.2-100" "REQ-38331-6.3.2-101" "REQ-38331-6.3.2-105" "REQ-38331-6.3.2-102"]
def reportSlotOffset (scsIs480Or960 : Bool) (base extended : List Nat) (dci : Nat) : Option Nat :=
  (if scsIs480Or960 && !extended.isEmpty then extended else base)[dci]?

/-! ## CSI-RS resources for mobility -/

structure MobilityResource where
  associatedSsb : Option Nat := none
  /-- `cellId` of the `CSI-RS-CellMobility` of the resource. -/
  cellId : Nat
  refServCellIndex : Option Nat := none
  deriving Repr, DecidableEq

inductive TimingSource where
  | cell (cellId : Nat)
  | servingCell (index : Nat)
  deriving Repr, DecidableEq

/-- Without `associatedSSB` the timing is that of the serving cell of
`refServCellIndex`, the PCell (index 0) when that is absent too. With
`associatedSSB` this model takes the permitted timing of the cell of the
resource (`permittedCellTiming`). -/
@[req "REQ-38331-6.3.2-113" "REQ-38331-6.3.2-110"]
def timing (r : MobilityResource) : TimingSource :=
  match r.associatedSsb with
  | some _ => .cell r.cellId
  | none => .servingCell (r.refServCellIndex.getD 0)

/-- The other timing that the UE may use for a resource: that of the cell of
`cellId`, only when `associatedSSB` is present. -/
@[req "REQ-38331-6.3.2-112"]
def permittedCellTiming (r : MobilityResource) : Option TimingSource :=
  r.associatedSsb.map fun _ => .cell r.cellId

/-- `refServCellIndex` may be present only if a resource is configured without
`associatedSSB`. -/
@[req "REQ-38331-6.3.2-109"]
def refServCellAllowed (present : Bool) (resources : List MobilityResource) : Bool :=
  !present || resources.any fun r => r.associatedSsb.isNone

/-- What holds for a `refServCellIndex` and the CSI-RS resources timed by it. -/
structure RefServCellCheck where
  /-- The mandatory part, `refServCellAllowed`. -/
  allowed : Bool
  /-- The recommendation: the CSI-RS resources and the serving cell that
  `refServCellIndex` names are in the same band. A configuration that does not
  follow it is still accepted. -/
  asRecommended : Bool
  deriving Repr, DecidableEq

/-- The check of `refServCellIndex`: `refServCellBand` is the band of the serving
cell that the field names, `none` without the field, when there is no timing
reference whose band could differ from that of the CSI-RS resources. -/
@[req "REQ-38331-6.3.2-111"]
def refServCellCheck (refServCellBand : Option Nat) (csiRsResourceBand : Nat)
    (resources : List MobilityResource) : RefServCellCheck :=
  ⟨refServCellAllowed refServCellBand.isSome resources,
    refServCellBand.all (· == csiRsResourceBand)⟩

#guard refServCellCheck (some 78) 77 [{ cellId := 1 }] = ⟨true, false⟩
#guard refServCellCheck none 77 [{ cellId := 1 }] = ⟨true, true⟩

/-- The number of values `k_i` that a row of the CSI-RS location table of
TS 38.211 takes: the number of bits of `frequencyDomainAllocation` to set. -/
def bitsOfRow (row : Nat) : Option Nat :=
  (TS38211.CsiRsTable.table.find? (·.row == row)).map fun r =>
    (r.locs.map (·.ki)).eraseDups.length

/-- The bits set in the bitmap match the chosen row of the table. -/
@[req "REQ-38331-6.3.2-115"]
def bitmapValid (row : Nat) (bitmap : List Bool) : Bool :=
  bitsOfRow row == some (bitmap.filter id).length

#guard bitmapValid 1 [false, true, false, false]
#guard !bitmapValid 2 [true, true]

@[req "REQ-38331-6.3.2-116"]
def usedSlotConfig {α : Type} (slotConfig : α) (r17 : Option α) : α := r17.getD slotConfig

/-! ## High speed operation

The functions below only name the enhanced requirements that the fields switch on. The
requirements themselves (TS 38.133 and TS 38.101-4) are not modelled, so the sentences that
have the UE apply them are not linked. -/

/-- The high speed fields of `HighSpeedConfig`, as present or absent. -/
structure HighSpeedFields where
  demodCaScell : Bool := false
  demodFlag : Bool := false
  measCaScell : Bool := false
  measFlag : Bool := false
  measFlagFr2SpCell : Bool := false
  measFlagFr2SCell : Bool := false
  measInterFreq : Bool := false
  deriving Repr, DecidableEq

/-- The UE capabilities that the fields depend on. -/
structure HighSpeedCapability where
  demodulationEnhancementCa : Bool := false
  demodulationEnhancement : Bool := false
  measurementEnhancementCa : Bool := false
  measurementEnhancement : Bool := false
  intraNrMeasurementEnhancement : Bool := false
  interRatMeasurementEnhancement : Bool := false
  powerClass6 : Bool := false
  interFrequencyIdleFr2 : Bool := false
  measEnhCaInterFreqFr2 : Bool := false
  measurementEnhancementInterFreq : Bool := false
  deriving Repr, DecidableEq

inductive Enhancement where
  | hstSfnDemodulationSCell
  | hstSfnDemodulation
  | rrmSCellFrequency
  | rrmIntraNrAndEutra
  | rrmIntraNr
  | rrmInterRatEutra
  | fr2IntraFrequencySpCell
  | fr2InterFrequencyIdle
  | fr2InterFrequencyConnected
  | fr2IntraFrequencySCell
  | interFrequencyConnected
  deriving Repr, DecidableEq

private def when_ (c : Bool) (e : Enhancement) : List Enhancement := if c then [e] else []

def demodulationEnhancements (f : HighSpeedFields) (c : HighSpeedCapability) :
    List Enhancement :=
  when_ (f.demodCaScell && c.demodulationEnhancementCa) .hstSfnDemodulationSCell
    ++ when_ (f.demodFlag && c.demodulationEnhancement) .hstSfnDemodulation

def rrmEnhancements (f : HighSpeedFields) (c : HighSpeedCapability) : List Enhancement :=
  when_ (f.measCaScell && c.measurementEnhancementCa) .rrmSCellFrequency
    ++ when_ (f.measFlag && c.measurementEnhancement) .rrmIntraNrAndEutra
    ++ when_ (f.measFlag && c.intraNrMeasurementEnhancement) .rrmIntraNr
    ++ when_ (f.measFlag && c.interRatMeasurementEnhancement) .rrmInterRatEutra

def fr2Enhancements (f : HighSpeedFields) (c : HighSpeedCapability) (connected : Bool) :
    List Enhancement :=
  if connected then
    when_ (f.measFlagFr2SpCell && c.powerClass6) .fr2IntraFrequencySpCell
      ++ when_ (f.measFlagFr2SpCell && c.measEnhCaInterFreqFr2) .fr2InterFrequencyConnected
      ++ when_ (f.measFlagFr2SCell && c.measEnhCaInterFreqFr2) .fr2IntraFrequencySCell
  else
    when_ (f.measFlagFr2SpCell && c.powerClass6) .fr2IntraFrequencySpCell
      ++ when_ (f.measFlagFr2SpCell && c.interFrequencyIdleFr2) .fr2InterFrequencyIdle

def interFrequencyEnhancements (f : HighSpeedFields) (c : HighSpeedCapability)
    (connected : Bool) : List Enhancement :=
  when_ (connected && f.measInterFreq && c.measurementEnhancementInterFreq)
    .interFrequencyConnected

#guard rrmEnhancements { measFlag := true } {} = []

inductive Deployment where
  | unidirectional
  | bidirectional
  deriving Repr, DecidableEq

/-- The deployment that the UE assumes for FR2 up to 350 km/h, from
`highSpeedDeploymentTypeFR2` (`true` is `bidirectional`); nothing without the
field. -/
@[req "REQ-38331-6.3.2-155"]
def deploymentAssumedFr2UpTo350kmh (highSpeedDeploymentTypeFr2 : Option Bool) :
    Option Deployment :=
  highSpeedDeploymentTypeFr2.map fun bidirectional =>
    if bidirectional then .bidirectional else .unidirectional

/-! ## LTM CSI reporting -/

inductive LtmReportType where
  | gnbScheduled
  | eventTriggered
  | executionCondition
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-170"]
def measuredCandidates (configured : Option (List Nat)) (associated : List Nat) : List Nat :=
  configured.getD associated

inductive LtmDelivery where
  | scheduledReport
  | macControlElement
  | executionConditions
  deriving Repr, DecidableEq

/-- What `ltm-ReportConfigType` asks for. -/
@[req "REQ-38331-6.3.2-171"]
def ltmDelivery : LtmReportType → LtmDelivery
  | .gnbScheduled => .scheduledReport
  | .eventTriggered => .macControlElement
  | .executionCondition => .executionConditions

/-- In an `LTM-Candidate` the report configuration type is ignored. -/
@[req "REQ-38331-6.3.2-172"]
def usedReportType (inCandidate : Bool) (t : LtmReportType) : Option LtmReportType :=
  if inCandidate then none else some t

/-- `ltm-ReportContent-r18` is ignored with event triggering and with an early
CSI report configuration. -/
@[req "REQ-38331-6.3.2-173"]
def reportContentUsed (earlyCsiReportConfig : Bool) (t : LtmReportType) : Bool :=
  t != .eventTriggered && !earlyCsiReportConfig

@[req "REQ-38331-6.3.2-174"]
def ltmReportsOnLeave (reportOnLeave leavingConditionMet : Bool) : Bool :=
  reportOnLeave && leavingConditionMet

/-- With `semiPersistentOnPUSCH` the offset of `reportSlotConfig` is
ignored. -/
@[req "REQ-38331-6.3.2-175"]
def ltmSlotOffset (semiPersistentOnPusch : Bool) (offset : Nat) : Option Nat :=
  if semiPersistentOnPusch then none else some offset

/-- With `spCellInclusion` the report has a measurement of the current SpCell
too. -/
@[req "REQ-38331-6.3.2-176"]
def ltmReportedCells (spCellInclusion : Bool) (spCell : Nat) (candidates : List Nat) :
    List Nat :=
  (if spCellInclusion then [spCell] else []) ++ candidates

/-! ## Gaps, idle measurements and results -/

@[req "REQ-38331-6.3.2-190"]
def gapLength (mgl : Nat) (mglR16 : Option Nat) : Nat := mglR16.getD mgl

/-- The first listed band that the UE supports represents the frequency. -/
@[req "REQ-38331-6.3.2-192"]
def bandFor (listed : List Nat) (supported : List Nat) : Option Nat :=
  listed.find? supported.contains

theorem band_is_supported (l s : List Nat) (b : Nat) (h : bandFor l s = some b) :
    b ∈ s ∧ b ∈ l := by
  refine ⟨?_, List.mem_of_find?_eq_some h⟩
  simpa using List.find?_some h

/-- Beam results are in the idle and inactive mode results exactly with
`includeBeamMeasurements`. -/
@[req "REQ-38331-6.3.2-193"]
def idleBeams (includeBeamMeasurements : Bool) (q : Quantities)
    (beams : List (Nat × Measured)) : List IndexResult :=
  if includeBeamMeasurements then indexResults q beams else []

/-- In the idle and inactive mode results each beam index has exactly the
quantities that are configured for it. -/
@[req "REQ-38331-6.3.2-194"]
def idleInactiveBeamResults (quantitiesPerBeamIndex : Quantities)
    (beams : List (Nat × Measured)) : List IndexResult :=
  indexResults quantitiesPerBeamIndex beams

inductive Report where
  | successHandover
  | successPsCell
  | radioLinkFailure
  | scgFailure
  deriving Repr, DecidableEq

inductive SuccessField where
  | choCandidate
  | choConfig
  deriving Repr, DecidableEq

/-- `choCandidate` is only in the successful handover and PSCell reports,
`choConfig` only in the radio link failure report. -/
@[req "REQ-38331-6.3.2-205" "REQ-38331-6.3.2-206"]
def successFieldAllowed : SuccessField → Report → Bool
  | .choCandidate, r => r = .successHandover || r = .successPsCell
  | .choConfig, r => r = .radioLinkFailure

/-- Distances are rounded down to steps of 50 m. -/
@[req "REQ-38331-6.3.2-207"]
def distanceStep (metres : Nat) : Nat := metres / 50

theorem distance_floor (d : Nat) : distanceStep d * 50 ≤ d ∧ d < (distanceStep d + 1) * 50 := by
  unfold distanceStep
  omega

/-! ## Examples -/

#guard cellOffset 3 (some 5) = 5
#guard bandFor [78, 41] [41, 77] = some 41
#guard reportSlotOffset true [1, 2] [4, 8] 1 = some 8
#guard distanceStep 149 = 2

end FiveGLean.TS38331.FieldMeas
