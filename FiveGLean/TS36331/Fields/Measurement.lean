/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6.3.5: measurement configuration fields

What the fields of the measurement configuration make the UE measure, report and
ignore.
-/

namespace FiveGLean.TS36331.Fields.Measurement

open FiveGLean.TS36331.Fields

/-! ## RSRQ measurements and SSB timing -/

/-- The symbols and bandwidth an RSRQ measurement uses. -/
structure RsrqSetup where
  allSymbols : Bool
  widerBandwidth : Bool
  deriving Repr, DecidableEq

/-- `measRSRQ-OnAllSymbols` and `widebandRSRQ-Meas` of the frequency. -/
@[req "REQ-36331-6.3.5-001" "REQ-36331-6.3.5-002" "REQ-36331-6.3.5-020"]
def rsrqSetup (onAllSymbols widebandOfFrequency : Bool) : RsrqSetup :=
  { allSymbols := onAllSymbols, widerBandwidth := widebandOfFrequency }

theorem wideband_on_all_symbols : rsrqSetup true true = ⟨true, true⟩ := rfl

/-- Where the UE may take the SSB index of a neighbour from. -/
inductive TimingSource where
  | servingNrCell
  | detectedCell
  deriving Repr, DecidableEq

/-- For an idle measurement: the timing of any detected cell with the same SSB
frequency and subcarrier spacing may be used. -/
@[req "REQ-36331-6.3.5-010"]
def idleSsbTiming (derive : Bool) : Option TimingSource :=
  if derive then some .detectedCell else none

/-- In a `MeasObjectNR`: the NR serving cell on the same SSB frequency and
spacing is used if configured, otherwise any detected cell. -/
@[req "REQ-36331-6.3.5-022" "REQ-36331-6.3.5-023"]
def measSsbTiming (derive nrServingCellOnFrequency : Bool) : Option TimingSource :=
  if derive then
    if nrServingCellOnFrequency then some .servingNrCell else some .detectedCell
  else none

/-- The first listed band that the UE supports represents the NR carrier. -/
@[req "REQ-36331-6.3.5-009"]
def nrBandFor (listed supported : List Nat) : Option Nat := listed.find? supported.contains

theorem nrBandFor_supported (l s : List Nat) (b : Nat) (h : nrBandFor l s = some b) : b ∈ s := by
  have := List.find?_some h
  simpa using this

/-! ## Idle measurement results -/

/-- The NR quantities that a beam result can carry. -/
structure BeamQuantities where
  rsrp : Bool
  rsrq : Bool
  deriving Repr, DecidableEq

/-- The content of the results per beam index of an idle or inactive NR
measurement. -/
structure IdleBeamResult where
  /-- The quantities given for each beam index (`reportQuantityRS-IndexNR`). -/
  indexQuantities : BeamQuantities
  /-- Whether the beam measurements go with the indexes
  (`reportRS-IndexResultsNR`). -/
  measurements : Bool
  deriving Repr, DecidableEq

/-- Beam results are reported when `reportQuantityRS-IndexNR` is configured. -/
@[req "REQ-36331-6.3.5-011" "REQ-36331-6.3.5-012"]
def idleBeamResult (quantity : Option BeamQuantities) (includeBeamMeasurements : Bool) :
    Option IdleBeamResult :=
  quantity.map fun q => ⟨q, includeBeamMeasurements⟩

/-! ## Object and cell configuration -/

/-- A list entry for a range of cells applies its value to all of them. -/
@[req "REQ-36331-6.3.5-015"]
def cellRangeValue {α : Type} (range : Nat × Nat) (value : α) (pci : Nat) : Option α :=
  if range.1 ≤ pci ∧ pci < range.1 + range.2 then some value else none

/-- What the UE assumes of a subframe taken as non-MBSFN. -/
structure AssumedNonMbsfn where
  specialSubframeConfig : Nat
  deriving Repr, DecidableEq

/-- For a cell of `measSubframeCellList`, a subframe of
`measSubframePatternNeigh` is assumed non-MBSFN, with the special subframe
configuration of the PCell. -/
@[req "REQ-36331-6.3.5-017"]
def assumedSubframe (listedCell : Bool) (patternSubframes : List Nat)
    (pCellSpecialSubframeConfig subframe : Nat) : Option AssumedNonMbsfn :=
  if listedCell && patternSubframes.contains subframe then
    some ⟨pCellSpecialSubframeConfig⟩
  else none

/-- The DS occasion duration: ignored and 1 on an unlicensed carrier. -/
@[req "REQ-36331-6.3.5-007"]
def dsOccasionDuration (unlicensed : Bool) (configured : Nat) : Nat :=
  if unlicensed then 1 else configured

/-- How the initiation of measurements is decided, besides the signal
quality. -/
inductive Initiation where
  | locationBased
  | timeBased
  deriving Repr, DecidableEq

/-- `locationMeasConfig` makes the UE initiate measurements by location,
`timeMeasConfig` by time. -/
@[req "REQ-36331-6.3.5-005" "REQ-36331-6.3.5-006"]
def initiationMethods {α β : Type} (locationMeasConfig : Option α) (timeMeasConfig : Option β) :
    List Initiation :=
  (if locationMeasConfig.isSome then [.locationBased] else []) ++
    (if timeMeasConfig.isSome then [.timeBased] else [])

/-! ## Report configuration -/

/-- The report configuration fields that other fields make irrelevant. -/
inductive ReportField where
  | triggerType | reportQuantity | maxReportCells | reportInterval | reportAmount
  | triggerQuantity | reportQuantityCell | hysteresis
  deriving Repr, DecidableEq

/-- What a configuration contains. -/
structure ReportConfig where
  condTriggerEutra : Bool := false
  condTriggerNr : Bool := false
  h1h2Hysteresis : Bool := false
  rssiConfig : Bool := false
  rssiConfigNr : Bool := false
  sstdMeas : Bool := false
  rxTxTimeDiff : Bool := false
  ulDelayQci : Bool := false
  ulDelayDrb : Bool := false
  sftdMeas : Bool := false

/-- Condition: conditional reconfiguration trigger. -/
@[req "REQ-36331-6.3.5-030"]
def ignoredByCondTriggerEutra (c : ReportConfig) : List ReportField :=
  if c.condTriggerEutra then
    [.triggerType, .reportQuantity, .maxReportCells, .reportInterval, .reportAmount]
  else []

@[req "REQ-36331-6.3.5-054"]
def ignoredByCondTriggerNr (c : ReportConfig) : List ReportField :=
  if c.condTriggerNr then [.triggerType, .maxReportCells, .reportInterval, .reportAmount] else []

@[req "REQ-36331-6.3.5-032"]
def ignoredByHysteresis (c : ReportConfig) : List ReportField :=
  if c.h1h2Hysteresis then [.hysteresis] else []

/-- A measurement that a field sets up in place of the ordinary one. -/
inductive Replacement where
  | rssiAndChannelOccupancy
  /-- SSTD between the PCell and the PSCell, TS 36.214. -/
  | sstdPCellPSCell
  | ueRxTxTimeDiff
  | ulPdcpDelayPerQci
  /-- UL PDCP packet delay per DRB, TS 38.314. -/
  | ulPdcpDelayPerDrb
  deriving Repr, DecidableEq

/-- What the UE measures instead and which fields it then ignores. -/
structure Override where
  performs : Option Replacement := none
  ignores : List ReportField := []
  deriving Repr, DecidableEq

/-- RSSI and channel occupancy reporting; E-UTRA and NR variants. -/
@[req "REQ-36331-6.3.5-034" "REQ-36331-6.3.5-055"]
def rssiOverride (c : ReportConfig) : Override :=
  if c.rssiConfig || c.rssiConfigNr then
    ⟨some .rssiAndChannelOccupancy, [.triggerQuantity, .reportQuantity, .maxReportCells]⟩
  else {}

/-- `reportSSTD-Meas` set to true. -/
@[req "REQ-36331-6.3.5-037"]
def sstdOverride (c : ReportConfig) : Override :=
  if c.sstdMeas then
    ⟨some .sstdPCellPSCell, [.triggerQuantity, .reportQuantity, .maxReportCells]⟩
  else {}

@[req "REQ-36331-6.3.5-038"]
def rxTxOverride (c : ReportConfig) : Override :=
  if c.rxTxTimeDiff then
    ⟨some .ueRxTxTimeDiff, [.triggerQuantity, .reportQuantity, .maxReportCells]⟩
  else {}

@[req "REQ-36331-6.3.5-043"]
def ulDelayQciOverride (c : ReportConfig) : Override :=
  if c.ulDelayQci then ⟨some .ulPdcpDelayPerQci, [.triggerQuantity, .maxReportCells]⟩ else {}

@[req "REQ-36331-6.3.5-044"]
def ulDelayDrbOverride (c : ReportConfig) : Override :=
  if c.ulDelayDrb then ⟨some .ulPdcpDelayPerDrb, [.reportQuantityCell, .maxReportCells]⟩ else {}

@[req "REQ-36331-6.3.5-060"]
def ignoredBySftd (c : ReportConfig) : List ReportField :=
  if c.sftdMeas then [.maxReportCells] else []

/-- All the fields that the configuration makes irrelevant. -/
def ignoredFields (c : ReportConfig) : List ReportField :=
  ignoredByCondTriggerEutra c ++ ignoredByCondTriggerNr c ++ ignoredByHysteresis c ++
    (rssiOverride c).ignores ++ (sstdOverride c).ignores ++ (rxTxOverride c).ignores ++
    (ulDelayQciOverride c).ignores ++ (ulDelayDrbOverride c).ignores ++ ignoredBySftd c

theorem plain_config_ignores_nothing : ignoredFields {} = [] := by decide

/-- A conditional reconfiguration trigger overrides the report triggering
itself. -/
theorem cond_trigger_ignores_trigger_type (c : ReportConfig) (h : c.condTriggerEutra = true) :
    ReportField.triggerType ∈ ignoredFields c := by
  unfold ignoredFields ignoredByCondTriggerEutra
  simp [h]

/-- `ue-RxTxTimeDiffPeriodicalTDD` TRUE selects the TDD report mapping. -/
@[req "REQ-36331-6.3.5-039"]
def rxTxTddMapping (field : Bool) : String := if field then "EUTRAN TDD" else "default"

/-- `usePSCell` TRUE: the PSCell takes the place of the PCell. -/
@[req "REQ-36331-6.3.5-041"]
def referenceCell (usePSCell : Bool) (pCell psCell : Nat) : Nat := if usePSCell then psCell else pCell

/-- With `useT312` TRUE the UE runs T312 with the value `t312` of the
measurement object. -/
@[req "REQ-36331-6.3.5-042"]
def t312Value (useT312 : Bool) (objectT312 : Option Nat) : Option Nat :=
  if useT312 then objectT312 else none

/-- Whether leaving a trigger condition starts the reporting procedure, for a
CSI-RS resource of `csi-RS-TriggeredList`. -/
@[req "REQ-36331-6.3.5-028"]
def reportsLeavingCsiRs (reportOnLeave inCsiRsTriggeredList : Bool) : Bool :=
  reportOnLeave && inCsiRsTriggeredList

/-- The same for a cell of `cellsTriggeredList` or for event `D1` or `D2`. -/
@[req "REQ-36331-6.3.5-036"]
def reportsLeavingCell (reportOnLeave inCellsTriggeredList eventD1OrD2 : Bool) : Bool :=
  reportOnLeave && (inCellsTriggeredList || eventD1OrD2)

/-- The same for an NR cell of `cellsTriggeredList`. -/
@[req "REQ-36331-6.3.5-056"]
def reportsLeavingNrCell (reportOnLeave inCellsTriggeredList : Bool) : Bool :=
  reportOnLeave && inCellsTriggeredList

/-! ## What the report includes -/

/-- Coarse location, multi band information and CSI-RS extras included in a
measurement report. -/
@[req "REQ-36331-6.3.5-029"]
def includesCoarseLocation (requested available : Bool) : Bool := requested && available

/-- What the UE does about multi band information. -/
inductive MultiBandAction where
  | acquire
  | includeInReport
  deriving Repr, DecidableEq

/-- With `includeMultiBandInfo` the UE both acquires the information and
reports it. -/
@[req "REQ-36331-6.3.5-033"]
def multiBandActions (includeMultiBandInfo : Bool) : List MultiBandAction :=
  if includeMultiBandInfo then [.acquire, .includeInReport] else []

/-- `reportCRS-Meas` TRUE: RSRP and RSRQ go with CSI-RSRP where possible. -/
@[req "REQ-36331-6.3.5-035"]
def includesCrsWithCsiRs (reportCrsMeas possible : Bool) : Bool := reportCrsMeas && possible

/-- The NR beam measurement results put into the report. -/
@[req "REQ-36331-6.3.5-057"]
def reportedNrBeams {α : Type} (reportRsIndexResultsNr : Bool) (beams : List α) : List α :=
  if reportRsIndexResultsNr then beams else []

/-- The NR quantities requested: SS-RSRP, SS-RSRQ and SS-SINR. -/
@[req "REQ-36331-6.3.5-061" "REQ-36331-6.3.5-062" "REQ-36331-6.3.5-063"]
def nrQuantities (rsrp rsrq sinr : Bool) : List String :=
  (if rsrp then ["SS-RSRP"] else []) ++ (if rsrq then ["SS-RSRQ"] else []) ++
    (if sinr then ["SS-SINR"] else [])

/-- The WLAN quantities that can be requested, each included if available. -/
inductive WlanMetric where
  | availableAdmissionCapacity | backhaulDownlink | backhaulUplink | band
  | carrierInfo | channelUtilization | stationCount
  deriving Repr, DecidableEq

/-- The requested WLAN quantities that the report includes. -/
@[req "REQ-36331-6.3.5-048" "REQ-36331-6.3.5-049" "REQ-36331-6.3.5-050"
  "REQ-36331-6.3.5-051"]
def wlanReportCapacityAndBand (requested available : List WlanMetric) : List WlanMetric :=
  requested.filter fun m => m == .band || available.contains m

@[req "REQ-36331-6.3.5-052" "REQ-36331-6.3.5-053" "REQ-36331-6.3.5-064"]
def wlanReportCarrierAndStations (requested available : List WlanMetric) : List WlanMetric :=
  wlanReportCapacityAndBand requested available

/-- The band is included whenever requested; the other quantities only if
available. -/
theorem wlan_band_always (a : List WlanMetric) :
    wlanReportCapacityAndBand [.band] a = [.band] := rfl

/-! ## SFTD -/

/-- The NR cells for which SFTD is measured with the PCell. -/
inductive SftdTargets where
  | psCell
  | neighbourCells (cells : List Nat)
  deriving Repr, DecidableEq

/-- The values of `reportSFTD-Meas`. -/
inductive ReportSftdMeas where
  | pSCell
  | neighborCells
  deriving Repr, DecidableEq

/-- With `pSCell` the PSCell is measured; with `neighborCells` the cells of
`cellsForWhichToReportSFTD`, otherwise up to 3 strongest detected NR cells. -/
@[req "REQ-36331-6.3.5-058" "REQ-36331-6.3.5-059"]
def sftdTargets (setting : ReportSftdMeas) (cellsForWhichToReport : Option (List Nat))
    (detectedByStrength : List Nat) : SftdTargets :=
  match setting with
  | .pSCell => .psCell
  | .neighborCells =>
    match cellsForWhichToReport with
    | some l => .neighbourCells l
    | none => .neighbourCells (detectedByStrength.take 3)

theorem sftd_unconfigured_at_most_three (d l : List Nat)
    (h : sftdTargets .neighborCells none d = .neighbourCells l) : l.length ≤ 3 := by
  simp only [sftdTargets, SftdTargets.neighbourCells.injEq] at h
  subst h
  exact List.length_take_le _ _

/-! ## Shared spectrum and WLAN suspension -/

/-- The bitmap of `SSB-ToMeasure` with shared spectrum: bit `k` (from 1) stands
for SS/PBCH block index `k - 1`, which may be transmitted within the SMTC
measurement duration if set. -/
@[req "REQ-36331-6.3.5-072"]
def ssbMayBeTransmitted (bitmap : List Bool) (ssbIndex : Nat) : Bool := bitmap.getD ssbIndex false

theorem ssb_bit_k (bitmap : List Bool) (k : Nat) :
    ssbMayBeTransmitted bitmap (k + 1 - 1) = bitmap.getD k false := by
  simp [ssbMayBeTransmitted]

/-- The PDCP status report on WLAN suspension. -/
@[req "REQ-36331-6.3.5-073"]
def statusReportOnWlanSuspend (configured wlanUnavailableReported : Bool) : Bool :=
  configured && wlanUnavailableReported

end FiveGLean.TS36331.Fields.Measurement
