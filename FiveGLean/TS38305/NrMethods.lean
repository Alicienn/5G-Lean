/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.RatIndependent

/-!
# TS 38.305 clauses 8.10 to 8.14 and 8.16: Multi-RTT, DL-AoD, DL-TDOA, UL-TDOA, UL-AoA and
DL-AIML information

The information tables of the NR methods as data over one vocabulary (`Info`), the measurement
gaps of the DL methods, the sources of the gNB measurements and what the gNB does when it has no
SRS resources.

Main properties: `tdoa_assisted_subset`, `aod_assisted_only_priority`,
`aoa_request_within_rtt_and_tdoa`, `rtt_aoa_same_srs_request`, `aiml_reports_position_only` and
`aiml_extends_tdoa`.
-/

namespace FiveGLean.TS38305.NrMethods

open FiveGLean.Spec

/-- The information elements of the tables of clause 8. -/
inductive Info where
  -- identifiers, timing and configuration of TRPs
  | trpIds | timing | fineTiming | prsConfig | aggregationLinking | ssbInfo | spatialDirection
  | trpCoordinates | trpType | onDemandPrs | txTegAssociation | commonTa | beamAntenna
  | associatedId | mobileTrpLocation | mobileIabMtId | wabMtId
  -- assistance data for the UE
  | prsOnlyTp | losIndicators | expectedAngle | priorityList | validityArea | pruMeasurements
  | integrityData
  -- UE results
  | position | positionTime | protectionLevel | measurementIds | rsrp | rsrpp | rxTxDifference
  | rscp | rstd | rscpd | timeStamp | quality | taOffset | tegIds | losNlos | rxBeamIndex
  | txTegSrs | aggregationUsed | hopsUsed | subframeOffset | timingDrift
  -- UE configuration reported by the serving gNB
  | srsConfig | sfnInitTime | srsTxStatus | validityCells | preconfigurationList | newCgi
  | srsTrpTiming | srsTegAssociation
  -- gNB results
  | cellTrpId | gnbRxTx | ulRtoa | ulAoa | multipleAoa | srsResourceType | beamInfo | arpId
  | hops | aggregatedResources | aggregationIndication | channelMeasurements
  -- requested SRS characteristics
  | duration | bandwidth | resourceType | setCount | pathlossReference | spatialRelation
  | periodicity | carrierFrequency | aggregationRequest | validitySrsInfo
  -- TRP measurement request
  | ulTimingUncertainty | reportCharacteristics | quantities | measurementPeriodicity
  | beamRequest | searchWindow | rxTegCount | rxTxTegCount | responseTime
  | characteristicsRequest | timeOccasions | timeWindows | tdctWindow
  -- ground truth labels for data collection
  | labelTrpId | labelRxTx | labelRtoa | labelLosNlos | labelTime | labelQuality
  deriving DecidableEq, Repr

/-! ## Measurement gaps of the DL methods -/

/-- The ways a UE connected to a gNB gets measurement gaps. -/
inductive GapWay where
  | request
  | activatePreconfigured
  deriving DecidableEq, Repr

/-- The UE may require gaps for Multi-RTT, DL-AoD and DL-TDOA measurements from NR TRPs; it may
request them or activate pre-configured ones. A UE that requires none does nothing. -/
@[req "REQ-38305-8.10.1-002" "REQ-38305-8.11.1-001" "REQ-38305-8.12.1-001"]
def gapWays (needsGaps preconfigured : Bool) : List GapWay :=
  if !needsGaps then []
  else .request :: if preconfigured then [.activatePreconfigured] else []

/-- A UE that needs gaps may always request them (clause 7.4.1.1). -/
@[req "REQ-38305-8.10.1-003" "REQ-38305-8.11.1-002" "REQ-38305-8.12.1-002"]
theorem can_always_request (preconfigured : Bool) : .request ∈ gapWays true preconfigured := by
  cases preconfigured <;> decide

/-- It may activate only pre-configured gaps (clause 7.7.2). -/
@[req "REQ-38305-8.10.1-004" "REQ-38305-8.11.1-003" "REQ-38305-8.12.1-003"]
theorem activate_iff_preconfigured (needs preconfigured : Bool) :
    .activatePreconfigured ∈ gapWays needs preconfigured ↔
      needs = true ∧ preconfigured = true := by
  cases needs <;> cases preconfigured <;> decide

/-! ## Where the gNB and LMF results come from -/

/-- How a result is obtained. -/
inductive Source where
  | measured
  | aiml
  deriving DecidableEq, Repr

/-- The gNB Rx-Tx time difference and the UL-RTOA may also be derived by AI/ML model inference
at the gNB; the other quantities are measured. -/
@[req "REQ-38305-8.10.1-001" "REQ-38305-8.13.1-001"]
def gnbSources : Info → List Source
  | .gnbRxTx | .ulRtoa => [.measured, .aiml]
  | _ => [.measured]

/-- Only those two quantities may be inferred. -/
theorem inferred_only (i : Info) : .aiml ∈ gnbSources i ↔ i = .gnbRxTx ∨ i = .ulRtoa := by
  cases i <;> decide

/-- The LMF may use its own trained model to infer the UE location from TRP measurements. -/
@[req "REQ-38305-8.13.1-002"]
def inferLocation (model : List Int → Int × Int) (trpMeasurements : List Int) : Int × Int :=
  model trpMeasurements

/-! ## SRS characteristics and resources of the UL methods -/

/-- The SRS characteristics are static over the periodic transmission. -/
@[req "REQ-38305-8.13.1-003" "REQ-38305-8.14.1-001"]
def staticCharacteristics {α : Type} [DecidableEq α] (transmissions : List α) : Bool :=
  transmissions.all (fun c => transmissions.head? == some c)

/-- Static characteristics means all transmissions are equal. -/
theorem static_all_equal {α : Type} [DecidableEq α] (t : List α)
    (h : staticCharacteristics t = true) (a b : α) (ha : a ∈ t) (hb : b ∈ t) : a = b := by
  simp only [staticCharacteristics, List.all_eq_true, beq_iff_eq] at h
  exact Option.some.inj ((h a ha).symm.trans (h b hb))

/-- The result of configuring SRS resources for the UE. -/
inductive SrsOutcome where
  | configured (resources : List Nat)
  | emptyConfigurationReported
  | procedureFailed
  deriving DecidableEq, Repr

/-- With no resources available the gNB configures none: for UL-TDOA it reports the empty
configuration to the LMF, for UL-AoA it fails the NRPPa procedure. -/
@[req "REQ-38305-8.13.1-004" "REQ-38305-8.14.1-002"]
def configureSrs (angleOfArrival : Bool) (available : List Nat) : SrsOutcome :=
  if available.isEmpty then
    if angleOfArrival then .procedureFailed else .emptyConfigurationReported
  else .configured available

/-- Resources are configured exactly when some are available. -/
theorem configured_iff (aoa : Bool) (r : List Nat) :
    configureSrs aoa r = .configured r ↔ r ≠ [] := by
  cases r <;> cases aoa <;> simp [configureSrs]

/-! ## Multi-RTT tables (8.10.2) -/

/-- The tables of this clause group define what is transferred between LMF and UE or gNB. -/
@[req "REQ-38305-8.10.2.0-001" "REQ-38305-8.11.2.0-001" "REQ-38305-8.12.2.0-001"]
inductive Flow where
  | lmfToUe
  | ueToLmf
  | gnbToLmf
  | lmfToGnb
  deriving DecidableEq, Repr

/-- The same for UL-TDOA, UL-AoA and DL-AIML. -/
@[req "REQ-38305-8.13.2-001" "REQ-38305-8.14.2-001" "REQ-38305-8.16.2.0-001"]
def usesUe : Flow → Bool
  | .lmfToUe | .ueToLmf => true
  | .gnbToLmf | .lmfToGnb => false

/-- Table 8.10.2.1-1: assistance data from the LMF to the UE. -/
@[req "REQ-38305-8.10.2.1-001" "REQ-38305-8.10.2.1-002"]
def rttAssistance : List Info :=
  [.trpIds, .timing, .prsConfig, .aggregationLinking, .ssbInfo, .prsOnlyTp, .onDemandPrs,
    .validityArea]

/-- Table 8.10.2.2-1: UE measurement results. -/
@[req "REQ-38305-8.10.2.2-001" "REQ-38305-8.10.2.2-002"]
def rttUeResults : List Info :=
  [.measurementIds, .rsrp, .rxTxDifference, .rscp, .timeStamp, .quality, .taOffset, .tegIds,
    .losNlos, .rsrpp, .txTegSrs, .aggregationUsed, .hopsUsed, .subframeOffset, .timingDrift]

/-- Table 8.10.2.3-1: assistance data from the gNB to the LMF. -/
@[req "REQ-38305-8.10.2.3-001" "REQ-38305-8.10.2.3-002"]
def rttGnbAssistance : List Info :=
  [.trpIds, .timing, .prsConfig, .aggregationLinking, .ssbInfo, .spatialDirection,
    .trpCoordinates, .trpType, .onDemandPrs, .txTegAssociation, .commonTa, .mobileTrpLocation,
    .mobileIabMtId, .wabMtId]

/-- Table 8.10.2.3-2: UE configuration data from the serving gNB. -/
@[req "REQ-38305-8.10.2.3-003" "REQ-38305-8.10.2.3-004"]
def rttUeConfig : List Info :=
  [.srsConfig, .sfnInitTime, .srsTxStatus, .validityCells, .preconfigurationList, .newCgi]

/-- Table 8.10.2.3-3: gNB measurement results. -/
@[req "REQ-38305-8.10.2.3-005" "REQ-38305-8.10.2.3-006"]
def rttGnbResults : List Info :=
  [.cellTrpId, .gnbRxTx, .rsrp, .rsrpp, .rscp, .ulAoa, .multipleAoa, .srsResourceType,
    .timeStamp, .quality, .beamInfo, .losNlos, .arpId, .mobileTrpLocation, .hops,
    .aggregatedResources, .aggregationIndication]

/-- Table 8.10.2.4-1: requested UL SRS transmission characteristics. -/
@[req "REQ-38305-8.10.2.4-001" "REQ-38305-8.10.2.4-002"]
def rttSrsRequest : List Info :=
  [.duration, .bandwidth, .resourceType, .setCount, .pathlossReference, .spatialRelation,
    .periodicity, .ssbInfo, .carrierFrequency, .aggregationRequest, .validityCells,
    .validitySrsInfo]

/-- Table 8.10.2.4-2: TRP measurement request. -/
@[req "REQ-38305-8.10.2.4-003" "REQ-38305-8.10.2.4-004"]
def rttTrpRequest : List Info :=
  [.cellTrpId, .srsConfig, .ulTimingUncertainty, .reportCharacteristics, .quantities,
    .measurementPeriodicity, .beamRequest, .searchWindow, .expectedAngle, .rxTegCount,
    .rxTxTegCount, .responseTime, .characteristicsRequest, .timeOccasions, .timeWindows]

/-- The rows of the positioning activation and deactivation tables. -/
inductive ActivationRow where
  | semiPersistent
  | aperiodic
  | releaseAll
  deriving DecidableEq, Repr

/-- Table 8.10.2.4-3: the activation and deactivation information of Multi-RTT. -/
@[req "REQ-38305-8.10.2.4-005" "REQ-38305-8.10.2.4-006"]
def rttActivation : List ActivationRow := [.semiPersistent, .aperiodic, .releaseAll]

/-- Table 8.10.2.4-4: data collection information with the ground truth of gNB Rx-Tx. -/
@[req "REQ-38305-8.10.2.4-007" "REQ-38305-8.10.2.4-008"]
def rttGroundTruth : List Info :=
  [.labelTrpId, .labelRxTx, .labelLosNlos, .labelTime, .labelQuality]

/-! ## DL-AoD tables (8.11.2) -/

/-- A table row with the modes in which it is used. -/
structure Row where
  info : Info
  assisted : Bool
  computing : Bool
  deriving DecidableEq, Repr

/-- A row used in both modes. -/
def both (i : Info) : Row := ⟨i, true, true⟩

/-- A row used only in the UE-based mode. -/
def based (i : Info) : Row := ⟨i, false, true⟩

/-- A row used only in the UE-assisted mode. -/
def assistedRow (i : Info) : Row := ⟨i, true, false⟩

/-- Table 8.11.2.1.0-1: DL-AoD assistance data from the LMF to the UE. -/
@[req "REQ-38305-8.11.2.1.0-001" "REQ-38305-8.11.2.1.0-002"]
def aodAssistance : List Row :=
  [both .trpIds, both .timing, both .prsConfig, both .ssbInfo, both .spatialDirection,
    based .trpCoordinates, both .prsOnlyTp, based .beamAntenna, based .losIndicators,
    both .onDemandPrs, both .expectedAngle, assistedRow .priorityList, both .validityArea,
    based .integrityData]

/-- Table 8.11.2.2-1: DL-AoD UE results. -/
@[req "REQ-38305-8.11.2.2-001" "REQ-38305-8.11.2.2-002"]
def aodUeResults : List Row :=
  [based .position, assistedRow .measurementIds, assistedRow .rsrp, assistedRow .timeStamp,
    based .positionTime, assistedRow .rxBeamIndex, assistedRow .rsrpp, assistedRow .losNlos,
    based .protectionLevel]

/-- Table 8.11.2.3-1: DL-AoD assistance data from the gNB to the LMF. -/
@[req "REQ-38305-8.11.2.3-001" "REQ-38305-8.11.2.3-002"]
def aodGnbAssistance : List Info :=
  [.trpIds, .timing, .prsConfig, .ssbInfo, .spatialDirection, .trpCoordinates, .trpType,
    .onDemandPrs, .beamAntenna, .mobileTrpLocation, .mobileIabMtId, .wabMtId]

/-! ## DL-TDOA tables (8.12.2) -/

/-- Table 8.12.2.1.0-1: DL-TDOA assistance data from the LMF to the UE. -/
@[req "REQ-38305-8.12.2.1.0-001" "REQ-38305-8.12.2.1.0-002"]
def tdoaAssistance : List Row :=
  [both .trpIds, both .timing, both .prsConfig, both .aggregationLinking, both .ssbInfo,
    based .spatialDirection, based .trpCoordinates, based .fineTiming, both .prsOnlyTp,
    based .txTegAssociation, based .losIndicators, both .onDemandPrs, both .validityArea,
    based .pruMeasurements, based .integrityData]

/-- Table 8.12.2.2.0-1: DL-TDOA UE results. -/
@[req "REQ-38305-8.12.2.2.0-001" "REQ-38305-8.12.2.2.0-002"]
def tdoaUeResults : List Row :=
  [based .position, assistedRow .measurementIds, assistedRow .rstd, assistedRow .rsrp,
    assistedRow .rscpd, assistedRow .timeStamp, based .positionTime, assistedRow .quality,
    assistedRow .tegIds, assistedRow .rsrpp, assistedRow .losNlos,
    assistedRow .aggregationUsed, assistedRow .hopsUsed, based .protectionLevel]

/-- Table 8.12.2.3.0-1: DL-TDOA assistance data from the gNB to the LMF. -/
@[req "REQ-38305-8.12.2.3.0-001" "REQ-38305-8.12.2.3.0-002"]
def tdoaGnbAssistance : List Info :=
  [.trpIds, .timing, .prsConfig, .aggregationLinking, .ssbInfo, .spatialDirection,
    .trpCoordinates, .trpType, .onDemandPrs, .txTegAssociation, .mobileTrpLocation,
    .mobileIabMtId, .wabMtId]

/-- The information sent in a mode (`computing` for the UE-based mode). -/
def inMode (t : List Row) (computing : Bool) : List Info :=
  (t.filter (fun r => if computing then r.computing else r.assisted)).map (·.info)

/-- All the DL-TDOA assistance data of the UE-assisted mode is also given in the UE-based mode. -/
theorem tdoa_assisted_subset : ∀ i ∈ inMode tdoaAssistance false,
    i ∈ inMode tdoaAssistance true := by
  decide

/-- For DL-AoD the only data specific to the UE-assisted mode is the PRS priority list. -/
theorem aod_assisted_only_priority :
    (inMode aodAssistance false).filter (fun i => !(inMode aodAssistance true).contains i) =
      [.priorityList] := by
  decide

/-- In both DL methods no result is sent in both modes: measurements go up when the UE assists,
the position when it computes. -/
theorem results_split_by_mode :
    (aodUeResults ++ tdoaUeResults).all (fun r => r.assisted != r.computing) = true := by
  decide

/-! ## UL-TDOA tables (8.13.2) -/

/-- Table 8.13.2.0-1: assistance data from the gNB to the LMF. -/
@[req "REQ-38305-8.13.2.0-001" "REQ-38305-8.13.2.0-002"]
def ulTdoaGnbAssistance : List Info :=
  [.trpIds, .ssbInfo, .trpCoordinates, .trpType, .mobileTrpLocation, .mobileIabMtId, .wabMtId]

/-- Table 8.13.2.1-1: UE configuration data from the serving gNB. -/
@[req "REQ-38305-8.13.2.1-001" "REQ-38305-8.13.2.1-002"]
def ulTdoaUeConfig : List Info :=
  [.srsConfig, .srsTrpTiming, .srsTegAssociation, .srsTxStatus, .validityCells,
    .preconfigurationList, .newCgi]

/-- Table 8.13.2.2-1: gNB measurement results. -/
@[req "REQ-38305-8.13.2.2-001" "REQ-38305-8.13.2.2-002"]
def ulTdoaGnbResults : List Info :=
  [.cellTrpId, .ulRtoa, .rsrp, .rsrpp, .rscp, .ulAoa, .multipleAoa, .srsResourceType,
    .timeStamp, .quality, .beamInfo, .losNlos, .arpId, .mobileTrpLocation, .hops,
    .aggregatedResources, .aggregationIndication, .channelMeasurements]

/-- Table 8.13.2.3-1: requested UL SRS transmission characteristics. -/
@[req "REQ-38305-8.13.2.3-001" "REQ-38305-8.13.2.3-002"]
def ulTdoaSrsRequest : List Info :=
  [.duration, .bandwidth, .resourceType, .pathlossReference, .spatialRelation, .ssbInfo,
    .periodicity, .carrierFrequency, .aggregationRequest, .validityCells, .validitySrsInfo]

/-- Table 8.13.2.3-2: TRP measurement request. -/
@[req "REQ-38305-8.13.2.3-003" "REQ-38305-8.13.2.3-004"]
def ulTdoaTrpRequest : List Info :=
  [.cellTrpId, .srsConfig, .ulTimingUncertainty, .reportCharacteristics, .quantities,
    .measurementPeriodicity, .beamRequest, .searchWindow, .expectedAngle, .rxTegCount,
    .responseTime, .characteristicsRequest, .timeOccasions, .timeWindows, .tdctWindow]

/-- Table 8.13.2.3-3: activation and deactivation information. -/
@[req "REQ-38305-8.13.2.3-005" "REQ-38305-8.13.2.3-006"]
def ulTdoaActivation : List ActivationRow := [.semiPersistent, .aperiodic, .releaseAll]

/-- Table 8.13.2.3-4: data collection information with the ground truth of UL-RTOA. -/
@[req "REQ-38305-8.13.2.3-007" "REQ-38305-8.13.2.3-008"]
def ulTdoaGroundTruth : List Info :=
  [.labelTrpId, .labelRtoa, .labelLosNlos, .labelTime, .labelQuality]

/-! ## UL-AoA tables (8.14.2) -/

/-- Table 8.14.2.0-1: assistance data from the gNB to the LMF. -/
@[req "REQ-38305-8.14.2.0-001" "REQ-38305-8.14.2.0-002"]
def ulAoaGnbAssistance : List Info :=
  [.trpIds, .ssbInfo, .trpCoordinates, .trpType, .mobileTrpLocation, .mobileIabMtId, .wabMtId]

/-- Table 8.14.2.1-1: UE configuration data from the serving gNB. -/
@[req "REQ-38305-8.14.2.1-001" "REQ-38305-8.14.2.1-002"]
def ulAoaUeConfig : List Info :=
  [.srsConfig, .srsTrpTiming, .srsTxStatus, .validityCells, .preconfigurationList, .newCgi]

/-- Table 8.14.2.2-1: gNB measurement results. -/
@[req "REQ-38305-8.14.2.2-001" "REQ-38305-8.14.2.2-002"]
def ulAoaGnbResults : List Info :=
  [.cellTrpId, .ulAoa, .multipleAoa, .srsResourceType, .rsrp, .rsrpp, .timeStamp, .quality,
    .beamInfo, .losNlos, .arpId, .mobileTrpLocation, .hops]

/-- Table 8.14.2.3-1: requested UL SRS transmission characteristics. -/
@[req "REQ-38305-8.14.2.3-001" "REQ-38305-8.14.2.3-002"]
def ulAoaSrsRequest : List Info :=
  [.duration, .bandwidth, .resourceType, .setCount, .pathlossReference, .spatialRelation,
    .ssbInfo, .periodicity, .carrierFrequency, .aggregationRequest, .validityCells,
    .validitySrsInfo]

/-- Table 8.14.2.3-2: TRP measurement request. -/
@[req "REQ-38305-8.14.2.3-003" "REQ-38305-8.14.2.3-004"]
def ulAoaTrpRequest : List Info :=
  [.cellTrpId, .srsConfig, .ulTimingUncertainty, .reportCharacteristics, .quantities,
    .measurementPeriodicity, .beamRequest, .expectedAngle, .responseTime,
    .characteristicsRequest, .timeOccasions]

/-- Table 8.14.2.3-3: activation and deactivation information. -/
@[req "REQ-38305-8.14.2.3-005" "REQ-38305-8.14.2.3-006"]
def ulAoaActivation : List ActivationRow := [.semiPersistent, .aperiodic, .releaseAll]

/-- A UL-AoA TRP measurement request asks for nothing that Multi-RTT and UL-TDOA do not. -/
theorem aoa_request_within_rtt_and_tdoa : ∀ i ∈ ulAoaTrpRequest,
    i ∈ rttTrpRequest ∧ i ∈ ulTdoaTrpRequest := by
  decide

/-- Multi-RTT and UL-AoA ask the same SRS characteristics of the gNB. -/
theorem rtt_aoa_same_srs_request :
    (∀ i ∈ rttSrsRequest, i ∈ ulAoaSrsRequest) ∧ (∀ i ∈ ulAoaSrsRequest, i ∈ rttSrsRequest) := by
  decide

/-- The three methods with UL SRS share the activation information. -/
theorem same_activation : rttActivation = ulTdoaActivation ∧
    ulTdoaActivation = ulAoaActivation := ⟨rfl, rfl⟩

/-! ## DL-AIML tables (8.16.2) -/

/-- Table 8.16.2.1.0-1: assistance data from the LMF to the UE. -/
@[req "REQ-38305-8.16.2.1.0-001" "REQ-38305-8.16.2.1.0-002"]
def aimlAssistance : List Info :=
  [.trpIds, .timing, .prsConfig, .aggregationLinking, .ssbInfo, .spatialDirection,
    .trpCoordinates, .associatedId, .fineTiming, .prsOnlyTp, .txTegAssociation, .losIndicators,
    .onDemandPrs, .validityArea, .pruMeasurements, .integrityData]

/-- Table 8.16.2.2.0-1: the UE results. -/
@[req "REQ-38305-8.16.2.2.0-001" "REQ-38305-8.16.2.2.0-002"]
def aimlUeResults : List Info := [.position, .positionTime, .protectionLevel]

/-- Table 8.16.2.3.0-1: assistance data from the gNB to the LMF. -/
@[req "REQ-38305-8.16.2.3.0-001" "REQ-38305-8.16.2.3.0-002"]
def aimlGnbAssistance : List Info :=
  [.trpIds, .timing, .prsConfig, .aggregationLinking, .ssbInfo, .spatialDirection,
    .trpCoordinates, .trpType, .onDemandPrs, .txTegAssociation, .mobileTrpLocation,
    .mobileIabMtId]

/-- DL-AIML positioning at the UE reports only the estimate: the UE results are those of DL-TDOA
in the UE-based mode. -/
theorem aiml_reports_position_only : aimlUeResults = inMode tdoaUeResults true := by
  decide

/-- The DL-AIML assistance data contains all the UE-based DL-TDOA data and adds only the
associated ID of the TRPs. -/
theorem aiml_extends_tdoa :
    (∀ i ∈ inMode tdoaAssistance true, i ∈ aimlAssistance) ∧
      aimlAssistance.filter (fun i => !(inMode tdoaAssistance true).contains i) =
        [.associatedId] := by
  decide

end FiveGLean.TS38305.NrMethods
