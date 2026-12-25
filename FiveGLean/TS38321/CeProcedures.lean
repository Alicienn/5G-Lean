/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Ce
import FiveGLean.TS38321.CeLtm
import FiveGLean.TS38321.CeSemantics
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.18: handling of MAC CEs (reception)

In plain words: the network steers many radio functions with MAC control elements (activate a
TCI state, switch on a semi-persistent SRS, recommend a bit rate, order a cell switch, ...). For
most of them the MAC entity does nothing but pass the information to the lower or the upper
layers. This module classifies the decoded control elements of `Ce` by sub-clause and provides
one focused handler per sub-clause; `onCe` dispatches to those handlers and returns the list of
effects the specification prescribes (`CeEffect`). Richer receiver rules (matching
`iab-ResourceConfigID` to time slots, extracting guard-symbol SCS and counts, selecting NCR-Fwd
resource lists, and decoding PSI-based SDU discard effects) have dedicated helper structures and
functions. The procedures with more state (the LTM cell switch command, the candidate-cell
activations, positioning gap and PPW commands) live in `CeLtm` and `Positioning`. The queries
that the UE itself sends are in `CeQueries`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-- What the MAC entity does on reception of a control element of clause 5.18. -/
inductive CeEffect where
  /-- "indicate to lower layers the information regarding the MAC CE". -/
  | lower (ce : Ce)
  /-- "indicate to upper layers the information regarding the MAC CE". -/
  | upper (ce : Ce)
  /-- Clause 5.18.10: indicate to upper layers the recommended bit rate for the logical channel
  and the direction (`uplink`). `bitRate` is the index of table 6.1.3.20-1. -/
  | recommendedBitRate (lcid : Nat) (uplink : Bool) (bitRate : Nat)
  /-- Clause 5.18.18: apply `Tdelta` as specified in TS 38.213. -/
  | applyTdelta (tdelta : Nat)
  /-- Clause 5.18.18: apply `Toffset,2` as specified in TS 38.213. -/
  | applyToffset2 (tOffset2 : Nat)
  /-- Clause 5.18.19: indicate to lower layers the number of provided guard symbols and the SCS
  configuration for the indicated Serving Cell. -/
  | providedGuardSymbols (ce : Ce)
  /-- Clauses 5.18.26, 5.18.27, 5.18.29: apply the configuration signalled in the MAC CE to the
  time slots of the `IAB-ResourceConfig` whose `iab-ResourceConfigID` matches the Resource
  Configuration ID field of the MAC CE (the field is a raw octet of the CE). -/
  | iabApply (ce : Ce)
  /-- Clauses 5.18.31, 5.18.32: indicate to NCR-Fwd to apply the configuration of the MAC CE
  received by the NCR-MT. -/
  | ncrFwdApply (ce : Ce)
  deriving Repr, DecidableEq

/-- The sub-clause of clause 5.18 that describes the control element, for the control elements
that clause 5.18 handles (those received, and those the UE generates in a query). The LTM
(Enhanced) Cell Switch Command is 5.18.35. -/
def CeKind.clause518 : CeKind → Option String
  | .spCsiRsCsiImActivationDeactivation => some "5.18.2"
  | .aperiodicCsiTriggerStateSubselection => some "5.18.3"
  | .tciStatesActivationDeactivationPdsch | .enhancedTciStatesActivationDeactivationPdsch => some "5.18.4"
  | .tciStateIndicationPdcch | .enhancedTciStatesIndicationPdcch | .crossRrhTciStateIndicationPdcch =>
    some "5.18.5"
  | .spCsiReportingPucchActivationDeactivation | .enhancedSpCsiReportingPucchActivationDeactivation =>
    some "5.18.6"
  | .spSrsActivationDeactivation | .enhancedSpApSrsSpatialRelationIndication
  | .spApSrsTciStateIndication => some "5.18.7"
  | .pucchSpatialRelationActivationDeactivation | .enhancedPucchSpatialRelationActivationDeactivation
  | .pucchSpatialRelationActivationDeactivationMultiTrp => some "5.18.8"
  | .spZpCsiRsActivationDeactivation => some "5.18.9"
  | .recommendedBitRate | .recommendedBitRateQuery => some "5.18.10"
  | .srsPathlossReferenceRsUpdate => some "5.18.14"
  | .puschPathlossReferenceRsUpdate => some "5.18.15"
  | .servingCellSetSrsSpatialRelationIndication | .servingCellSetSrsTciStateIndication => some "5.18.16"
  | .spPositioningSrsActivationDeactivation => some "5.18.17"
  | .timingDelta | .case7TimingAdvanceOffset => some "5.18.18"
  | .providedGuardSymbols | .desiredGuardSymbols | .providedGuardSymbolsCase6
  | .providedGuardSymbolsCase7 | .desiredGuardSymbolsCase6 | .desiredGuardSymbolsCase7 => some "5.18.19"
  | .positioningMeasurementGapActivationDeactivationCommand => some "5.18.20"
  | .ppwActivationDeactivationCommand => some "5.18.21"
  | .pucchPowerControlSetUpdateMultiTrp => some "5.18.22"
  | .unifiedTciStatesActivationDeactivation => some "5.18.23"
  | .differentialKoffset => some "5.18.24"
  | .bfdRsIndication => some "5.18.25"
  | .childIabDuRestrictedBeamIndication | .iabMtRecommendedBeamIndication => some "5.18.26"
  | .dlTxPowerAdjustment | .desiredDlTxPowerAdjustment => some "5.18.27"
  | .desiredIabMtPsdRange => some "5.18.28"
  | .timingCaseIndication => some "5.18.29"
  | .case6TimingRequest => some "5.18.30"
  | .ncrDownlinkBackhaulLinkBeamIndication | .ncrUplinkBackhaulLinkBeamIndication => some "5.18.31"
  | .ncrAccessLinkBeamIndication => some "5.18.32"
  | .enhancedUnifiedTciJoint | .enhancedUnifiedTciSeparate => some "5.18.33"
  | .psiBasedSduDiscardActivationDeactivation => some "5.18.34"
  | .ltmCellSwitchCommand | .enhancedLtmCellSwitchCommand => some "5.18.35"
  | .candidateCellTciStatesActivationDeactivation => some "5.18.36"
  | .aggregatedSpPositioningSrsActivationDeactivation => some "5.18.37"
  | .spCsiRsCsiImActivationDeactivationCandidateCell => some "5.18.38"
  | .pathlossOffsetUpdate => some "5.18.39"
  | .ulRateControl => some "5.18.40"
  | .spCliMeasurementResourceSetActivationDeactivation => some "5.18.41"
  | .onDemandSsbActivationDeactivationOneOctet | .onDemandSsbActivationDeactivationFourOctets =>
    some "5.18.42"
  | _ => none

/-- Configuration the receiver rules of clause 5.18 depend on. -/
structure CeRxConfig where
  /-- `discardTimerForLowImportance` is configured for the DRB with this identity (1 to 32) and
  an RLC entity of the DRB is associated with this MAC entity. -/
  psiDrbConfigured : Nat → Bool := fun _ => false

/-- An `IAB-ResourceConfig` entry (TS 38.331) used by clauses 5.18.26, 5.18.27 and 5.18.29. -/
structure IabResourceCfg where
  /-- `iab-ResourceConfigID`. -/
  iabResourceConfigId : Nat
  /-- Time slots configured in this `IAB-ResourceConfig`. -/
  timeSlots : List Nat
  deriving Repr, DecidableEq

/-- Time slots belonging to the `IAB-ResourceConfig` entries whose `iab-ResourceConfigID` matches
the Resource Configuration ID field `rcId` of an IAB MAC CE. -/
def iabMatchingSlots (cfgs : List IabResourceCfg) (rcId : Nat) : List Nat :=
  cfgs.flatMap fun c => if c.iabResourceConfigId == rcId then c.timeSlots else []

/-- Decoded guard-symbol indication handed to lower layers (clause 5.18.19). -/
structure LowerLayerGuardSymbolIndication where
  servingCellId : Nat
  scs : Nat
  guardSymbols : List Nat
  deriving Repr, DecidableEq

/-- Extract the serving cell ID, SCS configuration and guard-symbol fields from a Provided Guard
Symbols MAC CE (Case-1, Case-6 or Case-7). -/
@[req "REQ-38321-5.18.19-003"]
def providedGuardSymbolInfo (received : Ce) : Option LowerLayerGuardSymbolIndication :=
  match received with
  | .providedGuardSymbols x =>
    some {
      servingCellId := x.servingCellId
      scs := x.scs
      guardSymbols :=
        [x.nmbGs1, x.nmbGs2, x.nmbGs3, x.nmbGs4, x.nmbGs5, x.nmbGs6, x.nmbGs7, x.nmbGs8] }
  | .providedGuardSymbolsCase6 x =>
    some {
      servingCellId := x.servingCellId
      scs := x.scs
      guardSymbols := [x.nmbGs9, x.nmbGs10, x.nmbGs13, x.nmbGs14] }
  | .providedGuardSymbolsCase7 x =>
    some {
      servingCellId := x.servingCellId
      scs := x.scs
      guardSymbols := [x.nmbGs11, x.nmbGs12, x.nmbGs15, x.nmbGs16] }
  | _ => none

/-- Forwarding resource list configured via RRC for an NCR access link (clause 5.18.32). -/
structure NcrForwardingResourceCfg where
  resourceSetId : Nat
  beamIndices : List Nat
  deriving Repr, DecidableEq

/-- Apply the access link beam indication received by the NCR-MT to the forwarding resource
lists indicated via RRC, giving the lists (with their beam indices) that the NCR-Fwd is operated
with after it (clause 5.18.32). A/D = 1 activates the list named by the Resource set ID, with the
beam indices of the MAC CE when C = 1 (the i-th index for the i-th forwarding resource) and the
RRC ones otherwise; A/D = 0 deactivates it. The other operated lists are unchanged
(clause 6.1.3.68). -/
@[req "REQ-38321-5.18.32-002"]
def ncrAccessLinkApply (rrcForwardingResourceLists operated : List NcrForwardingResourceCfg)
    (receivedByNcrMt : NcrAccessLinkBeamIndication) : List NcrForwardingResourceCfg :=
  let others := operated.filter fun l => l.resourceSetId != receivedByNcrMt.resourceSetId
  if receivedByNcrMt.activate == 1 then
    others ++ (rrcForwardingResourceLists.filter
        fun l => l.resourceSetId == receivedByNcrMt.resourceSetId).map fun l =>
      if receivedByNcrMt.c == 1 then
        { l with beamIndices := receivedByNcrMt.items.map (·.beamIndexId) }
      else l
  else others

/-- Recommended bit rate entries carried by a UL Rate Control MAC CE (clause 5.18.40). -/
def ulRateControlBitRates (x : UlRateControl) : List Nat :=
  x.items.map (·.bitRate)

/-- The PSI-Based SDU Discard Activation/Deactivation CE: for each DRB configured with
`discardTimerForLowImportance`, indicate the activation or the deactivation to upper layers. -/
inductive PsiEffect where
  | indicateDiscardToUpperLayers (drb : Nat) (activated : Bool)
  deriving Repr, DecidableEq

/-- Clause 5.18.34: one effect per DRB configured with `discardTimerForLowImportance`. `D_i`
(`0 ≤ i ≤ 7`) belongs to the `i`-th of these DRBs in ascending order of DRB identity
(clause 6.1.3.73). -/
@[req "REQ-38321-5.18.34-002" "REQ-38321-5.18.34-003"]
def psiEffects (cfg : CeRxConfig) (received : PsiBasedSduDiscardActivationDeactivation) :
    List PsiEffect :=
  (((List.range' 1 32).filter cfg.psiDrbConfigured).take 8).zipIdx.map fun p =>
    .indicateDiscardToUpperLayers p.1 (received.activated p.2)

/-! ## Per-sub-clause reception handlers (clauses 5.18.2 to 5.18.42) -/

/-- Clause 5.18.2: SP CSI-RS/CSI-IM Resource Set Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.2-003"]
def onSpCsiRsCsiImActivationDeactivation
    (received : SpCsiRsCsiImActivationDeactivation) : List CeEffect :=
  [.lower (.spCsiRsCsiImActivationDeactivation received)]

/-- Clause 5.18.3: Aperiodic CSI trigger State Subselection MAC CE. -/
@[req "REQ-38321-5.18.3-003"]
def onAperiodicCsiTriggerStateSubselection
    (received : AperiodicCsiTriggerStateSubselection) : List CeEffect :=
  [.lower (.aperiodicCsiTriggerStateSubselection received)]

/-- Clause 5.18.4: (Enhanced) TCI States Activation/Deactivation for UE-specific PDSCH MAC CE. -/
@[req "REQ-38321-5.18.4-004" "REQ-38321-5.18.4-005"]
def onTciStatesPdsch (received : Ce) : List CeEffect :=
  match received with
  | .tciStatesActivationDeactivationPdsch _ => [.lower received]
  | .enhancedTciStatesActivationDeactivationPdsch _ => [.lower received]
  | _ => []

/-- Clause 5.18.5: (Enhanced / cross-RRH) TCI State Indication for UE-specific PDCCH MAC CE. -/
@[req "REQ-38321-5.18.5-004" "REQ-38321-5.18.5-005" "REQ-38321-5.18.5-006"]
def onTciStatePdcch (received : Ce) : List CeEffect :=
  match received with
  | .tciStateIndicationPdcch _ => [.lower received]
  | .enhancedTciStatesIndicationPdcch _ => [.lower received]
  | .crossRrhTciStateIndicationPdcch _ => [.lower received]
  | _ => []

/-- Clause 5.18.6: (Enhanced) SP CSI reporting on PUCCH Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.6-006"]
def onSpCsiReportingPucch (received : Ce) : List CeEffect :=
  match received with
  | .spCsiReportingPucchActivationDeactivation _ => [.lower received]
  | .enhancedSpCsiReportingPucchActivationDeactivation _ => [.lower received]
  | _ => []

/-- Clause 5.18.7: SP SRS activation/deactivation and spatial relation / TCI indications. -/
@[req "REQ-38321-5.18.7-006" "REQ-38321-5.18.7-007" "REQ-38321-5.18.7-008"]
def onSpSrsActivation (received : Ce) : List CeEffect :=
  match received with
  | .spSrsActivationDeactivation _ => [.lower received]
  | .enhancedSpApSrsSpatialRelationIndication _ => [.lower received]
  | .spApSrsTciStateIndication _ => [.lower received]
  | _ => []

/-- Clause 5.18.8: PUCCH spatial relation Activation/Deactivation MAC CEs. -/
@[req "REQ-38321-5.18.8-005" "REQ-38321-5.18.8-006" "REQ-38321-5.18.8-007"]
def onPucchSpatialRelation (received : Ce) : List CeEffect :=
  match received with
  | .pucchSpatialRelationActivationDeactivation _ => [.lower received]
  | .enhancedPucchSpatialRelationActivationDeactivation _ => [.lower received]
  | .pucchSpatialRelationActivationDeactivationMultiTrp _ => [.lower received]
  | _ => []

/-- Clause 5.18.9: SP ZP CSI-RS Resource Set Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.9-003"]
def onSpZpCsiRsActivation (received : SpZpCsiRsActivationDeactivation) : List CeEffect :=
  [.lower (.spZpCsiRsActivationDeactivation received)]

/-- Clause 5.18.10: Recommended bit rate MAC CE. -/
@[req "REQ-38321-5.18.10-001"]
def onRecommendedBitRate (received : RecommendedBitRate) : List CeEffect :=
  [.recommendedBitRate received.lcid (received.ulDl == 1) received.bitRate]

/-- The recommended bit rate as indicated to upper layers. -/
structure UpperLayerBitRateIndication where
  logicalChannel : Nat
  /-- The direction: `true` for uplink, `false` for downlink. -/
  uplink : Bool
  /-- Index of table 6.1.3.20-1. -/
  bitRate : Nat
  deriving Repr, DecidableEq

/-- Upon reception of a Recommended bit rate MAC CE, upper layers are given the recommended
bit rate for the indicated logical channel and direction (clause 5.18.10). -/
@[req "REQ-38321-5.18.10-003"]
def bitRateIndicationToUpperLayers (received : RecommendedBitRate) :
    UpperLayerBitRateIndication :=
  { logicalChannel := received.lcid, uplink := received.ulDl == 1, bitRate := received.bitRate }

/-- Clause 5.18.14: SRS Pathloss Reference RS Update MAC CE. -/
@[req "REQ-38321-5.18.14-003"]
def onSrsPathlossReferenceRsUpdate
    (received : SrsPathlossReferenceRsUpdate) : List CeEffect :=
  [.lower (.srsPathlossReferenceRsUpdate received)]

/-- Clause 5.18.15: PUSCH Pathloss Reference RS Update MAC CE. -/
@[req "REQ-38321-5.18.15-003"]
def onPuschPathlossReferenceRsUpdate
    (received : PuschPathlossReferenceRsUpdate) : List CeEffect :=
  [.lower (.puschPathlossReferenceRsUpdate received)]

/-- Clause 5.18.16: Serving Cell set based SRS Spatial Relation / TCI State Indication MAC CEs. -/
@[req "REQ-38321-5.18.16-003" "REQ-38321-5.18.16-004"]
def onServingCellSetSrsIndication (received : Ce) : List CeEffect :=
  match received with
  | .servingCellSetSrsSpatialRelationIndication _ => [.lower received]
  | .servingCellSetSrsTciStateIndication _ => [.lower received]
  | _ => []

/-- Clause 5.18.17: SP Positioning SRS Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.17-003"]
def onSpPositioningSrsActivation
    (received : SpPositioningSrsActivationDeactivation) : List CeEffect :=
  [.lower (.spPositioningSrsActivationDeactivation received)]

/-- Clause 5.18.18: Timing Delta MAC CE (`Tdelta`). -/
@[req "REQ-38321-5.18.18-004"]
def onTimingDelta
    (received : TimingDelta) : List CeEffect :=
  [.applyTdelta received.tdelta]

/-- Clause 5.18.18: Case-7 Timing advance offset MAC CE (`Toffset,2`). -/
@[req "REQ-38321-5.18.18-006"]
def onCase7TimingAdvanceOffset
    (received : Case7TimingAdvanceOffset) : List CeEffect :=
  [.applyToffset2 received.tOffset2]

/-- Clause 5.18.19: Provided Guard Symbols MAC CE (Case-1, Case-6 and Case-7). -/
def onProvidedGuardSymbols (received : Ce) : List CeEffect :=
  match received with
  | .providedGuardSymbols _ => [.providedGuardSymbols received]
  | .providedGuardSymbolsCase6 _ => [.providedGuardSymbols received]
  | .providedGuardSymbolsCase7 _ => [.providedGuardSymbols received]
  | _ => []

/-- Clause 5.18.22: PUCCH power control set update for multiple TRP PUCCH repetition MAC CE. -/
@[req "REQ-38321-5.18.22-003"]
def onPucchPowerControlSetUpdateMultiTrp
    (received : PucchPowerControlSetUpdateMultiTrp) : List CeEffect :=
  [.lower (.pucchPowerControlSetUpdateMultiTrp received)]

/-- Clause 5.18.23: Unified TCI States Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.23-003"]
def onUnifiedTciStates
    (received : UnifiedTciStatesActivationDeactivation) : List CeEffect :=
  [.lower (.unifiedTciStatesActivationDeactivation received)]

/-- Clause 5.18.24: Differential Koffset MAC CE. -/
@[req "REQ-38321-5.18.24-003"]
def onDifferentialKoffset
    (received : DifferentialKoffset) : List CeEffect :=
  [.lower (.differentialKoffset received)]

/-- Clause 5.18.25: BFD-RS Indication MAC CE. -/
@[req "REQ-38321-5.18.25-003"]
def onBfdRsIndication (received : BfdRsIndication) : List CeEffect :=
  [.lower (.bfdRsIndication received)]

/-- Clause 5.18.26: Child IAB-DU Restricted Beam Indication MAC CE. -/
def onChildIabDuRestrictedBeam (x : ChildIabDuRestrictedBeamIndication) : List CeEffect :=
  [.iabApply (.childIabDuRestrictedBeamIndication x)]

/-- Clause 5.18.27: DL TX Power Adjustment MAC CE. -/
def onDlTxPowerAdjustment (x : DlTxPowerAdjustment) : List CeEffect :=
  [.iabApply (.dlTxPowerAdjustment x)]

/-- Clause 5.18.29: Timing Case Indication MAC CE. -/
def onTimingCaseIndication (x : TimingCaseIndication) : List CeEffect :=
  [.iabApply (.timingCaseIndication x)]

/-- Clause 5.18.31: NCR Downlink Backhaul Link Beam Indication MAC CE. -/
@[req "REQ-38321-5.18.31-002"]
def onNcrDlBackhaulBeam
    (receivedByNcrMt : NcrDownlinkBackhaulLinkBeamIndication) : List CeEffect :=
  [.ncrFwdApply (.ncrDownlinkBackhaulLinkBeamIndication receivedByNcrMt)]

/-- Clause 5.18.31: NCR Uplink Backhaul Link Beam Indication MAC CE. -/
@[req "REQ-38321-5.18.31-004"]
def onNcrUlBackhaulBeam
    (receivedByNcrMt : NcrUplinkBackhaulLinkBeamIndication) : List CeEffect :=
  [.ncrFwdApply (.ncrUplinkBackhaulLinkBeamIndication receivedByNcrMt)]

/-- Clause 5.18.32: NCR Access Link Beam Indication MAC CE. -/
def onNcrAccessLinkBeam (x : NcrAccessLinkBeamIndication) : List CeEffect :=
  [.ncrFwdApply (.ncrAccessLinkBeamIndication x)]

/-- Clause 5.18.33: Enhanced Unified TCI States Activation/Deactivation MAC CE (joint/separate). -/
@[req "REQ-38321-5.18.33-003"]
def onEnhancedUnifiedTci (received : Ce) : List CeEffect :=
  match received with
  | .enhancedUnifiedTciJoint _ => [.lower received]
  | .enhancedUnifiedTciSeparate _ => [.lower received]
  | _ => []

/-- Clause 5.18.36: Candidate Cell TCI States Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.36-005"]
def onCandidateCellTciStates (receivedOnServingCell : CandidateCellTciStatesActivationDeactivation) : List CeEffect :=
  [.lower (.candidateCellTciStatesActivationDeactivation receivedOnServingCell)]

/-- Clause 5.18.37: Aggregated SP Positioning SRS Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.37-003"]
def onAggregatedSpPositioningSrs (received : AggregatedSpPositioningSrsActivationDeactivation) : List CeEffect :=
  [.lower (.aggregatedSpPositioningSrsActivationDeactivation received)]

/-- Clause 5.18.38: SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell MAC CE. -/
@[req "REQ-38321-5.18.38-005"]
def onSpCsiRsCandidateCell (received : SpCsiRsCsiImActivationDeactivationCandidateCell) : List CeEffect :=
  [.lower (.spCsiRsCsiImActivationDeactivationCandidateCell received)]

/-- Clause 5.18.39: Pathloss Offset Update MAC CE. -/
@[req "REQ-38321-5.18.39-003"]
def onPathlossOffsetUpdate (receivedForServingCell : PathlossOffsetUpdate) : List CeEffect :=
  [.lower (.pathlossOffsetUpdate receivedForServingCell)]

/-- Clause 5.18.40: UL Rate Control MAC CE. -/
@[req "REQ-38321-5.18.40-002"]
def onUlRateControl (received : UlRateControl) : List CeEffect :=
  [.upper (.ulRateControl received)]

/-- Clause 5.18.41: SP CLI Measurement Resource Set Activation/Deactivation MAC CE. -/
@[req "REQ-38321-5.18.41-003"]
def onSpCliMeasurementResourceSet (receivedOnServingCell : SpCliMeasurementResourceSetActivationDeactivation) : List CeEffect :=
  [.lower (.spCliMeasurementResourceSetActivationDeactivation receivedOnServingCell)]

/-- Clause 5.18.42: On-demand SSB Activation/Deactivation MAC CE (one-octet and four-octets). -/
@[req "REQ-38321-5.18.42-003" "REQ-38321-5.18.42-004"]
def onOnDemandSsb (received : Ce) : List CeEffect :=
  match received with
  | .onDemandSsbActivationDeactivationOneOctet _ => [.upper received, .lower received]
  | .onDemandSsbActivationDeactivationFourOctets _ => [.upper received, .lower received]
  | _ => []

attribute [simp]
  onSpCsiRsCsiImActivationDeactivation onAperiodicCsiTriggerStateSubselection
  onTciStatesPdsch onTciStatePdcch onSpCsiReportingPucch onSpSrsActivation
  onPucchSpatialRelation onSpZpCsiRsActivation onRecommendedBitRate
  onSrsPathlossReferenceRsUpdate onPuschPathlossReferenceRsUpdate
  onServingCellSetSrsIndication onSpPositioningSrsActivation onTimingDelta
  onCase7TimingAdvanceOffset onProvidedGuardSymbols onPucchPowerControlSetUpdateMultiTrp
  onUnifiedTciStates onDifferentialKoffset onBfdRsIndication onChildIabDuRestrictedBeam
  onDlTxPowerAdjustment onTimingCaseIndication onNcrDlBackhaulBeam onNcrUlBackhaulBeam
  onNcrAccessLinkBeam onEnhancedUnifiedTci onCandidateCellTciStates
  onAggregatedSpPositioningSrs onSpCsiRsCandidateCell onPathlossOffsetUpdate
  onUlRateControl onSpCliMeasurementResourceSet onOnDemandSsb

/-- Reception of a control element (clause 5.18). The result is empty for a control element that
clause 5.18 does not handle on reception, and for the LTM (Enhanced) Cell Switch Command, the
Positioning Measurement Gap and PPW commands and the PSI-Based SDU Discard CE, which have their
own functions (`onLtmCellSwitch`, `PosGapState.onCommand`, `PpwState.onCommand`, `psiEffects`). -/
def onCe : Ce → List CeEffect
  | .spCsiRsCsiImActivationDeactivation x => onSpCsiRsCsiImActivationDeactivation x
  | .aperiodicCsiTriggerStateSubselection x => onAperiodicCsiTriggerStateSubselection x
  | ce@(.tciStatesActivationDeactivationPdsch _) => onTciStatesPdsch ce
  | ce@(.enhancedTciStatesActivationDeactivationPdsch _) => onTciStatesPdsch ce
  | ce@(.tciStateIndicationPdcch _) => onTciStatePdcch ce
  | ce@(.enhancedTciStatesIndicationPdcch _) => onTciStatePdcch ce
  | ce@(.crossRrhTciStateIndicationPdcch _) => onTciStatePdcch ce
  | ce@(.spCsiReportingPucchActivationDeactivation _) => onSpCsiReportingPucch ce
  | ce@(.enhancedSpCsiReportingPucchActivationDeactivation _) => onSpCsiReportingPucch ce
  | ce@(.spSrsActivationDeactivation _) => onSpSrsActivation ce
  | ce@(.enhancedSpApSrsSpatialRelationIndication _) => onSpSrsActivation ce
  | ce@(.spApSrsTciStateIndication _) => onSpSrsActivation ce
  | ce@(.pucchSpatialRelationActivationDeactivation _) => onPucchSpatialRelation ce
  | ce@(.enhancedPucchSpatialRelationActivationDeactivation _) => onPucchSpatialRelation ce
  | ce@(.pucchSpatialRelationActivationDeactivationMultiTrp _) => onPucchSpatialRelation ce
  | .spZpCsiRsActivationDeactivation x => onSpZpCsiRsActivation x
  | .recommendedBitRate x => onRecommendedBitRate x
  | .srsPathlossReferenceRsUpdate x => onSrsPathlossReferenceRsUpdate x
  | .puschPathlossReferenceRsUpdate x => onPuschPathlossReferenceRsUpdate x
  | ce@(.servingCellSetSrsSpatialRelationIndication _) => onServingCellSetSrsIndication ce
  | ce@(.servingCellSetSrsTciStateIndication _) => onServingCellSetSrsIndication ce
  | .spPositioningSrsActivationDeactivation x => onSpPositioningSrsActivation x
  | .timingDelta x => onTimingDelta x
  | .case7TimingAdvanceOffset x => onCase7TimingAdvanceOffset x
  | ce@(.providedGuardSymbols _) => onProvidedGuardSymbols ce
  | ce@(.providedGuardSymbolsCase6 _) => onProvidedGuardSymbols ce
  | ce@(.providedGuardSymbolsCase7 _) => onProvidedGuardSymbols ce
  | .pucchPowerControlSetUpdateMultiTrp x => onPucchPowerControlSetUpdateMultiTrp x
  | .unifiedTciStatesActivationDeactivation x => onUnifiedTciStates x
  | .differentialKoffset x => onDifferentialKoffset x
  | .bfdRsIndication x => onBfdRsIndication x
  | .childIabDuRestrictedBeamIndication x => onChildIabDuRestrictedBeam x
  | .dlTxPowerAdjustment x => onDlTxPowerAdjustment x
  | .timingCaseIndication x => onTimingCaseIndication x
  | .ncrDownlinkBackhaulLinkBeamIndication x => onNcrDlBackhaulBeam x
  | .ncrUplinkBackhaulLinkBeamIndication x => onNcrUlBackhaulBeam x
  | .ncrAccessLinkBeamIndication x => onNcrAccessLinkBeam x
  | ce@(.enhancedUnifiedTciJoint _) => onEnhancedUnifiedTci ce
  | ce@(.enhancedUnifiedTciSeparate _) => onEnhancedUnifiedTci ce
  | .candidateCellTciStatesActivationDeactivation x => onCandidateCellTciStates x
  | .aggregatedSpPositioningSrsActivationDeactivation x => onAggregatedSpPositioningSrs x
  | .spCsiRsCsiImActivationDeactivationCandidateCell x => onSpCsiRsCandidateCell x
  | .pathlossOffsetUpdate x => onPathlossOffsetUpdate x
  | .ulRateControl x => onUlRateControl x
  | .spCliMeasurementResourceSetActivationDeactivation x => onSpCliMeasurementResourceSet x
  | ce@(.onDemandSsbActivationDeactivationOneOctet _) => onOnDemandSsb ce
  | ce@(.onDemandSsbActivationDeactivationFourOctets _) => onOnDemandSsb ce
  | _ => []

/-- Control elements whose reception has its own function and that `onCe` leaves aside. -/
def CeKind.ownHandler : CeKind → Bool
  | .ltmCellSwitchCommand | .enhancedLtmCellSwitchCommand
  | .positioningMeasurementGapActivationDeactivationCommand | .ppwActivationDeactivationCommand
  | .psiBasedSduDiscardActivationDeactivation => true
  | _ => false

/-- Control elements that the UE only sends (queries and requests), never receives, in clause 5.18. -/
def CeKind.uplinkOnly : CeKind → Bool
  | .recommendedBitRateQuery | .desiredGuardSymbols | .desiredGuardSymbolsCase6
  | .desiredGuardSymbolsCase7 | .iabMtRecommendedBeamIndication | .desiredDlTxPowerAdjustment
  | .desiredIabMtPsdRange | .case6TimingRequest => true
  | _ => false

/-- Every control element of clause 5.18 that is received and has no own handler produces at
least one effect; nothing else does. -/
theorem onCe_ne_nil_iff (ce : Ce) :
    onCe ce ≠ [] ↔
      ce.kind.clause518.isSome ∧ ce.kind.uplinkOnly = false ∧ ce.kind.ownHandler = false := by
  cases ce <;>
    simp [onCe, Ce.kind, CeKind.clause518, CeKind.uplinkOnly, CeKind.ownHandler,
      onSpCsiRsCsiImActivationDeactivation, onAperiodicCsiTriggerStateSubselection,
      onTciStatesPdsch, onTciStatePdcch, onSpCsiReportingPucch, onSpSrsActivation,
      onPucchSpatialRelation, onSpZpCsiRsActivation, onRecommendedBitRate,
      onSrsPathlossReferenceRsUpdate, onPuschPathlossReferenceRsUpdate,
      onServingCellSetSrsIndication, onSpPositioningSrsActivation, onTimingDelta,
      onCase7TimingAdvanceOffset, onProvidedGuardSymbols, onPucchPowerControlSetUpdateMultiTrp,
      onUnifiedTciStates, onDifferentialKoffset, onBfdRsIndication, onChildIabDuRestrictedBeam,
      onDlTxPowerAdjustment, onTimingCaseIndication, onNcrDlBackhaulBeam, onNcrUlBackhaulBeam,
      onNcrAccessLinkBeam, onEnhancedUnifiedTci, onCandidateCellTciStates,
      onAggregatedSpPositioningSrs, onSpCsiRsCandidateCell, onPathlossOffsetUpdate,
      onUlRateControl, onSpCliMeasurementResourceSet, onOnDemandSsb]

/-- The effects of a control element of clause 5.18 that is not handled on reception are empty
for every sidelink, BSR, PHR, ... element: a control element outside clause 5.18 has no effect
here. -/
theorem onCe_nil_of_not_518 (ce : Ce) (h : ce.kind.clause518 = none) : onCe ce = [] := by
  refine Classical.byContradiction fun hne => ?_
  have := (onCe_ne_nil_iff ce).1 hne
  simp [h] at this

/-! ## Per-sub-clause properties -/

theorem onCe_spCsiRsCsiIm (x : SpCsiRsCsiImActivationDeactivation) :
    onCe (.spCsiRsCsiImActivationDeactivation x) =
      [.lower (.spCsiRsCsiImActivationDeactivation x)] := rfl

theorem onCe_aperiodicCsiTrigger (x : AperiodicCsiTriggerStateSubselection) :
    onCe (.aperiodicCsiTriggerStateSubselection x) =
      [.lower (.aperiodicCsiTriggerStateSubselection x)] := rfl

theorem onCe_tciStatesPdsch (x : TciStatesActivationDeactivationPdsch) :
    onCe (.tciStatesActivationDeactivationPdsch x) =
      [.lower (.tciStatesActivationDeactivationPdsch x)] := rfl

theorem onCe_tciStatePdcch (x : TciStateIndicationPdcch) :
    onCe (.tciStateIndicationPdcch x) =
      [.lower (.tciStateIndicationPdcch x)] := rfl

theorem onCe_spCsiReportingPucch (x : SpCsiReportingPucchActivationDeactivation) :
    onCe (.spCsiReportingPucchActivationDeactivation x) =
      [.lower (.spCsiReportingPucchActivationDeactivation x)] := rfl

theorem onCe_spSrsActivation (x : SpSrsActivationDeactivation) :
    onCe (.spSrsActivationDeactivation x) =
      [.lower (.spSrsActivationDeactivation x)] := rfl

theorem onCe_pucchSpatialRelation (x : PucchSpatialRelationActivationDeactivation) :
    onCe (.pucchSpatialRelationActivationDeactivation x) =
      [.lower (.pucchSpatialRelationActivationDeactivation x)] := rfl

theorem onCe_spZpCsiRs (x : SpZpCsiRsActivationDeactivation) :
    onCe (.spZpCsiRsActivationDeactivation x) =
      [.lower (.spZpCsiRsActivationDeactivation x)] := rfl

theorem onCe_recommendedBitRate_dir (x : RecommendedBitRate) :
    onCe (.recommendedBitRate x) =
      [.recommendedBitRate x.lcid (x.ulDl == 1) x.bitRate] := rfl

theorem onCe_srsPathlossReference (x : SrsPathlossReferenceRsUpdate) :
    onCe (.srsPathlossReferenceRsUpdate x) =
      [.lower (.srsPathlossReferenceRsUpdate x)] := rfl

theorem onCe_puschPathlossReference (x : PuschPathlossReferenceRsUpdate) :
    onCe (.puschPathlossReferenceRsUpdate x) =
      [.lower (.puschPathlossReferenceRsUpdate x)] := rfl

theorem onCe_servingCellSetSrs (x : ServingCellSetSrsSpatialRelationIndication) :
    onCe (.servingCellSetSrsSpatialRelationIndication x) =
      [.lower (.servingCellSetSrsSpatialRelationIndication x)] := rfl

theorem onCe_spPositioningSrs (x : SpPositioningSrsActivationDeactivation) :
    onCe (.spPositioningSrsActivationDeactivation x) =
      [.lower (.spPositioningSrsActivationDeactivation x)] := rfl

theorem onCe_timingDelta (x : TimingDelta) :
    onCe (.timingDelta x) = [.applyTdelta x.tdelta] := rfl

theorem onCe_case7TimingAdvanceOffset (x : Case7TimingAdvanceOffset) :
    onCe (.case7TimingAdvanceOffset x) = [.applyToffset2 x.tOffset2] := rfl

theorem onCe_providedGuardSymbols (x : ProvidedGuardSymbols) :
    onCe (.providedGuardSymbols x) = [.providedGuardSymbols (.providedGuardSymbols x)] ∧
      (providedGuardSymbolInfo (.providedGuardSymbols x)).map (·.scs) = some x.scs :=
  ⟨rfl, rfl⟩

theorem onCe_pucchPowerControlSetUpdate (x : PucchPowerControlSetUpdateMultiTrp) :
    onCe (.pucchPowerControlSetUpdateMultiTrp x) =
      [.lower (.pucchPowerControlSetUpdateMultiTrp x)] := rfl

theorem onCe_unifiedTciStates (x : UnifiedTciStatesActivationDeactivation) :
    onCe (.unifiedTciStatesActivationDeactivation x) =
      [.lower (.unifiedTciStatesActivationDeactivation x)] := rfl

theorem onCe_differentialKoffset (x : DifferentialKoffset) :
    onCe (.differentialKoffset x) =
      [.lower (.differentialKoffset x)] := rfl

theorem onCe_bfdRsIndication (x : BfdRsIndication) :
    onCe (.bfdRsIndication x) =
      [.lower (.bfdRsIndication x)] := rfl

theorem onCe_childIabDuRestrictedBeam (x : ChildIabDuRestrictedBeamIndication) :
    onCe (.childIabDuRestrictedBeamIndication x) =
      [.iabApply (.childIabDuRestrictedBeamIndication x)] := rfl

theorem onCe_dlTxPowerAdjustment (x : DlTxPowerAdjustment) :
    onCe (.dlTxPowerAdjustment x) =
      [.iabApply (.dlTxPowerAdjustment x)] := rfl

theorem onCe_timingCaseIndication (x : TimingCaseIndication) :
    onCe (.timingCaseIndication x) =
      [.iabApply (.timingCaseIndication x)] := rfl

/-- Only `IAB-ResourceConfig` entries whose `iab-ResourceConfigID` matches contribute slots. -/
theorem iabMatchingSlots_mem_iff (cfgs : List IabResourceCfg) (rcId slot : Nat) :
    slot ∈ iabMatchingSlots cfgs rcId ↔
      ∃ c ∈ cfgs, c.iabResourceConfigId = rcId ∧ slot ∈ c.timeSlots := by
  simp only [iabMatchingSlots, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hs⟩
    by_cases he : c.iabResourceConfigId = rcId
    · refine ⟨c, hc, he, ?_⟩
      simpa [he] using hs
    · simp [he] at hs
  · rintro ⟨c, hc, he, hs⟩
    exact ⟨c, hc, by simpa [he] using hs⟩

theorem onCe_ncrBackhaulBeam (x : NcrDownlinkBackhaulLinkBeamIndication)
    (y : NcrUplinkBackhaulLinkBeamIndication) :
    onCe (.ncrDownlinkBackhaulLinkBeamIndication x) =
        [.ncrFwdApply (.ncrDownlinkBackhaulLinkBeamIndication x)] ∧
      onCe (.ncrUplinkBackhaulLinkBeamIndication y) =
        [.ncrFwdApply (.ncrUplinkBackhaulLinkBeamIndication y)] :=
  ⟨rfl, rfl⟩

theorem onCe_ncrAccessLinkBeam (x : NcrAccessLinkBeamIndication) :
    onCe (.ncrAccessLinkBeamIndication x) =
      [.ncrFwdApply (.ncrAccessLinkBeamIndication x)] := rfl

theorem ncrAccessLinkApply_deactivates (rrc operated : List NcrForwardingResourceCfg)
    (x : NcrAccessLinkBeamIndication) (c : NcrForwardingResourceCfg) (h : x.activate ≠ 1)
    (hc : c ∈ ncrAccessLinkApply rrc operated x) : c.resourceSetId ≠ x.resourceSetId := by
  simp only [ncrAccessLinkApply, beq_iff_eq, ite_eq_right h, List.mem_filter, bne_iff_ne] at hc
  exact hc.2

theorem onCe_enhancedUnifiedTci (x : EnhancedUnifiedTciJoint) :
    onCe (.enhancedUnifiedTciJoint x) = [.lower (.enhancedUnifiedTciJoint x)] := rfl

/-- `psiEffects` emits an effect for a DRB if and only if it is the `i`-th configured DRB in
ascending order of identity, `i < 8`, and the effect then carries `D_i`. -/
theorem psiEffects_mem_iff (cfg : CeRxConfig) (x : PsiBasedSduDiscardActivationDeactivation)
    (drb : Nat) (b : Bool) :
    PsiEffect.indicateDiscardToUpperLayers drb b ∈ psiEffects cfg x ↔
      ∃ i, (((List.range' 1 32).filter cfg.psiDrbConfigured).take 8)[i]? = some drb ∧
        b = x.activated i := by
  simp only [psiEffects, List.mem_map]
  constructor
  · rintro ⟨⟨d, i⟩, hm, heq⟩
    cases heq
    exact ⟨i, List.mem_zipIdx_iff_getElem?.1 hm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(drb, i), List.mem_zipIdx_iff_getElem?.2 hi, rfl⟩

theorem onCe_candidateCellTciStates (x : CandidateCellTciStatesActivationDeactivation) :
    onCe (.candidateCellTciStatesActivationDeactivation x) =
      [.lower (.candidateCellTciStatesActivationDeactivation x)] := rfl

theorem onCe_aggregatedSpPositioningSrs (x : AggregatedSpPositioningSrsActivationDeactivation) :
    onCe (.aggregatedSpPositioningSrsActivationDeactivation x) =
      [.lower (.aggregatedSpPositioningSrsActivationDeactivation x)] := rfl

theorem onCe_spCsiRsCandidateCell (x : SpCsiRsCsiImActivationDeactivationCandidateCell) :
    onCe (.spCsiRsCsiImActivationDeactivationCandidateCell x) =
      [.lower (.spCsiRsCsiImActivationDeactivationCandidateCell x)] := rfl

theorem onCe_pathlossOffsetUpdate (x : PathlossOffsetUpdate) :
    onCe (.pathlossOffsetUpdate x) = [.lower (.pathlossOffsetUpdate x)] := rfl

theorem onCe_ulRateControl (x : UlRateControl) :
    onCe (.ulRateControl x) = [.upper (.ulRateControl x)] := rfl

theorem onCe_spCliMeasurementResourceSet (x : SpCliMeasurementResourceSetActivationDeactivation) :
    onCe (.spCliMeasurementResourceSetActivationDeactivation x) =
      [.lower (.spCliMeasurementResourceSetActivationDeactivation x)] := rfl

/-- On-demand SSB Activation/Deactivation indicates both upper and lower layers (clause 5.18.42). -/
theorem onCe_onDemandSsb_both (x : OnDemandSsbActivationDeactivationOneOctet)
    (y : OnDemandSsbActivationDeactivationFourOctets) :
    onCe (.onDemandSsbActivationDeactivationOneOctet x) =
        [.upper (.onDemandSsbActivationDeactivationOneOctet x),
         .lower (.onDemandSsbActivationDeactivationOneOctet x)] ∧
      onCe (.onDemandSsbActivationDeactivationFourOctets y) =
        [.upper (.onDemandSsbActivationDeactivationFourOctets y),
         .lower (.onDemandSsbActivationDeactivationFourOctets y)] :=
  ⟨rfl, rfl⟩

/-! ## Module checks -/

example :
    iabMatchingSlots
      [{ iabResourceConfigId := 1, timeSlots := [0, 2] },
       { iabResourceConfigId := 2, timeSlots := [3] },
       { iabResourceConfigId := 1, timeSlots := [5] }] 1 = [0, 2, 5] := by decide

example :
    providedGuardSymbolInfo
      (.providedGuardSymbolsCase6
        { servingCellId := 3, scs := 2, nmbGs9 := 1, nmbGs10 := 2, nmbGs13 := 3, nmbGs14 := 4 }) =
      some { servingCellId := 3, scs := 2, guardSymbols := [1, 2, 3, 4] } := by decide

example :
    ncrAccessLinkApply
      [{ resourceSetId := 4, beamIndices := [1, 2] }, { resourceSetId := 9, beamIndices := [3] }]
      [{ resourceSetId := 9, beamIndices := [3] }]
      { c := 1, activate := 1, resourceSetId := 4,
        items := [{ beamIndexId := 7 }, { beamIndexId := 8 }] } =
      [{ resourceSetId := 9, beamIndices := [3] }, { resourceSetId := 4, beamIndices := [7, 8] }] := by
  decide

example :
    ncrAccessLinkApply
      [{ resourceSetId := 4, beamIndices := [1, 2] }]
      [{ resourceSetId := 4, beamIndices := [1, 2] }]
      { c := 0, activate := 0, resourceSetId := 4 } = [] := by decide

example :
    ulRateControlBitRates { f7to0 := 1, f15to8 := 0, items := [{ bitRate := 12 }, { bitRate := 20 }] } =
      [12, 20] := by decide

end FiveGLean.TS38321
