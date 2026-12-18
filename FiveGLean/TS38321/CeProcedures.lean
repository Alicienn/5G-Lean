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
layers. This module classifies the decoded control elements of `Ce` by sub-clause and gives, for
each received control element, the list of effects the specification prescribes
(`CeEffect`). The procedures with more behaviour (the LTM cell switch command, the PSI-based SDU
discard, the deactivation rules of the candidate-cell activations) are separate functions. The
queries that the UE itself sends are in `CeQueries`.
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
  /-- `discardTimerForLowImportance` is configured for the DRB with this identity (0 to 7 for
  the bits `D_i` of the PSI-Based SDU Discard CE). -/
  psiDrbConfigured : Nat → Bool := fun _ => false

/-- The PSI-Based SDU Discard Activation/Deactivation CE: for each DRB configured with
`discardTimerForLowImportance`, indicate the activation or the deactivation to upper layers. -/
inductive PsiEffect where
  | discard (drb : Nat) (activated : Bool)
  deriving Repr, DecidableEq

/-- Clause 5.18.34: one effect per configured DRB (`D_i`, `0 ≤ i ≤ 7`). -/
@[req "REQ-38321-5.18.34-001" "REQ-38321-5.18.34-002" "REQ-38321-5.18.34-003"]
def psiEffects (cfg : CeRxConfig) (x : PsiBasedSduDiscardActivationDeactivation) : List PsiEffect :=
  ((List.range 8).filter cfg.psiDrbConfigured).map fun i => .discard i (x.activated i)

/-- Reception of a control element (clause 5.18). The result is empty for a control element that
clause 5.18 does not handle on reception, and for the LTM (Enhanced) Cell Switch Command, the
Positioning Measurement Gap and PPW commands and the PSI-Based SDU Discard CE, which have their
own functions (`onLtmCellSwitch`, `PosGapState.onCommand`, `PpwState.onCommand`, `psiEffects`). -/
@[req "REQ-38321-5.18.2-002" "REQ-38321-5.18.2-003" "REQ-38321-5.18.3-002" "REQ-38321-5.18.3-003"
  "REQ-38321-5.18.4-003" "REQ-38321-5.18.4-004" "REQ-38321-5.18.4-005" "REQ-38321-5.18.5-003"
  "REQ-38321-5.18.5-004" "REQ-38321-5.18.5-005" "REQ-38321-5.18.5-006" "REQ-38321-5.18.6-005"
  "REQ-38321-5.18.6-006" "REQ-38321-5.18.7-005" "REQ-38321-5.18.7-006" "REQ-38321-5.18.7-007"
  "REQ-38321-5.18.7-008" "REQ-38321-5.18.8-004" "REQ-38321-5.18.8-005" "REQ-38321-5.18.8-006"
  "REQ-38321-5.18.8-007" "REQ-38321-5.18.9-002" "REQ-38321-5.18.9-003" "REQ-38321-5.18.10-002"
  "REQ-38321-5.18.10-003" "REQ-38321-5.18.14-002" "REQ-38321-5.18.14-003" "REQ-38321-5.18.15-002"
  "REQ-38321-5.18.15-003" "REQ-38321-5.18.16-002" "REQ-38321-5.18.16-003" "REQ-38321-5.18.16-004"
  "REQ-38321-5.18.17-002" "REQ-38321-5.18.17-003" "REQ-38321-5.18.18-003" "REQ-38321-5.18.18-004"
  "REQ-38321-5.18.18-005" "REQ-38321-5.18.18-006" "REQ-38321-5.18.19-002" "REQ-38321-5.18.19-003"
  "REQ-38321-5.18.22-002" "REQ-38321-5.18.22-003" "REQ-38321-5.18.23-002" "REQ-38321-5.18.23-003"
  "REQ-38321-5.18.24-002" "REQ-38321-5.18.24-003" "REQ-38321-5.18.25-002" "REQ-38321-5.18.25-003"
  "REQ-38321-5.18.26-001" "REQ-38321-5.18.26-002" "REQ-38321-5.18.27-001" "REQ-38321-5.18.27-002"
  "REQ-38321-5.18.29-002" "REQ-38321-5.18.29-003" "REQ-38321-5.18.31-001" "REQ-38321-5.18.31-002"
  "REQ-38321-5.18.31-003" "REQ-38321-5.18.31-004" "REQ-38321-5.18.32-001" "REQ-38321-5.18.32-002"
  "REQ-38321-5.18.33-002" "REQ-38321-5.18.33-003" "REQ-38321-5.18.36-004" "REQ-38321-5.18.36-005"
  "REQ-38321-5.18.37-002" "REQ-38321-5.18.37-003" "REQ-38321-5.18.38-004" "REQ-38321-5.18.38-005"
  "REQ-38321-5.18.39-002" "REQ-38321-5.18.39-003" "REQ-38321-5.18.40-002" "REQ-38321-5.18.41-002"
  "REQ-38321-5.18.41-003" "REQ-38321-5.18.42-002" "REQ-38321-5.18.42-003" "REQ-38321-5.18.42-004"]
def onCe : Ce → List CeEffect
  | ce@(.spCsiRsCsiImActivationDeactivation _) => [.lower ce]
  | ce@(.aperiodicCsiTriggerStateSubselection _) => [.lower ce]
  | ce@(.tciStatesActivationDeactivationPdsch _) => [.lower ce]
  | ce@(.enhancedTciStatesActivationDeactivationPdsch _) => [.lower ce]
  | ce@(.tciStateIndicationPdcch _) => [.lower ce]
  | ce@(.enhancedTciStatesIndicationPdcch _) => [.lower ce]
  | ce@(.crossRrhTciStateIndicationPdcch _) => [.lower ce]
  | ce@(.spCsiReportingPucchActivationDeactivation _) => [.lower ce]
  | ce@(.enhancedSpCsiReportingPucchActivationDeactivation _) => [.lower ce]
  | ce@(.spSrsActivationDeactivation _) => [.lower ce]
  | ce@(.enhancedSpApSrsSpatialRelationIndication _) => [.lower ce]
  | ce@(.spApSrsTciStateIndication _) => [.lower ce]
  | ce@(.pucchSpatialRelationActivationDeactivation _) => [.lower ce]
  | ce@(.enhancedPucchSpatialRelationActivationDeactivation _) => [.lower ce]
  | ce@(.pucchSpatialRelationActivationDeactivationMultiTrp _) => [.lower ce]
  | ce@(.spZpCsiRsActivationDeactivation _) => [.lower ce]
  | .recommendedBitRate x => [.recommendedBitRate x.lcid (x.ulDl == 1) x.bitRate]
  | ce@(.srsPathlossReferenceRsUpdate _) => [.lower ce]
  | ce@(.puschPathlossReferenceRsUpdate _) => [.lower ce]
  | ce@(.servingCellSetSrsSpatialRelationIndication _) => [.lower ce]
  | ce@(.servingCellSetSrsTciStateIndication _) => [.lower ce]
  | ce@(.spPositioningSrsActivationDeactivation _) => [.lower ce]
  | .timingDelta x => [.applyTdelta x.tdelta]
  | .case7TimingAdvanceOffset x => [.applyToffset2 x.tOffset2]
  | ce@(.providedGuardSymbols _) => [.providedGuardSymbols ce]
  | ce@(.providedGuardSymbolsCase6 _) => [.providedGuardSymbols ce]
  | ce@(.providedGuardSymbolsCase7 _) => [.providedGuardSymbols ce]
  | ce@(.pucchPowerControlSetUpdateMultiTrp _) => [.lower ce]
  | ce@(.unifiedTciStatesActivationDeactivation _) => [.lower ce]
  | ce@(.differentialKoffset _) => [.lower ce]
  | ce@(.bfdRsIndication _) => [.lower ce]
  | ce@(.childIabDuRestrictedBeamIndication _) => [.iabApply ce]
  | ce@(.dlTxPowerAdjustment _) => [.iabApply ce]
  | ce@(.timingCaseIndication _) => [.iabApply ce]
  | ce@(.ncrDownlinkBackhaulLinkBeamIndication _) => [.ncrFwdApply ce]
  | ce@(.ncrUplinkBackhaulLinkBeamIndication _) => [.ncrFwdApply ce]
  | ce@(.ncrAccessLinkBeamIndication _) => [.ncrFwdApply ce]
  | ce@(.enhancedUnifiedTciJoint _) => [.lower ce]
  | ce@(.enhancedUnifiedTciSeparate _) => [.lower ce]
  | ce@(.candidateCellTciStatesActivationDeactivation _) => [.lower ce]
  | ce@(.aggregatedSpPositioningSrsActivationDeactivation _) => [.lower ce]
  | ce@(.spCsiRsCsiImActivationDeactivationCandidateCell _) => [.lower ce]
  | ce@(.pathlossOffsetUpdate _) => [.lower ce]
  | ce@(.ulRateControl _) => [.upper ce]
  | ce@(.spCliMeasurementResourceSetActivationDeactivation _) => [.lower ce]
  | ce@(.onDemandSsbActivationDeactivationOneOctet _) => [.upper ce, .lower ce]
  | ce@(.onDemandSsbActivationDeactivationFourOctets _) => [.upper ce, .lower ce]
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
  cases ce <;> simp [onCe, Ce.kind, CeKind.clause518, CeKind.uplinkOnly, CeKind.ownHandler]

/-- The effects of a control element of clause 5.18 that is not handled on reception are empty
for every sidelink, BSR, PHR, ... element: a control element outside clause 5.18 has no effect
here. -/
theorem onCe_nil_of_not_518 (ce : Ce) (h : ce.kind.clause518 = none) : onCe ce = [] := by
  refine Classical.byContradiction fun hne => ?_
  have := (onCe_ne_nil_iff ce).1 hne
  simp [h] at this

end FiveGLean.TS38321
