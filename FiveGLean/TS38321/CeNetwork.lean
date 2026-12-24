/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeProcedures
import FiveGLean.TS38321.CeRules
import FiveGLean.TS38321.Ltm
import FiveGLean.TS38321.Positioning
import FiveGLean.TS38321.ScgActivation

/-!
# TS 38.321 clauses 4.2.2 and 5.18: what the network may send, and what the MAC entity does with it

In plain words: most sentences of clause 5.18 say "the network may activate/deactivate/indicate X
by sending MAC CE Y". The network is free to send the control element or not. The MAC entity
does nothing when nothing is sent and, when it is sent, applies the reception rule of
`CeProcedures.onCe` (or the own handler of the control element). This module states, for each of
those sentences, that the control element is the one of the sub-clause, that its reception
produces an effect, and that no reception produces none (`macReceive none = []`). It also fixes
what the SP resource set identifier fields of 6.1.3.12, 6.1.3.19 and 6.1.3.87 designate, the
transport channels of a MAC entity (4.2.2) and the network side activation of the SCG (5.29).

The `net_5_18_*` theorems only say that a control element the network sends has an effect;
they are not links to the sentences that say what each control element does (those are on
`CeProcedures`).

Main theorems: `macReceive_none`, `net_5_18_2_001` (and its siblings), `macTotals_dl`,
`macTotals_ltm_ul`, `scgNetwork_none`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-- Reception of the control element the network sent, if any: the network "may" send it. -/
def macReceive (sent : Option Ce) : List CeEffect :=
  match sent with
  | none => []
  | some ce => onCe ce

theorem macReceive_none : macReceive none = [] := rfl

theorem macReceive_some (ce : Ce) : macReceive (some ce) = onCe ce := rfl

/-! ## The network may send a control element (5.18) -/

theorem net_5_18_2_001 (x0 : SpCsiRsCsiImActivationDeactivation) :
    ((Ce.spCsiRsCsiImActivationDeactivation x0).kind.clause518 = some "5.18.2" ∧ onCe (Ce.spCsiRsCsiImActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.spCsiRsCsiImActivationDeactivation x0)) = onCe (Ce.spCsiRsCsiImActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_3_001 (x0 : AperiodicCsiTriggerStateSubselection) :
    ((Ce.aperiodicCsiTriggerStateSubselection x0).kind.clause518 = some "5.18.3" ∧ onCe (Ce.aperiodicCsiTriggerStateSubselection x0) ≠ [] ∧ macReceive (some (Ce.aperiodicCsiTriggerStateSubselection x0)) = onCe (Ce.aperiodicCsiTriggerStateSubselection x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_4_001 (x0 : TciStatesActivationDeactivationPdsch) :
    ((Ce.tciStatesActivationDeactivationPdsch x0).kind.clause518 = some "5.18.4" ∧ onCe (Ce.tciStatesActivationDeactivationPdsch x0) ≠ [] ∧ macReceive (some (Ce.tciStatesActivationDeactivationPdsch x0)) = onCe (Ce.tciStatesActivationDeactivationPdsch x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_4_002 (x0 : EnhancedTciStatesActivationDeactivationPdsch) :
    ((Ce.enhancedTciStatesActivationDeactivationPdsch x0).kind.clause518 = some "5.18.4" ∧ onCe (Ce.enhancedTciStatesActivationDeactivationPdsch x0) ≠ [] ∧ macReceive (some (Ce.enhancedTciStatesActivationDeactivationPdsch x0)) = onCe (Ce.enhancedTciStatesActivationDeactivationPdsch x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_5_001 (x0 : TciStateIndicationPdcch) (x1 : CrossRrhTciStateIndicationPdcch) :
    ((Ce.tciStateIndicationPdcch x0).kind.clause518 = some "5.18.5" ∧ onCe (Ce.tciStateIndicationPdcch x0) ≠ [] ∧ macReceive (some (Ce.tciStateIndicationPdcch x0)) = onCe (Ce.tciStateIndicationPdcch x0)) ∧
    ((Ce.crossRrhTciStateIndicationPdcch x1).kind.clause518 = some "5.18.5" ∧ onCe (Ce.crossRrhTciStateIndicationPdcch x1) ≠ [] ∧ macReceive (some (Ce.crossRrhTciStateIndicationPdcch x1)) = onCe (Ce.crossRrhTciStateIndicationPdcch x1)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, ⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_5_002 (x0 : EnhancedTciStatesIndicationPdcch) :
    ((Ce.enhancedTciStatesIndicationPdcch x0).kind.clause518 = some "5.18.5" ∧ onCe (Ce.enhancedTciStatesIndicationPdcch x0) ≠ [] ∧ macReceive (some (Ce.enhancedTciStatesIndicationPdcch x0)) = onCe (Ce.enhancedTciStatesIndicationPdcch x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_6_001 (x0 : SpCsiReportingPucchActivationDeactivation) (x1 : EnhancedSpCsiReportingPucchActivationDeactivation) :
    ((Ce.spCsiReportingPucchActivationDeactivation x0).kind.clause518 = some "5.18.6" ∧ onCe (Ce.spCsiReportingPucchActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.spCsiReportingPucchActivationDeactivation x0)) = onCe (Ce.spCsiReportingPucchActivationDeactivation x0)) ∧
    ((Ce.enhancedSpCsiReportingPucchActivationDeactivation x1).kind.clause518 = some "5.18.6" ∧ onCe (Ce.enhancedSpCsiReportingPucchActivationDeactivation x1) ≠ [] ∧ macReceive (some (Ce.enhancedSpCsiReportingPucchActivationDeactivation x1)) = onCe (Ce.enhancedSpCsiReportingPucchActivationDeactivation x1)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, ⟨rfl, by simp [onCe], rfl⟩, rfl⟩

/-! ## 5.18.6: activation and deactivation of Semi-persistent CSI reporting on PUCCH -/

/-- A Semi-persistent CSI reporting on PUCCH configuration: whether it is configured with
measurement prediction and the number of its sub-configurations (`csi-ReportSubConfigToAddModList`).
-/
structure SpCsiPucchCfg where
  measPrediction : Bool := false
  nSubConfigs : Nat := 0
  deriving Repr, DecidableEq

/-- The activation state of a configuration: it is initially deactivated upon (re-)configuration
by upper layers and after reconfiguration with sync. -/
structure SpCsiPucchState where
  active : Bool := false
  /-- Indices of the activated sub-configurations. -/
  subActive : List Nat := []
  deriving Repr, DecidableEq

/-- The network may activate a configuration configured with measurement prediction only when the
UE reported its applicability (TS 38.331); deactivation, and configurations without measurement
prediction, are not restricted. -/
def spCsiNetworkMayActivate (c : SpCsiPucchCfg) (applicableReportedByUe : Bool) (activate : Bool) : Bool :=
  !activate || !c.measPrediction || applicableReportedByUe

theorem spCsiNetworkMayActivate_prediction (c : SpCsiPucchCfg) (h : c.measPrediction = true) (ap : Bool) :
    spCsiNetworkMayActivate c ap true = ap := by
  simp [spCsiNetworkMayActivate, h]

theorem spCsiNetworkMayActivate_deactivate (c : SpCsiPucchCfg) (ap : Bool) :
    spCsiNetworkMayActivate c ap false = true := by
  simp [spCsiNetworkMayActivate]

/-- The SP CSI reporting on PUCCH Activation/Deactivation MAC CE (6.1.3.16) for a configuration:
`Si = 1` activates it, `Si = 0` deactivates it and all its sub-configurations. -/
def spCsiApplySp (st : SpCsiPucchState) (si : Bool) : SpCsiPucchState :=
  if si then { st with active := true } else { active := false, subActive := [] }

/-- Sending the SP CSI reporting on PUCCH Activation/Deactivation MAC CE with `Si = 0` deactivates
all configured sub-configurations. -/
theorem spCsiApplySp_deactivate_all (st : SpCsiPucchState) :
    spCsiApplySp st false = { active := false, subActive := [] } := by
  simp [spCsiApplySp]

theorem spCsiApplySp_activate_keeps_sub (st : SpCsiPucchState) :
    (spCsiApplySp st true).subActive = st.subActive := by
  simp [spCsiApplySp]

/-- The Enhanced SP CSI reporting on PUCCH Activation/Deactivation MAC CE (6.1.3.80) for a
configuration: `Si = 1` activates it and the flags `N_{i,x}` activate or deactivate its
sub-configurations (a flag for a sub-configuration that is not configured is ignored); `Si = 0`
deactivates it and all its sub-configurations. -/
def spCsiApplyEnh (c : SpCsiPucchCfg) (si : Bool) (n : List Bool) : SpCsiPucchState :=
  if si then { active := true, subActive := (List.range c.nSubConfigs).filter fun x => n.getD x false }
  else { active := false, subActive := [] }

theorem spCsiApplyEnh_sub (c : SpCsiPucchCfg) (n : List Bool) (x : Nat) :
    x ∈ (spCsiApplyEnh c true n).subActive ↔ x < c.nSubConfigs ∧ n.getD x false = true := by
  simp [spCsiApplyEnh, List.mem_filter, List.mem_range]

/-- The MAC entity applies a received control element of this clause to the state of the
configuration; any other control element leaves it. -/
def spCsiOnCe (c : SpCsiPucchCfg) (st : SpCsiPucchState) (ce : Ce) (si : Bool) (n : List Bool) :
    SpCsiPucchState :=
  match ce with
  | .spCsiReportingPucchActivationDeactivation _ => spCsiApplySp st si
  | .enhancedSpCsiReportingPucchActivationDeactivation _ => spCsiApplyEnh c si n
  | _ => st

theorem net_5_18_7_001 (x0 : SpSrsActivationDeactivation) :
    ((Ce.spSrsActivationDeactivation x0).kind.clause518 = some "5.18.7" ∧ onCe (Ce.spSrsActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.spSrsActivationDeactivation x0)) = onCe (Ce.spSrsActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_7_002 (x0 : EnhancedSpApSrsSpatialRelationIndication) :
    ((Ce.enhancedSpApSrsSpatialRelationIndication x0).kind.clause518 = some "5.18.7" ∧ onCe (Ce.enhancedSpApSrsSpatialRelationIndication x0) ≠ [] ∧ macReceive (some (Ce.enhancedSpApSrsSpatialRelationIndication x0)) = onCe (Ce.enhancedSpApSrsSpatialRelationIndication x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_7_003 (x0 : SpApSrsTciStateIndication) :
    ((Ce.spApSrsTciStateIndication x0).kind.clause518 = some "5.18.7" ∧ onCe (Ce.spApSrsTciStateIndication x0) ≠ [] ∧ macReceive (some (Ce.spApSrsTciStateIndication x0)) = onCe (Ce.spApSrsTciStateIndication x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_7_004 (x0 : EnhancedSpApSrsSpatialRelationIndication) :
    ((Ce.enhancedSpApSrsSpatialRelationIndication x0).kind.clause518 = some "5.18.7" ∧ onCe (Ce.enhancedSpApSrsSpatialRelationIndication x0) ≠ [] ∧ macReceive (some (Ce.enhancedSpApSrsSpatialRelationIndication x0)) = onCe (Ce.enhancedSpApSrsSpatialRelationIndication x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_8_001 (x0 : PucchSpatialRelationActivationDeactivation) :
    ((Ce.pucchSpatialRelationActivationDeactivation x0).kind.clause518 = some "5.18.8" ∧ onCe (Ce.pucchSpatialRelationActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.pucchSpatialRelationActivationDeactivation x0)) = onCe (Ce.pucchSpatialRelationActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_8_002 (x0 : EnhancedPucchSpatialRelationActivationDeactivation) :
    ((Ce.enhancedPucchSpatialRelationActivationDeactivation x0).kind.clause518 = some "5.18.8" ∧ onCe (Ce.enhancedPucchSpatialRelationActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.enhancedPucchSpatialRelationActivationDeactivation x0)) = onCe (Ce.enhancedPucchSpatialRelationActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_8_003 (x0 : PucchSpatialRelationActivationDeactivationMultiTrp) :
    ((Ce.pucchSpatialRelationActivationDeactivationMultiTrp x0).kind.clause518 = some "5.18.8" ∧ onCe (Ce.pucchSpatialRelationActivationDeactivationMultiTrp x0) ≠ [] ∧ macReceive (some (Ce.pucchSpatialRelationActivationDeactivationMultiTrp x0)) = onCe (Ce.pucchSpatialRelationActivationDeactivationMultiTrp x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_9_001 (x0 : SpZpCsiRsActivationDeactivation) :
    ((Ce.spZpCsiRsActivationDeactivation x0).kind.clause518 = some "5.18.9" ∧ onCe (Ce.spZpCsiRsActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.spZpCsiRsActivationDeactivation x0)) = onCe (Ce.spZpCsiRsActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_10_001 (x0 : RecommendedBitRate) :
    ((Ce.recommendedBitRate x0).kind.clause518 = some "5.18.10" ∧ onCe (Ce.recommendedBitRate x0) ≠ [] ∧ macReceive (some (Ce.recommendedBitRate x0)) = onCe (Ce.recommendedBitRate x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_14_001 (x0 : SrsPathlossReferenceRsUpdate) :
    ((Ce.srsPathlossReferenceRsUpdate x0).kind.clause518 = some "5.18.14" ∧ onCe (Ce.srsPathlossReferenceRsUpdate x0) ≠ [] ∧ macReceive (some (Ce.srsPathlossReferenceRsUpdate x0)) = onCe (Ce.srsPathlossReferenceRsUpdate x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_15_001 (x0 : PuschPathlossReferenceRsUpdate) :
    ((Ce.puschPathlossReferenceRsUpdate x0).kind.clause518 = some "5.18.15" ∧ onCe (Ce.puschPathlossReferenceRsUpdate x0) ≠ [] ∧ macReceive (some (Ce.puschPathlossReferenceRsUpdate x0)) = onCe (Ce.puschPathlossReferenceRsUpdate x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_16_001 (x0 : ServingCellSetSrsSpatialRelationIndication) (x1 : ServingCellSetSrsTciStateIndication) :
    ((Ce.servingCellSetSrsSpatialRelationIndication x0).kind.clause518 = some "5.18.16" ∧ onCe (Ce.servingCellSetSrsSpatialRelationIndication x0) ≠ [] ∧ macReceive (some (Ce.servingCellSetSrsSpatialRelationIndication x0)) = onCe (Ce.servingCellSetSrsSpatialRelationIndication x0)) ∧
    ((Ce.servingCellSetSrsTciStateIndication x1).kind.clause518 = some "5.18.16" ∧ onCe (Ce.servingCellSetSrsTciStateIndication x1) ≠ [] ∧ macReceive (some (Ce.servingCellSetSrsTciStateIndication x1)) = onCe (Ce.servingCellSetSrsTciStateIndication x1)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, ⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_17_001 (x0 : SpPositioningSrsActivationDeactivation) :
    ((Ce.spPositioningSrsActivationDeactivation x0).kind.clause518 = some "5.18.17" ∧ onCe (Ce.spPositioningSrsActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.spPositioningSrsActivationDeactivation x0)) = onCe (Ce.spPositioningSrsActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_22_001 (x0 : PucchPowerControlSetUpdateMultiTrp) :
    ((Ce.pucchPowerControlSetUpdateMultiTrp x0).kind.clause518 = some "5.18.22" ∧ onCe (Ce.pucchPowerControlSetUpdateMultiTrp x0) ≠ [] ∧ macReceive (some (Ce.pucchPowerControlSetUpdateMultiTrp x0)) = onCe (Ce.pucchPowerControlSetUpdateMultiTrp x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_23_001 (x0 : UnifiedTciStatesActivationDeactivation) :
    ((Ce.unifiedTciStatesActivationDeactivation x0).kind.clause518 = some "5.18.23" ∧ onCe (Ce.unifiedTciStatesActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.unifiedTciStatesActivationDeactivation x0)) = onCe (Ce.unifiedTciStatesActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_24_001 (x0 : DifferentialKoffset) :
    ((Ce.differentialKoffset x0).kind.clause518 = some "5.18.24" ∧ onCe (Ce.differentialKoffset x0) ≠ [] ∧ macReceive (some (Ce.differentialKoffset x0)) = onCe (Ce.differentialKoffset x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_25_001 (x0 : BfdRsIndication) :
    ((Ce.bfdRsIndication x0).kind.clause518 = some "5.18.25" ∧ onCe (Ce.bfdRsIndication x0) ≠ [] ∧ macReceive (some (Ce.bfdRsIndication x0)) = onCe (Ce.bfdRsIndication x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_33_001 (x0 : EnhancedUnifiedTciJoint) (x1 : EnhancedUnifiedTciSeparate) :
    ((Ce.enhancedUnifiedTciJoint x0).kind.clause518 = some "5.18.33" ∧ onCe (Ce.enhancedUnifiedTciJoint x0) ≠ [] ∧ macReceive (some (Ce.enhancedUnifiedTciJoint x0)) = onCe (Ce.enhancedUnifiedTciJoint x0)) ∧
    ((Ce.enhancedUnifiedTciSeparate x1).kind.clause518 = some "5.18.33" ∧ onCe (Ce.enhancedUnifiedTciSeparate x1) ≠ [] ∧ macReceive (some (Ce.enhancedUnifiedTciSeparate x1)) = onCe (Ce.enhancedUnifiedTciSeparate x1)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, ⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_37_001 (x0 : AggregatedSpPositioningSrsActivationDeactivation) :
    ((Ce.aggregatedSpPositioningSrsActivationDeactivation x0).kind.clause518 = some "5.18.37" ∧ onCe (Ce.aggregatedSpPositioningSrsActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.aggregatedSpPositioningSrsActivationDeactivation x0)) = onCe (Ce.aggregatedSpPositioningSrsActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_38_001 (x0 : SpCsiRsCsiImActivationDeactivationCandidateCell) :
    ((Ce.spCsiRsCsiImActivationDeactivationCandidateCell x0).kind.clause518 = some "5.18.38" ∧ onCe (Ce.spCsiRsCsiImActivationDeactivationCandidateCell x0) ≠ [] ∧ macReceive (some (Ce.spCsiRsCsiImActivationDeactivationCandidateCell x0)) = onCe (Ce.spCsiRsCsiImActivationDeactivationCandidateCell x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_39_001 (x0 : PathlossOffsetUpdate) :
    ((Ce.pathlossOffsetUpdate x0).kind.clause518 = some "5.18.39" ∧ onCe (Ce.pathlossOffsetUpdate x0) ≠ [] ∧ macReceive (some (Ce.pathlossOffsetUpdate x0)) = onCe (Ce.pathlossOffsetUpdate x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_40_001 (x0 : UlRateControl) :
    ((Ce.ulRateControl x0).kind.clause518 = some "5.18.40" ∧ onCe (Ce.ulRateControl x0) ≠ [] ∧ macReceive (some (Ce.ulRateControl x0)) = onCe (Ce.ulRateControl x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_41_001 (x0 : SpCliMeasurementResourceSetActivationDeactivation) :
    ((Ce.spCliMeasurementResourceSetActivationDeactivation x0).kind.clause518 = some "5.18.41" ∧ onCe (Ce.spCliMeasurementResourceSetActivationDeactivation x0) ≠ [] ∧ macReceive (some (Ce.spCliMeasurementResourceSetActivationDeactivation x0)) = onCe (Ce.spCliMeasurementResourceSetActivationDeactivation x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_42_001 (x0 : OnDemandSsbActivationDeactivationOneOctet) (x1 : OnDemandSsbActivationDeactivationFourOctets) :
    ((Ce.onDemandSsbActivationDeactivationOneOctet x0).kind.clause518 = some "5.18.42" ∧ onCe (Ce.onDemandSsbActivationDeactivationOneOctet x0) ≠ [] ∧ macReceive (some (Ce.onDemandSsbActivationDeactivationOneOctet x0)) = onCe (Ce.onDemandSsbActivationDeactivationOneOctet x0)) ∧
    ((Ce.onDemandSsbActivationDeactivationFourOctets x1).kind.clause518 = some "5.18.42" ∧ onCe (Ce.onDemandSsbActivationDeactivationFourOctets x1) ≠ [] ∧ macReceive (some (Ce.onDemandSsbActivationDeactivationFourOctets x1)) = onCe (Ce.onDemandSsbActivationDeactivationFourOctets x1)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, ⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_18_001 (x0 : TimingDelta) :
    ((Ce.timingDelta x0).kind.clause518 = some "5.18.18" ∧ onCe (Ce.timingDelta x0) ≠ [] ∧ macReceive (some (Ce.timingDelta x0)) = onCe (Ce.timingDelta x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

theorem net_5_18_29_001 (x0 : TimingCaseIndication) :
    ((Ce.timingCaseIndication x0).kind.clause518 = some "5.18.29" ∧ onCe (Ce.timingCaseIndication x0) ≠ [] ∧ macReceive (some (Ce.timingCaseIndication x0)) = onCe (Ce.timingCaseIndication x0)) ∧
    macReceive none = [] := by
  refine ⟨⟨rfl, by simp [onCe], rfl⟩, rfl⟩

/-- Clause 5.18.18: a timing adjustment provided to an IAB node by its parent node is applied by
the MAC entity; two different values may be provided, related to the Case-1/Case-6 timing modes
(`Tdelta`) and to the Case-7 timing mode (`Toffset,2`). -/
theorem net_5_18_18_002 (x : TimingDelta) (y : Case7TimingAdvanceOffset) :
    onCe (Ce.timingDelta x) = [CeEffect.applyTdelta x.tdelta] ∧
    onCe (Ce.case7TimingAdvanceOffset y) = [CeEffect.applyToffset2 y.tOffset2] ∧
    CeEffect.applyTdelta x.tdelta ≠ CeEffect.applyToffset2 y.tOffset2 := by
  refine ⟨rfl, rfl, by simp⟩

/-- Clause 5.18.18: the MAC entity applies the value of a received Timing Delta control element
as `Tdelta` (the permission of 5.18.18-001 to send it is the network's). -/
theorem net_5_18_18_apply (x : TimingDelta) :
    macReceive (some (Ce.timingDelta x)) = [CeEffect.applyTdelta x.tdelta] := rfl

/-- Clause 5.18.29: the Timing Case Indication MAC CE is used by an IAB-DU to indicate to its child
node the timing modes that apply to the time resources indicated via RRC: the child applies it
to the resource configuration it designates. -/
theorem net_5_18_29_apply (x : TimingCaseIndication) :
    macReceive (some (Ce.timingCaseIndication x)) = [CeEffect.iabApply (Ce.timingCaseIndication x)] := rfl

/-- Clause 5.18.20: the network may send the Positioning Measurement Gap Activation/Deactivation
Command to a UE configured with pre-configured measurement gaps; the control element has its own
handler, which activates (A/D = 1) the gap it designates. -/
theorem net_5_18_20_001 (x : PositioningMeasurementGapActivationDeactivationCommand) (s : PosGapState) :
    (Ce.positioningMeasurementGapActivationDeactivationCommand x).kind.clause518 = some "5.18.20" ∧
    (Ce.positioningMeasurementGapActivationDeactivationCommand x).kind.ownHandler = true ∧
    (x.activate = 1 → x.positioningMgId ∈ (s.onCommand x).1.activated) ∧
    macReceive none = [] :=
  ⟨rfl, rfl, fun h => PosGapState.onCommand_activate s x h, rfl⟩

/-- Clause 5.18.21: the network may send the PPW Activation/Deactivation Command to a UE configured
with pre-configured PPWs; the control element has its own handler. -/
theorem net_5_18_21_001 (x : PpwActivationDeactivationCommand) :
    (Ce.ppwActivationDeactivationCommand x).kind.clause518 = some "5.18.21" ∧
    (Ce.ppwActivationDeactivationCommand x).kind.ownHandler = true ∧
    macReceive none = [] :=
  ⟨rfl, rfl, rfl⟩

/-- Clause 5.18.35: the network may instruct the UE to perform the LTM cell switch procedure by
sending the LTM Cell Switch Command or the Enhanced LTM Cell Switch Command; each has its own
handler, which always indicates the trigger to the upper layers. -/
theorem net_5_18_35_001 (x : LtmCellSwitchCommand) (y : EnhancedLtmCellSwitchCommand)
    (ctx : LtmCtx) (c : LtmCmd) :
    (Ce.ltmCellSwitchCommand x).kind.clause518 = some "5.18.35" ∧
    (Ce.enhancedLtmCellSwitchCommand y).kind.clause518 = some "5.18.35" ∧
    (Ce.ltmCellSwitchCommand x).kind.ownHandler = true ∧
    (Ce.enhancedLtmCellSwitchCommand y).kind.ownHandler = true ∧
    LtmEffect.indicateTriggeredToUpperLayers c.targetConfigId c.ncc ∈ onLtmCellSwitch ctx c ∧
    macReceive none = [] :=
  ⟨rfl, rfl, rfl, rfl, by simp [onLtmCellSwitch], rfl⟩

/-! ## Resource sets designated by SP activation control elements (6.1.3.12, 6.1.3.19, 6.1.3.87) -/

/-- The kind of resource set an activation control element designates. -/
inductive ResourceSetKind where
  /-- `NZP-CSI-RS-ResourceSet` with Semi Persistent NZP CSI-RS resources. -/
  | nzpCsiRs
  /-- `CSI-IM-ResourceSet` with Semi Persistent CSI-IM resources. -/
  | csiIm
  /-- `sp-ZP-CSI-RS-ResourceSetsToAddModList` entry. -/
  | spZpCsiRs
  /-- `SRS-RSRP-MeasResourceSet` with Semi Persistent SRS-RSRP measurement resources. -/
  | srsRsrpMeas
  /-- `CLI-RSSI-MeasResourceSet` with Semi Persistent CLI-RSSI measurement resources. -/
  | cliRssiMeas
  deriving Repr, DecidableEq

/-- A resource set to activate (`true`) or deactivate (`false`). -/
structure SetActivation where
  kind : ResourceSetKind
  id : Nat
  activate : Bool
  deriving Repr, DecidableEq

/-- Clause 6.1.3.12: the SP CSI-RS resource set ID designates the Semi Persistent NZP CSI-RS resource
set to activate or deactivate, and, if present (IM = 1), the SP CSI-IM resource set ID designates the
Semi Persistent CSI-IM resource set. -/
@[req "REQ-38321-6.1.3.12-001" "REQ-38321-6.1.3.12-002"]
def spCsiRsTargets (x : SpCsiRsCsiImActivationDeactivation) : List SetActivation :=
  { kind := .nzpCsiRs, id := x.spCsiRsResourceSetId, activate := x.activate == 1 } ::
    (match x.spCsiImResourceSetId with
     | some i => [{ kind := .csiIm, id := i, activate := x.activate == 1 }]
     | none => [])

theorem spCsiRsTargets_first (x : SpCsiRsCsiImActivationDeactivation) :
    (spCsiRsTargets x).head? = some ⟨.nzpCsiRs, x.spCsiRsResourceSetId, x.activate == 1⟩ := rfl

theorem spCsiRsTargets_im (x : SpCsiRsCsiImActivationDeactivation) (i : Nat)
    (h : x.spCsiImResourceSetId = some i) :
    ⟨.csiIm, i, x.activate == 1⟩ ∈ spCsiRsTargets x := by
  simp [spCsiRsTargets, h]

/-- Clause 6.1.3.19: the SP ZP CSI-RS resource set ID designates the Semi Persistent ZP CSI-RS
resource set to activate or deactivate. -/
@[req "REQ-38321-6.1.3.19-001"]
def spZpCsiRsTarget (x : SpZpCsiRsActivationDeactivation) : SetActivation :=
  { kind := .spZpCsiRs, id := x.spZpCsiRsResourceSetId, activate := x.activate == 1 }

/-- Clause 6.1.3.87: the SP CLI measurement resource set ID designates either an
`SRS-RSRP-MeasResourceSet` or a `CLI-RSSI-MeasResourceSet` (which of the two is known from the RRC
configuration, `isRssi`). -/
@[req "REQ-38321-6.1.3.87-001"]
def spCliTarget (isRssi : Nat → Bool) (x : SpCliMeasurementResourceSetActivationDeactivation) :
    SetActivation :=
  { kind := if isRssi x.spCliResourceSetId then .cliRssiMeas else .srsRsrpMeas,
    id := x.spCliResourceSetId, activate := x.activate == 1 }

theorem spCliTarget_kind (isRssi : Nat → Bool) (x : SpCliMeasurementResourceSetActivationDeactivation) :
    (spCliTarget isRssi x).kind = .cliRssiMeas ∨ (spCliTarget isRssi x).kind = .srsRsrpMeas := by
  unfold spCliTarget; split <;> simp

/-! ## Transport channels of the MAC entity (4.2.2) -/

/-- The role of a cell of the MAC entity. -/
inductive CellRole where
  | spCell
  | sCell
  /-- A configured LTM candidate cell: it shares the MAC entity of the Serving Cell. -/
  | ltmCandidate
  deriving Repr, DecidableEq

/-- Transport channels of one cell: numbers of DL-SCH, UL-SCH and RACH. -/
structure CellChannels where
  dlSch : Nat
  ulSch : Nat
  rach : Nat
  deriving Repr, DecidableEq

/-- One DL-SCH, one UL-SCH and one RACH on the SpCell; one DL-SCH, zero or one UL-SCH and zero or
one RACH on a SCell (`ul`, `rach` tell whether it has them); zero or one RACH and no DL-SCH or
UL-SCH of its own for an LTM candidate cell. -/
def cellChannels (role : CellRole) (ul rach : Bool) : CellChannels :=
  match role with
  | .spCell => { dlSch := 1, ulSch := 1, rach := 1 }
  | .sCell => { dlSch := 1, ulSch := if ul then 1 else 0, rach := if rach then 1 else 0 }
  | .ltmCandidate => { dlSch := 0, ulSch := 0, rach := if rach then 1 else 0 }

/-- Transport channels of a MAC entity: the SpCell and the configured SCells (each with its `ul` and
`rach` flags) and LTM candidate cells (with their `rach` flags). -/
@[req "REQ-38321-4.2.2-001"]
def macTotals (scells : List (Bool × Bool)) (ltm : List Bool) : CellChannels :=
  let cs := cellChannels .spCell true true ::
    (scells.map fun (u, r) => cellChannels .sCell u r) ++ ltm.map fun r => cellChannels .ltmCandidate false r
  { dlSch := (cs.map (·.dlSch)).sum, ulSch := (cs.map (·.ulSch)).sum, rach := (cs.map (·.rach)).sum }

theorem sum_map_le_len {α : Type} (l : List α) (f : α → Nat) (h : ∀ a, f a ≤ 1) :
    (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := h a; omega

theorem sum_map_eq_len {α : Type} (l : List α) (f : α → Nat) (h : ∀ a, f a = 1) :
    (l.map f).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [h a, ih]; omega

theorem sum_map_eq_zero {α : Type} (l : List α) (f : α → Nat) (h : ∀ a, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; rw [h a, ih]

/-- With one or more SCells there are several DL-SCH (one per cell) and at most one UL-SCH and one
RACH per cell; the DL-SCH count is exactly one plus the number of SCells. -/
theorem macTotals_dl (scells : List (Bool × Bool)) (ltm : List Bool) :
    (macTotals scells ltm).dlSch = 1 + scells.length ∧
    (macTotals scells ltm).ulSch ≤ 1 + scells.length ∧
    (macTotals scells ltm).rach ≤ 1 + scells.length + ltm.length := by
  unfold macTotals
  simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append, cellChannels, Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_map_eq_len scells _ (fun a => rfl), sum_map_eq_zero ltm _ (fun a => rfl)]; omega
  · have := sum_map_le_len scells (fun a : Bool × Bool => (if a.1 then 1 else 0)) (fun a => by split <;> omega)
    rw [sum_map_eq_zero ltm _ (fun a => rfl)]
    simpa [Function.comp_def] using (by omega : 1 + (scells.map fun a : Bool × Bool => (if a.1 then 1 else 0)).sum + 0 ≤ 1 + scells.length)
  · have h1 := sum_map_le_len scells (fun a : Bool × Bool => (if a.2 then 1 else 0)) (fun a => by split <;> omega)
    have h2 := sum_map_le_len ltm (fun a : Bool => (if a then 1 else 0)) (fun a => by split <;> omega)
    omega

/-- An LTM candidate cell adds at most one RACH and no other transport channel to the MAC entity of
the Serving Cell. -/
@[req "REQ-38321-4.2.2-002"]
theorem macTotals_ltm_ul (scells : List (Bool × Bool)) (r : Bool) (ltm : List Bool) :
    (macTotals scells (r :: ltm)).dlSch = (macTotals scells ltm).dlSch ∧
    (macTotals scells (r :: ltm)).ulSch = (macTotals scells ltm).ulSch ∧
    (macTotals scells (r :: ltm)).rach ≤ (macTotals scells ltm).rach + 1 := by
  unfold macTotals
  simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append, cellChannels, Function.comp_def]
  cases r <;> simp <;> omega

/-! ## Activation and deactivation of the SCG by the network (5.29) -/

/-- The network may activate or deactivate the SCG: the indication of the upper layers (if any)
drives the SCG machine; without it the SCG state is unchanged. -/
def scgNetwork (s : ScgState) : Option ScgInput → ScgState
  | none => s
  | some i => (scgStep s i).1

theorem scgNetwork_none (s : ScgState) : scgNetwork s none = s := rfl

theorem scgNetwork_activate (s : ScgState) (b t : Bool) : (scgNetwork s (some (.activated b t))).active = true := rfl

theorem scgNetwork_deactivate (s : ScgState) : (scgNetwork s (some .deactivated)).active = false := rfl

/-! ## Examples -/

#guard !spCsiNetworkMayActivate { measPrediction := true } false true
#guard spCsiNetworkMayActivate { measPrediction := true } true true
#guard spCsiNetworkMayActivate { measPrediction := true } false false
#guard spCsiNetworkMayActivate {} false true
#guard spCsiApplySp { active := true, subActive := [0, 2] } false == {}
#guard (spCsiApplyEnh { nSubConfigs := 3 } true [true, false, true, true]).subActive == [0, 2]
#guard (spCsiApplyEnh { nSubConfigs := 3 } false [true, true, true]) == {}

/-! ## The Serving Cell that a Semi-persistent activation or deactivation is about -/

/-- Semi-persistent resource sets of one Serving Cell, each to be activated or deactivated. -/
structure ServingCellSetActivations where
  servingCell : Nat
  sets : List SetActivation
  deriving Repr, DecidableEq

/-- By the SP CSI-RS/CSI-IM Resource Set Activation/Deactivation MAC CE, the network
activates or deactivates such resource sets of a Serving Cell. -/
@[req "REQ-38321-5.18.2-001"]
def spCsiRsOfServingCell (received : SpCsiRsCsiImActivationDeactivation) :
    ServingCellSetActivations :=
  { servingCell := received.servingCellId, sets := spCsiRsTargets received }

/-- By the SP ZP CSI-RS Resource Set Activation/Deactivation MAC CE, the network activates or
deactivates a ZP CSI-RS resource set of a Serving Cell. -/
@[req "REQ-38321-5.18.9-001"]
def spZpCsiRsOfServingCell (received : SpZpCsiRsActivationDeactivation) :
    ServingCellSetActivations :=
  { servingCell := received.servingCellId, sets := [spZpCsiRsTarget received] }

/-- By the SP CLI Resource Set Activation/Deactivation MAC CE, the network activates or
deactivates a semi-persistent CLI measurement resource set of a Serving Cell. -/
@[req "REQ-38321-5.18.41-001"]
def spCliOfServingCell (isRssi : Nat → Bool)
    (received : SpCliMeasurementResourceSetActivationDeactivation) : ServingCellSetActivations :=
  { servingCell := received.servingCellId, sets := [spCliTarget isRssi received] }

/-- One Semi-persistent CSI reporting on PUCCH configuration of a Serving Cell, to be
activated or deactivated. -/
structure ServingCellCsiReportActivation where
  servingCell : Nat
  reportConfig : Nat
  activate : Bool
  deriving Repr, DecidableEq

/-- Activation or deactivation of a configuration by the SP CSI reporting on PUCCH MAC CE. -/
@[req "REQ-38321-5.18.6-001"]
def spCsiReportOfServingCell (received : SpCsiReportingPucchActivationDeactivation) (i : Nat) :
    ServingCellCsiReportActivation :=
  { servingCell := received.servingCellId, reportConfig := i, activate := received.activated i }

/-- Activation or deactivation of a configuration by the Enhanced SP CSI reporting on PUCCH
MAC CE. -/
@[req "REQ-38321-5.18.6-001"]
def enhSpCsiReportOfServingCell
    (received : EnhancedSpCsiReportingPucchActivationDeactivation) (i : Nat) :
    ServingCellCsiReportActivation :=
  { servingCell := received.servingCellId, reportConfig := i, activate := received.activated i }

/-- The state of a Semi-persistent CSI reporting on PUCCH configuration of a Serving Cell. -/
structure ServingCellSpCsiPucchState where
  servingCell : Nat
  state : SpCsiPucchState
  deriving Repr, DecidableEq

/-- The Enhanced SP CSI reporting on PUCCH MAC CE activates or deactivates the configured
sub-configurations of configuration `i` of a Serving Cell, according to its `N` bits. -/
@[req "REQ-38321-5.18.6-003"]
def enhSpCsiSubConfigsOfServingCell
    (received : EnhancedSpCsiReportingPucchActivationDeactivation) (c : SpCsiPucchCfg)
    (i : Nat) : ServingCellSpCsiPucchState :=
  { servingCell := received.servingCellId
    state := spCsiApplyEnh c (received.activated i)
      ((List.range c.nSubConfigs).map fun k => (received.subActivated i k).getD false) }

/-- For a configuration that has sub-configurations (`csi-ReportSubConfigToAddModList`), the
SP CSI reporting on PUCCH MAC CE with `Si = 0` deactivates all of them. -/
@[req "REQ-38321-5.18.6-004"]
theorem spCsi_ce_deactivates_all_subConfigs (c : SpCsiPucchCfg) (st : SpCsiPucchState)
    (received : SpCsiReportingPucchActivationDeactivation) (i : Nat) (n : List Bool)
    (_ : 0 < c.nSubConfigs) (h : received.activated i = false) :
    (spCsiOnCe c st (.spCsiReportingPucchActivationDeactivation received)
      (received.activated i) n).subActive = [] := by
  simp [spCsiOnCe, spCsiApplySp, h]

/-- A Semi-persistent SRS resource set of a Serving Cell, to be activated or deactivated. -/
structure ServingCellSrsSetActivation where
  servingCell : Nat
  resourceSet : Nat
  activate : Bool
  deriving Repr, DecidableEq

/-- Activation or deactivation of a Semi-persistent SRS resource set by the Enhanced SP/AP SRS
Spatial Relation Indication MAC CE; nothing for an aperiodic set. -/
@[req "REQ-38321-5.18.7-002"]
def enhSrsSpatialRelationOfServingCell (isAp : Bool)
    (received : EnhancedSpApSrsSpatialRelationIndication) : Option ServingCellSrsSetActivation :=
  (received.activationIf isAp).map fun a =>
    { servingCell := received.srsResourceSetCellId, resourceSet := received.srsResourceSetId
      activate := a }

/-- Activation or deactivation of a Semi-persistent SRS resource set by the SP/AP SRS TCI
State Indication MAC CE; nothing for an aperiodic set. -/
@[req "REQ-38321-5.18.7-003"]
def srsTciStateOfServingCell (isAp : Bool) (received : SpApSrsTciStateIndication) :
    Option ServingCellSrsSetActivation :=
  (received.activationIf isAp).map fun a =>
    { servingCell := received.srsResourceSetCellId, resourceSet := received.srsResourceSetId
      activate := a }

end FiveGLean.TS38321
