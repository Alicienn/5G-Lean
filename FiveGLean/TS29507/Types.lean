/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Basic

/-!
# TS 29.507: supported features, triggers, causes and errors (clauses 4.2.3.2 and 5.6 to 5.8)
-/

namespace FiveGLean.TS29507

open FiveGLean.Spec

/-- The optional features of the Npcf_AMPolicyControl API (table 5.8-1), in numbering order. -/
inductive Feature where
  | sliceSupport | pendingTransaction | ueAmbrAuthorization | dnnReplacementControl
  | multipleAccessTypes | wirelineWirelessConvergence | immediateReport | es3xx
  | ueSliceMbrAuthorization | amInfluence | eneNa | targetNssai | accessStratumTime
  | featureRenegotiation | netSliceRepl | rfspValidityTime | netTimeSyncStatus
  | netSliceUsageCtrl | partNetSliceSupport | slamup | ratTypeChange | chfGroup
  | afNetSliceRepl | energy
  deriving DecidableEq, Repr

/-- The features in the order of their numbers in table 5.8-1. -/
def Feature.all : List Feature :=
  [.sliceSupport, .pendingTransaction, .ueAmbrAuthorization, .dnnReplacementControl,
   .multipleAccessTypes, .wirelineWirelessConvergence, .immediateReport, .es3xx,
   .ueSliceMbrAuthorization, .amInfluence, .eneNa, .targetNssai, .accessStratumTime,
   .featureRenegotiation, .netSliceRepl, .rfspValidityTime, .netTimeSyncStatus,
   .netSliceUsageCtrl, .partNetSliceSupport, .slamup, .ratTypeChange, .chfGroup,
   .afNetSliceRepl, .energy]

/-- The number of a feature in table 5.8-1 (bit position in the `suppFeat` attribute). -/
def Feature.number (f : Feature) : Nat := Feature.all.idxOf f + 1

theorem Feature.mem_all (f : Feature) : f ∈ Feature.all := by cases f <;> decide

theorem Feature.all_nodup : Feature.all.Nodup := by decide

/-- A negotiated or advertised set of features. -/
abbrev Features := List Feature

/-- Clause 5.8: features are negotiated with the mechanism of TS 29.500 clause 6.6, that is,
the intersection of the sets of the two peers (computed by `TS29500.negotiate` on numbers). -/
@[req "REQ-29507-5.8-001"]
def negotiate (consumer pcf : Features) : Features :=
  Feature.all.filter fun f =>
    (TS29500.negotiate (consumer.map Feature.number) (pcf.map Feature.number)).contains f.number

/-- Two features depend on others (table 5.8-1). -/
def featureDependenciesOk (s : Features) : Bool :=
  (!s.contains .netTimeSyncStatus || s.contains .accessStratumTime) &&
  (!s.contains .netSliceUsageCtrl || s.contains .sliceSupport || s.contains .dnnReplacementControl)

/-- The Policy Control Request Triggers (clause 4.2.3.2, table 5.6.3.3-1). -/
inductive Trigger where
  | locCh | praCh | servAreaCh | rfspCh | allowedNssaiCh | ueAmbrCh | smfSelectCh
  | accessTypeCh | ueSliceMbrCh | nwdafDataCh | targetNssai | sliceReplaceMgmt | featReneg
  | partiallyAllowedNssaiCh | snssaisPartiallyRejectedCh | rejectedSnssaisCh | pendingNssaiCh
  | ratTypeCh | sliceReplaceOutcome | energySavIndCh
  deriving DecidableEq, Repr

/-- The wire value of a trigger. -/
def Trigger.wire : Trigger → String
  | .locCh => "LOC_CH" | .praCh => "PRA_CH" | .servAreaCh => "SERV_AREA_CH" | .rfspCh => "RFSP_CH"
  | .allowedNssaiCh => "ALLOWED_NSSAI_CH" | .ueAmbrCh => "UE_AMBR_CH"
  | .smfSelectCh => "SMF_SELECT_CH" | .accessTypeCh => "ACCESS_TYPE_CH"
  | .ueSliceMbrCh => "UE_SLICE_MBR_CH" | .nwdafDataCh => "NWDAF_DATA_CH"
  | .targetNssai => "TARGET_NSSAI" | .sliceReplaceMgmt => "SLICE_REPLACE_MGMT"
  | .featReneg => "FEAT_RENEG" | .partiallyAllowedNssaiCh => "PARTIALLY_ALLOWED_NSSAI_CH"
  | .snssaisPartiallyRejectedCh => "SNSSAIS_PARTIALLY_REJECTED_CH"
  | .rejectedSnssaisCh => "REJECTED_SNSSAIS_CH" | .pendingNssaiCh => "PENDING_NSSAI_CH"
  | .ratTypeCh => "RAT_TYPE_CH" | .sliceReplaceOutcome => "SLICE_REPLACE_OUTCOME"
  | .energySavIndCh => "ENERGY_SAV_IND_CH"

/-- All triggers. -/
@[req "REQ-29507-5.6.3.3-001"]
def Trigger.all : List Trigger :=
  [.locCh, .praCh, .servAreaCh, .rfspCh, .allowedNssaiCh, .ueAmbrCh, .smfSelectCh,
   .accessTypeCh, .ueSliceMbrCh, .nwdafDataCh, .targetNssai, .sliceReplaceMgmt, .featReneg,
   .partiallyAllowedNssaiCh, .snssaisPartiallyRejectedCh, .rejectedSnssaisCh, .pendingNssaiCh,
   .ratTypeCh, .sliceReplaceOutcome, .energySavIndCh]

theorem Trigger.mem_all (t : Trigger) : t ∈ Trigger.all := by cases t <;> decide

theorem Trigger.wire_injective : ∀ a b : Trigger, a.wire = b.wire → a = b := by
  intro a b
  cases a <;> cases b <;> decide

/-- The "Applicability" column of table 5.6.3.3-1: the features of which at least one must be
supported for the trigger to be used (empty: no feature needed). -/
def Trigger.applicability : Trigger → Features
  | .allowedNssaiCh => [.sliceSupport, .dnnReplacementControl, .netSliceRepl]
  | .ueAmbrCh => [.ueAmbrAuthorization]
  | .smfSelectCh => [.dnnReplacementControl]
  | .accessTypeCh => [.multipleAccessTypes]
  | .ueSliceMbrCh => [.ueSliceMbrAuthorization]
  | .nwdafDataCh => [.eneNa]
  | .targetNssai => [.targetNssai]
  | .sliceReplaceMgmt => [.netSliceRepl]
  | .featReneg => [.featureRenegotiation]
  | .partiallyAllowedNssaiCh => [.partNetSliceSupport, .netSliceRepl]
  | .snssaisPartiallyRejectedCh | .rejectedSnssaisCh | .pendingNssaiCh => [.partNetSliceSupport]
  | .ratTypeCh => [.ratTypeChange]
  | .sliceReplaceOutcome => [.afNetSliceRepl]
  | .energySavIndCh => [.energy]
  | _ => []

/-- Is the trigger usable with the negotiated features? -/
def Trigger.applicable (s : Features) (t : Trigger) : Bool :=
  t.applicability.isEmpty || t.applicability.any s.contains

/-- Whether the AMF reports the trigger only when the PCF subscribed to it: triggers marked with
NOTE 1 in table 5.6.3.3-1 need the subscription, those marked NOTE 2 (changes notified by the
UDM, NWDAF data and feature renegotiation) do not. The others (presence reporting, SMF
selection, slices) are provisioned by the PCF and therefore need it. -/
def Trigger.needsSubscription : Trigger → Bool
  | .servAreaCh | .rfspCh | .ueAmbrCh | .nwdafDataCh | .featReneg => false
  | _ => true

/-- `PolicyAssociationReleaseCause` (table 5.6.3.4-1). -/
inductive ReleaseCause where
  | unspecified | ueSubscription | insufficientRes
  deriving DecidableEq, Repr

/-- The wire value of a release cause. -/
@[req "REQ-29507-5.6.3.4-001"]
def ReleaseCause.wire : ReleaseCause → String
  | .unspecified => "UNSPECIFIED"
  | .ueSubscription => "UE_SUBSCRIPTION"
  | .insufficientRes => "INSUFFICIENT_RES"

/-- The application errors of tables 5.7.3-1 and 5.7.3-2. -/
inductive AppError where
  | userUnknown | errorRequestParameters | pendingTransaction | policyAssociationNotFound
  deriving DecidableEq, Repr

/-- The `cause` value of an application error. -/
def AppError.cause : AppError → String
  | .userUnknown => "USER_UNKNOWN"
  | .errorRequestParameters => "ERROR_REQUEST_PARAMETERS"
  | .pendingTransaction => "PENDING_TRANSACTION"
  | .policyAssociationNotFound => "POLICY_ASSOCIATION_NOT_FOUND"

/-- The HTTP status code of an application error. -/
def AppError.status : AppError → Nat
  | .policyAssociationNotFound => 404
  | _ => 400

/-- The application errors that the PCF may return. -/
def pcfErrors : List AppError :=
  [.userUnknown, .errorRequestParameters, .pendingTransaction, .policyAssociationNotFound]

/-- The application errors that the NF service consumer may return to a notification. -/
def consumerErrors : List AppError := [.pendingTransaction]

/-- `PENDING_TRANSACTION` applies when the feature is supported and the receiver has an ongoing
transaction on the same association that it cannot handle concurrently (TS 29.513 clause 9.2). -/
@[req "REQ-29507-5.7.3-001" "REQ-29507-5.7.3-002"]
def pendingTransactionError (s : Features) (ongoing canHandle : Bool) : Option AppError :=
  if s.contains .pendingTransaction && ongoing && !canHandle then some .pendingTransaction
  else none

theorem pendingTransaction_needs_feature (s : Features) (o c : Bool)
    (h : s.contains .pendingTransaction = false) : pendingTransactionError s o c = none := by
  unfold pendingTransactionError
  rw [h]
  rfl

#guard Feature.sliceSupport.number == 1 && Feature.partNetSliceSupport.number == 19 &&
  Feature.energy.number == 24
#guard negotiate [.energy, .es3xx, .slamup] [.es3xx, .energy] == [.es3xx, .energy]

end FiveGLean.TS29507
