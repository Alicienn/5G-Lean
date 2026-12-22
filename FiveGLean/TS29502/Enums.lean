/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502 clauses 6.1.6.3.3 to 6.1.6.3.35: enumerations

Each enumeration has its JSON string `str` and the decoder `ofString?`, with a round trip
theorem.
-/

namespace FiveGLean.TS29502.Enums

open FiveGLean.Spec

/-- `UpCnxState`, clause 6.1.6.3.3. -/
inductive UpCnxState where
  | activated | deactivated | activating | suspended
  deriving DecidableEq, Repr

namespace UpCnxState

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.3-001"]
def str : UpCnxState → String
  | .activated => "ACTIVATED"
  | .deactivated => "DEACTIVATED"
  | .activating => "ACTIVATING"
  | .suspended => "SUSPENDED"

/-- All values of the enumeration. -/
def all : List UpCnxState :=
  [.activated, .deactivated, .activating, .suspended]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option UpCnxState := all.find? fun v => v.str == s

theorem ofString?_str (v : UpCnxState) : ofString? v.str = some v := by cases v <;> rfl

end UpCnxState

/-- `HoState`, clause 6.1.6.3.4. -/
inductive HoState where
  | none | preparing | prepared | completed | cancelled
  deriving DecidableEq, Repr

namespace HoState

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.4-001"]
def str : HoState → String
  | .none => "NONE"
  | .preparing => "PREPARING"
  | .prepared => "PREPARED"
  | .completed => "COMPLETED"
  | .cancelled => "CANCELLED"

/-- All values of the enumeration. -/
def all : List HoState :=
  [.none, .preparing, .prepared, .completed, .cancelled]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option HoState := all.find? fun v => v.str == s

theorem ofString?_str (v : HoState) : ofString? v.str = some v := by cases v <;> rfl

end HoState

/-- `RequestType`, clause 6.1.6.3.5. -/
inductive RequestType where
  | initialRequest | existingPduSession | initialEmergencyRequest | existingEmergencyPduSession
  deriving DecidableEq, Repr

namespace RequestType

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.5-001"]
def str : RequestType → String
  | .initialRequest => "INITIAL_REQUEST"
  | .existingPduSession => "EXISTING_PDU_SESSION"
  | .initialEmergencyRequest => "INITIAL_EMERGENCY_REQUEST"
  | .existingEmergencyPduSession => "EXISTING_EMERGENCY_PDU_SESSION"

/-- All values of the enumeration. -/
def all : List RequestType :=
  [.initialRequest, .existingPduSession, .initialEmergencyRequest, .existingEmergencyPduSession]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option RequestType := all.find? fun v => v.str == s

theorem ofString?_str (v : RequestType) : ofString? v.str = some v := by cases v <;> rfl

end RequestType

/-- `RequestIndication`, clause 6.1.6.3.6. -/
inductive RequestIndication where
  | ueReqPduSesMod | ueReqPduSesRel | pduSesMob | nwReqPduSesAuth | nwReqPduSesMod
  | nwReqPduSesRel | ebiAssignmentReq | relDueTo5gAnRequest
  deriving DecidableEq, Repr

namespace RequestIndication

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.6-001"]
def str : RequestIndication → String
  | .ueReqPduSesMod => "UE_REQ_PDU_SES_MOD"
  | .ueReqPduSesRel => "UE_REQ_PDU_SES_REL"
  | .pduSesMob => "PDU_SES_MOB"
  | .nwReqPduSesAuth => "NW_REQ_PDU_SES_AUTH"
  | .nwReqPduSesMod => "NW_REQ_PDU_SES_MOD"
  | .nwReqPduSesRel => "NW_REQ_PDU_SES_REL"
  | .ebiAssignmentReq => "EBI_ASSIGNMENT_REQ"
  | .relDueTo5gAnRequest => "REL_DUE_TO_5G_AN_REQUEST"

/-- All values of the enumeration. -/
def all : List RequestIndication :=
  [.ueReqPduSesMod, .ueReqPduSesRel, .pduSesMob, .nwReqPduSesAuth, .nwReqPduSesMod,
  .nwReqPduSesRel, .ebiAssignmentReq, .relDueTo5gAnRequest]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option RequestIndication := all.find? fun v => v.str == s

theorem ofString?_str (v : RequestIndication) : ofString? v.str = some v := by cases v <;> rfl

end RequestIndication

/-- `NotificationCause`, clause 6.1.6.3.7. -/
inductive NotificationCause where
  | qosFulfilled | qosNotFulfilled | qosNotFulfilledDl | qosNotFulfilledUl | upSecFulfilled
  | upSecNotFulfilled
  deriving DecidableEq, Repr

namespace NotificationCause

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.7-001"]
def str : NotificationCause → String
  | .qosFulfilled => "QOS_FULFILLED"
  | .qosNotFulfilled => "QOS_NOT_FULFILLED"
  | .qosNotFulfilledDl => "QOS_NOT_FULFILLED_DL"
  | .qosNotFulfilledUl => "QOS_NOT_FULFILLED_UL"
  | .upSecFulfilled => "UP_SEC_FULFILLED"
  | .upSecNotFulfilled => "UP_SEC_NOT_FULFILLED"

/-- All values of the enumeration. -/
def all : List NotificationCause :=
  [.qosFulfilled, .qosNotFulfilled, .qosNotFulfilledDl, .qosNotFulfilledUl, .upSecFulfilled,
  .upSecNotFulfilled]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option NotificationCause := all.find? fun v => v.str == s

theorem ofString?_str (v : NotificationCause) : ofString? v.str = some v := by cases v <;> rfl

end NotificationCause

/-- `Cause`, clause 6.1.6.3.8. -/
inductive Cause where
  | relDueToHo | epsFallback | relDueToUpSec | dnnCongestion | sNssaiCongestion
  | relDueToReactivation | v5gAnNotResponding | relDueToSliceNotAvailable
  | relDueToDuplicateSessionId | pduSessionStatusMismatch | hoFailure | insufficientUpResources
  | pduSessionHandedOver | pduSessionResumed | cnAssistedRanParameterTuning | ismfContextTransfer
  | smfContextTransfer | relDueToPsToCsHo | relDueToSubscriptionChange | hoCancel
  | relDueToSliceNotAuthorized | pduSessionHandOverFailure | ddnFailureStatus
  | relDueToCpOnlyNotApplicable | notSupportedWithIsmf | changedAnchorSmf
  | changedIntermediateSmf | targetDnaiNotification | relDueToVplmnQosFailure
  | relDueToSmfNotSupportPsetr | relDueToSnpnSnpnMobility | relDueToNoHrAgreement
  | relDueToSnssaiDenied | relDueToDnnDenied | relDueToPdutypeDenied | relDueToSscDenied
  | relDueToSubscriptionDenied | relDueToDnnNotSupported | relDueToPdutypeNotSupported
  | relDueToSscNotSupported | relDueToInsufficientResourcesSlice
  | relDueToInsufficientResourcesSliceDnn | relDueToDnnCongestion | relDueToSNssaiCongestion
  | relDueToPeerNotResponding | relDueToNetworkFailure | relDueToUpfNotResponding
  | relDueToNoEps5gsContinuity | relDueToNotSupportedWithIsmf | relDueToExceededUeSliceDataRate
  | relDueToExceededSliceDataRate | relDueToContextNotFound | relDueToUnspecifiedReason
  | relDueToMobAccessRestrictions | relDueToSliceInactivity | relDueToNsiNotAvailable
  | relDueToMbsrNotAuthorized | deactDueToUeOutOfSliceSupportArea | rejectDueToN1SmError
  | relDueToDuplicateSessionEpdg | relDueToAfRequestedSliceReplacement
  deriving DecidableEq, Repr

namespace Cause

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.8-001"]
def str : Cause → String
  | .relDueToHo => "REL_DUE_TO_HO"
  | .epsFallback => "EPS_FALLBACK"
  | .relDueToUpSec => "REL_DUE_TO_UP_SEC"
  | .dnnCongestion => "DNN_CONGESTION"
  | .sNssaiCongestion => "S_NSSAI_CONGESTION"
  | .relDueToReactivation => "REL_DUE_TO_REACTIVATION"
  | .v5gAnNotResponding => "5G_AN_NOT_RESPONDING"
  | .relDueToSliceNotAvailable => "REL_DUE_TO_SLICE_NOT_AVAILABLE"
  | .relDueToDuplicateSessionId => "REL_DUE_TO_DUPLICATE_SESSION_ID"
  | .pduSessionStatusMismatch => "PDU_SESSION_STATUS_MISMATCH"
  | .hoFailure => "HO_FAILURE"
  | .insufficientUpResources => "INSUFFICIENT_UP_RESOURCES"
  | .pduSessionHandedOver => "PDU_SESSION_HANDED_OVER"
  | .pduSessionResumed => "PDU_SESSION_RESUMED"
  | .cnAssistedRanParameterTuning => "CN_ASSISTED_RAN_PARAMETER_TUNING"
  | .ismfContextTransfer => "ISMF_CONTEXT_TRANSFER"
  | .smfContextTransfer => "SMF_CONTEXT_TRANSFER"
  | .relDueToPsToCsHo => "REL_DUE_TO_PS_TO_CS_HO"
  | .relDueToSubscriptionChange => "REL_DUE_TO_SUBSCRIPTION_CHANGE"
  | .hoCancel => "HO_CANCEL"
  | .relDueToSliceNotAuthorized => "REL_DUE_TO_SLICE_NOT_AUTHORIZED"
  | .pduSessionHandOverFailure => "PDU_SESSION_HAND_OVER_FAILURE"
  | .ddnFailureStatus => "DDN_FAILURE_STATUS"
  | .relDueToCpOnlyNotApplicable => "REL_DUE_TO_CP_ONLY_NOT_APPLICABLE"
  | .notSupportedWithIsmf => "NOT_SUPPORTED_WITH_ISMF"
  | .changedAnchorSmf => "CHANGED_ANCHOR_SMF"
  | .changedIntermediateSmf => "CHANGED_INTERMEDIATE_SMF"
  | .targetDnaiNotification => "TARGET_DNAI_NOTIFICATION"
  | .relDueToVplmnQosFailure => "REL_DUE_TO_VPLMN_QOS_FAILURE"
  | .relDueToSmfNotSupportPsetr => "REL_DUE_TO_SMF_NOT_SUPPORT_PSETR"
  | .relDueToSnpnSnpnMobility => "REL_DUE_TO_SNPN_SNPN_MOBILITY"
  | .relDueToNoHrAgreement => "REL_DUE_TO_NO_HR_AGREEMENT"
  | .relDueToSnssaiDenied => "REL_DUE_TO_SNSSAI_DENIED"
  | .relDueToDnnDenied => "REL_DUE_TO_DNN_DENIED"
  | .relDueToPdutypeDenied => "REL_DUE_TO_PDUTYPE_DENIED"
  | .relDueToSscDenied => "REL_DUE_TO_SSC_DENIED"
  | .relDueToSubscriptionDenied => "REL_DUE_TO_SUBSCRIPTION_DENIED"
  | .relDueToDnnNotSupported => "REL_DUE_TO_DNN_NOT_SUPPORTED"
  | .relDueToPdutypeNotSupported => "REL_DUE_TO_PDUTYPE_NOT_SUPPORTED"
  | .relDueToSscNotSupported => "REL_DUE_TO_SSC_NOT_SUPPORTED"
  | .relDueToInsufficientResourcesSlice => "REL_DUE_TO_INSUFFICIENT_RESOURCES_SLICE"
  | .relDueToInsufficientResourcesSliceDnn => "REL_DUE_TO_INSUFFICIENT_RESOURCES_SLICE_DNN"
  | .relDueToDnnCongestion => "REL_DUE_TO_DNN_CONGESTION"
  | .relDueToSNssaiCongestion => "REL_DUE_TO_S_NSSAI_CONGESTION"
  | .relDueToPeerNotResponding => "REL_DUE_TO_PEER_NOT_RESPONDING"
  | .relDueToNetworkFailure => "REL_DUE_TO_NETWORK_FAILURE"
  | .relDueToUpfNotResponding => "REL_DUE_TO_UPF_NOT_RESPONDING"
  | .relDueToNoEps5gsContinuity => "REL_DUE_TO_NO_EPS_5GS_CONTINUITY"
  | .relDueToNotSupportedWithIsmf => "REL_DUE_TO_NOT_SUPPORTED_WITH_ISMF"
  | .relDueToExceededUeSliceDataRate => "REL_DUE_TO_EXCEEDED_UE_SLICE_DATA_RATE"
  | .relDueToExceededSliceDataRate => "REL_DUE_TO_EXCEEDED_SLICE_DATA_RATE"
  | .relDueToContextNotFound => "REL_DUE_TO_CONTEXT_NOT_FOUND"
  | .relDueToUnspecifiedReason => "REL_DUE_TO_UNSPECIFIED_REASON"
  | .relDueToMobAccessRestrictions => "REL_DUE_TO_MOB_ACCESS_RESTRICTIONS"
  | .relDueToSliceInactivity => "REL_DUE_TO_SLICE_INACTIVITY"
  | .relDueToNsiNotAvailable => "REL_DUE_TO_NSI_NOT_AVAILABLE"
  | .relDueToMbsrNotAuthorized => "REL_DUE_TO_MBSR_NOT_AUTHORIZED"
  | .deactDueToUeOutOfSliceSupportArea => "DEACT_DUE_TO_UE_OUT_OF_SLICE_SUPPORT_AREA"
  | .rejectDueToN1SmError => "REJECT_DUE_TO_N1_SM_ERROR"
  | .relDueToDuplicateSessionEpdg => "REL_DUE_TO_DUPLICATE_SESSION_EPDG"
  | .relDueToAfRequestedSliceReplacement => "REL_DUE_TO_AF_REQUESTED_SLICE_REPLACEMENT"

/-- All values of the enumeration. -/
def all : List Cause :=
  [.relDueToHo, .epsFallback, .relDueToUpSec, .dnnCongestion, .sNssaiCongestion,
  .relDueToReactivation, .v5gAnNotResponding, .relDueToSliceNotAvailable,
  .relDueToDuplicateSessionId, .pduSessionStatusMismatch, .hoFailure, .insufficientUpResources,
  .pduSessionHandedOver, .pduSessionResumed, .cnAssistedRanParameterTuning, .ismfContextTransfer,
  .smfContextTransfer, .relDueToPsToCsHo, .relDueToSubscriptionChange, .hoCancel,
  .relDueToSliceNotAuthorized, .pduSessionHandOverFailure, .ddnFailureStatus,
  .relDueToCpOnlyNotApplicable, .notSupportedWithIsmf, .changedAnchorSmf,
  .changedIntermediateSmf, .targetDnaiNotification, .relDueToVplmnQosFailure,
  .relDueToSmfNotSupportPsetr, .relDueToSnpnSnpnMobility, .relDueToNoHrAgreement,
  .relDueToSnssaiDenied, .relDueToDnnDenied, .relDueToPdutypeDenied, .relDueToSscDenied,
  .relDueToSubscriptionDenied, .relDueToDnnNotSupported, .relDueToPdutypeNotSupported,
  .relDueToSscNotSupported, .relDueToInsufficientResourcesSlice,
  .relDueToInsufficientResourcesSliceDnn, .relDueToDnnCongestion, .relDueToSNssaiCongestion,
  .relDueToPeerNotResponding, .relDueToNetworkFailure, .relDueToUpfNotResponding,
  .relDueToNoEps5gsContinuity, .relDueToNotSupportedWithIsmf, .relDueToExceededUeSliceDataRate,
  .relDueToExceededSliceDataRate, .relDueToContextNotFound, .relDueToUnspecifiedReason,
  .relDueToMobAccessRestrictions, .relDueToSliceInactivity, .relDueToNsiNotAvailable,
  .relDueToMbsrNotAuthorized, .deactDueToUeOutOfSliceSupportArea, .rejectDueToN1SmError,
  .relDueToDuplicateSessionEpdg, .relDueToAfRequestedSliceReplacement]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option Cause := all.find? fun v => v.str == s

theorem ofString?_str (v : Cause) : ofString? v.str = some v := by cases v <;> rfl

end Cause

/-- `ResourceStatus`, clause 6.1.6.3.9. -/
inductive ResourceStatus where
  | released | unchanged | transferred | updated | altAnchorSmf
  deriving DecidableEq, Repr

namespace ResourceStatus

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.9-001"]
def str : ResourceStatus → String
  | .released => "RELEASED"
  | .unchanged => "UNCHANGED"
  | .transferred => "TRANSFERRED"
  | .updated => "UPDATED"
  | .altAnchorSmf => "ALT_ANCHOR_SMF"

/-- All values of the enumeration. -/
def all : List ResourceStatus :=
  [.released, .unchanged, .transferred, .updated, .altAnchorSmf]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option ResourceStatus := all.find? fun v => v.str == s

theorem ofString?_str (v : ResourceStatus) : ofString? v.str = some v := by cases v <;> rfl

end ResourceStatus

/-- `DnnSelectionMode`, clause 6.1.6.3.10. -/
inductive DnnSelectionMode where
  | verified | ueDnnNotVerified | nwDnnNotVerified
  deriving DecidableEq, Repr

namespace DnnSelectionMode

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.10-001"]
def str : DnnSelectionMode → String
  | .verified => "VERIFIED"
  | .ueDnnNotVerified => "UE_DNN_NOT_VERIFIED"
  | .nwDnnNotVerified => "NW_DNN_NOT_VERIFIED"

/-- All values of the enumeration. -/
def all : List DnnSelectionMode :=
  [.verified, .ueDnnNotVerified, .nwDnnNotVerified]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option DnnSelectionMode := all.find? fun v => v.str == s

theorem ofString?_str (v : DnnSelectionMode) : ofString? v.str = some v := by cases v <;> rfl

end DnnSelectionMode

/-- `EpsInterworkingIndication`, clause 6.1.6.3.11. -/
inductive EpsInterworkingIndication where
  | none | withN26 | withoutN26 | iwkNon3gpp
  deriving DecidableEq, Repr

namespace EpsInterworkingIndication

/-- The JSON string of the value. -/
def str : EpsInterworkingIndication → String
  | .none => "NONE"
  | .withN26 => "WITH_N26"
  | .withoutN26 => "WITHOUT_N26"
  | .iwkNon3gpp => "IWK_NON_3GPP"

/-- All values of the enumeration. -/
def all : List EpsInterworkingIndication :=
  [.none, .withN26, .withoutN26, .iwkNon3gpp]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option EpsInterworkingIndication := all.find? fun v => v.str == s

theorem ofString?_str (v : EpsInterworkingIndication) : ofString? v.str = some v :=
  by cases v <;> rfl

end EpsInterworkingIndication

/-- `N2SmInfoType`, clause 6.1.6.3.12. -/
inductive N2SmInfoType where
  | pduResSetupReq | pduResSetupRsp | pduResSetupFail | pduResRelCmd | pduResRelRsp
  | pduResModReq | pduResModRsp | pduResModFail | pduResNty | pduResNtyRel | pduResModInd
  | pduResModCfm | pathSwitchReq | pathSwitchSetupFail | pathSwitchReqAck | pathSwitchReqFail
  | handoverRequired | handoverCmd | handoverPrepFail | handoverReqAck | handoverResAllocFail
  | secondaryRatUsage | pduResModIndFail | ueContextResumeReq | ueContextResumeRsp
  | ueContextSuspendReq
  deriving DecidableEq, Repr

namespace N2SmInfoType

/-- The JSON string of the value. -/
def str : N2SmInfoType → String
  | .pduResSetupReq => "PDU_RES_SETUP_REQ"
  | .pduResSetupRsp => "PDU_RES_SETUP_RSP"
  | .pduResSetupFail => "PDU_RES_SETUP_FAIL"
  | .pduResRelCmd => "PDU_RES_REL_CMD"
  | .pduResRelRsp => "PDU_RES_REL_RSP"
  | .pduResModReq => "PDU_RES_MOD_REQ"
  | .pduResModRsp => "PDU_RES_MOD_RSP"
  | .pduResModFail => "PDU_RES_MOD_FAIL"
  | .pduResNty => "PDU_RES_NTY"
  | .pduResNtyRel => "PDU_RES_NTY_REL"
  | .pduResModInd => "PDU_RES_MOD_IND"
  | .pduResModCfm => "PDU_RES_MOD_CFM"
  | .pathSwitchReq => "PATH_SWITCH_REQ"
  | .pathSwitchSetupFail => "PATH_SWITCH_SETUP_FAIL"
  | .pathSwitchReqAck => "PATH_SWITCH_REQ_ACK"
  | .pathSwitchReqFail => "PATH_SWITCH_REQ_FAIL"
  | .handoverRequired => "HANDOVER_REQUIRED"
  | .handoverCmd => "HANDOVER_CMD"
  | .handoverPrepFail => "HANDOVER_PREP_FAIL"
  | .handoverReqAck => "HANDOVER_REQ_ACK"
  | .handoverResAllocFail => "HANDOVER_RES_ALLOC_FAIL"
  | .secondaryRatUsage => "SECONDARY_RAT_USAGE"
  | .pduResModIndFail => "PDU_RES_MOD_IND_FAIL"
  | .ueContextResumeReq => "UE_CONTEXT_RESUME_REQ"
  | .ueContextResumeRsp => "UE_CONTEXT_RESUME_RSP"
  | .ueContextSuspendReq => "UE_CONTEXT_SUSPEND_REQ"

/-- All values of the enumeration. -/
def all : List N2SmInfoType :=
  [.pduResSetupReq, .pduResSetupRsp, .pduResSetupFail, .pduResRelCmd, .pduResRelRsp,
  .pduResModReq, .pduResModRsp, .pduResModFail, .pduResNty, .pduResNtyRel, .pduResModInd,
  .pduResModCfm, .pathSwitchReq, .pathSwitchSetupFail, .pathSwitchReqAck, .pathSwitchReqFail,
  .handoverRequired, .handoverCmd, .handoverPrepFail, .handoverReqAck, .handoverResAllocFail,
  .secondaryRatUsage, .pduResModIndFail, .ueContextResumeReq, .ueContextResumeRsp,
  .ueContextSuspendReq]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option N2SmInfoType := all.find? fun v => v.str == s

theorem ofString?_str (v : N2SmInfoType) : ofString? v.str = some v := by cases v <;> rfl

end N2SmInfoType

/-- `MaxIntegrityProtectedDataRate`, clause 6.1.6.3.13. -/
inductive MaxIntegrityProtectedDataRate where
  | v64Kbps | maxUeRate
  deriving DecidableEq, Repr

namespace MaxIntegrityProtectedDataRate

/-- The JSON string of the value. -/
def str : MaxIntegrityProtectedDataRate → String
  | .v64Kbps => "64_KBPS"
  | .maxUeRate => "MAX_UE_RATE"

/-- All values of the enumeration. -/
def all : List MaxIntegrityProtectedDataRate :=
  [.v64Kbps, .maxUeRate]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option MaxIntegrityProtectedDataRate := all.find? fun v => v.str == s

theorem ofString?_str (v : MaxIntegrityProtectedDataRate) : ofString? v.str = some v :=
  by cases v <;> rfl

end MaxIntegrityProtectedDataRate

/-- `MaReleaseIndication`, clause 6.1.6.3.14. -/
inductive MaReleaseIndication where
  | relMapduOver3gpp | relMapduOverN3gpp
  deriving DecidableEq, Repr

namespace MaReleaseIndication

/-- The JSON string of the value. -/
def str : MaReleaseIndication → String
  | .relMapduOver3gpp => "REL_MAPDU_OVER_3GPP"
  | .relMapduOverN3gpp => "REL_MAPDU_OVER_N3GPP"

/-- All values of the enumeration. -/
def all : List MaReleaseIndication :=
  [.relMapduOver3gpp, .relMapduOverN3gpp]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option MaReleaseIndication := all.find? fun v => v.str == s

theorem ofString?_str (v : MaReleaseIndication) : ofString? v.str = some v := by cases v <;> rfl

end MaReleaseIndication

/-- `SmContextType`, clause 6.1.6.3.15. -/
inductive SmContextType where
  | epsPdnConnection | smContext | afCoordinationInfo
  deriving DecidableEq, Repr

namespace SmContextType

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.15-001"]
def str : SmContextType → String
  | .epsPdnConnection => "EPS_PDN_CONNECTION"
  | .smContext => "SM_CONTEXT"
  | .afCoordinationInfo => "AF_COORDINATION_INFO"

/-- All values of the enumeration. -/
def all : List SmContextType :=
  [.epsPdnConnection, .smContext, .afCoordinationInfo]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option SmContextType := all.find? fun v => v.str == s

theorem ofString?_str (v : SmContextType) : ofString? v.str = some v := by cases v <;> rfl

end SmContextType

/-- `PsaIndication`, clause 6.1.6.3.16. -/
inductive PsaIndication where
  | psaInserted | psaRemoved | psaInsertedOnly | psaRemovedOnly
  deriving DecidableEq, Repr

namespace PsaIndication

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.16-001"]
def str : PsaIndication → String
  | .psaInserted => "PSA_INSERTED"
  | .psaRemoved => "PSA_REMOVED"
  | .psaInsertedOnly => "PSA_INSERTED_ONLY"
  | .psaRemovedOnly => "PSA_REMOVED_ONLY"

/-- All values of the enumeration. -/
def all : List PsaIndication :=
  [.psaInserted, .psaRemoved, .psaInsertedOnly, .psaRemovedOnly]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option PsaIndication := all.find? fun v => v.str == s

theorem ofString?_str (v : PsaIndication) : ofString? v.str = some v := by cases v <;> rfl

end PsaIndication

/-- `N4MessageType`, clause 6.1.6.3.17. -/
inductive N4MessageType where
  | pfcpSesEstReq | pfcpSesEstRsp | pfcpSesModReq | pfcpSesModRsp | pfcpSesDelReq | pfcpSesDelRsp
  | pfcpSesRepReq | pfcpSesRepRsp
  deriving DecidableEq, Repr

namespace N4MessageType

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.17-001"]
def str : N4MessageType → String
  | .pfcpSesEstReq => "PFCP_SES_EST_REQ"
  | .pfcpSesEstRsp => "PFCP_SES_EST_RSP"
  | .pfcpSesModReq => "PFCP_SES_MOD_REQ"
  | .pfcpSesModRsp => "PFCP_SES_MOD_RSP"
  | .pfcpSesDelReq => "PFCP_SES_DEL_REQ"
  | .pfcpSesDelRsp => "PFCP_SES_DEL_RSP"
  | .pfcpSesRepReq => "PFCP_SES_REP_REQ"
  | .pfcpSesRepRsp => "PFCP_SES_REP_RSP"

/-- All values of the enumeration. -/
def all : List N4MessageType :=
  [.pfcpSesEstReq, .pfcpSesEstRsp, .pfcpSesModReq, .pfcpSesModRsp, .pfcpSesDelReq,
  .pfcpSesDelRsp, .pfcpSesRepReq, .pfcpSesRepRsp]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option N4MessageType := all.find? fun v => v.str == s

theorem ofString?_str (v : N4MessageType) : ofString? v.str = some v := by cases v <;> rfl

end N4MessageType

/-- `QosFlowAccessType`, clause 6.1.6.3.18. -/
inductive QosFlowAccessType where
  | v3gpp | non3gpp | v3gppAndNon3gpp
  deriving DecidableEq, Repr

namespace QosFlowAccessType

/-- The JSON string of the value. -/
def str : QosFlowAccessType → String
  | .v3gpp => "3GPP"
  | .non3gpp => "NON_3GPP"
  | .v3gppAndNon3gpp => "3GPP_AND_NON_3GPP"

/-- All values of the enumeration. -/
def all : List QosFlowAccessType :=
  [.v3gpp, .non3gpp, .v3gppAndNon3gpp]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option QosFlowAccessType := all.find? fun v => v.str == s

theorem ofString?_str (v : QosFlowAccessType) : ofString? v.str = some v := by cases v <;> rfl

end QosFlowAccessType

/-- `UnavailableAccessIndication`, clause 6.1.6.3.19. -/
inductive UnavailableAccessIndication where
  | v3gaUnavailable | n3gaUnavailable
  deriving DecidableEq, Repr

namespace UnavailableAccessIndication

/-- The JSON string of the value. -/
def str : UnavailableAccessIndication → String
  | .v3gaUnavailable => "3GA_UNAVAILABLE"
  | .n3gaUnavailable => "N3GA_UNAVAILABLE"

/-- All values of the enumeration. -/
def all : List UnavailableAccessIndication :=
  [.v3gaUnavailable, .n3gaUnavailable]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option UnavailableAccessIndication := all.find? fun v => v.str == s

theorem ofString?_str (v : UnavailableAccessIndication) : ofString? v.str = some v :=
  by cases v <;> rfl

end UnavailableAccessIndication

/-- `ProtectionResult`, clause 6.1.6.3.20. -/
inductive ProtectionResult where
  | performed | notPerformed
  deriving DecidableEq, Repr

namespace ProtectionResult

/-- The JSON string of the value. -/
def str : ProtectionResult → String
  | .performed => "PERFORMED"
  | .notPerformed => "NOT_PERFORMED"

/-- All values of the enumeration. -/
def all : List ProtectionResult :=
  [.performed, .notPerformed]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option ProtectionResult := all.find? fun v => v.str == s

theorem ofString?_str (v : ProtectionResult) : ofString? v.str = some v := by cases v <;> rfl

end ProtectionResult

/-- `QosMonitoringReq`, clause 6.1.6.3.21. -/
inductive QosMonitoringReq where
  | ul | dl | both | none
  deriving DecidableEq, Repr

namespace QosMonitoringReq

/-- The JSON string of the value. -/
def str : QosMonitoringReq → String
  | .ul => "UL"
  | .dl => "DL"
  | .both => "BOTH"
  | .none => "NONE"

/-- All values of the enumeration. -/
def all : List QosMonitoringReq :=
  [.ul, .dl, .both, .none]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option QosMonitoringReq := all.find? fun v => v.str == s

theorem ofString?_str (v : QosMonitoringReq) : ofString? v.str = some v := by cases v <;> rfl

end QosMonitoringReq

/-- `Rsn`, clause 6.1.6.3.22. -/
inductive Rsn where
  | v1 | v2 | none
  deriving DecidableEq, Repr

namespace Rsn

/-- The JSON string of the value. -/
def str : Rsn → String
  | .v1 => "V1"
  | .v2 => "V2"
  | .none => "NONE"

/-- All values of the enumeration. -/
def all : List Rsn :=
  [.v1, .v2, .none]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option Rsn := all.find? fun v => v.str == s

theorem ofString?_str (v : Rsn) : ofString? v.str = some v := by cases v <;> rfl

end Rsn

/-- `SmfSelectionType`, clause 6.1.6.3.23. -/
inductive SmfSelectionType where
  | currentPduSession | nextPduSession
  deriving DecidableEq, Repr

namespace SmfSelectionType

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.23-001"]
def str : SmfSelectionType → String
  | .currentPduSession => "CURRENT_PDU_SESSION"
  | .nextPduSession => "NEXT_PDU_SESSION"

/-- All values of the enumeration. -/
def all : List SmfSelectionType :=
  [.currentPduSession, .nextPduSession]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option SmfSelectionType := all.find? fun v => v.str == s

theorem ofString?_str (v : SmfSelectionType) : ofString? v.str = some v := by cases v <;> rfl

end SmfSelectionType

/-- `PduSessionContextType`, clause 6.1.6.3.24. -/
inductive PduSessionContextType where
  | afCoordinationInfo
  deriving DecidableEq, Repr

namespace PduSessionContextType

/-- The JSON string of the value. -/
@[req "REQ-29502-6.1.6.3.24-001"]
def str : PduSessionContextType → String
  | .afCoordinationInfo => "AF_COORDINATION_INFO"

/-- All values of the enumeration. -/
def all : List PduSessionContextType :=
  [.afCoordinationInfo]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option PduSessionContextType := all.find? fun v => v.str == s

theorem ofString?_str (v : PduSessionContextType) : ofString? v.str = some v := by cases v <;> rfl

end PduSessionContextType

/-- `PendingUpdateInfo`, clause 6.1.6.3.25. -/
inductive PendingUpdateInfo where
  | ueLocation | timezone | accessType | ratType | amfId
  deriving DecidableEq, Repr

namespace PendingUpdateInfo

/-- The JSON string of the value. -/
def str : PendingUpdateInfo → String
  | .ueLocation => "UE_LOCATION"
  | .timezone => "TIMEZONE"
  | .accessType => "ACCESS_TYPE"
  | .ratType => "RAT_TYPE"
  | .amfId => "AMF_ID"

/-- All values of the enumeration. -/
def all : List PendingUpdateInfo :=
  [.ueLocation, .timezone, .accessType, .ratType, .amfId]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option PendingUpdateInfo := all.find? fun v => v.str == s

theorem ofString?_str (v : PendingUpdateInfo) : ofString? v.str = some v := by cases v <;> rfl

end PendingUpdateInfo

/-- `EstablishmentRejectionCause`, clause 6.1.6.3.26. -/
inductive EstablishmentRejectionCause where
  | operatorDeterminedBarring
  deriving DecidableEq, Repr

namespace EstablishmentRejectionCause

/-- The JSON string of the value. -/
def str : EstablishmentRejectionCause → String
  | .operatorDeterminedBarring => "OPERATOR_DETERMINED_BARRING"

/-- All values of the enumeration. -/
def all : List EstablishmentRejectionCause :=
  [.operatorDeterminedBarring]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option EstablishmentRejectionCause := all.find? fun v => v.str == s

theorem ofString?_str (v : EstablishmentRejectionCause) : ofString? v.str = some v :=
  by cases v <;> rfl

end EstablishmentRejectionCause

/-- `EcnMarkingReq`, clause 6.1.6.3.27. -/
inductive EcnMarkingReq where
  | ul | dl | both | stop
  deriving DecidableEq, Repr

namespace EcnMarkingReq

/-- The JSON string of the value. -/
def str : EcnMarkingReq → String
  | .ul => "UL"
  | .dl => "DL"
  | .both => "BOTH"
  | .stop => "STOP"

/-- All values of the enumeration. -/
def all : List EcnMarkingReq :=
  [.ul, .dl, .both, .stop]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option EcnMarkingReq := all.find? fun v => v.str == s

theorem ofString?_str (v : EcnMarkingReq) : ofString? v.str = some v := by cases v <;> rfl

end EcnMarkingReq

/-- `CongestionInfoReq`, clause 6.1.6.3.28. -/
inductive CongestionInfoReq where
  | ul | dl | both | stop
  deriving DecidableEq, Repr

namespace CongestionInfoReq

/-- The JSON string of the value. -/
def str : CongestionInfoReq → String
  | .ul => "UL"
  | .dl => "DL"
  | .both => "BOTH"
  | .stop => "STOP"

/-- All values of the enumeration. -/
def all : List CongestionInfoReq :=
  [.ul, .dl, .both, .stop]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option CongestionInfoReq := all.find? fun v => v.str == s

theorem ofString?_str (v : CongestionInfoReq) : ofString? v.str = some v := by cases v <;> rfl

end CongestionInfoReq

/-- `ActivationStatus`, clause 6.1.6.3.29. -/
inductive ActivationStatus where
  | active | notActive
  deriving DecidableEq, Repr

namespace ActivationStatus

/-- The JSON string of the value. -/
def str : ActivationStatus → String
  | .active => "ACTIVE"
  | .notActive => "NOT_ACTIVE"

/-- All values of the enumeration. -/
def all : List ActivationStatus :=
  [.active, .notActive]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option ActivationStatus := all.find? fun v => v.str == s

theorem ofString?_str (v : ActivationStatus) : ofString? v.str = some v := by cases v <;> rfl

end ActivationStatus

/-- `QosMonitoringPdSupported`, clause 6.1.6.3.30. -/
inductive QosMonitoringPdSupported where
  | supported | notSupported | unknown
  deriving DecidableEq, Repr

namespace QosMonitoringPdSupported

/-- The JSON string of the value. -/
def str : QosMonitoringPdSupported → String
  | .supported => "SUPPORTED"
  | .notSupported => "NOT_SUPPORTED"
  | .unknown => "UNKNOWN"

/-- All values of the enumeration. -/
def all : List QosMonitoringPdSupported :=
  [.supported, .notSupported, .unknown]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option QosMonitoringPdSupported := all.find? fun v => v.str == s

theorem ofString?_str (v : QosMonitoringPdSupported) : ofString? v.str = some v :=
  by cases v <;> rfl

end QosMonitoringPdSupported

/-- `QosMonitoringCongestionSupported`, clause 6.1.6.3.31. -/
inductive QosMonitoringCongestionSupported where
  | supported | notSupported | unknown
  deriving DecidableEq, Repr

namespace QosMonitoringCongestionSupported

/-- The JSON string of the value. -/
def str : QosMonitoringCongestionSupported → String
  | .supported => "SUPPORTED"
  | .notSupported => "NOT_SUPPORTED"
  | .unknown => "UNKNOWN"

/-- All values of the enumeration. -/
def all : List QosMonitoringCongestionSupported :=
  [.supported, .notSupported, .unknown]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option QosMonitoringCongestionSupported :=
  all.find? fun v => v.str == s

theorem ofString?_str (v : QosMonitoringCongestionSupported) : ofString? v.str = some v :=
  by cases v <;> rfl

end QosMonitoringCongestionSupported

/-- `AvailableBitrateRequest`, clause 6.1.6.3.32. -/
inductive AvailableBitrateRequest where
  | ul | dl | both | stop
  deriving DecidableEq, Repr

namespace AvailableBitrateRequest

/-- The JSON string of the value. -/
def str : AvailableBitrateRequest → String
  | .ul => "UL"
  | .dl => "DL"
  | .both => "BOTH"
  | .stop => "STOP"

/-- All values of the enumeration. -/
def all : List AvailableBitrateRequest :=
  [.ul, .dl, .both, .stop]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option AvailableBitrateRequest := all.find? fun v => v.str == s

theorem ofString?_str (v : AvailableBitrateRequest) : ofString? v.str = some v := by cases v <;> rfl

end AvailableBitrateRequest

/-- `AvailBitRateMonSupported`, clause 6.1.6.3.33. -/
inductive AvailBitRateMonSupported where
  | supported | notSupported | unknown
  deriving DecidableEq, Repr

namespace AvailBitRateMonSupported

/-- The JSON string of the value. -/
def str : AvailBitRateMonSupported → String
  | .supported => "SUPPORTED"
  | .notSupported => "NOT_SUPPORTED"
  | .unknown => "UNKNOWN"

/-- All values of the enumeration. -/
def all : List AvailBitRateMonSupported :=
  [.supported, .notSupported, .unknown]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option AvailBitRateMonSupported := all.find? fun v => v.str == s

theorem ofString?_str (v : AvailBitRateMonSupported) : ofString? v.str = some v :=
  by cases v <;> rfl

end AvailBitRateMonSupported

/-- `UliChangeGranularity`, clause 6.1.6.3.34. -/
inductive UliChangeGranularity where
  | gnb | tai
  deriving DecidableEq, Repr

namespace UliChangeGranularity

/-- The JSON string of the value. -/
def str : UliChangeGranularity → String
  | .gnb => "GNB"
  | .tai => "TAI"

/-- All values of the enumeration. -/
def all : List UliChangeGranularity :=
  [.gnb, .tai]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option UliChangeGranularity := all.find? fun v => v.str == s

theorem ofString?_str (v : UliChangeGranularity) : ofString? v.str = some v := by cases v <;> rfl

end UliChangeGranularity

/-- `QosMonitoringPdMethod`, clause 6.1.6.3.35. -/
inductive QosMonitoringPdMethod where
  | usingTimestamp | usingGtpUPath
  deriving DecidableEq, Repr

namespace QosMonitoringPdMethod

/-- The JSON string of the value. -/
def str : QosMonitoringPdMethod → String
  | .usingTimestamp => "USING_TIMESTAMP"
  | .usingGtpUPath => "USING_GTP_U_PATH"

/-- All values of the enumeration. -/
def all : List QosMonitoringPdMethod :=
  [.usingTimestamp, .usingGtpUPath]

/-- Decode a JSON string. -/
def ofString? (s : String) : Option QosMonitoringPdMethod := all.find? fun v => v.str == s

theorem ofString?_str (v : QosMonitoringPdMethod) : ofString? v.str = some v := by cases v <;> rfl

end QosMonitoringPdMethod

/-- The causes that transfer a context between two SMFs or I-SMFs. -/
@[req "REQ-29502-6.1.6.3.8-002" "REQ-29502-6.1.6.3.8-003"]
def Cause.isContextTransfer (c : Cause) : Bool :=
  c == .ismfContextTransfer || c == .smfContextTransfer

/-- A `TRANSFERRED` resource status means the SM context moved. -/
@[req "REQ-29502-6.1.6.3.9-002"]
def ResourceStatus.contextMoved (s : ResourceStatus) : Bool := s == .transferred

/-- Whether the PDU session may move to EPS or EPC/ePDG. -/
@[req "REQ-29502-6.1.6.3.11-001" "REQ-29502-6.1.6.3.11-003" "REQ-29502-6.1.6.3.11-005"]
def EpsInterworkingIndication.mayMoveToEps : EpsInterworkingIndication → Bool
  | .none => false
  | _ => true

/-- The cases that `WITH_N26` and `WITHOUT_N26` may correspond to: a session with 3GPP access,
or an MA session with non-3GPP access for a UE registered to the same PLMN over both accesses. -/
@[req "REQ-29502-6.1.6.3.11-002" "REQ-29502-6.1.6.3.11-004"]
def EpsInterworkingIndication.mayCorrespond (has3gppAccess maNon3gppSamePlmnBoth : Bool) :
    Bool := has3gppAccess || maNon3gppSamePlmnBoth

/-- `NONE` stops the ongoing UL and DL delay measurements. -/
@[req "REQ-29502-6.1.6.3.21-001"]
def QosMonitoringReq.stopsMeasurement (r : QosMonitoringReq) : Bool := r == .none

#guard Cause.ofString? "EPS_FALLBACK" == some .epsFallback
#guard Cause.ofString? "NOPE" == none
#guard QosFlowAccessType.ofString? "3GPP" == some .v3gpp

end FiveGLean.TS29502.Enums
