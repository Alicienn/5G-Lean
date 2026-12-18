/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Procedure

/-!
# PDU session management procedures (TS 38.413 clause 8.2): identifiers

`ProtocolIE-ID` values of the top-level IEs of the messages of the PDU Session
Resource Setup, Release, Modify, Notify and Modify Indication procedures, and
the cause values the procedures name. All numbers come from the ASN.1
module of TS 38.413 clause 9.4 (`asn1/38413.asn`).
-/

namespace FiveGLean.TS38413.PduSession

def idAmfUeNgapId : Nat := 10
def idCriticalityDiagnostics : Nat := 19
def idNasPdu : Nat := 38
def idRanPagingPriority : Nat := 83
def idRanUeNgapId : Nat := 85
def idUeAggregateMaximumBitRate : Nat := 110
def idUserLocationInformation : Nat := 121
def idUeSliceMaximumBitRateList : Nat := 335

-- PDU Session Resource Setup
def idSetupListSUReq : Nat := 74
def idSetupListSURes : Nat := 75
def idFailedToSetupListSURes : Nat := 58
-- PDU Session Resource Release
def idToReleaseListRelCmd : Nat := 79
def idReleasedListRelRes : Nat := 70
-- PDU Session Resource Modify
def idModifyListModReq : Nat := 64
def idModifyListModRes : Nat := 65
def idFailedToModifyListModRes : Nat := 54
-- PDU Session Resource Notify
def idNotifyList : Nat := 66
def idReleasedListNot : Nat := 67
-- PDU Session Resource Modify Indication / Confirm
def idModifyListModInd : Nat := 63
def idModifyListModCfm : Nat := 62
def idFailedToModifyListModCfm : Nat := 131

/-- Cause values (`CauseRadioNetwork` enumeration) used by the procedures. -/
def crnUnspecified : Nat := 0
def crnRadioResourcesNotAvailable : Nat := 22
def crnInvalidQosCombination : Nat := 23
def crnInteractionWithOtherProcedure : Nat := 25
def crnUnknownPduSessionId : Nat := 26
def crnUnknownQosFlowId : Nat := 27
def crnMultiplePduSessionIdInstances : Nat := 28
def crnMultipleQosFlowIdInstances : Nat := 29
def crnNgIntraSystemHandoverTriggered : Nat := 31
def crnNgInterSystemHandoverTriggered : Nat := 32
def crnXnHandoverTriggered : Nat := 33
def crnImsVoiceFallbackTriggered : Nat := 36
def crnUpIntegrityProtectionNotPossible : Nat := 37
def crnUpConfidentialityProtectionNotPossible : Nat := 38

#guard EP.pduSessionResourceModify.code == 26
#guard EP.pduSessionResourceModifyIndication.code == 27
#guard EP.pduSessionResourceRelease.code == 28
#guard EP.pduSessionResourceSetup.code == 29
#guard EP.pduSessionResourceNotify.code == 30
#guard [idSetupListSUReq, idSetupListSURes, idFailedToSetupListSURes, idToReleaseListRelCmd,
  idReleasedListRelRes, idModifyListModReq, idModifyListModRes, idFailedToModifyListModRes,
  idNotifyList, idReleasedListNot, idModifyListModInd, idModifyListModCfm,
  idFailedToModifyListModCfm] == [74, 75, 58, 79, 70, 64, 65, 54, 66, 67, 63, 62, 131]
#guard [idAmfUeNgapId, idRanUeNgapId, idNasPdu, idRanPagingPriority, idCriticalityDiagnostics,
  idUeAggregateMaximumBitRate, idUserLocationInformation, idUeSliceMaximumBitRateList]
  == [10, 85, 38, 83, 19, 110, 121, 335]
#guard [crnUnspecified, crnRadioResourcesNotAvailable, crnInvalidQosCombination,
  crnInteractionWithOtherProcedure, crnUnknownPduSessionId, crnUnknownQosFlowId,
  crnMultiplePduSessionIdInstances, crnMultipleQosFlowIdInstances,
  crnNgIntraSystemHandoverTriggered, crnNgInterSystemHandoverTriggered,
  crnXnHandoverTriggered, crnImsVoiceFallbackTriggered, crnUpIntegrityProtectionNotPossible,
  crnUpConfidentialityProtectionNotPossible]
  == [0, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 36, 37, 38]

end FiveGLean.TS38413.PduSession
