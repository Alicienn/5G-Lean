/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# NGAP interface management, paging and NAS transport: identifiers (TS 38.413)

`ProtocolIE-ID` values (clause 9.4.7, `asn1/38413.asn`) of the IEs of the
messages of clauses 8.5 to 8.8, the numeric ASN.1 values of the cause and enumeration
values that the models of this group return, and a `#guard` table that lists
every identifier next to its number in the ASN.1 module.

The name of a constant is the ASN.1 name without hyphens, each hyphen-separated word
capitalised: `id-AMF-UE-NGAP-ID` is `idAMFUENGAPID`.
-/

namespace FiveGLean.TS38413.Iface

/-- `id-UEPagingIdentity` -/
def idUEPagingIdentity : Nat := 115

/-- `id-PagingDRX` -/
def idPagingDRX : Nat := 50

/-- `id-TAIListForPaging` -/
def idTAIListForPaging : Nat := 103

/-- `id-PagingPriority` -/
def idPagingPriority : Nat := 52

/-- `id-UERadioCapabilityForPaging` -/
def idUERadioCapabilityForPaging : Nat := 118

/-- `id-PagingOrigin` -/
def idPagingOrigin : Nat := 51

/-- `id-AssistanceDataForPaging` -/
def idAssistanceDataForPaging : Nat := 11

/-- `id-NB-IoT-Paging-eDRXInfo` -/
def idNBIoTPagingEDRXInfo : Nat := 203

/-- `id-NB-IoT-PagingDRX` -/
def idNBIoTPagingDRX : Nat := 202

/-- `id-Enhanced-CoverageRestriction` -/
def idEnhancedCoverageRestriction : Nat := 205

/-- `id-WUS-Assistance-Information` -/
def idWUSAssistanceInformation : Nat := 208

/-- `id-EUTRA-PagingeDRXInformation` -/
def idEUTRAPagingeDRXInformation : Nat := 223

/-- `id-CEmodeBrestricted` -/
def idCEmodeBrestricted : Nat := 222

/-- `id-NR-PagingeDRXInformation` -/
def idNRPagingeDRXInformation : Nat := 332

/-- `id-PagingCause` -/
def idPagingCause : Nat := 342

/-- `id-PEIPSassistanceInformation` -/
def idPEIPSassistanceInformation : Nat := 344

/-- `id-LPWUSPSAssistanceInformation` -/
def idLPWUSPSAssistanceInformation : Nat := 477

/-- `id-LPWUSDisableIndication` -/
def idLPWUSDisableIndication : Nat := 495

/-- `id-RAN-UE-NGAP-ID` -/
def idRANUENGAPID : Nat := 85

/-- `id-NAS-PDU` -/
def idNASPDU : Nat := 38

/-- `id-UserLocationInformation` -/
def idUserLocationInformation : Nat := 121

/-- `id-RRCEstablishmentCause` -/
def idRRCEstablishmentCause : Nat := 90

/-- `id-FiveG-S-TMSI` -/
def idFiveGSTMSI : Nat := 26

/-- `id-AMFSetID` -/
def idAMFSetID : Nat := 3

def idIntersystemSONInformationRequest : Nat := 290

/-- `id-UEContextRequest` -/
def idUEContextRequest : Nat := 112

/-- `id-AllowedNSSAI` -/
def idAllowedNSSAI : Nat := 0

/-- `id-SourceToTarget-AMFInformationReroute` -/
def idSourceToTargetAMFInformationReroute : Nat := 171

/-- `id-SelectedPLMNIdentity` -/
def idSelectedPLMNIdentity : Nat := 174

/-- `id-IABNodeIndication` -/
def idIABNodeIndication : Nat := 201

/-- `id-CEmodeBSupport-Indicator` -/
def idCEmodeBSupportIndicator : Nat := 224

/-- `id-LTEM-Indication` -/
def idLTEMIndication : Nat := 225

/-- `id-EDT-Session` -/
def idEDTSession : Nat := 227

/-- `id-AuthenticatedIndication` -/
def idAuthenticatedIndication : Nat := 245

/-- `id-NPN-AccessInformation` -/
def idNPNAccessInformation : Nat := 259

/-- `id-RedCapIndication` -/
def idRedCapIndication : Nat := 333

/-- `id-SelectedNID` -/
def idSelectedNID : Nat := 371

/-- `id-MobileIABNodeIndication` -/
def idMobileIABNodeIndication : Nat := 402

/-- `id-Partially-Allowed-NSSAI` -/
def idPartiallyAllowedNSSAI : Nat := 414

/-- `id-ERedCapIndication` -/
def idERedCapIndication : Nat := 427

/-- `id-AUN3DeviceAccessInfo` -/
def idAUN3DeviceAccessInfo : Nat := 440

/-- `id-GUAMI` -/
def idGUAMI : Nat := 28

/-- `id-GUAMIType` -/
def idGUAMIType : Nat := 176

/-- `id-RequestedNSSAI` -/
def idRequestedNSSAI : Nat := 454

/-- `id-AMF-UE-NGAP-ID` -/
def idAMFUENGAPID : Nat := 10

/-- `id-OldAMF` -/
def idOldAMF : Nat := 48

/-- `id-RANPagingPriority` -/
def idRANPagingPriority : Nat := 83

/-- `id-MobilityRestrictionList` -/
def idMobilityRestrictionList : Nat := 36

/-- `id-IndexToRFSP` -/
def idIndexToRFSP : Nat := 31

/-- `id-UEAggregateMaximumBitRate` -/
def idUEAggregateMaximumBitRate : Nat := 110

/-- `id-SRVCCOperationPossible` -/
def idSRVCCOperationPossible : Nat := 177

/-- `id-Extended-ConnectedTime` -/
def idExtendedConnectedTime : Nat := 206

/-- `id-UE-DifferentiationInfo` -/
def idUEDifferentiationInfo : Nat := 209

/-- `id-UERadioCapability` -/
def idUERadioCapability : Nat := 117

/-- `id-UECapabilityInfoRequest` -/
def idUECapabilityInfoRequest : Nat := 228

/-- `id-EndIndication` -/
def idEndIndication : Nat := 226

/-- `id-UERadioCapabilityID` -/
def idUERadioCapabilityID : Nat := 264

/-- `id-TargetNSSAIInformation` -/
def idTargetNSSAIInformation : Nat := 334

/-- `id-MaskedIMEISV` -/
def idMaskedIMEISV : Nat := 34

/-- `id-MobileIAB-Authorized` -/
def idMobileIABAuthorized : Nat := 400

/-- `id-ExtendedOldAMF` -/
def idExtendedOldAMF : Nat := 443

/-- `id-W-AGFIdentityInformation` -/
def idWAGFIdentityInformation : Nat := 239

/-- `id-TNGFIdentityInformation` -/
def idTNGFIdentityInformation : Nat := 246

/-- `id-TWIFIdentityInformation` -/
def idTWIFIdentityInformation : Nat := 247

/-- `id-Cause` -/
def idCause : Nat := 15

/-- `id-NGAP-Message` -/
def idNGAPMessage : Nat := 42

/-- `id-GlobalRANNodeID` -/
def idGlobalRANNodeID : Nat := 27

/-- `id-RANNodeName` -/
def idRANNodeName : Nat := 82

/-- `id-SupportedTAList` -/
def idSupportedTAList : Nat := 102

/-- `id-DefaultPagingDRX` -/
def idDefaultPagingDRX : Nat := 21

/-- `id-UERetentionInformation` -/
def idUERetentionInformation : Nat := 147

/-- `id-NB-IoT-DefaultPagingDRX` -/
def idNBIoTDefaultPagingDRX : Nat := 204

/-- `id-Extended-RANNodeName` -/
def idExtendedRANNodeName : Nat := 273

/-- `id-AIoT-Support` -/
def idAIoTSupport : Nat := 475

/-- `id-AdditionalULI` -/
def idAdditionalULI : Nat := 483

/-- `id-AMFName` -/
def idAMFName : Nat := 1

/-- `id-ServedGUAMIList` -/
def idServedGUAMIList : Nat := 96

/-- `id-RelativeAMFCapacity` -/
def idRelativeAMFCapacity : Nat := 86

/-- `id-PLMNSupportList` -/
def idPLMNSupportList : Nat := 80

/-- `id-CriticalityDiagnostics` -/
def idCriticalityDiagnostics : Nat := 19

/-- `id-IAB-Supported` -/
def idIABSupported : Nat := 200

/-- `id-Extended-AMFName` -/
def idExtendedAMFName : Nat := 274

/-- `id-MobileIAB-Supported` -/
def idMobileIABSupported : Nat := 404

/-- `id-AIOTFIdentifier` -/
def idAIOTFIdentifier : Nat := 467

/-- `id-AIOTFName` -/
def idAIOTFName : Nat := 476

/-- `id-TimeToWait` -/
def idTimeToWait : Nat := 107

/-- `id-NGRAN-TNLAssociationToRemoveList` -/
def idNGRANTNLAssociationToRemoveList : Nat := 167

/-- `id-AMF-TNLAssociationToAddList` -/
def idAMFTNLAssociationToAddList : Nat := 6

/-- `id-AMF-TNLAssociationToRemoveList` -/
def idAMFTNLAssociationToRemoveList : Nat := 7

/-- `id-AMF-TNLAssociationToUpdateList` -/
def idAMFTNLAssociationToUpdateList : Nat := 8

/-- `id-AMF-TNLAssociationSetupList` -/
def idAMFTNLAssociationSetupList : Nat := 5

/-- `id-AMF-TNLAssociationFailedToSetupList` -/
def idAMFTNLAssociationFailedToSetupList : Nat := 4

/-- `id-ResetType` -/
def idResetType : Nat := 88

/-- `id-UE-associatedLogicalNG-connectionList` -/
def idUEAssociatedLogicalNGConnectionList : Nat := 111

/-- `id-UnavailableGUAMIList` -/
def idUnavailableGUAMIList : Nat := 120

/-- `id-AMFOverloadResponse` -/
def idAMFOverloadResponse : Nat := 2

/-- `id-AMFTrafficLoadReductionIndication` -/
def idAMFTrafficLoadReductionIndication : Nat := 9

/-- `id-OverloadStartNSSAIList` -/
def idOverloadStartNSSAIList : Nat := 49

/-- `id-GUAMIList` -/
def idGUAMIList : Nat := 451

/-- `id-SONConfigurationTransferUL` -/
def idSONConfigurationTransferUL : Nat := 99

/-- `id-ENDC-SONConfigurationTransferUL` -/
def idENDCSONConfigurationTransferUL : Nat := 158

/-- `id-IntersystemSONConfigurationTransferUL` -/
def idIntersystemSONConfigurationTransferUL : Nat := 251

/-- `id-SONConfigurationTransferDL` -/
def idSONConfigurationTransferDL : Nat := 98

/-- `id-ENDC-SONConfigurationTransferDL` -/
def idENDCSONConfigurationTransferDL : Nat := 157

/-- `id-IntersystemSONConfigurationTransferDL` -/
def idIntersystemSONConfigurationTransferDL : Nat := 250

/-- `id-MBS-SessionID` -/
def idMBSSessionID : Nat := 299

/-- `id-MBS-ServiceArea` -/
def idMBSServiceArea : Nat := 298

/-- `id-MulticastGroupPagingAreaList` -/
def idMulticastGroupPagingAreaList : Nat := 307

/-- Every identifier of this group with its ASN.1 name. -/
def allIds : List (String × Nat) := [
  ("id-UEPagingIdentity", idUEPagingIdentity),
  ("id-PagingDRX", idPagingDRX),
  ("id-TAIListForPaging", idTAIListForPaging),
  ("id-PagingPriority", idPagingPriority),
  ("id-UERadioCapabilityForPaging", idUERadioCapabilityForPaging),
  ("id-PagingOrigin", idPagingOrigin),
  ("id-AssistanceDataForPaging", idAssistanceDataForPaging),
  ("id-NB-IoT-Paging-eDRXInfo", idNBIoTPagingEDRXInfo),
  ("id-NB-IoT-PagingDRX", idNBIoTPagingDRX),
  ("id-Enhanced-CoverageRestriction", idEnhancedCoverageRestriction),
  ("id-WUS-Assistance-Information", idWUSAssistanceInformation),
  ("id-EUTRA-PagingeDRXInformation", idEUTRAPagingeDRXInformation),
  ("id-CEmodeBrestricted", idCEmodeBrestricted),
  ("id-NR-PagingeDRXInformation", idNRPagingeDRXInformation),
  ("id-PagingCause", idPagingCause),
  ("id-PEIPSassistanceInformation", idPEIPSassistanceInformation),
  ("id-LPWUSPSAssistanceInformation", idLPWUSPSAssistanceInformation),
  ("id-LPWUSDisableIndication", idLPWUSDisableIndication),
  ("id-RAN-UE-NGAP-ID", idRANUENGAPID),
  ("id-NAS-PDU", idNASPDU),
  ("id-UserLocationInformation", idUserLocationInformation),
  ("id-RRCEstablishmentCause", idRRCEstablishmentCause),
  ("id-FiveG-S-TMSI", idFiveGSTMSI),
  ("id-AMFSetID", idAMFSetID),
  ("id-UEContextRequest", idUEContextRequest),
  ("id-AllowedNSSAI", idAllowedNSSAI),
  ("id-SourceToTarget-AMFInformationReroute", idSourceToTargetAMFInformationReroute),
  ("id-SelectedPLMNIdentity", idSelectedPLMNIdentity),
  ("id-IABNodeIndication", idIABNodeIndication),
  ("id-CEmodeBSupport-Indicator", idCEmodeBSupportIndicator),
  ("id-LTEM-Indication", idLTEMIndication),
  ("id-EDT-Session", idEDTSession),
  ("id-AuthenticatedIndication", idAuthenticatedIndication),
  ("id-NPN-AccessInformation", idNPNAccessInformation),
  ("id-RedCapIndication", idRedCapIndication),
  ("id-SelectedNID", idSelectedNID),
  ("id-MobileIABNodeIndication", idMobileIABNodeIndication),
  ("id-Partially-Allowed-NSSAI", idPartiallyAllowedNSSAI),
  ("id-ERedCapIndication", idERedCapIndication),
  ("id-AUN3DeviceAccessInfo", idAUN3DeviceAccessInfo),
  ("id-GUAMI", idGUAMI),
  ("id-GUAMIType", idGUAMIType),
  ("id-RequestedNSSAI", idRequestedNSSAI),
  ("id-AMF-UE-NGAP-ID", idAMFUENGAPID),
  ("id-OldAMF", idOldAMF),
  ("id-RANPagingPriority", idRANPagingPriority),
  ("id-MobilityRestrictionList", idMobilityRestrictionList),
  ("id-IndexToRFSP", idIndexToRFSP),
  ("id-UEAggregateMaximumBitRate", idUEAggregateMaximumBitRate),
  ("id-SRVCCOperationPossible", idSRVCCOperationPossible),
  ("id-Extended-ConnectedTime", idExtendedConnectedTime),
  ("id-UE-DifferentiationInfo", idUEDifferentiationInfo),
  ("id-UERadioCapability", idUERadioCapability),
  ("id-UECapabilityInfoRequest", idUECapabilityInfoRequest),
  ("id-EndIndication", idEndIndication),
  ("id-UERadioCapabilityID", idUERadioCapabilityID),
  ("id-TargetNSSAIInformation", idTargetNSSAIInformation),
  ("id-MaskedIMEISV", idMaskedIMEISV),
  ("id-MobileIAB-Authorized", idMobileIABAuthorized),
  ("id-ExtendedOldAMF", idExtendedOldAMF),
  ("id-W-AGFIdentityInformation", idWAGFIdentityInformation),
  ("id-TNGFIdentityInformation", idTNGFIdentityInformation),
  ("id-TWIFIdentityInformation", idTWIFIdentityInformation),
  ("id-Cause", idCause),
  ("id-NGAP-Message", idNGAPMessage),
  ("id-GlobalRANNodeID", idGlobalRANNodeID),
  ("id-RANNodeName", idRANNodeName),
  ("id-SupportedTAList", idSupportedTAList),
  ("id-DefaultPagingDRX", idDefaultPagingDRX),
  ("id-UERetentionInformation", idUERetentionInformation),
  ("id-NB-IoT-DefaultPagingDRX", idNBIoTDefaultPagingDRX),
  ("id-Extended-RANNodeName", idExtendedRANNodeName),
  ("id-AIoT-Support", idAIoTSupport),
  ("id-AdditionalULI", idAdditionalULI),
  ("id-AMFName", idAMFName),
  ("id-ServedGUAMIList", idServedGUAMIList),
  ("id-RelativeAMFCapacity", idRelativeAMFCapacity),
  ("id-PLMNSupportList", idPLMNSupportList),
  ("id-CriticalityDiagnostics", idCriticalityDiagnostics),
  ("id-IAB-Supported", idIABSupported),
  ("id-Extended-AMFName", idExtendedAMFName),
  ("id-MobileIAB-Supported", idMobileIABSupported),
  ("id-AIOTFIdentifier", idAIOTFIdentifier),
  ("id-AIOTFName", idAIOTFName),
  ("id-TimeToWait", idTimeToWait),
  ("id-NGRAN-TNLAssociationToRemoveList", idNGRANTNLAssociationToRemoveList),
  ("id-AMF-TNLAssociationToAddList", idAMFTNLAssociationToAddList),
  ("id-AMF-TNLAssociationToRemoveList", idAMFTNLAssociationToRemoveList),
  ("id-AMF-TNLAssociationToUpdateList", idAMFTNLAssociationToUpdateList),
  ("id-AMF-TNLAssociationSetupList", idAMFTNLAssociationSetupList),
  ("id-AMF-TNLAssociationFailedToSetupList", idAMFTNLAssociationFailedToSetupList),
  ("id-ResetType", idResetType),
  ("id-UE-associatedLogicalNG-connectionList", idUEAssociatedLogicalNGConnectionList),
  ("id-UnavailableGUAMIList", idUnavailableGUAMIList),
  ("id-AMFOverloadResponse", idAMFOverloadResponse),
  ("id-AMFTrafficLoadReductionIndication", idAMFTrafficLoadReductionIndication),
  ("id-OverloadStartNSSAIList", idOverloadStartNSSAIList),
  ("id-GUAMIList", idGUAMIList),
  ("id-SONConfigurationTransferUL", idSONConfigurationTransferUL),
  ("id-ENDC-SONConfigurationTransferUL", idENDCSONConfigurationTransferUL),
  ("id-IntersystemSONConfigurationTransferUL", idIntersystemSONConfigurationTransferUL),
  ("id-SONConfigurationTransferDL", idSONConfigurationTransferDL),
  ("id-ENDC-SONConfigurationTransferDL", idENDCSONConfigurationTransferDL),
  ("id-IntersystemSONConfigurationTransferDL", idIntersystemSONConfigurationTransferDL),
  ("id-MBS-SessionID", idMBSSessionID),
  ("id-MBS-ServiceArea", idMBSServiceArea),
  ("id-MulticastGroupPagingAreaList", idMulticastGroupPagingAreaList)]

#guard allIds == [
  ("id-UEPagingIdentity", 115),
  ("id-PagingDRX", 50),
  ("id-TAIListForPaging", 103),
  ("id-PagingPriority", 52),
  ("id-UERadioCapabilityForPaging", 118),
  ("id-PagingOrigin", 51),
  ("id-AssistanceDataForPaging", 11),
  ("id-NB-IoT-Paging-eDRXInfo", 203),
  ("id-NB-IoT-PagingDRX", 202),
  ("id-Enhanced-CoverageRestriction", 205),
  ("id-WUS-Assistance-Information", 208),
  ("id-EUTRA-PagingeDRXInformation", 223),
  ("id-CEmodeBrestricted", 222),
  ("id-NR-PagingeDRXInformation", 332),
  ("id-PagingCause", 342),
  ("id-PEIPSassistanceInformation", 344),
  ("id-LPWUSPSAssistanceInformation", 477),
  ("id-LPWUSDisableIndication", 495),
  ("id-RAN-UE-NGAP-ID", 85),
  ("id-NAS-PDU", 38),
  ("id-UserLocationInformation", 121),
  ("id-RRCEstablishmentCause", 90),
  ("id-FiveG-S-TMSI", 26),
  ("id-AMFSetID", 3),
  ("id-UEContextRequest", 112),
  ("id-AllowedNSSAI", 0),
  ("id-SourceToTarget-AMFInformationReroute", 171),
  ("id-SelectedPLMNIdentity", 174),
  ("id-IABNodeIndication", 201),
  ("id-CEmodeBSupport-Indicator", 224),
  ("id-LTEM-Indication", 225),
  ("id-EDT-Session", 227),
  ("id-AuthenticatedIndication", 245),
  ("id-NPN-AccessInformation", 259),
  ("id-RedCapIndication", 333),
  ("id-SelectedNID", 371),
  ("id-MobileIABNodeIndication", 402),
  ("id-Partially-Allowed-NSSAI", 414),
  ("id-ERedCapIndication", 427),
  ("id-AUN3DeviceAccessInfo", 440),
  ("id-GUAMI", 28),
  ("id-GUAMIType", 176),
  ("id-RequestedNSSAI", 454),
  ("id-AMF-UE-NGAP-ID", 10),
  ("id-OldAMF", 48),
  ("id-RANPagingPriority", 83),
  ("id-MobilityRestrictionList", 36),
  ("id-IndexToRFSP", 31),
  ("id-UEAggregateMaximumBitRate", 110),
  ("id-SRVCCOperationPossible", 177),
  ("id-Extended-ConnectedTime", 206),
  ("id-UE-DifferentiationInfo", 209),
  ("id-UERadioCapability", 117),
  ("id-UECapabilityInfoRequest", 228),
  ("id-EndIndication", 226),
  ("id-UERadioCapabilityID", 264),
  ("id-TargetNSSAIInformation", 334),
  ("id-MaskedIMEISV", 34),
  ("id-MobileIAB-Authorized", 400),
  ("id-ExtendedOldAMF", 443),
  ("id-W-AGFIdentityInformation", 239),
  ("id-TNGFIdentityInformation", 246),
  ("id-TWIFIdentityInformation", 247),
  ("id-Cause", 15),
  ("id-NGAP-Message", 42),
  ("id-GlobalRANNodeID", 27),
  ("id-RANNodeName", 82),
  ("id-SupportedTAList", 102),
  ("id-DefaultPagingDRX", 21),
  ("id-UERetentionInformation", 147),
  ("id-NB-IoT-DefaultPagingDRX", 204),
  ("id-Extended-RANNodeName", 273),
  ("id-AIoT-Support", 475),
  ("id-AdditionalULI", 483),
  ("id-AMFName", 1),
  ("id-ServedGUAMIList", 96),
  ("id-RelativeAMFCapacity", 86),
  ("id-PLMNSupportList", 80),
  ("id-CriticalityDiagnostics", 19),
  ("id-IAB-Supported", 200),
  ("id-Extended-AMFName", 274),
  ("id-MobileIAB-Supported", 404),
  ("id-AIOTFIdentifier", 467),
  ("id-AIOTFName", 476),
  ("id-TimeToWait", 107),
  ("id-NGRAN-TNLAssociationToRemoveList", 167),
  ("id-AMF-TNLAssociationToAddList", 6),
  ("id-AMF-TNLAssociationToRemoveList", 7),
  ("id-AMF-TNLAssociationToUpdateList", 8),
  ("id-AMF-TNLAssociationSetupList", 5),
  ("id-AMF-TNLAssociationFailedToSetupList", 4),
  ("id-ResetType", 88),
  ("id-UE-associatedLogicalNG-connectionList", 111),
  ("id-UnavailableGUAMIList", 120),
  ("id-AMFOverloadResponse", 2),
  ("id-AMFTrafficLoadReductionIndication", 9),
  ("id-OverloadStartNSSAIList", 49),
  ("id-GUAMIList", 451),
  ("id-SONConfigurationTransferUL", 99),
  ("id-ENDC-SONConfigurationTransferUL", 158),
  ("id-IntersystemSONConfigurationTransferUL", 251),
  ("id-SONConfigurationTransferDL", 98),
  ("id-ENDC-SONConfigurationTransferDL", 157),
  ("id-IntersystemSONConfigurationTransferDL", 250),
  ("id-MBS-SessionID", 299),
  ("id-MBS-ServiceArea", 298),
  ("id-MulticastGroupPagingAreaList", 307)]

/-! ## Numeric values of enumerations used by the models -/

/-- Index of `unknown-local-UE-NGAP-ID` in `CauseRadioNetwork`. -/
def causeUnknownLocalUeNgapId : Nat := 14
/-- Index of `inconsistent-remote-UE-NGAP-ID` in `CauseRadioNetwork`. -/
def causeInconsistentRemoteUeNgapId : Nat := 15
/-- Index of `ng-intra-system-handover-triggered` in `CauseRadioNetwork`. -/
def causeNgIntraSystemHandoverTriggered : Nat := 31
/-- Index of `ng-inter-system-handover-triggered` in `CauseRadioNetwork`. -/
def causeNgInterSystemHandoverTriggered : Nat := 32
/-- Index of `xn-handover-triggered` in `CauseRadioNetwork`. -/
def causeXnHandoverTriggered : Nat := 33
/-- Index of `unknown-PLMN-or-SNPN` in `CauseMisc`. -/
def causeUnknownPlmnOrSnpn : Nat := 4
/-- Index of `unspecified` in `CauseMisc`. -/
def causeMiscUnspecified : Nat := 5

/-- The AMF TNL association port used when the address carries none (clause 8.7.3.2). -/
def defaultNgcPort : Nat := 38412

/-- Seconds of the `TimeToWait` enumeration (`v1s, v2s, v5s, v10s, v20s, v60s`). -/
def timeToWaitSeconds : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 10
  | 4 => 20
  | _ => 60

#guard (List.range 6).map timeToWaitSeconds == [1, 2, 5, 10, 20, 60]
#guard [causeUnknownLocalUeNgapId, causeInconsistentRemoteUeNgapId] == [14, 15]

/-! ## Identifiers of extension IEs and enumeration values used by the views -/

/-- `id-ConfiguredTACIndication` (extension IE of `SupportedTAItem`) -/
def idConfiguredTACIndication : Nat := 272
/-- `id-ExtendedBackupAMFName` (extension IE of `ServedGUAMIItem` and `UnavailableGUAMIItem`) -/
def idExtendedBackupAMFName : Nat := 442
/-- `id-OnboardingSupport` (extension IE of `PLMNSupportItem`) -/
def idOnboardingSupport : Nat := 325
/-- `id-NPN-Support` (extension IE of `PLMNSupportItem` and `BroadcastPLMNItem`) -/
def idNPNSupport : Nat := 258
/-- `id-NPN-MobilityInformation` (extension IE of `MobilityRestrictionList`) -/
def idNPNMobilityInformation : Nat := 261
/-- `id-NR-CGI` (extension IE of `TargetRANNodeID-SON`) -/
def idNRCGI : Nat := 45
/-- `id-TNLAssociationTransportLayerAddressNGRAN` (extension IE of `AMF-TNLAssociationToRemoveItem`) -/
def idTNLAssocAddrNgran : Nat := 168
/-- `id-TAINSAGSupportList` (extension IE of `BroadcastPLMNItem`) -/
def idTAINSAGSupportList : Nat := 353

#guard [idNPNSupport, idNPNMobilityInformation, idNRCGI, idTNLAssocAddrNgran] == [258, 261, 45, 168]

#guard [idConfiguredTACIndication, idExtendedBackupAMFName, idOnboardingSupport,
  idTAINSAGSupportList] == [272, 442, 325, 353]

end FiveGLean.TS38413.Iface
