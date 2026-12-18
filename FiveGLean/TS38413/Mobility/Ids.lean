/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Identifiers of the UE mobility management procedures (TS 38.413 clause 8.4)

`ProtocolIE-ID` values (clause 9.4.7, `asn1/38413.asn`) of the IEs of the messages of
clause 8.4 (top-level IEs) and of the extension IEs that the clause text refers to
(`iE-Extensions` of the transfer IEs and of the nested IEs), plus the radio network
cause values the procedures use. The Lean name of an identifier is `id` followed by
the ASN.1 name without hyphens (`id-AMF-UE-NGAP-ID` becomes `idAMFUENGAPID`).
-/

namespace FiveGLean.TS38413.Mobility

/-- `id-AMF-UE-NGAP-ID` -/
def idAMFUENGAPID : Nat := 10

/-- `id-RAN-UE-NGAP-ID` -/
def idRANUENGAPID : Nat := 85

/-- `id-HandoverType` -/
def idHandoverType : Nat := 29

/-- `id-Cause` -/
def idCause : Nat := 15

/-- `id-TargetID` -/
def idTargetID : Nat := 105

/-- `id-DirectForwardingPathAvailability` -/
def idDirectForwardingPathAvailability : Nat := 22

/-- `id-PDUSessionResourceListHORqd` -/
def idPDUSessionResourceListHORqd : Nat := 61

/-- `id-SourceToTarget-TransparentContainer` -/
def idSourceToTargetTransparentContainer : Nat := 101

/-- `id-NASSecurityParametersFromNGRAN` -/
def idNASSecurityParametersFromNGRAN : Nat := 39

/-- `id-PDUSessionResourceHandoverList` -/
def idPDUSessionResourceHandoverList : Nat := 59

/-- `id-PDUSessionResourceToReleaseListHOCmd` -/
def idPDUSessionResourceToReleaseListHOCmd : Nat := 78

/-- `id-TargetToSource-TransparentContainer` -/
def idTargetToSourceTransparentContainer : Nat := 106

/-- `id-CriticalityDiagnostics` -/
def idCriticalityDiagnostics : Nat := 19

/-- `id-TargettoSource-Failure-TransparentContainer` -/
def idTargettoSourceFailureTransparentContainer : Nat := 262

/-- `id-UEAggregateMaximumBitRate` -/
def idUEAggregateMaximumBitRate : Nat := 110

/-- `id-CoreNetworkAssistanceInformationForInactive` -/
def idCoreNetworkAssistanceInformationForInactive : Nat := 18

/-- `id-UESecurityCapabilities` -/
def idUESecurityCapabilities : Nat := 119

/-- `id-SecurityContext` -/
def idSecurityContext : Nat := 93

/-- `id-NewSecurityContextInd` -/
def idNewSecurityContextInd : Nat := 41

/-- `id-NASC` -/
def idNASC : Nat := 37

/-- `id-PDUSessionResourceSetupListHOReq` -/
def idPDUSessionResourceSetupListHOReq : Nat := 73

/-- `id-AllowedNSSAI` -/
def idAllowedNSSAI : Nat := 0

/-- `id-TraceActivation` -/
def idTraceActivation : Nat := 108

/-- `id-MaskedIMEISV` -/
def idMaskedIMEISV : Nat := 34

/-- `id-MobilityRestrictionList` -/
def idMobilityRestrictionList : Nat := 36

/-- `id-LocationReportingRequestType` -/
def idLocationReportingRequestType : Nat := 33

/-- `id-RRCInactiveTransitionReportRequest` -/
def idRRCInactiveTransitionReportRequest : Nat := 91

/-- `id-GUAMI` -/
def idGUAMI : Nat := 28

/-- `id-RedirectionVoiceFallback` -/
def idRedirectionVoiceFallback : Nat := 146

/-- `id-CNAssistedRANTuning` -/
def idCNAssistedRANTuning : Nat := 165

/-- `id-SRVCCOperationPossible` -/
def idSRVCCOperationPossible : Nat := 177

/-- `id-IAB-Authorized` -/
def idIABAuthorized : Nat := 199

/-- `id-Enhanced-CoverageRestriction` -/
def idEnhancedCoverageRestriction : Nat := 205

/-- `id-UE-DifferentiationInfo` -/
def idUEDifferentiationInfo : Nat := 209

/-- `id-NRV2XServicesAuthorized` -/
def idNRV2XServicesAuthorized : Nat := 216

/-- `id-LTEV2XServicesAuthorized` -/
def idLTEV2XServicesAuthorized : Nat := 215

/-- `id-NRUESidelinkAggregateMaximumBitrate` -/
def idNRUESidelinkAggregateMaximumBitrate : Nat := 218

/-- `id-LTEUESidelinkAggregateMaximumBitrate` -/
def idLTEUESidelinkAggregateMaximumBitrate : Nat := 217

/-- `id-PC5QoSParameters` -/
def idPC5QoSParameters : Nat := 219

/-- `id-CEmodeBrestricted` -/
def idCEmodeBrestricted : Nat := 222

/-- `id-UE-UP-CIoT-Support` -/
def idUEUPCIoTSupport : Nat := 234

/-- `id-ManagementBasedMDTPLMNList` -/
def idManagementBasedMDTPLMNList : Nat := 254

/-- `id-UERadioCapabilityID` -/
def idUERadioCapabilityID : Nat := 264

/-- `id-Extended-ConnectedTime` -/
def idExtendedConnectedTime : Nat := 206

/-- `id-TimeSyncAssistanceInfo` -/
def idTimeSyncAssistanceInfo : Nat := 326

/-- `id-UESliceMaximumBitRateList` -/
def idUESliceMaximumBitRateList : Nat := 335

/-- `id-FiveG-ProSeAuthorized` -/
def idFiveGProSeAuthorized : Nat := 345

/-- `id-FiveG-ProSeUEPC5AggregateMaximumBitRate` -/
def idFiveGProSeUEPC5AggregateMaximumBitRate : Nat := 346

/-- `id-FiveG-ProSePC5QoSParameters` -/
def idFiveGProSePC5QoSParameters : Nat := 347

/-- `id-AerialUEsubscriptionInformation` -/
def idAerialUEsubscriptionInformation : Nat := 373

/-- `id-NR-A2X-ServicesAuthorized` -/
def idNRA2XServicesAuthorized : Nat := 374

/-- `id-LTE-A2X-ServicesAuthorized` -/
def idLTEA2XServicesAuthorized : Nat := 375

/-- `id-NR-A2X-UE-PC5-AggregateMaximumBitRate` -/
def idNRA2XUEPC5AggregateMaximumBitRate : Nat := 376

/-- `id-LTE-A2X-UE-PC5-AggregateMaximumBitRate` -/
def idLTEA2XUEPC5AggregateMaximumBitRate : Nat := 377

/-- `id-A2X-PC5-QoS-Parameters` -/
def idA2XPC5QoSParameters : Nat := 378

/-- `id-MobileIAB-Authorized` -/
def idMobileIABAuthorized : Nat := 400

/-- `id-NoPDUSessionIndication` -/
def idNoPDUSessionIndication : Nat := 403

/-- `id-Partially-Allowed-NSSAI` -/
def idPartiallyAllowedNSSAI : Nat := 414

/-- `id-SLPositioningRangingServiceInfo` -/
def idSLPositioningRangingServiceInfo : Nat := 430

/-- `id-AMF-UE-NGAP-ID2` -/
def idAMFUENGAPID2 : Nat := 450

/-- `id-Target-RAN-Node-ID` -/
def idTargetRANNodeID : Nat := 455

/-- `id-PDUSessionResourceAdmittedList` -/
def idPDUSessionResourceAdmittedList : Nat := 53

/-- `id-PDUSessionResourceFailedToSetupListHOAck` -/
def idPDUSessionResourceFailedToSetupListHOAck : Nat := 56

/-- `id-NPN-AccessInformation` -/
def idNPNAccessInformation : Nat := 259

/-- `id-RedCapIndication` -/
def idRedCapIndication : Nat := 333

/-- `id-ERedCapIndication` -/
def idERedCapIndication : Nat := 427

/-- `id-RRCState` (the value of `asn1/38413.asn`). -/
def idRRCState : Nat := 92

/-- `id-UserLocationInformation` -/
def idUserLocationInformation : Nat := 121

/-- `id-NotifySourceNGRANNode` -/
def idNotifySourceNGRANNode : Nat := 269

/-- `id-SourceAMF-UE-NGAP-ID` -/
def idSourceAMFUENGAPID : Nat := 100

/-- `id-PDUSessionResourceToBeSwitchedDLList` -/
def idPDUSessionResourceToBeSwitchedDLList : Nat := 76

/-- `id-PDUSessionResourceFailedToSetupListPSReq` -/
def idPDUSessionResourceFailedToSetupListPSReq : Nat := 57

/-- `id-RRC-Resume-Cause` -/
def idRRCResumeCause : Nat := 237

/-- `id-SourceAMF-GUAMI` -/
def idSourceAMFGUAMI : Nat := 453

/-- `id-PDUSessionResourceSwitchedList` -/
def idPDUSessionResourceSwitchedList : Nat := 77

/-- `id-PDUSessionResourceReleasedListPSAck` -/
def idPDUSessionResourceReleasedListPSAck : Nat := 68

/-- `id-ManagementBasedMDTPLMNModificationList` -/
def idManagementBasedMDTPLMNModificationList : Nat := 359

/-- `id-PDUSessionResourceReleasedListPSFail` -/
def idPDUSessionResourceReleasedListPSFail : Nat := 69

/-- `id-EarlyStatusTransfer-TransparentContainer` -/
def idEarlyStatusTransferTransparentContainer : Nat := 268

/-- `id-RANStatusTransfer-TransparentContainer` -/
def idRANStatusTransferTransparentContainer : Nat := 84

/-- `id-PDUSessionAggregateMaximumBitRate` -/
def idPDUSessionAggregateMaximumBitRate : Nat := 130

/-- `id-UL-NGU-UP-TNLInformation` -/
def idULNGUUPTNLInformation : Nat := 139

/-- `id-AdditionalUL-NGU-UP-TNLInformation` -/
def idAdditionalULNGUUPTNLInformation : Nat := 126

/-- `id-DataForwardingNotPossible` -/
def idDataForwardingNotPossible : Nat := 127

/-- `id-PDUSessionType` -/
def idPDUSessionType : Nat := 134

/-- `id-SecurityIndication` -/
def idSecurityIndication : Nat := 138

/-- `id-NetworkInstance` -/
def idNetworkInstance : Nat := 129

/-- `id-QosFlowSetupRequestList` -/
def idQosFlowSetupRequestList : Nat := 136

/-- `id-CommonNetworkInstance` -/
def idCommonNetworkInstance : Nat := 166

/-- `id-RedundantUL-NGU-UP-TNLInformation` -/
def idRedundantULNGUUPTNLInformation : Nat := 195

/-- `id-AdditionalRedundantUL-NGU-UP-TNLInformation` -/
def idAdditionalRedundantULNGUUPTNLInformation : Nat := 186

/-- `id-RedundantCommonNetworkInstance` -/
def idRedundantCommonNetworkInstance : Nat := 190

/-- `id-RedundantPDUSessionInformation` -/
def idRedundantPDUSessionInformation : Nat := 197

/-- `id-MBSSessionSetupRequestList` -/
def idMBSSessionSetupRequestList : Nat := 318

/-- `id-DownlinkTLContainer` -/
def idDownlinkTLContainer : Nat := 394

/-- `id-EUTRA-PagingeDRXInformation` -/
def idEUTRAPagingeDRXInformation : Nat := 223

/-- `id-ExtendedUEIdentityIndexValue` -/
def idExtendedUEIdentityIndexValue : Nat := 280

/-- `id-UERadioCapabilityForPaging` -/
def idUERadioCapabilityForPaging : Nat := 118

/-- `id-MicoAllPLMN` -/
def idMicoAllPLMN : Nat := 282

/-- `id-NR-PagingeDRXInformation` -/
def idNRPagingeDRXInformation : Nat := 332

/-- `id-PagingCauseIndicationForVoiceService` -/
def idPagingCauseIndicationForVoiceService : Nat := 343

/-- `id-PEIPSassistanceInformation` -/
def idPEIPSassistanceInformation : Nat := 344

/-- `id-HashedUEIdentityIndexValue` -/
def idHashedUEIdentityIndexValue : Nat := 365

/-- `id-CN-MT-CommunicationHandling` -/
def idCNMTCommunicationHandling : Nat := 405

/-- `id-LPWUSPSAssistanceInformation` -/
def idLPWUSPSAssistanceInformation : Nat := 477

/-- `id-FurtherExtendedUEIdentityIndexValue` -/
def idFurtherExtendedUEIdentityIndexValue : Nat := 478

/-- `id-LPWUSDisableIndication` -/
def idLPWUSDisableIndication : Nat := 495

/-- `id-MDTConfiguration` -/
def idMDTConfiguration : Nat := 255

/-- `id-TraceCollectionEntityURI` -/
def idTraceCollectionEntityURI : Nat := 257

/-- `id-LastEUTRAN-PLMNIdentity` -/
def idLastEUTRANPLMNIdentity : Nat := 150

/-- `id-CNTypeRestrictionsForServing` -/
def idCNTypeRestrictionsForServing : Nat := 161

/-- `id-CNTypeRestrictionsForEquivalent` -/
def idCNTypeRestrictionsForEquivalent : Nat := 160

/-- `id-NPN-MobilityInformation` -/
def idNPNMobilityInformation : Nat := 261

/-- `id-SgNB-UE-X2AP-ID` -/
def idSgNBUEX2APID : Nat := 182

/-- `id-UEHistoryInformationFromTheUE` -/
def idUEHistoryInformationFromTheUE : Nat := 253

/-- `id-SourceNodeID` -/
def idSourceNodeID : Nat := 286

/-- `id-UEContextReferenceAtSource` -/
def idUEContextReferenceAtSource : Nat := 288

/-- `id-MBS-ActiveSessionInformation-SourcetoTargetList` -/
def idMBSActiveSessionInformationSourcetoTargetList : Nat := 323

/-- `id-QMCConfigInfo` -/
def idQMCConfigInfo : Nat := 328

/-- `id-NGAPIESupportInformationRequestList` -/
def idNGAPIESupportInformationRequestList : Nat := 355

/-- `id-CandidateRelayUEInformationList` -/
def idCandidateRelayUEInformationList : Nat := 382

/-- `id-TimeBasedHandoverInformation` -/
def idTimeBasedHandoverInformation : Nat := 420

/-- `id-SourceSN-to-TargetSN-QMCInfo` -/
def idSourceSNtoTargetSNQMCInfo : Nat := 437

/-- `id-DAPSResponseInfoList` -/
def idDAPSResponseInfoList : Nat := 267

/-- `id-MBS-ActiveSessionInformation-TargettoSourceList` -/
def idMBSActiveSessionInformationTargettoSourceList : Nat := 324

/-- `id-NGAPIESupportInformationResponseList` -/
def idNGAPIESupportInformationResponseList : Nat := 356

/-- `id-ULForwarding` -/
def idULForwarding : Nat := 163

/-- `id-SourceTNLAddrInfo` -/
def idSourceTNLAddrInfo : Nat := 284

/-- `id-SourceNodeTNLAddrInfo` -/
def idSourceNodeTNLAddrInfo : Nat := 354

/-- `id-DAPSRequestInfo` -/
def idDAPSRequestInfo : Nat := 266

/-- `id-AdditionalDLForwardingUPTNLInformation` -/
def idAdditionalDLForwardingUPTNLInformation : Nat := 152

/-- `id-ULForwardingUP-TNLInformation` -/
def idULForwardingUPTNLInformation : Nat := 164

/-- `id-AdditionalULForwardingUPTNLInformation` -/
def idAdditionalULForwardingUPTNLInformation : Nat := 172

/-- `id-DataForwardingResponseERABList` -/
def idDataForwardingResponseERABList : Nat := 249

/-- `id-QosFlowFailedToSetupList` -/
def idQosFlowFailedToSetupList : Nat := 283

/-- `id-AdditionalDLUPTNLInformationForHOList` -/
def idAdditionalDLUPTNLInformationForHOList : Nat := 153

/-- `id-RedundantDL-NGU-UP-TNLInformation` -/
def idRedundantDLNGUUPTNLInformation : Nat := 192

/-- `id-UsedRSNInformation` -/
def idUsedRSNInformation : Nat := 198

/-- `id-GlobalRANNodeID` -/
def idGlobalRANNodeID : Nat := 27

/-- `id-MBS-SupportIndicator` -/
def idMBSSupportIndicator : Nat := 309

/-- `id-PDUSetbasedHandlingIndicator` -/
def idPDUSetbasedHandlingIndicator : Nat := 423

/-- `id-ECNMarkingorCongestionInformationReportingStatus` -/
def idECNMarkingorCongestionInformationReportingStatus : Nat := 426

/-- `id-AdditionalDLQosFlowPerTNLInformation` -/
def idAdditionalDLQosFlowPerTNLInformation : Nat := 155

/-- `id-RedundantDL-NGU-TNLInformationReused` -/
def idRedundantDLNGUTNLInformationReused : Nat := 191

/-- `id-AdditionalRedundantDLQosFlowPerTNLInformation` -/
def idAdditionalRedundantDLQosFlowPerTNLInformation : Nat := 184

/-- `id-AdditionalNGU-UP-TNLInformation` -/
def idAdditionalNGUUPTNLInformation : Nat := 154

/-- `id-AdditionalRedundantNGU-UP-TNLInformation` -/
def idAdditionalRedundantNGUUPTNLInformation : Nat := 185

/-- `id-QosFlowParametersList` -/
def idQosFlowParametersList : Nat := 277

/-- `id-QosMonitoringRequest` -/
def idQosMonitoringRequest : Nat := 181

/-- `id-QosMonitoringReportingFrequency` -/
def idQosMonitoringReportingFrequency : Nat := 276

/-- `id-PDUsetQoSParameters` -/
def idPDUsetQoSParameters : Nat := 422

/-- `id-DLPDUSetInformationMarkingSupportIndication` -/
def idDLPDUSetInformationMarkingSupportIndication : Nat := 488

/-- `id-MMSID` -/
def idMMSID : Nat := 490

/-- `id-Indication-of-Bitrate-Adaptation` -/
def idIndicationofBitrateAdaptation : Nat := 491

/-- `id-PduSessionExpectedUEActivityBehaviour` -/
def idPduSessionExpectedUEActivityBehaviour : Nat := 281

/-- `id-OldAssociatedQosFlowList-ULendmarkerexpected` -/
def idOldAssociatedQosFlowListULendmarkerexpected : Nat := 159

/-- `id-PNI-NPN-AreaScopeofMDT` -/
def idPNINPNAreaScopeofMDT : Nat := 409

/-- `id-NetworkSliceAreaScopeofMDT` -/
def idNetworkSliceAreaScopeofMDT : Nat := 447

/-- `id-MN-only-MDT-collection` -/
def idMNonlyMDTcollection : Nat := 433

/-- All identifiers of this module with their ASN.1 names, in the order of first use. -/
def allIds : List (String × Nat) := [
  ("id-AMF-UE-NGAP-ID", idAMFUENGAPID),
  ("id-RAN-UE-NGAP-ID", idRANUENGAPID),
  ("id-HandoverType", idHandoverType),
  ("id-Cause", idCause),
  ("id-TargetID", idTargetID),
  ("id-DirectForwardingPathAvailability", idDirectForwardingPathAvailability),
  ("id-PDUSessionResourceListHORqd", idPDUSessionResourceListHORqd),
  ("id-SourceToTarget-TransparentContainer", idSourceToTargetTransparentContainer),
  ("id-NASSecurityParametersFromNGRAN", idNASSecurityParametersFromNGRAN),
  ("id-PDUSessionResourceHandoverList", idPDUSessionResourceHandoverList),
  ("id-PDUSessionResourceToReleaseListHOCmd", idPDUSessionResourceToReleaseListHOCmd),
  ("id-TargetToSource-TransparentContainer", idTargetToSourceTransparentContainer),
  ("id-CriticalityDiagnostics", idCriticalityDiagnostics),
  ("id-TargettoSource-Failure-TransparentContainer", idTargettoSourceFailureTransparentContainer),
  ("id-UEAggregateMaximumBitRate", idUEAggregateMaximumBitRate),
  ("id-CoreNetworkAssistanceInformationForInactive", idCoreNetworkAssistanceInformationForInactive),
  ("id-UESecurityCapabilities", idUESecurityCapabilities),
  ("id-SecurityContext", idSecurityContext),
  ("id-NewSecurityContextInd", idNewSecurityContextInd),
  ("id-NASC", idNASC),
  ("id-PDUSessionResourceSetupListHOReq", idPDUSessionResourceSetupListHOReq),
  ("id-AllowedNSSAI", idAllowedNSSAI),
  ("id-TraceActivation", idTraceActivation),
  ("id-MaskedIMEISV", idMaskedIMEISV),
  ("id-MobilityRestrictionList", idMobilityRestrictionList),
  ("id-LocationReportingRequestType", idLocationReportingRequestType),
  ("id-RRCInactiveTransitionReportRequest", idRRCInactiveTransitionReportRequest),
  ("id-GUAMI", idGUAMI),
  ("id-RedirectionVoiceFallback", idRedirectionVoiceFallback),
  ("id-CNAssistedRANTuning", idCNAssistedRANTuning),
  ("id-SRVCCOperationPossible", idSRVCCOperationPossible),
  ("id-IAB-Authorized", idIABAuthorized),
  ("id-Enhanced-CoverageRestriction", idEnhancedCoverageRestriction),
  ("id-UE-DifferentiationInfo", idUEDifferentiationInfo),
  ("id-NRV2XServicesAuthorized", idNRV2XServicesAuthorized),
  ("id-LTEV2XServicesAuthorized", idLTEV2XServicesAuthorized),
  ("id-NRUESidelinkAggregateMaximumBitrate", idNRUESidelinkAggregateMaximumBitrate),
  ("id-LTEUESidelinkAggregateMaximumBitrate", idLTEUESidelinkAggregateMaximumBitrate),
  ("id-PC5QoSParameters", idPC5QoSParameters),
  ("id-CEmodeBrestricted", idCEmodeBrestricted),
  ("id-UE-UP-CIoT-Support", idUEUPCIoTSupport),
  ("id-ManagementBasedMDTPLMNList", idManagementBasedMDTPLMNList),
  ("id-UERadioCapabilityID", idUERadioCapabilityID),
  ("id-Extended-ConnectedTime", idExtendedConnectedTime),
  ("id-TimeSyncAssistanceInfo", idTimeSyncAssistanceInfo),
  ("id-UESliceMaximumBitRateList", idUESliceMaximumBitRateList),
  ("id-FiveG-ProSeAuthorized", idFiveGProSeAuthorized),
  ("id-FiveG-ProSeUEPC5AggregateMaximumBitRate", idFiveGProSeUEPC5AggregateMaximumBitRate),
  ("id-FiveG-ProSePC5QoSParameters", idFiveGProSePC5QoSParameters),
  ("id-AerialUEsubscriptionInformation", idAerialUEsubscriptionInformation),
  ("id-NR-A2X-ServicesAuthorized", idNRA2XServicesAuthorized),
  ("id-LTE-A2X-ServicesAuthorized", idLTEA2XServicesAuthorized),
  ("id-NR-A2X-UE-PC5-AggregateMaximumBitRate", idNRA2XUEPC5AggregateMaximumBitRate),
  ("id-LTE-A2X-UE-PC5-AggregateMaximumBitRate", idLTEA2XUEPC5AggregateMaximumBitRate),
  ("id-A2X-PC5-QoS-Parameters", idA2XPC5QoSParameters),
  ("id-MobileIAB-Authorized", idMobileIABAuthorized),
  ("id-NoPDUSessionIndication", idNoPDUSessionIndication),
  ("id-Partially-Allowed-NSSAI", idPartiallyAllowedNSSAI),
  ("id-SLPositioningRangingServiceInfo", idSLPositioningRangingServiceInfo),
  ("id-AMF-UE-NGAP-ID2", idAMFUENGAPID2),
  ("id-Target-RAN-Node-ID", idTargetRANNodeID),
  ("id-PDUSessionResourceAdmittedList", idPDUSessionResourceAdmittedList),
  ("id-PDUSessionResourceFailedToSetupListHOAck", idPDUSessionResourceFailedToSetupListHOAck),
  ("id-NPN-AccessInformation", idNPNAccessInformation),
  ("id-RedCapIndication", idRedCapIndication),
  ("id-ERedCapIndication", idERedCapIndication),
  ("id-UserLocationInformation", idUserLocationInformation),
  ("id-NotifySourceNGRANNode", idNotifySourceNGRANNode),
  ("id-SourceAMF-UE-NGAP-ID", idSourceAMFUENGAPID),
  ("id-PDUSessionResourceToBeSwitchedDLList", idPDUSessionResourceToBeSwitchedDLList),
  ("id-PDUSessionResourceFailedToSetupListPSReq", idPDUSessionResourceFailedToSetupListPSReq),
  ("id-RRC-Resume-Cause", idRRCResumeCause),
  ("id-SourceAMF-GUAMI", idSourceAMFGUAMI),
  ("id-PDUSessionResourceSwitchedList", idPDUSessionResourceSwitchedList),
  ("id-PDUSessionResourceReleasedListPSAck", idPDUSessionResourceReleasedListPSAck),
  ("id-ManagementBasedMDTPLMNModificationList", idManagementBasedMDTPLMNModificationList),
  ("id-PDUSessionResourceReleasedListPSFail", idPDUSessionResourceReleasedListPSFail),
  ("id-EarlyStatusTransfer-TransparentContainer", idEarlyStatusTransferTransparentContainer),
  ("id-RANStatusTransfer-TransparentContainer", idRANStatusTransferTransparentContainer),
  ("id-PDUSessionAggregateMaximumBitRate", idPDUSessionAggregateMaximumBitRate),
  ("id-UL-NGU-UP-TNLInformation", idULNGUUPTNLInformation),
  ("id-AdditionalUL-NGU-UP-TNLInformation", idAdditionalULNGUUPTNLInformation),
  ("id-DataForwardingNotPossible", idDataForwardingNotPossible),
  ("id-PDUSessionType", idPDUSessionType),
  ("id-SecurityIndication", idSecurityIndication),
  ("id-NetworkInstance", idNetworkInstance),
  ("id-QosFlowSetupRequestList", idQosFlowSetupRequestList),
  ("id-CommonNetworkInstance", idCommonNetworkInstance),
  ("id-RedundantUL-NGU-UP-TNLInformation", idRedundantULNGUUPTNLInformation),
  ("id-AdditionalRedundantUL-NGU-UP-TNLInformation", idAdditionalRedundantULNGUUPTNLInformation),
  ("id-RedundantCommonNetworkInstance", idRedundantCommonNetworkInstance),
  ("id-RedundantPDUSessionInformation", idRedundantPDUSessionInformation),
  ("id-MBSSessionSetupRequestList", idMBSSessionSetupRequestList),
  ("id-DownlinkTLContainer", idDownlinkTLContainer),
  ("id-EUTRA-PagingeDRXInformation", idEUTRAPagingeDRXInformation),
  ("id-ExtendedUEIdentityIndexValue", idExtendedUEIdentityIndexValue),
  ("id-UERadioCapabilityForPaging", idUERadioCapabilityForPaging),
  ("id-MicoAllPLMN", idMicoAllPLMN),
  ("id-NR-PagingeDRXInformation", idNRPagingeDRXInformation),
  ("id-PagingCauseIndicationForVoiceService", idPagingCauseIndicationForVoiceService),
  ("id-PEIPSassistanceInformation", idPEIPSassistanceInformation),
  ("id-HashedUEIdentityIndexValue", idHashedUEIdentityIndexValue),
  ("id-CN-MT-CommunicationHandling", idCNMTCommunicationHandling),
  ("id-LPWUSPSAssistanceInformation", idLPWUSPSAssistanceInformation),
  ("id-FurtherExtendedUEIdentityIndexValue", idFurtherExtendedUEIdentityIndexValue),
  ("id-LPWUSDisableIndication", idLPWUSDisableIndication),
  ("id-MDTConfiguration", idMDTConfiguration),
  ("id-TraceCollectionEntityURI", idTraceCollectionEntityURI),
  ("id-LastEUTRAN-PLMNIdentity", idLastEUTRANPLMNIdentity),
  ("id-CNTypeRestrictionsForServing", idCNTypeRestrictionsForServing),
  ("id-CNTypeRestrictionsForEquivalent", idCNTypeRestrictionsForEquivalent),
  ("id-NPN-MobilityInformation", idNPNMobilityInformation),
  ("id-SgNB-UE-X2AP-ID", idSgNBUEX2APID),
  ("id-UEHistoryInformationFromTheUE", idUEHistoryInformationFromTheUE),
  ("id-SourceNodeID", idSourceNodeID),
  ("id-UEContextReferenceAtSource", idUEContextReferenceAtSource),
  ("id-MBS-ActiveSessionInformation-SourcetoTargetList", idMBSActiveSessionInformationSourcetoTargetList),
  ("id-QMCConfigInfo", idQMCConfigInfo),
  ("id-NGAPIESupportInformationRequestList", idNGAPIESupportInformationRequestList),
  ("id-CandidateRelayUEInformationList", idCandidateRelayUEInformationList),
  ("id-TimeBasedHandoverInformation", idTimeBasedHandoverInformation),
  ("id-SourceSN-to-TargetSN-QMCInfo", idSourceSNtoTargetSNQMCInfo),
  ("id-DAPSResponseInfoList", idDAPSResponseInfoList),
  ("id-MBS-ActiveSessionInformation-TargettoSourceList", idMBSActiveSessionInformationTargettoSourceList),
  ("id-NGAPIESupportInformationResponseList", idNGAPIESupportInformationResponseList),
  ("id-ULForwarding", idULForwarding),
  ("id-SourceTNLAddrInfo", idSourceTNLAddrInfo),
  ("id-SourceNodeTNLAddrInfo", idSourceNodeTNLAddrInfo),
  ("id-DAPSRequestInfo", idDAPSRequestInfo),
  ("id-AdditionalDLForwardingUPTNLInformation", idAdditionalDLForwardingUPTNLInformation),
  ("id-ULForwardingUP-TNLInformation", idULForwardingUPTNLInformation),
  ("id-AdditionalULForwardingUPTNLInformation", idAdditionalULForwardingUPTNLInformation),
  ("id-DataForwardingResponseERABList", idDataForwardingResponseERABList),
  ("id-QosFlowFailedToSetupList", idQosFlowFailedToSetupList),
  ("id-AdditionalDLUPTNLInformationForHOList", idAdditionalDLUPTNLInformationForHOList),
  ("id-RedundantDL-NGU-UP-TNLInformation", idRedundantDLNGUUPTNLInformation),
  ("id-UsedRSNInformation", idUsedRSNInformation),
  ("id-GlobalRANNodeID", idGlobalRANNodeID),
  ("id-MBS-SupportIndicator", idMBSSupportIndicator),
  ("id-PDUSetbasedHandlingIndicator", idPDUSetbasedHandlingIndicator),
  ("id-ECNMarkingorCongestionInformationReportingStatus", idECNMarkingorCongestionInformationReportingStatus),
  ("id-AdditionalDLQosFlowPerTNLInformation", idAdditionalDLQosFlowPerTNLInformation),
  ("id-RedundantDL-NGU-TNLInformationReused", idRedundantDLNGUTNLInformationReused),
  ("id-AdditionalRedundantDLQosFlowPerTNLInformation", idAdditionalRedundantDLQosFlowPerTNLInformation),
  ("id-AdditionalNGU-UP-TNLInformation", idAdditionalNGUUPTNLInformation),
  ("id-AdditionalRedundantNGU-UP-TNLInformation", idAdditionalRedundantNGUUPTNLInformation),
  ("id-QosFlowParametersList", idQosFlowParametersList),
  ("id-QosMonitoringRequest", idQosMonitoringRequest),
  ("id-QosMonitoringReportingFrequency", idQosMonitoringReportingFrequency),
  ("id-PDUsetQoSParameters", idPDUsetQoSParameters),
  ("id-DLPDUSetInformationMarkingSupportIndication", idDLPDUSetInformationMarkingSupportIndication),
  ("id-MMSID", idMMSID),
  ("id-Indication-of-Bitrate-Adaptation", idIndicationofBitrateAdaptation),
  ("id-PduSessionExpectedUEActivityBehaviour", idPduSessionExpectedUEActivityBehaviour),
  ("id-OldAssociatedQosFlowList-ULendmarkerexpected", idOldAssociatedQosFlowListULendmarkerexpected),
  ("id-PNI-NPN-AreaScopeofMDT", idPNINPNAreaScopeofMDT),
  ("id-NetworkSliceAreaScopeofMDT", idNetworkSliceAreaScopeofMDT),
  ("id-MN-only-MDT-collection", idMNonlyMDTcollection)]

-- The ASN.1 values, for cross-checking against `asn1/38413.asn`.
#guard allIds.map (·.2) == [10, 85, 29, 15, 105, 22, 61, 101, 39, 59, 78, 106, 19, 262, 110, 18, 119, 93, 41, 37, 73, 0, 108, 34, 36, 33, 91, 28, 146, 165, 177, 199, 205, 209, 216, 215, 218, 217, 219, 222, 234, 254, 264, 206, 326, 335, 345, 346, 347, 373, 374, 375, 376, 377, 378, 400, 403, 414, 430, 450, 455, 53, 56, 259, 333, 427, 121, 269, 100, 76, 57, 237, 453, 77, 68, 359, 69, 268, 84, 130, 139, 126, 127, 134, 138, 129, 136, 166, 195, 186, 190, 197, 318, 394, 223, 280, 118, 282, 332, 343, 344, 365, 405, 477, 478, 495, 255, 257, 150, 161, 160, 261, 182, 253, 286, 288, 323, 328, 355, 382, 420, 437, 267, 324, 356, 163, 284, 354, 266, 152, 164, 172, 249, 283, 153, 192, 198, 27, 309, 423, 426, 155, 191, 184, 154, 185, 277, 181, 276, 422, 488, 490, 491, 281, 159, 409, 447, 433]

#guard (allIds.map (·.2)).eraseDups.length == allIds.length

/-! ## Radio network cause values (`CauseRadioNetwork`, index in the enumeration) -/

/-- `handover-cancelled`. -/
def causeHandoverCancelled : Nat := 5
/-- `ho-failure-in-target-5GC-ngran-node-or-target-system`. -/
def causeHoFailureInTarget : Nat := 7
/-- `ho-target-not-allowed`. -/
def causeHoTargetNotAllowed : Nat := 8
/-- `tngrelocoverall-expiry`. -/
def causeTNGRelocOverallExpiry : Nat := 9
/-- `tngrelocprep-expiry`. -/
def causeTNGRelocPrepExpiry : Nat := 10
/-- `cell-not-available`. -/
def causeCellNotAvailable : Nat := 11
/-- `no-radio-resources-available-in-target-cell`. -/
def causeNoRadioResourcesInTarget : Nat := 13
/-- `interaction-with-other-procedure`. -/
def causeInteractionWithOtherProcedure : Nat := 25
/-- `encryption-and-or-integrity-protection-algorithms-not-supported`. -/
def causeAlgorithmsNotSupported : Nat := 30
/-- `ng-intra-system-handover-triggered`. -/
def causeNgIntraSystemHandoverTriggered : Nat := 31
/-- `ng-inter-system-handover-triggered`. -/
def causeNgInterSystemHandoverTriggered : Nat := 32
/-- `slice-not-supported`. -/
def causeSliceNotSupported : Nat := 39
/-- `npn-access-denied`. -/
def causeNpnAccessDenied : Nat := 49
/-- `cag-only-access-denied`. -/
def causeCagOnlyAccessDenied : Nat := 50

#guard causeTNGRelocPrepExpiry == 10 && causeNgIntraSystemHandoverTriggered == 31

end FiveGLean.TS38413.Mobility
