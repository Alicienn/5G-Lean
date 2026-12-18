/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Identifiers used by the UE context management procedures (TS 38.413 clause 8.3)

`ProtocolIE-ID` values of clause 9.4.7 (and of `asn1/38413.asn`, module
`NGAP-Constants`) for the IEs of the messages of clause 8.3 and for the IEs
carried in the extension containers of `CoreNetworkAssistanceInformationForInactive`.
The name of a constant is the ASN.1 name without hyphens: `id-AMF-UE-NGAP-ID`
is `idAMFUENGAPID`. The `#guard` list at the end repeats a selection of values
for an easy cross-check against the ASN.1 module.
-/

namespace FiveGLean.TS38413.UeContext

/-! ## Protocol IE identifiers -/

/-- `id-AMF-UE-NGAP-ID` -/
def idAMFUENGAPID : Nat := 10

/-- `id-RAN-UE-NGAP-ID` -/
def idRANUENGAPID : Nat := 85

/-- `id-OldAMF` -/
def idOldAMF : Nat := 48

/-- `id-UEAggregateMaximumBitRate` -/
def idUEAggregateMaximumBitRate : Nat := 110

/-- `id-CoreNetworkAssistanceInformationForInactive` -/
def idCoreNetworkAssistanceInformationForInactive : Nat := 18

/-- `id-GUAMI` -/
def idGUAMI : Nat := 28

/-- `id-PDUSessionResourceSetupListCxtReq` -/
def idPDUSessionResourceSetupListCxtReq : Nat := 71

/-- `id-AllowedNSSAI` -/
def idAllowedNSSAI : Nat := 0

/-- `id-UESecurityCapabilities` -/
def idUESecurityCapabilities : Nat := 119

/-- `id-SecurityKey` -/
def idSecurityKey : Nat := 94

/-- `id-TraceActivation` -/
def idTraceActivation : Nat := 108

/-- `id-MobilityRestrictionList` -/
def idMobilityRestrictionList : Nat := 36

/-- `id-UERadioCapability` -/
def idUERadioCapability : Nat := 117

/-- `id-IndexToRFSP` -/
def idIndexToRFSP : Nat := 31

/-- `id-MaskedIMEISV` -/
def idMaskedIMEISV : Nat := 34

/-- `id-NAS-PDU` -/
def idNASPDU : Nat := 38

/-- `id-EmergencyFallbackIndicator` -/
def idEmergencyFallbackIndicator : Nat := 24

/-- `id-RRCInactiveTransitionReportRequest` -/
def idRRCInactiveTransitionReportRequest : Nat := 91

/-- `id-UERadioCapabilityForPaging` -/
def idUERadioCapabilityForPaging : Nat := 118

/-- `id-RedirectionVoiceFallback` -/
def idRedirectionVoiceFallback : Nat := 146

/-- `id-LocationReportingRequestType` -/
def idLocationReportingRequestType : Nat := 33

/-- `id-CNAssistedRANTuning` -/
def idCNAssistedRANTuning : Nat := 165

/-- `id-SRVCCOperationPossible` -/
def idSRVCCOperationPossible : Nat := 177

/-- `id-IAB-Authorized` -/
def idIABAuthorized : Nat := 199

/-- `id-Enhanced-CoverageRestriction` -/
def idEnhancedCoverageRestriction : Nat := 205

/-- `id-Extended-ConnectedTime` -/
def idExtendedConnectedTime : Nat := 206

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

/-- `id-RGLevelWirelineAccessCharacteristics` -/
def idRGLevelWirelineAccessCharacteristics : Nat := 238

/-- `id-ManagementBasedMDTPLMNList` -/
def idManagementBasedMDTPLMNList : Nat := 254

/-- `id-UERadioCapabilityID` -/
def idUERadioCapabilityID : Nat := 264

/-- `id-TimeSyncAssistanceInfo` -/
def idTimeSyncAssistanceInfo : Nat := 326

/-- `id-QMCConfigInfo` -/
def idQMCConfigInfo : Nat := 328

/-- `id-TargetNSSAIInformation` -/
def idTargetNSSAIInformation : Nat := 334

/-- `id-UESliceMaximumBitRateList` -/
def idUESliceMaximumBitRateList : Nat := 335

/-- `id-FiveG-ProSeAuthorized` -/
def idFiveGProSeAuthorized : Nat := 345

/-- `id-FiveG-ProSeUEPC5AggregateMaximumBitRate` -/
def idFiveGProSeUEPC5AggregateMaximumBitRate : Nat := 346

/-- `id-FiveG-ProSePC5QoSParameters` -/
def idFiveGProSePC5QoSParameters : Nat := 347

/-- `id-NetworkControlledRepeaterAuthorized` -/
def idNetworkControlledRepeaterAuthorized : Nat := 367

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

/-- `id-Partially-Allowed-NSSAI` -/
def idPartiallyAllowedNSSAI : Nat := 414

/-- `id-SLPositioningRangingServiceInfo` -/
def idSLPositioningRangingServiceInfo : Nat := 430

/-- `id-ExtendedOldAMF` -/
def idExtendedOldAMF : Nat := 443

/-- `id-AMF-UE-NGAP-ID2` -/
def idAMFUENGAPID2 : Nat := 450

/-- `id-PDUSessionResourceSetupListCxtRes` -/
def idPDUSessionResourceSetupListCxtRes : Nat := 72

/-- `id-PDUSessionResourceFailedToSetupListCxtRes` -/
def idPDUSessionResourceFailedToSetupListCxtRes : Nat := 55

/-- `id-CriticalityDiagnostics` -/
def idCriticalityDiagnostics : Nat := 19

/-- `id-PDUSessionResourceFailedToSetupListCxtFail` -/
def idPDUSessionResourceFailedToSetupListCxtFail : Nat := 132

/-- `id-Cause` -/
def idCause : Nat := 15

/-- `id-PDUSessionResourceListCxtRelReq` -/
def idPDUSessionResourceListCxtRelReq : Nat := 133

/-- `id-GW-Context-Release-Indication` -/
def idGWContextReleaseIndication : Nat := 452

/-- `id-UE-NGAP-IDs` -/
def idUENGAPIDs : Nat := 114

/-- `id-UserLocationInformation` -/
def idUserLocationInformation : Nat := 121

/-- `id-InfoOnRecommendedCellsAndRANNodesForPaging` -/
def idInfoOnRecommendedCellsAndRANNodesForPaging : Nat := 32

/-- `id-PDUSessionResourceListCxtRelCpl` -/
def idPDUSessionResourceListCxtRelCpl : Nat := 60

/-- `id-PagingAssisDataforCEcapabUE` -/
def idPagingAssisDataforCEcapabUE : Nat := 207

/-- `id-RANPagingPriority` -/
def idRANPagingPriority : Nat := 83

/-- `id-NewAMF-UE-NGAP-ID` -/
def idNewAMFUENGAPID : Nat := 40

/-- `id-NewGUAMI` -/
def idNewGUAMI : Nat := 162

/-- `id-QMCDeactivation` -/
def idQMCDeactivation : Nat := 329

/-- `id-ManagementBasedMDTPLMNModificationList` -/
def idManagementBasedMDTPLMNModificationList : Nat := 359

/-- `id-RRCState` -/
def idRRCState : Nat := 92

/-- `id-EndIndication` -/
def idEndIndication : Nat := 226

/-- `id-S-NSSAI` -/
def idSNSSAI : Nat := 148

/-- `id-DL-CP-SecurityInformation` -/
def idDLCPSecurityInformation : Nat := 212

/-- `id-NB-IoT-UEPriority` -/
def idNBIoTUEPriority : Nat := 210

/-- `id-FiveG-S-TMSI` -/
def idFiveGSTMSI : Nat := 26

/-- `id-EUTRA-CGI` -/
def idEUTRACGI : Nat := 25

/-- `id-TAI` -/
def idTAI : Nat := 213

/-- `id-UL-CP-SecurityInformation` -/
def idULCPSecurityInformation : Nat := 211

/-- `id-PDUSessionResourceSuspendListSUSReq` -/
def idPDUSessionResourceSuspendListSUSReq : Nat := 231

/-- `id-SecurityContext` -/
def idSecurityContext : Nat := 93

/-- `id-RRC-Resume-Cause` -/
def idRRCResumeCause : Nat := 237

/-- `id-PDUSessionResourceResumeListRESReq` -/
def idPDUSessionResourceResumeListRESReq : Nat := 232

/-- `id-PDUSessionResourceFailedToResumeListRESReq` -/
def idPDUSessionResourceFailedToResumeListRESReq : Nat := 229

/-- `id-Suspend-Request-Indication` -/
def idSuspendRequestIndication : Nat := 235

/-- `id-PDUSessionResourceResumeListRESRes` -/
def idPDUSessionResourceResumeListRESRes : Nat := 233

/-- `id-PDUSessionResourceFailedToResumeListRESRes` -/
def idPDUSessionResourceFailedToResumeListRESRes : Nat := 230

/-- `id-Suspend-Response-Indication` -/
def idSuspendResponseIndication : Nat := 236

/-- `id-FiveGCAction` -/
def idFiveGCAction : Nat := 406

/-- `id-PDUSessionListMTCommHReq` -/
def idPDUSessionListMTCommHReq : Nat := 431

/-- `id-PagingPolicyDifferentiation` -/
def idPagingPolicyDifferentiation : Nat := 407

/-- `id-DL-Signalling` -/
def idDLSignalling : Nat := 408

/-- `id-EUTRA-PagingeDRXInformation` -/
def idEUTRAPagingeDRXInformation : Nat := 223

/-- `id-ExtendedUEIdentityIndexValue` -/
def idExtendedUEIdentityIndexValue : Nat := 280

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

/-- `id-UEContextRequest` -/
def idUEContextRequest : Nat := 112

/-! ## Cross-check -/

#guard idAMFUENGAPID == 10
#guard idRANUENGAPID == 85
#guard idOldAMF == 48
#guard idUEAggregateMaximumBitRate == 110
#guard idCoreNetworkAssistanceInformationForInactive == 18
#guard idGUAMI == 28
#guard idPDUSessionResourceSetupListCxtReq == 71
#guard idAllowedNSSAI == 0
#guard idUESecurityCapabilities == 119
#guard idSecurityKey == 94
#guard idTraceActivation == 108
#guard idMobilityRestrictionList == 36
#guard idUERadioCapability == 117
#guard idIndexToRFSP == 31
#guard idMaskedIMEISV == 34
#guard idNASPDU == 38
#guard idEmergencyFallbackIndicator == 24
#guard idRRCInactiveTransitionReportRequest == 91
#guard idUERadioCapabilityForPaging == 118
#guard idRedirectionVoiceFallback == 146
#guard idLocationReportingRequestType == 33
#guard idCNAssistedRANTuning == 165
#guard idSRVCCOperationPossible == 177
#guard idIABAuthorized == 199
#guard idEnhancedCoverageRestriction == 205
#guard idExtendedConnectedTime == 206
#guard idUEDifferentiationInfo == 209
#guard idNRV2XServicesAuthorized == 216
#guard idLTEV2XServicesAuthorized == 215
#guard idNRUESidelinkAggregateMaximumBitrate == 218
#guard idLTEUESidelinkAggregateMaximumBitrate == 217
#guard idPC5QoSParameters == 219
#guard idCEmodeBrestricted == 222
#guard idUEUPCIoTSupport == 234
#guard idRGLevelWirelineAccessCharacteristics == 238
#guard idManagementBasedMDTPLMNList == 254
#guard idUERadioCapabilityID == 264
#guard idTimeSyncAssistanceInfo == 326
#guard idQMCConfigInfo == 328
#guard idTargetNSSAIInformation == 334
#guard idUESliceMaximumBitRateList == 335
#guard idFiveGProSeAuthorized == 345
#guard idFiveGProSeUEPC5AggregateMaximumBitRate == 346
#guard idFiveGProSePC5QoSParameters == 347
#guard idNetworkControlledRepeaterAuthorized == 367
#guard idAerialUEsubscriptionInformation == 373
#guard idNRA2XServicesAuthorized == 374
#guard idLTEA2XServicesAuthorized == 375
#guard idNRA2XUEPC5AggregateMaximumBitRate == 376
#guard idLTEA2XUEPC5AggregateMaximumBitRate == 377
#guard idA2XPC5QoSParameters == 378
#guard idMobileIABAuthorized == 400
#guard idPartiallyAllowedNSSAI == 414
#guard idSLPositioningRangingServiceInfo == 430
#guard idExtendedOldAMF == 443
#guard idAMFUENGAPID2 == 450
#guard idPDUSessionResourceSetupListCxtRes == 72
#guard idPDUSessionResourceFailedToSetupListCxtRes == 55
#guard idCriticalityDiagnostics == 19
#guard idPDUSessionResourceFailedToSetupListCxtFail == 132
#guard idCause == 15
#guard idPDUSessionResourceListCxtRelReq == 133
#guard idGWContextReleaseIndication == 452
#guard idUENGAPIDs == 114
#guard idUserLocationInformation == 121
#guard idInfoOnRecommendedCellsAndRANNodesForPaging == 32
#guard idPDUSessionResourceListCxtRelCpl == 60
#guard idPagingAssisDataforCEcapabUE == 207
#guard idRANPagingPriority == 83
#guard idNewAMFUENGAPID == 40
#guard idNewGUAMI == 162
#guard idQMCDeactivation == 329
#guard idManagementBasedMDTPLMNModificationList == 359
#guard idRRCState == 92
#guard idEndIndication == 226
#guard idSNSSAI == 148
#guard idDLCPSecurityInformation == 212
#guard idNBIoTUEPriority == 210
#guard idFiveGSTMSI == 26
#guard idEUTRACGI == 25
#guard idTAI == 213
#guard idULCPSecurityInformation == 211
#guard idPDUSessionResourceSuspendListSUSReq == 231
#guard idSecurityContext == 93
#guard idRRCResumeCause == 237
#guard idPDUSessionResourceResumeListRESReq == 232
#guard idPDUSessionResourceFailedToResumeListRESReq == 229
#guard idSuspendRequestIndication == 235
#guard idPDUSessionResourceResumeListRESRes == 233
#guard idPDUSessionResourceFailedToResumeListRESRes == 230
#guard idSuspendResponseIndication == 236
#guard idFiveGCAction == 406
#guard idPDUSessionListMTCommHReq == 431
#guard idPagingPolicyDifferentiation == 407
#guard idDLSignalling == 408
#guard idEUTRAPagingeDRXInformation == 223
#guard idExtendedUEIdentityIndexValue == 280
#guard idMicoAllPLMN == 282
#guard idNRPagingeDRXInformation == 332
#guard idPagingCauseIndicationForVoiceService == 343
#guard idPEIPSassistanceInformation == 344
#guard idHashedUEIdentityIndexValue == 365
#guard idCNMTCommunicationHandling == 405
#guard idLPWUSPSAssistanceInformation == 477
#guard idFurtherExtendedUEIdentityIndexValue == 478
#guard idLPWUSDisableIndication == 495
#guard idUEContextRequest == 112

end FiveGLean.TS38413.UeContext
