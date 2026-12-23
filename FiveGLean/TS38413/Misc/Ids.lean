/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Message

/-!
# Identifiers and message shapes of the miscellaneous NGAP procedures (TS 38.413 8.9 to 8.20)

`ProtocolIE-ID` values (from the ASN.1 module of clause 9.4.7, `id-...`), and for
every message of the group the list of its top-level IEs with the criticality
and the presence given in clause 9.2 / the ASN.1 `...IEs` sets. The two UE NGAP
IDs (10 and 85) are carried by the fields `NgMsg.amfUeId` and `NgMsg.ranUeId`,
not by `NgMsg.ies`.
-/

namespace FiveGLean.TS38413.Misc

/-- `id-AMF-UE-NGAP-ID` -/
def idAMFUENGAPID : Nat := 10
/-- `id-BroadcastCancelledAreaList` -/
def idBroadcastCancelledAreaList : Nat := 12
/-- `id-BroadcastCompletedAreaList` -/
def idBroadcastCompletedAreaList : Nat := 13
/-- `id-CancelAllWarningMessages` -/
def idCancelAllWarningMessages : Nat := 14
/-- `id-Cause` -/
def idCause : Nat := 15
/-- `id-CellIDListForRestart` -/
def idCellIDListForRestart : Nat := 16
/-- `id-ConcurrentWarningMessageInd` -/
def idConcurrentWarningMessageInd : Nat := 17
/-- `id-CriticalityDiagnostics` -/
def idCriticalityDiagnostics : Nat := 19
/-- `id-DataCodingScheme` -/
def idDataCodingScheme : Nat := 20
/-- `id-EmergencyAreaIDListForRestart` -/
def idEmergencyAreaIDListForRestart : Nat := 23
/-- `id-GlobalRANNodeID` -/
def idGlobalRANNodeID : Nat := 27
/-- `id-IMSVoiceSupportIndicator` -/
def idIMSVoiceSupportIndicator : Nat := 30
/-- `id-LocationReportingRequestType` -/
def idLocationReportingRequestType : Nat := 33
/-- `id-MessageIdentifier` -/
def idMessageIdentifier : Nat := 35
/-- `id-NGRAN-CGI` -/
def idNGRANCGI : Nat := 43
/-- `id-NGRANTraceID` -/
def idNGRANTraceID : Nat := 44
/-- `id-NRPPa-PDU` -/
def idNRPPaPDU : Nat := 46
/-- `id-NumberOfBroadcastsRequested` -/
def idNumberOfBroadcastsRequested : Nat := 47
/-- `id-PWSFailedCellIDList` -/
def idPWSFailedCellIDList : Nat := 81
/-- `id-RAN-UE-NGAP-ID` -/
def idRANUENGAPID : Nat := 85
/-- `id-RepetitionPeriod` -/
def idRepetitionPeriod : Nat := 87
/-- `id-RoutingID` -/
def idRoutingID : Nat := 89
/-- `id-SerialNumber` -/
def idSerialNumber : Nat := 95
/-- `id-TAIListForRestart` -/
def idTAIListForRestart : Nat := 104
/-- `id-TraceActivation` -/
def idTraceActivation : Nat := 108
/-- `id-TraceCollectionEntityIPAddress` -/
def idTraceCollectionEntityIPAddress : Nat := 109
/-- `id-UEPresenceInAreaOfInterestList` -/
def idUEPresenceInAreaOfInterestList : Nat := 116
/-- `id-UERadioCapability` -/
def idUERadioCapability : Nat := 117
/-- `id-UERadioCapabilityForPaging` -/
def idUERadioCapabilityForPaging : Nat := 118
/-- `id-UserLocationInformation` -/
def idUserLocationInformation : Nat := 121
/-- `id-WarningAreaList` -/
def idWarningAreaList : Nat := 122
/-- `id-WarningMessageContents` -/
def idWarningMessageContents : Nat := 123
/-- `id-WarningSecurityInfo` -/
def idWarningSecurityInfo : Nat := 124
/-- `id-WarningType` -/
def idWarningType : Nat := 125
/-- `id-WarningAreaCoordinates` -/
def idWarningAreaCoordinates : Nat := 141
/-- `id-PDUSessionResourceSecondaryRATUsageList` -/
def idPDUSessionResourceSecondaryRATUsageList : Nat := 142
/-- `id-HandoverFlag` -/
def idHandoverFlag : Nat := 143
/-- `id-S-NSSAI` -/
def idSNSSAI : Nat := 148
/-- `id-LocationReportingAdditionalInfo` -/
def idLocationReportingAdditionalInfo : Nat := 170
/-- `id-RIMInformationTransfer` -/
def idRIMInformationTransfer : Nat := 175
/-- `id-UERadioCapabilityForPagingOfNB-IoT` -/
def idUERadioCapabilityForPagingOfNBIoT : Nat := 214
/-- `id-MDTConfiguration` -/
def idMDTConfiguration : Nat := 255
/-- `id-PrivacyIndicator` -/
def idPrivacyIndicator : Nat := 256
/-- `id-TraceCollectionEntityURI` -/
def idTraceCollectionEntityURI : Nat := 257
/-- `id-UERadioCapabilityID` -/
def idUERadioCapabilityID : Nat := 264
/-- `id-UERadioCapability-EUTRA-Format` -/
def idUERadioCapabilityEUTRAFormat : Nat := 265
/-- `id-MBS-AreaSessionID` -/
def idMBSAreaSessionID : Nat := 295
/-- `id-MBS-QoSFlowsToBeSetupModList` -/
def idMBSQoSFlowsToBeSetupModList : Nat := 297
/-- `id-MBS-ServiceArea` -/
def idMBSServiceArea : Nat := 298
/-- `id-MBS-SessionID` -/
def idMBSSessionID : Nat := 299
/-- `id-MBS-DistributionReleaseRequestTransfer` -/
def idMBSDistributionReleaseRequestTransfer : Nat := 300
/-- `id-MBS-DistributionSetupRequestTransfer` -/
def idMBSDistributionSetupRequestTransfer : Nat := 301
/-- `id-MBS-DistributionSetupResponseTransfer` -/
def idMBSDistributionSetupResponseTransfer : Nat := 302
/-- `id-MBS-DistributionSetupUnsuccessfulTransfer` -/
def idMBSDistributionSetupUnsuccessfulTransfer : Nat := 303
/-- `id-MulticastSessionActivationRequestTransfer` -/
def idMulticastSessionActivationRequestTransfer : Nat := 304
/-- `id-MulticastSessionDeactivationRequestTransfer` -/
def idMulticastSessionDeactivationRequestTransfer : Nat := 305
/-- `id-MulticastSessionUpdateRequestTransfer` -/
def idMulticastSessionUpdateRequestTransfer : Nat := 306
/-- `id-MBSSessionSetupFailureTransfer` -/
def idMBSSessionSetupFailureTransfer : Nat := 314
/-- `id-MBSSessionSetupRequestTransfer` -/
def idMBSSessionSetupRequestTransfer : Nat := 315
/-- `id-MBSSessionSetupResponseTransfer` -/
def idMBSSessionSetupResponseTransfer : Nat := 316
/-- `id-MBSSessionModificationFailureTransfer` -/
def idMBSSessionModificationFailureTransfer : Nat := 348
/-- `id-MBSSessionModificationRequestTransfer` -/
def idMBSSessionModificationRequestTransfer : Nat := 349
/-- `id-MBSSessionModificationResponseTransfer` -/
def idMBSSessionModificationResponseTransfer : Nat := 350
/-- `id-MBS-QoSFlowToReleaseList` -/
def idMBSQoSFlowToReleaseList : Nat := 351
/-- `id-MBS-SessionTNLInfo5GC` -/
def idMBSSessionTNLInfo5GC : Nat := 352
/-- `id-MBS-SessionFSAIDList` -/
def idMBSSessionFSAIDList : Nat := 357
/-- `id-MBSSessionReleaseResponseTransfer` -/
def idMBSSessionReleaseResponseTransfer : Nat := 358
/-- `id-AdditionalCancelledlocationReportingReferenceIDList` -/
def idAdditionalCancelledlocationReportingReferenceIDList : Nat := 368
/-- `id-SupportedUETypeList` -/
def idSupportedUETypeList : Nat := 372
/-- `id-RANTimingSynchronisationStatusInfo` -/
def idRANTimingSynchronisationStatusInfo : Nat := 387
/-- `id-RAN-TSSRequestType` -/
def idRANTSSRequestType : Nat := 388
/-- `id-RAN-TSSScope` -/
def idRANTSSScope : Nat := 389
/-- `id-PNI-NPN-AreaScopeofMDT` -/
def idPNINPNAreaScopeofMDT : Nat := 409
/-- `id-AssociatedSessionID` -/
def idAssociatedSessionID : Nat := 415
/-- `id-BroadcastTransportFailureTransfer` -/
def idBroadcastTransportFailureTransfer : Nat := 417
/-- `id-BroadcastTransportRequestTransfer` -/
def idBroadcastTransportRequestTransfer : Nat := 418
/-- `id-BroadcastTransportResponseTransfer` -/
def idBroadcastTransportResponseTransfer : Nat := 419
/-- `id-XrDeviceWith2Rx` -/
def idXrDeviceWith2Rx : Nat := 428
/-- `id-MN-only-MDT-collection` -/
def idMNonlyMDTcollection : Nat := 433
/-- `id-MBS-NGUFailureIndication` -/
def idMBSNGUFailureIndication : Nat := 434
/-- `id-TAIMBSSupportList` -/
def idTAIMBSSupportList : Nat := 441
/-- `id-MBS-UP-FailureIndication` -/
def idMBSUPFailureIndication : Nat := 444
/-- `id-Aerial-UE-FlightInformationOngoingReporting-failed` -/
def idAerialUEFlightInformationOngoingReportingfailed : Nat := 446
/-- `id-NetworkSliceAreaScopeofMDT` -/
def idNetworkSliceAreaScopeofMDT : Nat := 447
/-- `id-InventoryRequestTransfer` -/
def idInventoryRequestTransfer : Nat := 456
/-- `id-InventoryResponseTransfer` -/
def idInventoryResponseTransfer : Nat := 457
/-- `id-InventoryFailureTransfer` -/
def idInventoryFailureTransfer : Nat := 458
/-- `id-InventoryReportTransfer` -/
def idInventoryReportTransfer : Nat := 459
/-- `id-CommandRequestTransfer` -/
def idCommandRequestTransfer : Nat := 460
/-- `id-CommandResponseTransfer` -/
def idCommandResponseTransfer : Nat := 461
/-- `id-CommandFailureTransfer` -/
def idCommandFailureTransfer : Nat := 462
/-- `id-AIOTSessionReleaseCommandTransfer` -/
def idAIOTSessionReleaseCommandTransfer : Nat := 463
/-- `id-AIOTSessionReleaseCompleteTransfer` -/
def idAIOTSessionReleaseCompleteTransfer : Nat := 464
/-- `id-AIOTSessionReleaseRequestTransfer` -/
def idAIOTSessionReleaseRequestTransfer : Nat := 465
/-- `id-AIoT-CorrelationIdentifier` -/
def idAIoTCorrelationIdentifier : Nat := 466
/-- `id-AIOTFIdentifier` -/
def idAIOTFIdentifier : Nat := 467
/-- `id-AIoT-InventoryAssistanceInformation` -/
def idAIoTInventoryAssistanceInformation : Nat := 470
/-- `id-AIoT-FollowonCommandIndication` -/
def idAIoTFollowonCommandIndication : Nat := 471
/-- `id-RAN-AIOT-Device-NGAP-ID` -/
def idRANAIOTDeviceNGAPID : Nat := 472
/-- `id-Aerial-UE-FlightInformationReportingControlList` -/
def idAerialUEFlightInformationReportingControlList : Nat := 494

def idsTable : List (String × Nat × Nat) := [
  ("id-AMF-UE-NGAP-ID", idAMFUENGAPID, 10),
  ("id-BroadcastCancelledAreaList", idBroadcastCancelledAreaList, 12),
  ("id-BroadcastCompletedAreaList", idBroadcastCompletedAreaList, 13),
  ("id-CancelAllWarningMessages", idCancelAllWarningMessages, 14),
  ("id-Cause", idCause, 15),
  ("id-CellIDListForRestart", idCellIDListForRestart, 16),
  ("id-ConcurrentWarningMessageInd", idConcurrentWarningMessageInd, 17),
  ("id-CriticalityDiagnostics", idCriticalityDiagnostics, 19),
  ("id-DataCodingScheme", idDataCodingScheme, 20),
  ("id-EmergencyAreaIDListForRestart", idEmergencyAreaIDListForRestart, 23),
  ("id-GlobalRANNodeID", idGlobalRANNodeID, 27),
  ("id-IMSVoiceSupportIndicator", idIMSVoiceSupportIndicator, 30),
  ("id-LocationReportingRequestType", idLocationReportingRequestType, 33),
  ("id-MessageIdentifier", idMessageIdentifier, 35),
  ("id-NGRAN-CGI", idNGRANCGI, 43),
  ("id-NGRANTraceID", idNGRANTraceID, 44),
  ("id-NRPPa-PDU", idNRPPaPDU, 46),
  ("id-NumberOfBroadcastsRequested", idNumberOfBroadcastsRequested, 47),
  ("id-PWSFailedCellIDList", idPWSFailedCellIDList, 81),
  ("id-RAN-UE-NGAP-ID", idRANUENGAPID, 85),
  ("id-RepetitionPeriod", idRepetitionPeriod, 87),
  ("id-RoutingID", idRoutingID, 89),
  ("id-SerialNumber", idSerialNumber, 95),
  ("id-TAIListForRestart", idTAIListForRestart, 104),
  ("id-TraceActivation", idTraceActivation, 108),
  ("id-TraceCollectionEntityIPAddress", idTraceCollectionEntityIPAddress, 109),
  ("id-UEPresenceInAreaOfInterestList", idUEPresenceInAreaOfInterestList, 116),
  ("id-UERadioCapability", idUERadioCapability, 117),
  ("id-UERadioCapabilityForPaging", idUERadioCapabilityForPaging, 118),
  ("id-UserLocationInformation", idUserLocationInformation, 121),
  ("id-WarningAreaList", idWarningAreaList, 122),
  ("id-WarningMessageContents", idWarningMessageContents, 123),
  ("id-WarningSecurityInfo", idWarningSecurityInfo, 124),
  ("id-WarningType", idWarningType, 125),
  ("id-WarningAreaCoordinates", idWarningAreaCoordinates, 141),
  ("id-PDUSessionResourceSecondaryRATUsageList", idPDUSessionResourceSecondaryRATUsageList, 142),
  ("id-HandoverFlag", idHandoverFlag, 143),
  ("id-S-NSSAI", idSNSSAI, 148),
  ("id-LocationReportingAdditionalInfo", idLocationReportingAdditionalInfo, 170),
  ("id-RIMInformationTransfer", idRIMInformationTransfer, 175),
  ("id-UERadioCapabilityForPagingOfNB-IoT", idUERadioCapabilityForPagingOfNBIoT, 214),
  ("id-MDTConfiguration", idMDTConfiguration, 255),
  ("id-PrivacyIndicator", idPrivacyIndicator, 256),
  ("id-TraceCollectionEntityURI", idTraceCollectionEntityURI, 257),
  ("id-UERadioCapabilityID", idUERadioCapabilityID, 264),
  ("id-UERadioCapability-EUTRA-Format", idUERadioCapabilityEUTRAFormat, 265),
  ("id-MBS-AreaSessionID", idMBSAreaSessionID, 295),
  ("id-MBS-QoSFlowsToBeSetupModList", idMBSQoSFlowsToBeSetupModList, 297),
  ("id-MBS-ServiceArea", idMBSServiceArea, 298),
  ("id-MBS-SessionID", idMBSSessionID, 299),
  ("id-MBS-DistributionReleaseRequestTransfer", idMBSDistributionReleaseRequestTransfer, 300),
  ("id-MBS-DistributionSetupRequestTransfer", idMBSDistributionSetupRequestTransfer, 301),
  ("id-MBS-DistributionSetupResponseTransfer", idMBSDistributionSetupResponseTransfer, 302),
  ("id-MBS-DistributionSetupUnsuccessfulTransfer", idMBSDistributionSetupUnsuccessfulTransfer, 303),
  ("id-MulticastSessionActivationRequestTransfer", idMulticastSessionActivationRequestTransfer, 304),
  ("id-MulticastSessionDeactivationRequestTransfer", idMulticastSessionDeactivationRequestTransfer, 305),
  ("id-MulticastSessionUpdateRequestTransfer", idMulticastSessionUpdateRequestTransfer, 306),
  ("id-MBSSessionSetupFailureTransfer", idMBSSessionSetupFailureTransfer, 314),
  ("id-MBSSessionSetupRequestTransfer", idMBSSessionSetupRequestTransfer, 315),
  ("id-MBSSessionSetupResponseTransfer", idMBSSessionSetupResponseTransfer, 316),
  ("id-MBSSessionModificationFailureTransfer", idMBSSessionModificationFailureTransfer, 348),
  ("id-MBSSessionModificationRequestTransfer", idMBSSessionModificationRequestTransfer, 349),
  ("id-MBSSessionModificationResponseTransfer", idMBSSessionModificationResponseTransfer, 350),
  ("id-MBS-QoSFlowToReleaseList", idMBSQoSFlowToReleaseList, 351),
  ("id-MBS-SessionTNLInfo5GC", idMBSSessionTNLInfo5GC, 352),
  ("id-MBS-SessionFSAIDList", idMBSSessionFSAIDList, 357),
  ("id-MBSSessionReleaseResponseTransfer", idMBSSessionReleaseResponseTransfer, 358),
  ("id-AdditionalCancelledlocationReportingReferenceIDList", idAdditionalCancelledlocationReportingReferenceIDList, 368),
  ("id-SupportedUETypeList", idSupportedUETypeList, 372),
  ("id-RANTimingSynchronisationStatusInfo", idRANTimingSynchronisationStatusInfo, 387),
  ("id-RAN-TSSRequestType", idRANTSSRequestType, 388),
  ("id-RAN-TSSScope", idRANTSSScope, 389),
  ("id-PNI-NPN-AreaScopeofMDT", idPNINPNAreaScopeofMDT, 409),
  ("id-AssociatedSessionID", idAssociatedSessionID, 415),
  ("id-BroadcastTransportFailureTransfer", idBroadcastTransportFailureTransfer, 417),
  ("id-BroadcastTransportRequestTransfer", idBroadcastTransportRequestTransfer, 418),
  ("id-BroadcastTransportResponseTransfer", idBroadcastTransportResponseTransfer, 419),
  ("id-XrDeviceWith2Rx", idXrDeviceWith2Rx, 428),
  ("id-MN-only-MDT-collection", idMNonlyMDTcollection, 433),
  ("id-MBS-NGUFailureIndication", idMBSNGUFailureIndication, 434),
  ("id-TAIMBSSupportList", idTAIMBSSupportList, 441),
  ("id-MBS-UP-FailureIndication", idMBSUPFailureIndication, 444),
  ("id-Aerial-UE-FlightInformationOngoingReporting-failed", idAerialUEFlightInformationOngoingReportingfailed, 446),
  ("id-NetworkSliceAreaScopeofMDT", idNetworkSliceAreaScopeofMDT, 447),
  ("id-InventoryRequestTransfer", idInventoryRequestTransfer, 456),
  ("id-InventoryResponseTransfer", idInventoryResponseTransfer, 457),
  ("id-InventoryFailureTransfer", idInventoryFailureTransfer, 458),
  ("id-InventoryReportTransfer", idInventoryReportTransfer, 459),
  ("id-CommandRequestTransfer", idCommandRequestTransfer, 460),
  ("id-CommandResponseTransfer", idCommandResponseTransfer, 461),
  ("id-CommandFailureTransfer", idCommandFailureTransfer, 462),
  ("id-AIOTSessionReleaseCommandTransfer", idAIOTSessionReleaseCommandTransfer, 463),
  ("id-AIOTSessionReleaseCompleteTransfer", idAIOTSessionReleaseCompleteTransfer, 464),
  ("id-AIOTSessionReleaseRequestTransfer", idAIOTSessionReleaseRequestTransfer, 465),
  ("id-AIoT-CorrelationIdentifier", idAIoTCorrelationIdentifier, 466),
  ("id-AIOTFIdentifier", idAIOTFIdentifier, 467),
  ("id-AIoT-InventoryAssistanceInformation", idAIoTInventoryAssistanceInformation, 470),
  ("id-AIoT-FollowonCommandIndication", idAIoTFollowonCommandIndication, 471),
  ("id-RAN-AIOT-Device-NGAP-ID", idRANAIOTDeviceNGAPID, 472),
  ("id-Aerial-UE-FlightInformationReportingControlList", idAerialUEFlightInformationReportingControlList, 494)]

-- The identifiers are pairwise distinct and equal to the ASN.1 values.
#guard idsTable.all fun (_, v, n) => v == n
#guard (idsTable.map (fun (_, _, n) => n)).eraseDups.length == idsTable.length
#guard idMessageIdentifier == 35 && idSerialNumber == 95 && idRoutingID == 89
#guard idMBSSessionID == 299 && idAIOTFIdentifier == 467 && idCause == 15

/-- The top-level IEs of each message of the group: `(id, criticality, presence)`, in the
order of the ASN.1 definition. Messages that are not in the group have no entry. -/
def ieShape : EP → MsgKind → List (Nat × Criticality × Presence)
  | .writeReplaceWarning, .initiating => [(35, .reject, .mandatory), (95, .reject, .mandatory), (122, .ignore, .optional), (87, .reject, .mandatory), (47, .reject, .mandatory), (125, .ignore, .optional), (124, .ignore, .optional), (20, .ignore, .optional), (123, .ignore, .optional), (17, .reject, .optional), (141, .ignore, .optional)]
  | .writeReplaceWarning, .successful => [(35, .reject, .mandatory), (95, .reject, .mandatory), (13, .ignore, .optional), (19, .ignore, .optional)]
  | .pwsCancel, .initiating => [(35, .reject, .mandatory), (95, .reject, .mandatory), (122, .ignore, .optional), (14, .reject, .optional)]
  | .pwsCancel, .successful => [(35, .reject, .mandatory), (95, .reject, .mandatory), (12, .ignore, .optional), (19, .ignore, .optional)]
  | .pwsRestartIndication, .initiating => [(16, .reject, .mandatory), (27, .reject, .mandatory), (104, .reject, .mandatory), (23, .reject, .optional)]
  | .pwsFailureIndication, .initiating => [(81, .reject, .mandatory), (27, .reject, .mandatory)]
  | .downlinkUEAssociatedNRPPaTransport, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (89, .reject, .mandatory), (46, .reject, .mandatory)]
  | .uplinkUEAssociatedNRPPaTransport, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (89, .reject, .mandatory), (46, .reject, .mandatory)]
  | .downlinkNonUEAssociatedNRPPaTransport, .initiating => [(89, .reject, .mandatory), (46, .reject, .mandatory)]
  | .uplinkNonUEAssociatedNRPPaTransport, .initiating => [(89, .reject, .mandatory), (46, .reject, .mandatory)]
  | .traceStart, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (108, .ignore, .mandatory)]
  | .traceFailureIndication, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (44, .ignore, .mandatory), (15, .ignore, .mandatory)]
  | .deactivateTrace, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (44, .ignore, .mandatory)]
  | .cellTrafficTrace, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (44, .ignore, .mandatory), (43, .ignore, .mandatory), (109, .ignore, .mandatory), (256, .ignore, .optional), (257, .ignore, .optional)]
  | .locationReportingControl, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (33, .ignore, .mandatory)]
  | .locationReportingFailureIndication, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (15, .ignore, .mandatory), (446, .ignore, .optional)]
  | .locationReport, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (121, .ignore, .mandatory), (116, .ignore, .optional), (33, .ignore, .mandatory)]
  | .uetnlaBindingRelease, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory)]
  | .ueRadioCapabilityInfoIndication, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (117, .ignore, .mandatory), (118, .ignore, .optional), (265, .ignore, .optional), (428, .ignore, .optional)]
  | .ueRadioCapabilityCheck, .initiating => [(10, .reject, .mandatory), (85, .reject, .mandatory), (117, .ignore, .optional), (264, .reject, .optional)]
  | .ueRadioCapabilityCheck, .successful => [(10, .ignore, .mandatory), (85, .ignore, .mandatory), (30, .reject, .mandatory), (19, .ignore, .optional)]
  | .ueRadioCapabilityIDMapping, .initiating => [(264, .reject, .mandatory)]
  | .ueRadioCapabilityIDMapping, .successful => [(264, .reject, .mandatory), (117, .ignore, .mandatory), (19, .ignore, .optional)]
  | .secondaryRATDataUsageReport, .initiating => [(10, .ignore, .mandatory), (85, .ignore, .mandatory), (142, .ignore, .mandatory), (143, .ignore, .optional), (121, .ignore, .optional)]
  | .uplinkRIMInformationTransfer, .initiating => [(175, .ignore, .optional)]
  | .downlinkRIMInformationTransfer, .initiating => [(175, .ignore, .optional)]
  | .broadcastSessionSetup, .initiating => [(299, .reject, .mandatory), (148, .reject, .mandatory), (298, .reject, .mandatory), (315, .reject, .mandatory), (415, .ignore, .optional)]
  | .broadcastSessionSetup, .successful => [(299, .reject, .mandatory), (316, .reject, .optional), (19, .ignore, .optional)]
  | .broadcastSessionSetup, .unsuccessful => [(299, .reject, .mandatory), (314, .ignore, .optional), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .broadcastSessionModification, .initiating => [(299, .reject, .mandatory), (298, .reject, .optional), (349, .reject, .optional)]
  | .broadcastSessionModification, .successful => [(299, .reject, .mandatory), (350, .reject, .optional), (19, .ignore, .optional)]
  | .broadcastSessionModification, .unsuccessful => [(299, .reject, .mandatory), (348, .ignore, .optional), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .broadcastSessionRelease, .initiating => [(299, .reject, .mandatory), (15, .ignore, .mandatory)]
  | .broadcastSessionRelease, .successful => [(299, .reject, .mandatory), (358, .ignore, .optional), (19, .ignore, .optional)]
  | .broadcastSessionReleaseRequired, .initiating => [(299, .reject, .mandatory), (15, .ignore, .mandatory)]
  | .broadcastSessionTransport, .initiating => [(299, .reject, .mandatory), (418, .reject, .mandatory)]
  | .broadcastSessionTransport, .successful => [(299, .reject, .mandatory), (419, .reject, .mandatory), (19, .ignore, .optional)]
  | .broadcastSessionTransport, .unsuccessful => [(299, .reject, .mandatory), (417, .ignore, .mandatory), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .distributionSetup, .initiating => [(299, .reject, .mandatory), (295, .reject, .optional), (301, .reject, .mandatory)]
  | .distributionSetup, .successful => [(299, .reject, .mandatory), (295, .reject, .optional), (302, .reject, .mandatory), (19, .ignore, .optional)]
  | .distributionSetup, .unsuccessful => [(299, .reject, .mandatory), (295, .reject, .optional), (303, .ignore, .mandatory), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .distributionRelease, .initiating => [(299, .reject, .mandatory), (295, .reject, .optional), (300, .reject, .mandatory), (15, .ignore, .mandatory)]
  | .distributionRelease, .successful => [(299, .reject, .mandatory), (295, .reject, .optional), (19, .ignore, .optional)]
  | .multicastSessionActivation, .initiating => [(299, .reject, .mandatory), (304, .reject, .mandatory)]
  | .multicastSessionActivation, .successful => [(299, .reject, .mandatory), (19, .ignore, .optional)]
  | .multicastSessionActivation, .unsuccessful => [(299, .reject, .mandatory), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .multicastSessionDeactivation, .initiating => [(299, .reject, .mandatory), (305, .reject, .mandatory)]
  | .multicastSessionDeactivation, .successful => [(299, .reject, .mandatory), (19, .ignore, .optional)]
  | .multicastSessionUpdate, .initiating => [(299, .reject, .mandatory), (295, .reject, .optional), (306, .reject, .mandatory)]
  | .multicastSessionUpdate, .successful => [(299, .reject, .mandatory), (295, .reject, .optional), (19, .ignore, .optional)]
  | .multicastSessionUpdate, .unsuccessful => [(299, .reject, .mandatory), (295, .reject, .optional), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .timingSynchronisationStatus, .initiating => [(89, .reject, .mandatory), (388, .reject, .mandatory)]
  | .timingSynchronisationStatus, .successful => [(89, .ignore, .mandatory), (19, .ignore, .optional)]
  | .timingSynchronisationStatus, .unsuccessful => [(89, .ignore, .mandatory), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .timingSynchronisationStatusReport, .initiating => [(89, .ignore, .mandatory), (387, .ignore, .mandatory), (389, .ignore, .mandatory)]
  | .inventoryRequest, .initiating => [(467, .reject, .mandatory), (466, .reject, .mandatory), (456, .reject, .mandatory)]
  | .inventoryRequest, .successful => [(467, .reject, .mandatory), (466, .reject, .mandatory), (457, .reject, .mandatory), (19, .ignore, .optional)]
  | .inventoryRequest, .unsuccessful => [(467, .ignore, .mandatory), (466, .ignore, .mandatory), (458, .ignore, .mandatory), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .inventoryReport, .initiating => [(467, .reject, .mandatory), (466, .reject, .mandatory), (459, .reject, .mandatory)]
  | .commandRequest, .initiating => [(467, .reject, .mandatory), (466, .reject, .mandatory), (472, .reject, .mandatory), (460, .reject, .mandatory)]
  | .commandRequest, .successful => [(467, .reject, .mandatory), (466, .reject, .mandatory), (472, .reject, .mandatory), (461, .reject, .mandatory), (19, .ignore, .optional)]
  | .commandRequest, .unsuccessful => [(467, .ignore, .mandatory), (466, .ignore, .mandatory), (472, .ignore, .mandatory), (462, .ignore, .mandatory), (15, .ignore, .mandatory), (19, .ignore, .optional)]
  | .aiotSessionRelease, .initiating => [(467, .reject, .mandatory), (466, .reject, .mandatory), (463, .reject, .mandatory)]
  | .aiotSessionRelease, .successful => [(467, .ignore, .mandatory), (466, .ignore, .mandatory), (464, .ignore, .mandatory), (19, .ignore, .optional)]
  | .aiotSessionReleaseRequest, .initiating => [(467, .reject, .mandatory), (466, .reject, .mandatory), (465, .reject, .mandatory)]
  | _, _ => []

end FiveGLean.TS38413.Misc
