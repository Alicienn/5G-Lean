/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Layout

/-!
# Layouts of the ASN.1 types referred to by the IE semantics rules (TS 38.413 clause 9.2 and 9.3)

Generated from `asn1/38413.asn` (clause 9.4): for every SEQUENCE the names of its root components in
declaration order (the last one is `iE-Extensions` when the type has one) and the
`ProtocolExtensionContainer` entries with their `ProtocolIE-ID`; for every message or transfer
IE container the `ProtocolIE-ID` of its IEs.
-/

namespace FiveGLean.TS38413.General


/-- `GBR-QosInformation` -/
def lGBR_QosInformation : Layout :=
  Layout.seq ["maximumFlowBitRateDL", "maximumFlowBitRateUL", "guaranteedFlowBitRateDL", "guaranteedFlowBitRateUL", "notificationControl", "maximumPacketLossRateDL", "maximumPacketLossRateUL", "iE-Extensions"] [(220, "AlternativeQoSParaSetList"), (489, "MonitoringRequestonAvailableBitrate")]

/-- `QosFlowLevelQosParameters` -/
def lQosFlowLevelQosParameters : Layout :=
  Layout.seq ["qosCharacteristics", "allocationAndRetentionPriority", "gBR-QosInformation", "reflectiveQosAttribute", "additionalQosFlowInformation", "iE-Extensions"] [(181, "QosMonitoringRequest"), (276, "QosMonitoringReportingFrequency"), (422, "PDUsetQoSParameters"), (488, "DLPDUSetInformationMarkingSupportIndication"), (490, "MMSID"), (491, "Indication-of-Bitrate-Adaptation")]

/-- `Dynamic5QIDescriptor` -/
def lDynamic5QIDescriptor : Layout :=
  Layout.seq ["priorityLevelQos", "packetDelayBudget", "packetErrorRate", "fiveQI", "delayCritical", "averagingWindow", "maximumDataBurstVolume", "iE-Extensions"] [(189, "ExtendedPacketDelayBudget"), (187, "CNPacketDelayBudgetDL"), (188, "CNPacketDelayBudgetUL")]

/-- `NonDynamic5QIDescriptor` -/
def lNonDynamic5QIDescriptor : Layout :=
  Layout.seq ["fiveQI", "priorityLevelQos", "averagingWindow", "maximumDataBurstVolume", "iE-Extensions"] [(187, "CNPacketDelayBudgetDL"), (188, "CNPacketDelayBudgetUL")]

/-- `SecurityIndication` -/
def lSecurityIndication : Layout :=
  Layout.seq ["integrityProtectionIndication", "confidentialityProtectionIndication", "maximumIntegrityProtectedDataRate-UL", "iE-Extensions"] [(151, "MaximumIntegrityProtectedDataRate-DL")]

/-- `MonitoringRequestonAvailableBitrate` -/
def lMonitoringRequestonAvailableBitrate : Layout :=
  Layout.seq ["monitoringRequest", "dlAvailableBitrateReportThresholds", "ulAvailableBitrateReportThresholds", "iE-Extensions"] []

/-- `LocationReportingRequestType` -/
def lLocationReportingRequestType : Layout :=
  Layout.seq ["eventType", "reportArea", "areaOfInterestList", "locationReportingReferenceIDToBeCancelled", "iE-Extensions"] [(170, "LocationReportingAdditionalInfo"), (368, "AdditionalCancelledlocationReportingReferenceIDList"), (494, "Aerial-UE-FlightInformationReportingControlList")]

/-- `ScheduledCommunicationTime` -/
def lScheduledCommunicationTime : Layout :=
  Layout.seq ["dayofWeek", "timeofDayStart", "timeofDayEnd", "iE-Extensions"] []

/-- `M1Configuration` -/
def lM1Configuration : Layout :=
  Layout.seq ["m1reportingTrigger", "m1thresholdEventA2", "m1periodicReporting", "iE-Extensions"] [(340, "IncludeBeamMeasurementsIndication"), (361, "BeamMeasurementsReportConfiguration")]

/-- `ImmediateMDTNr` -/
def lImmediateMDTNr : Layout :=
  Layout.seq ["measurementsToActivate", "m1Configuration", "m4Configuration", "m5Configuration", "m6Configuration", "m7Configuration", "bluetoothMeasurementConfiguration", "wLANMeasurementConfiguration", "mDT-Location-Info", "sensorMeasurementConfiguration", "iE-Extensions"] []

/-- `MDT-Configuration-NR` -/
def lMDT_Configuration_NR : Layout :=
  Layout.seq ["mdt-Activation", "areaScopeOfMDT", "mDTModeNr", "signallingBasedMDTPLMNList", "iE-Extensions"] [(409, "PNI-NPN-AreaScopeofMDT"), (447, "NetworkSliceAreaScopeofMDT")]

/-- `AlternativeQoSParaSetItem` -/
def lAlternativeQoSParaSetItem : Layout :=
  Layout.seq ["alternativeQoSParaSetIndex", "guaranteedFlowBitRateDL", "guaranteedFlowBitRateUL", "packetDelayBudget", "packetErrorRate", "iE-Extensions"] [(432, "MaximumDataBurstVolume"), (484, "PduSetDelayBudgetDownlink"), (485, "PduSetDelayBudgetUplink"), (486, "PduSetErrorRateDownlink"), (487, "PduSetErrorRateUplink")]

/-- `CNAssistedRANTuning` -/
def lCNAssistedRANTuning : Layout :=
  Layout.seq ["expectedUEBehaviour", "iE-Extensions"] []

/-- `TimeSyncAssistanceInfo` -/
def lTimeSyncAssistanceInfo : Layout :=
  Layout.seq ["timeDistributionIndication", "uUTimeSyncErrorBudget", "iE-Extensions"] [(390, "ClockQualityReportingControlInfo")]

/-- `SONConfigurationTransfer` -/
def lSONConfigurationTransfer : Layout :=
  Layout.seq ["targetRANNodeID-SON", "sourceRANNodeID", "sONInformation", "xnTNLConfigurationInfo", "iE-Extensions"] [(445, "RequestedTNLInfo")]

/-- `HOReport` -/
def lHOReport : Layout :=
  Layout.seq ["handoverReportType", "handoverCause", "sourcecellCGI", "targetcellCGI", "reestablishmentcellCGI", "sourcecellC-RNTI", "targetcellinE-UTRAN", "mobilityInformation", "uERLFReportContainer", "iE-Extensions"] [(366, "ExtendedMobilityInformation"), (385, "TargetCellCRNTI"), (386, "TimeSinceFailure")]

/-- `PathSwitchRequestAcknowledgeTransfer` -/
def lPathSwitchRequestAcknowledgeTransfer : Layout :=
  Layout.seq ["uL-NGU-UP-TNLInformation", "securityIndication", "iE-Extensions"] [(154, "AdditionalNGU-UP-TNLInformation"), (195, "RedundantUL-NGU-UP-TNLInformation"), (185, "AdditionalRedundantNGU-UP-TNLInformation"), (277, "QosFlowParametersList")]

/-- `RedundantPDUSessionInformation` -/
def lRedundantPDUSessionInformation : Layout :=
  Layout.seq ["rSN", "iE-Extensions"] [(331, "PDUSessionPairID")]

/-- `QosFlowParametersItem` -/
def lQosFlowParametersItem : Layout :=
  Layout.seq ["qosFlowIdentifier", "alternativeQoSParaSetList", "iE-Extensions"] [(187, "CNPacketDelayBudgetDL"), (188, "CNPacketDelayBudgetUL"), (279, "BurstArrivalTimeDownlink")]

/-- `UEAppLayerMeasConfigInfo` -/
def lUEAppLayerMeasConfigInfo : Layout :=
  Layout.seq ["qoEReference", "serviceType", "areaScopeOfQMC", "measCollEntityIPAddress", "qoEMeasurementStatus", "containerForAppLayerMeasConfig", "measConfigAppLayerID", "sliceSupportListQMC", "mDT-AlignmentInfo", "availableRANVisibleQoEMetrics", "iE-Extensions"] [(398, "AssistanceInformationQoE-Meas"), (399, "CommServiceType"), (438, "QoERVQoEReportingPaths")]

/-- `SourceToTarget-AMFInformationReroute` -/
def lSourceToTarget_AMFInformationReroute : Layout :=
  Layout.seq ["configuredNSSAI", "rejectedNSSAIinPLMN", "rejectedNSSAIinTA", "iE-Extensions"] []

/-- `UESecurityCapabilities` -/
def lUESecurityCapabilities : Layout :=
  Layout.seq ["nRencryptionAlgorithms", "nRintegrityProtectionAlgorithms", "eUTRAencryptionAlgorithms", "eUTRAintegrityProtectionAlgorithms", "iE-Extensions"] []

/-- `DataForwardingResponseERABListItem` -/
def lDataForwardingResponseERABListItem : Layout :=
  Layout.seq ["e-RAB-ID", "dLForwardingUP-TNLInformation", "iE-Extensions"] []

/-- `AllocationAndRetentionPriority` -/
def lAllocationAndRetentionPriority : Layout :=
  Layout.seq ["priorityLevelARP", "pre-emptionCapability", "pre-emptionVulnerability", "iE-Extensions"] []

/-- `TraceActivation` -/
def lTraceActivation : Layout :=
  Layout.seq ["nGRANTraceID", "interfacesToTrace", "traceDepth", "traceCollectionEntityIPAddress", "iE-Extensions"] [(255, "MDTConfiguration"), (257, "TraceCollectionEntityURI")]

/-- `QosFlowItemWithDataForwarding` -/
def lQosFlowItemWithDataForwarding : Layout :=
  Layout.seq ["qosFlowIdentifier", "dataForwardingAccepted", "iE-Extensions"] [(221, "CurrentQoSParaSetIndex")]

/-- `PDUSessionResourceSetupResponseTransfer` -/
def lPDUSessionResourceSetupResponseTransfer : Layout :=
  Layout.seq ["dLQosFlowPerTNLInformation", "additionalDLQosFlowPerTNLInformation", "securityResult", "qosFlowFailedToSetupList", "iE-Extensions"] [(193, "RedundantDLQosFlowPerTNLInformation"), (184, "AdditionalRedundantDLQosFlowPerTNLInformation"), (198, "UsedRSNInformation"), (27, "GlobalRANNodeID"), (309, "MBS-SupportIndicator"), (312, "MBSSessionSetupResponseList"), (310, "MBSSessionFailedtoSetupList"), (392, "QoSFlowTSCList"), (395, "UplinkTLContainer"), (426, "ECNMarkingorCongestionInformationReportingStatus"), (423, "PDUSetbasedHandlingIndicator")]

/-- `TargetRANNodeID-SON` -/
def lTargetRANNodeID_SON : Layout :=
  Layout.seq ["globalRANNodeID", "selectedTAI", "iE-Extensions"] [(45, "NR-CGI")]

/-- `MobilityRestrictionList` -/
def lMobilityRestrictionList : Layout :=
  Layout.seq ["servingPLMN", "equivalentPLMNs", "rATRestrictions", "forbiddenAreaInformation", "serviceAreaInformation", "iE-Extensions"] [(150, "LastEUTRAN-PLMNIdentity"), (161, "CNTypeRestrictionsForServing"), (160, "CNTypeRestrictionsForEquivalent"), (261, "NPN-MobilityInformation")]

/-- `PNI-NPN-MobilityInformation` -/
def lPNI_NPN_MobilityInformation : Layout :=
  Layout.seq ["allowed-PNI-NPI-List", "iE-Extensions"] []

/-- `UEContextResumeResponseTransfer` -/
def lUEContextResumeResponseTransfer : Layout :=
  Layout.seq ["qosFlowFailedToResumeList", "iE-Extensions"] []

/-- `PDUSessionResourceSetupRequestTransfer` (IEs of `PDUSessionResourceSetupRequestTransferIEs`) -/
def lPDUSessionResourceSetupRequestTransfer : Layout :=
  Layout.ies [(130, "PDUSessionAggregateMaximumBitRate"), (139, "UL-NGU-UP-TNLInformation"), (126, "AdditionalUL-NGU-UP-TNLInformation"), (127, "DataForwardingNotPossible"), (134, "PDUSessionType"), (138, "SecurityIndication"), (129, "NetworkInstance"), (136, "QosFlowSetupRequestList"), (166, "CommonNetworkInstance"), (22, "DirectForwardingPathAvailability"), (195, "RedundantUL-NGU-UP-TNLInformation"), (186, "AdditionalRedundantUL-NGU-UP-TNLInformation"), (190, "RedundantCommonNetworkInstance"), (197, "RedundantPDUSessionInformation"), (318, "MBSSessionSetupRequestList"), (394, "DownlinkTLContainer")]

/-- `InitialContextSetupRequest` (IEs of `InitialContextSetupRequestIEs`) -/
def lInitialContextSetupRequest : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (85, "RAN-UE-NGAP-ID"), (48, "OldAMF"), (110, "UEAggregateMaximumBitRate"), (18, "CoreNetworkAssistanceInformationForInactive"), (28, "GUAMI"), (71, "PDUSessionResourceSetupListCxtReq"), (0, "AllowedNSSAI"), (119, "UESecurityCapabilities"), (94, "SecurityKey"), (108, "TraceActivation"), (36, "MobilityRestrictionList"), (117, "UERadioCapability"), (31, "IndexToRFSP"), (34, "MaskedIMEISV"), (38, "NAS-PDU"), (24, "EmergencyFallbackIndicator"), (91, "RRCInactiveTransitionReportRequest"), (118, "UERadioCapabilityForPaging"), (146, "RedirectionVoiceFallback"), (33, "LocationReportingRequestType"), (165, "CNAssistedRANTuning"), (177, "SRVCCOperationPossible"), (199, "IAB-Authorized"), (205, "Enhanced-CoverageRestriction"), (206, "Extended-ConnectedTime"), (209, "UE-DifferentiationInfo"), (216, "NRV2XServicesAuthorized"), (215, "LTEV2XServicesAuthorized"), (218, "NRUESidelinkAggregateMaximumBitrate"), (217, "LTEUESidelinkAggregateMaximumBitrate"), (219, "PC5QoSParameters"), (222, "CEmodeBrestricted"), (234, "UE-UP-CIoT-Support"), (238, "RGLevelWirelineAccessCharacteristics"), (254, "ManagementBasedMDTPLMNList"), (264, "UERadioCapabilityID"), (326, "TimeSyncAssistanceInfo"), (328, "QMCConfigInfo"), (334, "TargetNSSAIInformation"), (335, "UESliceMaximumBitRateList"), (345, "FiveG-ProSeAuthorized"), (346, "FiveG-ProSeUEPC5AggregateMaximumBitRate"), (347, "FiveG-ProSePC5QoSParameters"), (367, "NetworkControlledRepeaterAuthorized"), (373, "AerialUEsubscriptionInformation"), (374, "NR-A2X-ServicesAuthorized"), (375, "LTE-A2X-ServicesAuthorized"), (376, "NR-A2X-UE-PC5-AggregateMaximumBitRate"), (377, "LTE-A2X-UE-PC5-AggregateMaximumBitRate"), (378, "A2X-PC5-QoS-Parameters"), (400, "MobileIAB-Authorized"), (414, "Partially-Allowed-NSSAI"), (430, "SLPositioningRangingServiceInfo"), (443, "ExtendedOldAMF"), (450, "AMF-UE-NGAP-ID2")]

/-- `HandoverCommand` (IEs of `HandoverCommandIEs`) -/
def lHandoverCommand : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (85, "RAN-UE-NGAP-ID"), (29, "HandoverType"), (39, "NASSecurityParametersFromNGRAN"), (59, "PDUSessionResourceHandoverList"), (78, "PDUSessionResourceToReleaseListHOCmd"), (106, "TargetToSource-TransparentContainer"), (19, "CriticalityDiagnostics")]

/-- `AMFCPRelocationIndication` (IEs of `AMFCPRelocationIndicationIEs`) -/
def lAMFCPRelocationIndication : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (85, "RAN-UE-NGAP-ID"), (148, "S-NSSAI"), (0, "AllowedNSSAI"), (414, "Partially-Allowed-NSSAI")]

/-- `ErrorIndication` (IEs of `ErrorIndicationIEs`) -/
def lErrorIndication : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (85, "RAN-UE-NGAP-ID"), (15, "Cause"), (19, "CriticalityDiagnostics"), (26, "FiveG-S-TMSI")]

/-- `HandoverRequest` (IEs of `HandoverRequestIEs`) -/
def lHandoverRequest : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (29, "HandoverType"), (15, "Cause"), (110, "UEAggregateMaximumBitRate"), (18, "CoreNetworkAssistanceInformationForInactive"), (119, "UESecurityCapabilities"), (93, "SecurityContext"), (41, "NewSecurityContextInd"), (37, "NASC"), (73, "PDUSessionResourceSetupListHOReq"), (0, "AllowedNSSAI"), (108, "TraceActivation"), (34, "MaskedIMEISV"), (101, "SourceToTarget-TransparentContainer"), (36, "MobilityRestrictionList"), (33, "LocationReportingRequestType"), (91, "RRCInactiveTransitionReportRequest"), (28, "GUAMI"), (146, "RedirectionVoiceFallback"), (165, "CNAssistedRANTuning"), (177, "SRVCCOperationPossible"), (199, "IAB-Authorized"), (205, "Enhanced-CoverageRestriction"), (209, "UE-DifferentiationInfo"), (216, "NRV2XServicesAuthorized"), (215, "LTEV2XServicesAuthorized"), (218, "NRUESidelinkAggregateMaximumBitrate"), (217, "LTEUESidelinkAggregateMaximumBitrate"), (219, "PC5QoSParameters"), (222, "CEmodeBrestricted"), (234, "UE-UP-CIoT-Support"), (254, "ManagementBasedMDTPLMNList"), (264, "UERadioCapabilityID"), (206, "Extended-ConnectedTime"), (326, "TimeSyncAssistanceInfo"), (335, "UESliceMaximumBitRateList"), (345, "FiveG-ProSeAuthorized"), (346, "FiveG-ProSeUEPC5AggregateMaximumBitRate"), (347, "FiveG-ProSePC5QoSParameters"), (373, "AerialUEsubscriptionInformation"), (374, "NR-A2X-ServicesAuthorized"), (375, "LTE-A2X-ServicesAuthorized"), (376, "NR-A2X-UE-PC5-AggregateMaximumBitRate"), (377, "LTE-A2X-UE-PC5-AggregateMaximumBitRate"), (378, "A2X-PC5-QoS-Parameters"), (400, "MobileIAB-Authorized"), (403, "NoPDUSessionIndication"), (414, "Partially-Allowed-NSSAI"), (430, "SLPositioningRangingServiceInfo"), (450, "AMF-UE-NGAP-ID2"), (455, "Target-RAN-Node-ID")]

/-- `DownlinkNASTransport` (IEs of `DownlinkNASTransport-IEs`) -/
def lDownlinkNASTransport : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (85, "RAN-UE-NGAP-ID"), (48, "OldAMF"), (83, "RANPagingPriority"), (38, "NAS-PDU"), (36, "MobilityRestrictionList"), (31, "IndexToRFSP"), (110, "UEAggregateMaximumBitRate"), (0, "AllowedNSSAI"), (177, "SRVCCOperationPossible"), (205, "Enhanced-CoverageRestriction"), (206, "Extended-ConnectedTime"), (209, "UE-DifferentiationInfo"), (222, "CEmodeBrestricted"), (117, "UERadioCapability"), (228, "UECapabilityInfoRequest"), (226, "EndIndication"), (264, "UERadioCapabilityID"), (334, "TargetNSSAIInformation"), (34, "MaskedIMEISV"), (414, "Partially-Allowed-NSSAI"), (400, "MobileIAB-Authorized"), (443, "ExtendedOldAMF")]

/-- `UEContextResumeRequest` (IEs of `UEContextResumeRequestIEs`) -/
def lUEContextResumeRequest : Layout :=
  Layout.ies [(10, "AMF-UE-NGAP-ID"), (85, "RAN-UE-NGAP-ID"), (237, "RRC-Resume-Cause"), (232, "PDUSessionResourceResumeListRESReq"), (229, "PDUSessionResourceFailedToResumeListRESReq"), (235, "Suspend-Request-Indication"), (32, "InfoOnRecommendedCellsAndRANNodesForPaging"), (207, "PagingAssisDataforCEcapabUE"), (121, "UserLocationInformation")]

end FiveGLean.TS38413.General
