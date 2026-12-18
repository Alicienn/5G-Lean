/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Basic

/-!
# NGAP elementary procedures (TS 38.413 clause 8.1 and 9.4)

The table of the elementary procedures (EPs): procedure code, criticality of the
procedure code, class (clause 3.1) and which outcome messages the procedure
has (Tables 8.1-1 and 8.1-2). The order of the constructors is the order of the
procedure codes.
-/

namespace FiveGLean.TS38413

/-- An NGAP elementary procedure. -/
inductive EP where
  | amfConfigurationUpdate
  | amfStatusIndication
  | cellTrafficTrace
  | deactivateTrace
  | downlinkNASTransport
  | downlinkNonUEAssociatedNRPPaTransport
  | downlinkRANConfigurationTransfer
  | downlinkRANStatusTransfer
  | downlinkUEAssociatedNRPPaTransport
  | errorIndication
  | handoverCancel
  | handoverNotification
  | handoverPreparation
  | handoverResourceAllocation
  | initialContextSetup
  | initialUEMessage
  | locationReportingControl
  | locationReportingFailureIndication
  | locationReport
  | nasNonDeliveryIndication
  | ngReset
  | ngSetup
  | overloadStart
  | overloadStop
  | paging
  | pathSwitchRequest
  | pduSessionResourceModify
  | pduSessionResourceModifyIndication
  | pduSessionResourceRelease
  | pduSessionResourceSetup
  | pduSessionResourceNotify
  | privateMessage
  | pwsCancel
  | pwsFailureIndication
  | pwsRestartIndication
  | ranConfigurationUpdate
  | rerouteNASRequest
  | rrcInactiveTransitionReport
  | traceFailureIndication
  | traceStart
  | ueContextModification
  | ueContextRelease
  | ueContextReleaseRequest
  | ueRadioCapabilityCheck
  | ueRadioCapabilityInfoIndication
  | uetnlaBindingRelease
  | uplinkNASTransport
  | uplinkNonUEAssociatedNRPPaTransport
  | uplinkRANConfigurationTransfer
  | uplinkRANStatusTransfer
  | uplinkUEAssociatedNRPPaTransport
  | writeReplaceWarning
  | secondaryRATDataUsageReport
  | uplinkRIMInformationTransfer
  | downlinkRIMInformationTransfer
  | retrieveUEInformation
  | ueInformationTransfer
  | rancpRelocationIndication
  | ueContextResume
  | ueContextSuspend
  | ueRadioCapabilityIDMapping
  | handoverSuccess
  | uplinkRANEarlyStatusTransfer
  | downlinkRANEarlyStatusTransfer
  | amfcpRelocationIndication
  | connectionEstablishmentIndication
  | broadcastSessionModification
  | broadcastSessionRelease
  | broadcastSessionSetup
  | distributionSetup
  | distributionRelease
  | multicastSessionActivation
  | multicastSessionDeactivation
  | multicastSessionUpdate
  | multicastGroupPaging
  | broadcastSessionReleaseRequired
  | timingSynchronisationStatus
  | timingSynchronisationStatusReport
  | mtCommunicationHandling
  | ranPagingRequest
  | broadcastSessionTransport
  | ngRemoval
  | inventoryRequest
  | inventoryReport
  | commandRequest
  | aiotSessionRelease
  | aiotSessionReleaseRequest
  deriving DecidableEq, Repr, Inhabited, BEq

namespace EP

/-- All elementary procedures, in procedure-code order. -/
def all : List EP := [
  .amfConfigurationUpdate,
  .amfStatusIndication,
  .cellTrafficTrace,
  .deactivateTrace,
  .downlinkNASTransport,
  .downlinkNonUEAssociatedNRPPaTransport,
  .downlinkRANConfigurationTransfer,
  .downlinkRANStatusTransfer,
  .downlinkUEAssociatedNRPPaTransport,
  .errorIndication,
  .handoverCancel,
  .handoverNotification,
  .handoverPreparation,
  .handoverResourceAllocation,
  .initialContextSetup,
  .initialUEMessage,
  .locationReportingControl,
  .locationReportingFailureIndication,
  .locationReport,
  .nasNonDeliveryIndication,
  .ngReset,
  .ngSetup,
  .overloadStart,
  .overloadStop,
  .paging,
  .pathSwitchRequest,
  .pduSessionResourceModify,
  .pduSessionResourceModifyIndication,
  .pduSessionResourceRelease,
  .pduSessionResourceSetup,
  .pduSessionResourceNotify,
  .privateMessage,
  .pwsCancel,
  .pwsFailureIndication,
  .pwsRestartIndication,
  .ranConfigurationUpdate,
  .rerouteNASRequest,
  .rrcInactiveTransitionReport,
  .traceFailureIndication,
  .traceStart,
  .ueContextModification,
  .ueContextRelease,
  .ueContextReleaseRequest,
  .ueRadioCapabilityCheck,
  .ueRadioCapabilityInfoIndication,
  .uetnlaBindingRelease,
  .uplinkNASTransport,
  .uplinkNonUEAssociatedNRPPaTransport,
  .uplinkRANConfigurationTransfer,
  .uplinkRANStatusTransfer,
  .uplinkUEAssociatedNRPPaTransport,
  .writeReplaceWarning,
  .secondaryRATDataUsageReport,
  .uplinkRIMInformationTransfer,
  .downlinkRIMInformationTransfer,
  .retrieveUEInformation,
  .ueInformationTransfer,
  .rancpRelocationIndication,
  .ueContextResume,
  .ueContextSuspend,
  .ueRadioCapabilityIDMapping,
  .handoverSuccess,
  .uplinkRANEarlyStatusTransfer,
  .downlinkRANEarlyStatusTransfer,
  .amfcpRelocationIndication,
  .connectionEstablishmentIndication,
  .broadcastSessionModification,
  .broadcastSessionRelease,
  .broadcastSessionSetup,
  .distributionSetup,
  .distributionRelease,
  .multicastSessionActivation,
  .multicastSessionDeactivation,
  .multicastSessionUpdate,
  .multicastGroupPaging,
  .broadcastSessionReleaseRequired,
  .timingSynchronisationStatus,
  .timingSynchronisationStatusReport,
  .mtCommunicationHandling,
  .ranPagingRequest,
  .broadcastSessionTransport,
  .ngRemoval,
  .inventoryRequest,
  .inventoryReport,
  .commandRequest,
  .aiotSessionRelease,
  .aiotSessionReleaseRequest]

/-- The procedure code (ASN.1 `ProcedureCode`). -/
def code : EP → Nat
  | .amfConfigurationUpdate => 0
  | .amfStatusIndication => 1
  | .cellTrafficTrace => 2
  | .deactivateTrace => 3
  | .downlinkNASTransport => 4
  | .downlinkNonUEAssociatedNRPPaTransport => 5
  | .downlinkRANConfigurationTransfer => 6
  | .downlinkRANStatusTransfer => 7
  | .downlinkUEAssociatedNRPPaTransport => 8
  | .errorIndication => 9
  | .handoverCancel => 10
  | .handoverNotification => 11
  | .handoverPreparation => 12
  | .handoverResourceAllocation => 13
  | .initialContextSetup => 14
  | .initialUEMessage => 15
  | .locationReportingControl => 16
  | .locationReportingFailureIndication => 17
  | .locationReport => 18
  | .nasNonDeliveryIndication => 19
  | .ngReset => 20
  | .ngSetup => 21
  | .overloadStart => 22
  | .overloadStop => 23
  | .paging => 24
  | .pathSwitchRequest => 25
  | .pduSessionResourceModify => 26
  | .pduSessionResourceModifyIndication => 27
  | .pduSessionResourceRelease => 28
  | .pduSessionResourceSetup => 29
  | .pduSessionResourceNotify => 30
  | .privateMessage => 31
  | .pwsCancel => 32
  | .pwsFailureIndication => 33
  | .pwsRestartIndication => 34
  | .ranConfigurationUpdate => 35
  | .rerouteNASRequest => 36
  | .rrcInactiveTransitionReport => 37
  | .traceFailureIndication => 38
  | .traceStart => 39
  | .ueContextModification => 40
  | .ueContextRelease => 41
  | .ueContextReleaseRequest => 42
  | .ueRadioCapabilityCheck => 43
  | .ueRadioCapabilityInfoIndication => 44
  | .uetnlaBindingRelease => 45
  | .uplinkNASTransport => 46
  | .uplinkNonUEAssociatedNRPPaTransport => 47
  | .uplinkRANConfigurationTransfer => 48
  | .uplinkRANStatusTransfer => 49
  | .uplinkUEAssociatedNRPPaTransport => 50
  | .writeReplaceWarning => 51
  | .secondaryRATDataUsageReport => 52
  | .uplinkRIMInformationTransfer => 53
  | .downlinkRIMInformationTransfer => 54
  | .retrieveUEInformation => 55
  | .ueInformationTransfer => 56
  | .rancpRelocationIndication => 57
  | .ueContextResume => 58
  | .ueContextSuspend => 59
  | .ueRadioCapabilityIDMapping => 60
  | .handoverSuccess => 61
  | .uplinkRANEarlyStatusTransfer => 62
  | .downlinkRANEarlyStatusTransfer => 63
  | .amfcpRelocationIndication => 64
  | .connectionEstablishmentIndication => 65
  | .broadcastSessionModification => 66
  | .broadcastSessionRelease => 67
  | .broadcastSessionSetup => 68
  | .distributionSetup => 69
  | .distributionRelease => 70
  | .multicastSessionActivation => 71
  | .multicastSessionDeactivation => 72
  | .multicastSessionUpdate => 73
  | .multicastGroupPaging => 74
  | .broadcastSessionReleaseRequired => 75
  | .timingSynchronisationStatus => 76
  | .timingSynchronisationStatusReport => 77
  | .mtCommunicationHandling => 78
  | .ranPagingRequest => 79
  | .broadcastSessionTransport => 80
  | .ngRemoval => 81
  | .inventoryRequest => 82
  | .inventoryReport => 83
  | .commandRequest => 84
  | .aiotSessionRelease => 85
  | .aiotSessionReleaseRequest => 86

/-- Criticality of the procedure code, as carried in every message of the procedure. -/
def crit : EP → Criticality
  | .amfConfigurationUpdate => .reject
  | .amfStatusIndication => .ignore
  | .cellTrafficTrace => .ignore
  | .deactivateTrace => .ignore
  | .downlinkNASTransport => .ignore
  | .downlinkNonUEAssociatedNRPPaTransport => .ignore
  | .downlinkRANConfigurationTransfer => .ignore
  | .downlinkRANStatusTransfer => .ignore
  | .downlinkUEAssociatedNRPPaTransport => .ignore
  | .errorIndication => .ignore
  | .handoverCancel => .reject
  | .handoverNotification => .ignore
  | .handoverPreparation => .reject
  | .handoverResourceAllocation => .reject
  | .initialContextSetup => .reject
  | .initialUEMessage => .ignore
  | .locationReportingControl => .ignore
  | .locationReportingFailureIndication => .ignore
  | .locationReport => .ignore
  | .nasNonDeliveryIndication => .ignore
  | .ngReset => .reject
  | .ngSetup => .reject
  | .overloadStart => .ignore
  | .overloadStop => .reject
  | .paging => .ignore
  | .pathSwitchRequest => .reject
  | .pduSessionResourceModify => .reject
  | .pduSessionResourceModifyIndication => .reject
  | .pduSessionResourceRelease => .reject
  | .pduSessionResourceSetup => .reject
  | .pduSessionResourceNotify => .ignore
  | .privateMessage => .ignore
  | .pwsCancel => .reject
  | .pwsFailureIndication => .ignore
  | .pwsRestartIndication => .ignore
  | .ranConfigurationUpdate => .reject
  | .rerouteNASRequest => .reject
  | .rrcInactiveTransitionReport => .ignore
  | .traceFailureIndication => .ignore
  | .traceStart => .ignore
  | .ueContextModification => .reject
  | .ueContextRelease => .reject
  | .ueContextReleaseRequest => .ignore
  | .ueRadioCapabilityCheck => .reject
  | .ueRadioCapabilityInfoIndication => .ignore
  | .uetnlaBindingRelease => .ignore
  | .uplinkNASTransport => .ignore
  | .uplinkNonUEAssociatedNRPPaTransport => .ignore
  | .uplinkRANConfigurationTransfer => .ignore
  | .uplinkRANStatusTransfer => .ignore
  | .uplinkUEAssociatedNRPPaTransport => .ignore
  | .writeReplaceWarning => .reject
  | .secondaryRATDataUsageReport => .ignore
  | .uplinkRIMInformationTransfer => .ignore
  | .downlinkRIMInformationTransfer => .ignore
  | .retrieveUEInformation => .reject
  | .ueInformationTransfer => .reject
  | .rancpRelocationIndication => .reject
  | .ueContextResume => .reject
  | .ueContextSuspend => .reject
  | .ueRadioCapabilityIDMapping => .reject
  | .handoverSuccess => .ignore
  | .uplinkRANEarlyStatusTransfer => .reject
  | .downlinkRANEarlyStatusTransfer => .ignore
  | .amfcpRelocationIndication => .reject
  | .connectionEstablishmentIndication => .reject
  | .broadcastSessionModification => .reject
  | .broadcastSessionRelease => .reject
  | .broadcastSessionSetup => .reject
  | .distributionSetup => .reject
  | .distributionRelease => .reject
  | .multicastSessionActivation => .reject
  | .multicastSessionDeactivation => .reject
  | .multicastSessionUpdate => .reject
  | .multicastGroupPaging => .ignore
  | .broadcastSessionReleaseRequired => .reject
  | .timingSynchronisationStatus => .reject
  | .timingSynchronisationStatusReport => .ignore
  | .mtCommunicationHandling => .reject
  | .ranPagingRequest => .ignore
  | .broadcastSessionTransport => .reject
  | .ngRemoval => .reject
  | .inventoryRequest => .reject
  | .inventoryReport => .reject
  | .commandRequest => .reject
  | .aiotSessionRelease => .reject
  | .aiotSessionReleaseRequest => .reject

/-- A class 1 procedure has a response message; a class 2 procedure has none (clause 3.1). -/
def cls : EP → EPClass
  | .amfConfigurationUpdate => .class1
  | .amfStatusIndication => .class2
  | .cellTrafficTrace => .class2
  | .deactivateTrace => .class2
  | .downlinkNASTransport => .class2
  | .downlinkNonUEAssociatedNRPPaTransport => .class2
  | .downlinkRANConfigurationTransfer => .class2
  | .downlinkRANStatusTransfer => .class2
  | .downlinkUEAssociatedNRPPaTransport => .class2
  | .errorIndication => .class2
  | .handoverCancel => .class1
  | .handoverNotification => .class2
  | .handoverPreparation => .class1
  | .handoverResourceAllocation => .class1
  | .initialContextSetup => .class1
  | .initialUEMessage => .class2
  | .locationReportingControl => .class2
  | .locationReportingFailureIndication => .class2
  | .locationReport => .class2
  | .nasNonDeliveryIndication => .class2
  | .ngReset => .class1
  | .ngSetup => .class1
  | .overloadStart => .class2
  | .overloadStop => .class2
  | .paging => .class2
  | .pathSwitchRequest => .class1
  | .pduSessionResourceModify => .class1
  | .pduSessionResourceModifyIndication => .class1
  | .pduSessionResourceRelease => .class1
  | .pduSessionResourceSetup => .class1
  | .pduSessionResourceNotify => .class2
  | .privateMessage => .class2
  | .pwsCancel => .class1
  | .pwsFailureIndication => .class2
  | .pwsRestartIndication => .class2
  | .ranConfigurationUpdate => .class1
  | .rerouteNASRequest => .class2
  | .rrcInactiveTransitionReport => .class2
  | .traceFailureIndication => .class2
  | .traceStart => .class2
  | .ueContextModification => .class1
  | .ueContextRelease => .class1
  | .ueContextReleaseRequest => .class2
  | .ueRadioCapabilityCheck => .class1
  | .ueRadioCapabilityInfoIndication => .class2
  | .uetnlaBindingRelease => .class2
  | .uplinkNASTransport => .class2
  | .uplinkNonUEAssociatedNRPPaTransport => .class2
  | .uplinkRANConfigurationTransfer => .class2
  | .uplinkRANStatusTransfer => .class2
  | .uplinkUEAssociatedNRPPaTransport => .class2
  | .writeReplaceWarning => .class1
  | .secondaryRATDataUsageReport => .class2
  | .uplinkRIMInformationTransfer => .class2
  | .downlinkRIMInformationTransfer => .class2
  | .retrieveUEInformation => .class2
  | .ueInformationTransfer => .class2
  | .rancpRelocationIndication => .class2
  | .ueContextResume => .class1
  | .ueContextSuspend => .class1
  | .ueRadioCapabilityIDMapping => .class1
  | .handoverSuccess => .class2
  | .uplinkRANEarlyStatusTransfer => .class2
  | .downlinkRANEarlyStatusTransfer => .class2
  | .amfcpRelocationIndication => .class2
  | .connectionEstablishmentIndication => .class2
  | .broadcastSessionModification => .class1
  | .broadcastSessionRelease => .class1
  | .broadcastSessionSetup => .class1
  | .distributionSetup => .class1
  | .distributionRelease => .class1
  | .multicastSessionActivation => .class1
  | .multicastSessionDeactivation => .class1
  | .multicastSessionUpdate => .class1
  | .multicastGroupPaging => .class2
  | .broadcastSessionReleaseRequired => .class2
  | .timingSynchronisationStatus => .class1
  | .timingSynchronisationStatusReport => .class2
  | .mtCommunicationHandling => .class1
  | .ranPagingRequest => .class2
  | .broadcastSessionTransport => .class1
  | .ngRemoval => .class1
  | .inventoryRequest => .class1
  | .inventoryReport => .class2
  | .commandRequest => .class1
  | .aiotSessionRelease => .class1
  | .aiotSessionReleaseRequest => .class2

/-- Whether the procedure defines a message to report an unsuccessful outcome. -/
def hasFailure : EP → Bool
  | .amfConfigurationUpdate => true
  | .amfStatusIndication => false
  | .cellTrafficTrace => false
  | .deactivateTrace => false
  | .downlinkNASTransport => false
  | .downlinkNonUEAssociatedNRPPaTransport => false
  | .downlinkRANConfigurationTransfer => false
  | .downlinkRANStatusTransfer => false
  | .downlinkUEAssociatedNRPPaTransport => false
  | .errorIndication => false
  | .handoverCancel => false
  | .handoverNotification => false
  | .handoverPreparation => true
  | .handoverResourceAllocation => true
  | .initialContextSetup => true
  | .initialUEMessage => false
  | .locationReportingControl => false
  | .locationReportingFailureIndication => false
  | .locationReport => false
  | .nasNonDeliveryIndication => false
  | .ngReset => false
  | .ngSetup => true
  | .overloadStart => false
  | .overloadStop => false
  | .paging => false
  | .pathSwitchRequest => true
  | .pduSessionResourceModify => false
  | .pduSessionResourceModifyIndication => false
  | .pduSessionResourceRelease => false
  | .pduSessionResourceSetup => false
  | .pduSessionResourceNotify => false
  | .privateMessage => false
  | .pwsCancel => false
  | .pwsFailureIndication => false
  | .pwsRestartIndication => false
  | .ranConfigurationUpdate => true
  | .rerouteNASRequest => false
  | .rrcInactiveTransitionReport => false
  | .traceFailureIndication => false
  | .traceStart => false
  | .ueContextModification => true
  | .ueContextRelease => false
  | .ueContextReleaseRequest => false
  | .ueRadioCapabilityCheck => false
  | .ueRadioCapabilityInfoIndication => false
  | .uetnlaBindingRelease => false
  | .uplinkNASTransport => false
  | .uplinkNonUEAssociatedNRPPaTransport => false
  | .uplinkRANConfigurationTransfer => false
  | .uplinkRANStatusTransfer => false
  | .uplinkUEAssociatedNRPPaTransport => false
  | .writeReplaceWarning => false
  | .secondaryRATDataUsageReport => false
  | .uplinkRIMInformationTransfer => false
  | .downlinkRIMInformationTransfer => false
  | .retrieveUEInformation => false
  | .ueInformationTransfer => false
  | .rancpRelocationIndication => false
  | .ueContextResume => true
  | .ueContextSuspend => true
  | .ueRadioCapabilityIDMapping => false
  | .handoverSuccess => false
  | .uplinkRANEarlyStatusTransfer => false
  | .downlinkRANEarlyStatusTransfer => false
  | .amfcpRelocationIndication => false
  | .connectionEstablishmentIndication => false
  | .broadcastSessionModification => true
  | .broadcastSessionRelease => false
  | .broadcastSessionSetup => true
  | .distributionSetup => true
  | .distributionRelease => false
  | .multicastSessionActivation => true
  | .multicastSessionDeactivation => false
  | .multicastSessionUpdate => true
  | .multicastGroupPaging => false
  | .broadcastSessionReleaseRequired => false
  | .timingSynchronisationStatus => true
  | .timingSynchronisationStatusReport => false
  | .mtCommunicationHandling => true
  | .ranPagingRequest => false
  | .broadcastSessionTransport => true
  | .ngRemoval => true
  | .inventoryRequest => true
  | .inventoryReport => false
  | .commandRequest => true
  | .aiotSessionRelease => false
  | .aiotSessionReleaseRequest => false

/-- ASN.1 name of the initiating message type. -/
def initiatingName : EP → String
  | .amfConfigurationUpdate => "AMFConfigurationUpdate"
  | .amfStatusIndication => "AMFStatusIndication"
  | .cellTrafficTrace => "CellTrafficTrace"
  | .deactivateTrace => "DeactivateTrace"
  | .downlinkNASTransport => "DownlinkNASTransport"
  | .downlinkNonUEAssociatedNRPPaTransport => "DownlinkNonUEAssociatedNRPPaTransport"
  | .downlinkRANConfigurationTransfer => "DownlinkRANConfigurationTransfer"
  | .downlinkRANStatusTransfer => "DownlinkRANStatusTransfer"
  | .downlinkUEAssociatedNRPPaTransport => "DownlinkUEAssociatedNRPPaTransport"
  | .errorIndication => "ErrorIndication"
  | .handoverCancel => "HandoverCancel"
  | .handoverNotification => "HandoverNotify"
  | .handoverPreparation => "HandoverRequired"
  | .handoverResourceAllocation => "HandoverRequest"
  | .initialContextSetup => "InitialContextSetupRequest"
  | .initialUEMessage => "InitialUEMessage"
  | .locationReportingControl => "LocationReportingControl"
  | .locationReportingFailureIndication => "LocationReportingFailureIndication"
  | .locationReport => "LocationReport"
  | .nasNonDeliveryIndication => "NASNonDeliveryIndication"
  | .ngReset => "NGReset"
  | .ngSetup => "NGSetupRequest"
  | .overloadStart => "OverloadStart"
  | .overloadStop => "OverloadStop"
  | .paging => "Paging"
  | .pathSwitchRequest => "PathSwitchRequest"
  | .pduSessionResourceModify => "PDUSessionResourceModifyRequest"
  | .pduSessionResourceModifyIndication => "PDUSessionResourceModifyIndication"
  | .pduSessionResourceRelease => "PDUSessionResourceReleaseCommand"
  | .pduSessionResourceSetup => "PDUSessionResourceSetupRequest"
  | .pduSessionResourceNotify => "PDUSessionResourceNotify"
  | .privateMessage => "PrivateMessage"
  | .pwsCancel => "PWSCancelRequest"
  | .pwsFailureIndication => "PWSFailureIndication"
  | .pwsRestartIndication => "PWSRestartIndication"
  | .ranConfigurationUpdate => "RANConfigurationUpdate"
  | .rerouteNASRequest => "RerouteNASRequest"
  | .rrcInactiveTransitionReport => "RRCInactiveTransitionReport"
  | .traceFailureIndication => "TraceFailureIndication"
  | .traceStart => "TraceStart"
  | .ueContextModification => "UEContextModificationRequest"
  | .ueContextRelease => "UEContextReleaseCommand"
  | .ueContextReleaseRequest => "UEContextReleaseRequest"
  | .ueRadioCapabilityCheck => "UERadioCapabilityCheckRequest"
  | .ueRadioCapabilityInfoIndication => "UERadioCapabilityInfoIndication"
  | .uetnlaBindingRelease => "UETNLABindingReleaseRequest"
  | .uplinkNASTransport => "UplinkNASTransport"
  | .uplinkNonUEAssociatedNRPPaTransport => "UplinkNonUEAssociatedNRPPaTransport"
  | .uplinkRANConfigurationTransfer => "UplinkRANConfigurationTransfer"
  | .uplinkRANStatusTransfer => "UplinkRANStatusTransfer"
  | .uplinkUEAssociatedNRPPaTransport => "UplinkUEAssociatedNRPPaTransport"
  | .writeReplaceWarning => "WriteReplaceWarningRequest"
  | .secondaryRATDataUsageReport => "SecondaryRATDataUsageReport"
  | .uplinkRIMInformationTransfer => "UplinkRIMInformationTransfer"
  | .downlinkRIMInformationTransfer => "DownlinkRIMInformationTransfer"
  | .retrieveUEInformation => "RetrieveUEInformation"
  | .ueInformationTransfer => "UEInformationTransfer"
  | .rancpRelocationIndication => "RANCPRelocationIndication"
  | .ueContextResume => "UEContextResumeRequest"
  | .ueContextSuspend => "UEContextSuspendRequest"
  | .ueRadioCapabilityIDMapping => "UERadioCapabilityIDMappingRequest"
  | .handoverSuccess => "HandoverSuccess"
  | .uplinkRANEarlyStatusTransfer => "UplinkRANEarlyStatusTransfer"
  | .downlinkRANEarlyStatusTransfer => "DownlinkRANEarlyStatusTransfer"
  | .amfcpRelocationIndication => "AMFCPRelocationIndication"
  | .connectionEstablishmentIndication => "ConnectionEstablishmentIndication"
  | .broadcastSessionModification => "BroadcastSessionModificationRequest"
  | .broadcastSessionRelease => "BroadcastSessionReleaseRequest"
  | .broadcastSessionSetup => "BroadcastSessionSetupRequest"
  | .distributionSetup => "DistributionSetupRequest"
  | .distributionRelease => "DistributionReleaseRequest"
  | .multicastSessionActivation => "MulticastSessionActivationRequest"
  | .multicastSessionDeactivation => "MulticastSessionDeactivationRequest"
  | .multicastSessionUpdate => "MulticastSessionUpdateRequest"
  | .multicastGroupPaging => "MulticastGroupPaging"
  | .broadcastSessionReleaseRequired => "BroadcastSessionReleaseRequired"
  | .timingSynchronisationStatus => "TimingSynchronisationStatusRequest"
  | .timingSynchronisationStatusReport => "TimingSynchronisationStatusReport"
  | .mtCommunicationHandling => "MTCommunicationHandlingRequest"
  | .ranPagingRequest => "RANPagingRequest"
  | .broadcastSessionTransport => "BroadcastSessionTransportRequest"
  | .ngRemoval => "NGRemovalRequest"
  | .inventoryRequest => "InventoryRequest"
  | .inventoryReport => "InventoryReport"
  | .commandRequest => "CommandRequest"
  | .aiotSessionRelease => "AIOTSessionReleaseCommand"
  | .aiotSessionReleaseRequest => "AIOTSessionReleaseRequest"

end EP

end FiveGLean.TS38413
