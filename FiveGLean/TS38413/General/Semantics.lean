/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Layouts

/-!
# Conditional presence and "ignored" rules of the IE tables (TS 38.413 clauses 9.2 and 9.3)

Many semantics descriptions of the tabular format say one of

* "This IE shall be present if the X IE is set to the value V" (a conditional IE, `C` in the
  presence column; clause 9.1.1 adds that otherwise it shall not be included),
* "This IE shall be present for GBR QoS flows and is ignored otherwise",
* "This IE may be present in case of ... and is ignored otherwise",
* "In this version of the specification, this IE is not used, and shall be ignored if received".

A `SemRule` states one such sentence over the abstract value of the containing IE (see
`Layout`). Conditions that depend on facts outside the value (is the QoS flow GBR? is the
message a HANDOVER REQUEST?) are read from `Facts`, a parameter, never fixed.

* `violated`: the sender broke a "shall be present" (the check of the receiver of clause 10.3.5
  and of a conformance checker);
* `erroneous`: a conditional IE is present although its condition is false (clause 9.1.1, 10.3.3);
* `ignored`: the receiver must ignore the IE.
-/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1 FiveGLean.Spec

/-- Facts about the context of an IE that the IE tables refer to by name. -/
abbrev Facts := String → Bool

/-- The shape of a sentence. -/
inductive RuleKind where
  /-- "shall be present if C" (conditional IE: not included otherwise). -/
  | requiredIf
  /-- "shall be present if C", an Optional IE: when C does not hold its presence is allowed. -/
  | requiredIfElsePermitted
  /-- "shall be present if C and is ignored otherwise". -/
  | requiredIfElseIgnored
  /-- "may be present if C and is ignored otherwise". -/
  | ignoredUnless
  /-- "not used and shall be ignored if received". -/
  | ignoredAlways
  /-- "may be present" with no consequence for the receiver. -/
  | permitted
  deriving DecidableEq, Repr, Inhabited

/-- One IE sentence: the condition `trig` on the container value (and the facts) and the
presence `tgt` of the constrained IE in the container value. -/
structure SemRule where
  key : String
  kind : RuleKind
  trig : Facts → Val → Bool
  tgt : Val → Bool

namespace SemRule

/-- The sender violates a "shall be present". -/
def violated (r : SemRule) (f : Facts) (v : Val) : Bool :=
  match r.kind with
  | .requiredIf | .requiredIfElseIgnored | .requiredIfElsePermitted => r.trig f v && !r.tgt v
  | _ => false

/-- A conditional IE is included although its condition does not hold. -/
def erroneous (r : SemRule) (f : Facts) (v : Val) : Bool :=
  match r.kind with
  | .requiredIf => !r.trig f v && r.tgt v
  | _ => false

/-- The receiver ignores the IE. -/
def ignored (r : SemRule) (f : Facts) (v : Val) : Bool :=
  match r.kind with
  | .requiredIfElseIgnored | .ignoredUnless => !r.trig f v && r.tgt v
  | .ignoredAlways => r.tgt v
  | _ => false

/-- The container is acceptable for the rule. -/
def ok (r : SemRule) (f : Facts) (v : Val) : Bool := !r.violated f v && !r.erroneous f v

theorem violated_iff (r : SemRule) (f : Facts) (v : Val) :
    r.violated f v = true →
      (r.kind = .requiredIf ∨ r.kind = .requiredIfElseIgnored ∨ r.kind = .requiredIfElsePermitted) ∧ r.trig f v = true ∧ r.tgt v = false := by
  unfold violated
  cases h : r.kind <;> simp

theorem permitted_ok (r : SemRule) (h : r.kind = .permitted) (f : Facts) (v : Val) :
    r.ok f v = true ∧ r.ignored f v = false := by
  simp [ok, violated, erroneous, ignored, h]

theorem ignoredUnless_ok (r : SemRule) (h : r.kind = .ignoredUnless) (f : Facts) (v : Val) :
    r.ok f v = true := by
  simp [ok, violated, erroneous, h]

theorem ignored_tgt (r : SemRule) (f : Facts) (v : Val) (h : r.ignored f v = true) :
    r.tgt v = true := by
  unfold ignored at h
  cases hk : r.kind <;> simp_all

/-- A satisfied "shall be present" whose condition holds has its IE. -/
theorem ok_requiredIf (r : SemRule) (h : r.kind = .requiredIf) (f : Facts) (v : Val)
    (hok : r.ok f v = true) : r.trig f v = r.tgt v := by
  simp only [ok, violated, erroneous, h] at hok
  cases a : r.trig f v <;> cases b : r.tgt v <;> simp_all

end SemRule

/-- A layout knows the name. -/
def Layout.knows (L : Layout) (n : String) : Bool :=
  match L with
  | .seq root ext => root.contains n || ext.any (·.2 == n)
  | .ies ids => ids.any (·.2 == n)

/-! ## Rules of the message tables (clause 9.2) -/

/-- 9.2.2.1: *UE Aggregate Maximum Bit Rate* of the INITIAL CONTEXT SETUP REQUEST. -/
@[req "REQ-38413-9.2.2.1-001"]
def ctxSetupAmbrRule : SemRule where
  key := "InitialContextSetupRequest.UEAggregateMaximumBitRate"
  kind := .requiredIf
  trig := fun _ v => lInitialContextSetupRequest.has v "PDUSessionResourceSetupListCxtReq"
  tgt := fun v => lInitialContextSetupRequest.has v "UEAggregateMaximumBitRate"

/-- The three IEs of the AMF CP RELOCATION INDICATION that are not used. -/
@[req "REQ-38413-9.2.2.12-001"]
def relocSnssaiRule : SemRule where
  key := "AMFCPRelocationIndication.S-NSSAI"
  kind := .ignoredAlways
  trig := fun _ _ => false
  tgt := fun v => lAMFCPRelocationIndication.has v "S-NSSAI"

@[req "REQ-38413-9.2.2.12-002"]
def relocAllowedNssaiRule : SemRule where
  key := "AMFCPRelocationIndication.AllowedNSSAI"
  kind := .ignoredAlways
  trig := fun _ _ => false
  tgt := fun v => lAMFCPRelocationIndication.has v "AllowedNSSAI"

@[req "REQ-38413-9.2.2.12-003"]
def relocPartiallyAllowedRule : SemRule where
  key := "AMFCPRelocationIndication.Partially-Allowed-NSSAI"
  kind := .ignoredAlways
  trig := fun _ _ => false
  tgt := fun v => lAMFCPRelocationIndication.has v "Partially-Allowed-NSSAI"

/-- 9.2.3.2: *NAS Security Parameters from NG-RAN* of the HANDOVER COMMAND, present if the
*Handover Type* is "5GStoEPS" (index 1) or "5GtoUTRA" (extension index 3). -/
@[req "REQ-38413-9.2.3.2-001"]
def hoCommandNasSecRule : SemRule where
  key := "HandoverCommand.NASSecurityParametersFromNGRAN"
  kind := .requiredIf
  trig := fun _ v => lHandoverCommand.enumIn v "HandoverType" [1, 3]
  tgt := fun v => lHandoverCommand.has v "NASSecurityParametersFromNGRAN"

/-- 9.2.6.13: *5G-S-TMSI* of the ERROR INDICATION for an NB-IoT UE using Control Plane CIoT
5GS Optimisation when only the 5G-S-TMSI identifies the UE (fact `nbIotCpCiotOnlySTmsi`). -/
@[req "REQ-38413-9.2.6.13-001"]
def errorIndication5gSTmsiRule : SemRule where
  key := "ErrorIndication.FiveG-S-TMSI"
  kind := .requiredIfElsePermitted
  trig := fun f _ => f "nbIotCpCiotOnlySTmsi"
  tgt := fun v => lErrorIndication.has v "FiveG-S-TMSI"

/-! ## Rules of the IE tables (clause 9.3) -/

/-- 9.3.1.10: report thresholds of the *Monitoring Request on Available Bitrate*
(`MonitoringRequest`: ul 0, dl 1, both 2, stop 3). -/
@[req "REQ-38413-9.3.1.10-001"]
def monitorDlThresholdsRule : SemRule where
  key := "MonitoringRequestonAvailableBitrate.dlAvailableBitrateReportThresholds"
  kind := .requiredIf
  trig := fun _ v => lMonitoringRequestonAvailableBitrate.enumIn v "monitoringRequest" [1, 2]
  tgt := fun v => lMonitoringRequestonAvailableBitrate.has v "dlAvailableBitrateReportThresholds"

@[req "REQ-38413-9.3.1.10-002"]
def monitorUlThresholdsRule : SemRule where
  key := "MonitoringRequestonAvailableBitrate.ulAvailableBitrateReportThresholds"
  kind := .requiredIf
  trig := fun _ v => lMonitoringRequestonAvailableBitrate.enumIn v "monitoringRequest" [0, 2]
  tgt := fun v => lMonitoringRequestonAvailableBitrate.has v "ulAvailableBitrateReportThresholds"

/-- 9.3.1.12: *GBR QoS Flow Information* (fact `gbrFlow`). -/
@[req "REQ-38413-9.3.1.12-001"]
def gbrInfoRule : SemRule where
  key := "QosFlowLevelQosParameters.gBR-QosInformation"
  kind := .requiredIfElseIgnored
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lQosFlowLevelQosParameters.has v "gBR-QosInformation"

/-- 9.3.1.12: *Reflective QoS Attribute* may be present for non-GBR QoS flows, ignored otherwise. -/
@[req "REQ-38413-9.3.1.12-002"]
def reflectiveQosRule : SemRule where
  key := "QosFlowLevelQosParameters.reflectiveQosAttribute"
  kind := .ignoredUnless
  trig := fun f _ => !f "gbrFlow"
  tgt := fun v => lQosFlowLevelQosParameters.has v "reflectiveQosAttribute"

/-- 9.3.1.12: *Additional QoS Flow Information* may be present for non-GBR QoS flows, ignored
otherwise (second occurrence of the sentence in the table). -/
@[req "REQ-38413-9.3.1.12-003"]
def additionalQosFlowInfoRule : SemRule where
  key := "QosFlowLevelQosParameters.additionalQosFlowInformation"
  kind := .ignoredUnless
  trig := fun f _ => !f "gbrFlow"
  tgt := fun v => lQosFlowLevelQosParameters.has v "additionalQosFlowInformation"

/-- 9.3.1.18: *Maximum Data Burst Volume* of a dynamic 5QI descriptor (`DelayCritical`:
delay critical 0). -/
@[req "REQ-38413-9.3.1.18-001"]
def dynMdbvRule : SemRule where
  key := "Dynamic5QIDescriptor.maximumDataBurstVolume"
  kind := .requiredIfElseIgnored
  trig := fun _ v => lDynamic5QIDescriptor.enumIn v "delayCritical" [0]
  tgt := fun v => lDynamic5QIDescriptor.has v "maximumDataBurstVolume"

/-- 9.3.1.18: *CN Packet Delay Budget* downlink/uplink of a dynamic 5QI descriptor. -/
@[req "REQ-38413-9.3.1.18-002"]
def dynCnPdbDlRule : SemRule where
  key := "Dynamic5QIDescriptor.CNPacketDelayBudgetDL"
  kind := .ignoredUnless
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lDynamic5QIDescriptor.has v "CNPacketDelayBudgetDL"

@[req "REQ-38413-9.3.1.18-003"]
def dynCnPdbUlRule : SemRule where
  key := "Dynamic5QIDescriptor.CNPacketDelayBudgetUL"
  kind := .ignoredUnless
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lDynamic5QIDescriptor.has v "CNPacketDelayBudgetUL"

/-- The dynamic 5QI descriptor of a *QoS Flow Level QoS Parameters* value, if that is the
chosen *QoS Characteristics*. -/
def dynamicDescriptor (v : Val) : Option Val :=
  match lQosFlowLevelQosParameters.get v "qosCharacteristics" with
  | some (.choice 1 d) => some d
  | _ => none

/-- The QoS characteristics are a dynamic 5QI. -/
def isDynamic (v : Val) : Bool := (dynamicDescriptor v).isSome

/-- The dynamic 5QI descriptor of the value holds the component or IE `n`. -/
def dynamicHas (v : Val) (n : String) : Bool :=
  (dynamicDescriptor v).any fun d => lDynamic5QIDescriptor.has d n

/-- *Delay Critical* of a dynamic 5QI descriptor: conditional on a GBR QoS flow (*GBR QoS Flow
Information* present), so included exactly when that IE is present and the flow has a dynamic
descriptor. -/
def dynDelayCriticalRule : SemRule where
  key := "QosFlowLevelQosParameters.dynamic5QI.delayCritical"
  kind := .requiredIf
  trig := fun _ v => lQosFlowLevelQosParameters.has v "gBR-QosInformation" && isDynamic v
  tgt := fun v => dynamicHas v "delayCritical"

/-- *Averaging Window* of a dynamic 5QI descriptor, conditional in the same way. -/
def dynAveragingWindowRule : SemRule where
  key := "QosFlowLevelQosParameters.dynamic5QI.averagingWindow"
  kind := .requiredIf
  trig := fun _ v => lQosFlowLevelQosParameters.has v "gBR-QosInformation" && isDynamic v
  tgt := fun v => dynamicHas v "averagingWindow"

/-- The two conditional IEs of the dynamic 5QI descriptor that the condition *ifGBRflow*
governs. -/
@[req "REQ-38413-9.3.1.18-004"]
def dynGbrRules : List SemRule := [dynDelayCriticalRule, dynAveragingWindowRule]

/-- 9.3.1.27 (condition `ifIntegrityProtectionRequiredorPreferred`): `IntegrityProtectionIndication`
required 0, preferred 1, not needed 2. -/
@[req "REQ-38413-9.3.1.27-003"]
def maxIpRateUlRule : SemRule where
  key := "SecurityIndication.maximumIntegrityProtectedDataRate-UL"
  kind := .requiredIf
  trig := fun _ v => lSecurityIndication.enumIn v "integrityProtectionIndication" [0, 1]
  tgt := fun v => lSecurityIndication.has v "maximumIntegrityProtectedDataRate-UL"

/-- 9.3.1.28: *CN Packet Delay Budget* of a non-dynamic 5QI descriptor. -/
@[req "REQ-38413-9.3.1.28-001"]
def nonDynCnPdbDlRule : SemRule where
  key := "NonDynamic5QIDescriptor.CNPacketDelayBudgetDL"
  kind := .ignoredUnless
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lNonDynamic5QIDescriptor.has v "CNPacketDelayBudgetDL"

@[req "REQ-38413-9.3.1.28-002"]
def nonDynCnPdbUlRule : SemRule where
  key := "NonDynamic5QIDescriptor.CNPacketDelayBudgetUL"
  kind := .ignoredUnless
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lNonDynamic5QIDescriptor.has v "CNPacketDelayBudgetUL"

/-- 9.3.1.65 (condition `ifEventTypeisStopUEPresinAoI`): `EventType` index 4 is "stop UE
presence in the area of interest". -/
@[req "REQ-38413-9.3.1.65-001"]
def locReportCancelRule : SemRule where
  key := "LocationReportingRequestType.locationReportingReferenceIDToBeCancelled"
  kind := .requiredIf
  trig := fun _ v => lLocationReportingRequestType.enumIn v "eventType" [4]
  tgt := fun v => lLocationReportingRequestType.has v "locationReportingReferenceIDToBeCancelled"

/-- 9.3.1.119: *Expected UE Behaviour* of the CN assisted RAN parameters tuning, ignored when the
*Core Network Assistance Information for RRC INACTIVE* is included (fact
`cnAssistanceInfoForInactiveIncluded`). -/
def tuningExpectedBehaviourRule : SemRule where
  key := "CNAssistedRANTuning.expectedUEBehaviour"
  kind := .ignoredUnless
  trig := fun f _ => !f "cnAssistanceInfoForInactiveIncluded"
  tgt := fun v => lCNAssistedRANTuning.has v "expectedUEBehaviour"

/-- 9.3.1.136: *PDU Session Pair ID* may be present in the request message, ignored otherwise
(fact `requestMessage`). -/
@[req "REQ-38413-9.3.1.136-001"]
def pduSessionPairIdRule : SemRule where
  key := "RedundantPDUSessionInformation.PDUSessionPairID"
  kind := .ignoredUnless
  trig := fun f _ => f "requestMessage"
  tgt := fun v => lRedundantPDUSessionInformation.has v "PDUSessionPairID"

/-- 9.3.1.151: *Maximum Data Burst Volume* of an alternative QoS parameter set, ignored unless
the QoS flow is delay critical (fact `delayCritical`). -/
def altMdbvRule : SemRule where
  key := "AlternativeQoSParaSetItem.MaximumDataBurstVolume"
  kind := .ignoredUnless
  trig := fun f _ => f "delayCritical"
  tgt := fun v => lAlternativeQoSParaSetItem.has v "MaximumDataBurstVolume"

/-- The MDT measurement configurations of an immediate MDT: component `c` is present if bit `k`
of *Measurements to Activate* is `1` (M1 = bit 0, M4 = 2, M5 = 3, M6 = 4, M7 = 5). -/
def mdtRule (key c : String) (k : Nat) : SemRule where
  key := key
  kind := .requiredIf
  trig := fun _ v => lImmediateMDTNr.bitSet v "measurementsToActivate" k
  tgt := fun v => lImmediateMDTNr.has v c

@[req "REQ-38413-9.3.1.169-001"]
def mdtM1Rule : SemRule := mdtRule "ImmediateMDTNr.m1Configuration" "m1Configuration" 0
@[req "REQ-38413-9.3.1.169-002"]
def mdtM4Rule : SemRule := mdtRule "ImmediateMDTNr.m4Configuration" "m4Configuration" 2
@[req "REQ-38413-9.3.1.169-003"]
def mdtM5Rule : SemRule := mdtRule "ImmediateMDTNr.m5Configuration" "m5Configuration" 3
@[req "REQ-38413-9.3.1.169-004"]
def mdtM6Rule : SemRule := mdtRule "ImmediateMDTNr.m6Configuration" "m6Configuration" 4
@[req "REQ-38413-9.3.1.169-005"]
def mdtM7Rule : SemRule := mdtRule "ImmediateMDTNr.m7Configuration" "m7Configuration" 5

/-- 9.3.1.171: M1 configuration (`M1ReportingTrigger`: periodic 0, A2event-triggered 1,
A2event-triggered periodic 2). -/
@[req "REQ-38413-9.3.1.171-002"]
def m1A2Rule : SemRule where
  key := "M1Configuration.m1thresholdEventA2"
  kind := .requiredIf
  trig := fun _ v => lM1Configuration.enumIn v "m1reportingTrigger" [1, 2]
  tgt := fun v => lM1Configuration.has v "m1thresholdEventA2"

@[req "REQ-38413-9.3.1.171-003"]
def m1PeriodicRule : SemRule where
  key := "M1Configuration.m1periodicReporting"
  kind := .requiredIf
  trig := fun _ v => lM1Configuration.enumIn v "m1reportingTrigger" [0, 2]
  tgt := fun v => lM1Configuration.has v "m1periodicReporting"

@[req "REQ-38413-9.3.1.171-004"]
def m1BeamRule : SemRule where
  key := "M1Configuration.BeamMeasurementsReportConfiguration"
  kind := .requiredIf
  trig := fun _ v => lM1Configuration.enumIn v "IncludeBeamMeasurementsIndication" [0]
  tgt := fun v => lM1Configuration.has v "BeamMeasurementsReportConfiguration"

/-- 9.3.1.220: *Uu Time Synchronisation Error Budget* (`enabled` is index 0). -/
@[req "REQ-38413-9.3.1.220-001"]
def timeSyncBudgetRule : SemRule where
  key := "TimeSyncAssistanceInfo.uUTimeSyncErrorBudget"
  kind := .requiredIf
  trig := fun _ v => lTimeSyncAssistanceInfo.enumIn v "timeDistributionIndication" [0]
  tgt := fun v => lTimeSyncAssistanceInfo.has v "uUTimeSyncErrorBudget"

/-- 9.3.1.224: the application layer measurement configuration container is present for an
initial QoE configuration (fact `initialQoeConfiguration`) and shall be included in the Source to
Target Transparent Container for signalling-based QMC during NG-based handover (fact
`signallingQmcInHandoverContainer`). -/
@[req "REQ-38413-9.3.1.224-001"]
def qmcContainerRule : SemRule where
  key := "UEAppLayerMeasConfigInfo.containerForAppLayerMeasConfig"
  kind := .requiredIfElsePermitted
  trig := fun f _ => f "initialQoeConfiguration" || f "signallingQmcInHandoverContainer"
  tgt := fun v => lUEAppLayerMeasConfigInfo.has v "containerForAppLayerMeasConfig"

/-- 9.3.2.13: *Data Forwarding Accepted* may be included also for flows forwarded over DRB
forwarding tunnels (a permission without consequence for the receiver). -/
def dataForwardingAcceptedRule : SemRule where
  key := "QosFlowItemWithDataForwarding.dataForwardingAccepted"
  kind := .permitted
  trig := fun _ _ => true
  tgt := fun v => lQosFlowItemWithDataForwarding.has v "dataForwardingAccepted"

/-- 9.3.3.6: *Xn TNL Configuration Info* is present if the *SON Information* is the request
(alternative 0 of `SONInformation`) with value "Xn TNL Configuration Info" (index 0). -/
@[req "REQ-38413-9.3.3.6-001"]
def sonXnTnlRule : SemRule where
  key := "SONConfigurationTransfer.xnTNLConfigurationInfo"
  kind := .requiredIf
  trig := fun _ v => match lSONConfigurationTransfer.get v "sONInformation" with
    | some (.choice 0 (.enum 0)) => true
    | _ => false
  tgt := fun v => lSONConfigurationTransfer.has v "xnTNLConfigurationInfo"

/-- 9.3.3.39: handover report (`ho-to-wrong-cell` index 1, `intersystem-ping-pong` index 2). -/
@[req "REQ-38413-9.3.3.39-001"]
def hoReportReestablishmentRule : SemRule where
  key := "HOReport.reestablishmentcellCGI"
  kind := .requiredIf
  trig := fun _ v => lHOReport.enumIn v "handoverReportType" [1]
  tgt := fun v => lHOReport.has v "reestablishmentcellCGI"

@[req "REQ-38413-9.3.3.39-002"]
def hoReportEutraRule : SemRule where
  key := "HOReport.targetcellinE-UTRAN"
  kind := .requiredIf
  trig := fun _ v => lHOReport.enumIn v "handoverReportType" [2]
  tgt := fun v => lHOReport.has v "targetcellinE-UTRAN"

/-- `QosFlowSetupRequestItem` -/
def lQosFlowSetupRequestItem : Layout :=
  Layout.seq ["qosFlowIdentifier", "qosFlowLevelQosParameters", "e-RAB-ID", "iE-Extensions"] []

/-- At least one Non-GBR QoS flow is being setup: an item of the *QoS Flow Setup Request List* of
the transfer whose QoS parameters carry no *GBR QoS Flow Information*. -/
def nonGbrFlowBeingSetup (t : Val) : Bool :=
  match lPDUSessionResourceSetupRequestTransfer.get t "QosFlowSetupRequestList" with
  | some (.seqOf flows) => flows.any fun f =>
      (lQosFlowSetupRequestItem.get f "qosFlowLevelQosParameters").any fun q =>
        !lQosFlowLevelQosParameters.has q "gBR-QosInformation"
  | _ => false

/-- 9.3.4.1: PDU Session Resource Setup Request Transfer. -/
@[req "REQ-38413-9.3.4.1-001"]
def setupTransferAmbrRule : SemRule where
  key := "PDUSessionResourceSetupRequestTransfer.PDUSessionAggregateMaximumBitRate"
  kind := .requiredIfElseIgnored
  trig := fun _ v => nonGbrFlowBeingSetup v
  tgt := fun v => lPDUSessionResourceSetupRequestTransfer.has v "PDUSessionAggregateMaximumBitRate"

@[req "REQ-38413-9.3.4.1-002"]
def setupTransferNoFwdRule : SemRule where
  key := "PDUSessionResourceSetupRequestTransfer.DataForwardingNotPossible"
  kind := .ignoredUnless
  trig := fun f _ => f "handoverRequest"
  tgt := fun v => lPDUSessionResourceSetupRequestTransfer.has v "DataForwardingNotPossible"

def setupTransferDirectFwdRule : SemRule where
  key := "PDUSessionResourceSetupRequestTransfer.DirectForwardingPathAvailability"
  kind := .permitted
  trig := fun f _ => f "interSystemHandover" || f "intraSystemHandover"
  tgt := fun v => lPDUSessionResourceSetupRequestTransfer.has v "DirectForwardingPathAvailability"

/-- 9.3.4.9: *CN Packet Delay Budget* of the QoS flow parameters of the Path Switch Request
Acknowledge Transfer. -/
@[req "REQ-38413-9.3.4.9-001"]
def pathSwitchCnPdbDlRule : SemRule where
  key := "QosFlowParametersItem.CNPacketDelayBudgetDL"
  kind := .ignoredUnless
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lQosFlowParametersItem.has v "CNPacketDelayBudgetDL"

@[req "REQ-38413-9.3.4.9-002"]
def pathSwitchCnPdbUlRule : SemRule where
  key := "QosFlowParametersItem.CNPacketDelayBudgetUL"
  kind := .ignoredUnless
  trig := fun f _ => f "gbrFlow"
  tgt := fun v => lQosFlowParametersItem.has v "CNPacketDelayBudgetUL"

/-- Every rule of this module. -/
def allRules : List SemRule :=
  [ctxSetupAmbrRule, relocSnssaiRule, relocAllowedNssaiRule, relocPartiallyAllowedRule,
   hoCommandNasSecRule, errorIndication5gSTmsiRule, monitorDlThresholdsRule, monitorUlThresholdsRule,
   gbrInfoRule, reflectiveQosRule, additionalQosFlowInfoRule, dynMdbvRule, dynCnPdbDlRule, dynCnPdbUlRule, dynDelayCriticalRule, dynAveragingWindowRule,
   maxIpRateUlRule, nonDynCnPdbDlRule, nonDynCnPdbUlRule, locReportCancelRule,
   tuningExpectedBehaviourRule, pduSessionPairIdRule, altMdbvRule, mdtM1Rule, mdtM4Rule, mdtM5Rule,
   mdtM6Rule, mdtM7Rule, m1A2Rule, m1PeriodicRule, m1BeamRule, timeSyncBudgetRule, qmcContainerRule,
   dataForwardingAcceptedRule, sonXnTnlRule, hoReportReestablishmentRule, hoReportEutraRule,
   setupTransferAmbrRule, setupTransferNoFwdRule, setupTransferDirectFwdRule,
   pathSwitchCnPdbDlRule, pathSwitchCnPdbUlRule]

/-- Every component name used by a rule exists in its layout (cross-check against the ASN.1). -/
def layoutNames : List (Layout × String) :=
  [(lInitialContextSetupRequest, "PDUSessionResourceSetupListCxtReq"),
   (lInitialContextSetupRequest, "UEAggregateMaximumBitRate"),
   (lAMFCPRelocationIndication, "S-NSSAI"), (lAMFCPRelocationIndication, "AllowedNSSAI"),
   (lAMFCPRelocationIndication, "Partially-Allowed-NSSAI"),
   (lHandoverCommand, "HandoverType"), (lHandoverCommand, "NASSecurityParametersFromNGRAN"),
   (lErrorIndication, "FiveG-S-TMSI"),
   (lMonitoringRequestonAvailableBitrate, "monitoringRequest"),
   (lMonitoringRequestonAvailableBitrate, "dlAvailableBitrateReportThresholds"),
   (lMonitoringRequestonAvailableBitrate, "ulAvailableBitrateReportThresholds"),
   (lQosFlowLevelQosParameters, "gBR-QosInformation"),
   (lQosFlowLevelQosParameters, "reflectiveQosAttribute"),
   (lQosFlowLevelQosParameters, "qosCharacteristics"),
   (lDynamic5QIDescriptor, "delayCritical"), (lDynamic5QIDescriptor, "averagingWindow"),
   (lDynamic5QIDescriptor, "maximumDataBurstVolume"),
   (lDynamic5QIDescriptor, "CNPacketDelayBudgetDL"), (lDynamic5QIDescriptor, "CNPacketDelayBudgetUL"),
   (lSecurityIndication, "integrityProtectionIndication"),
   (lSecurityIndication, "maximumIntegrityProtectedDataRate-UL"),
   (lNonDynamic5QIDescriptor, "CNPacketDelayBudgetDL"), (lNonDynamic5QIDescriptor, "CNPacketDelayBudgetUL"),
   (lLocationReportingRequestType, "eventType"),
   (lLocationReportingRequestType, "locationReportingReferenceIDToBeCancelled"),
   (lCNAssistedRANTuning, "expectedUEBehaviour"),
   (lRedundantPDUSessionInformation, "PDUSessionPairID"),
   (lAlternativeQoSParaSetItem, "MaximumDataBurstVolume"),
   (lImmediateMDTNr, "measurementsToActivate"), (lImmediateMDTNr, "m1Configuration"),
   (lImmediateMDTNr, "m4Configuration"), (lImmediateMDTNr, "m5Configuration"),
   (lImmediateMDTNr, "m6Configuration"), (lImmediateMDTNr, "m7Configuration"),
   (lM1Configuration, "m1reportingTrigger"), (lM1Configuration, "m1thresholdEventA2"),
   (lM1Configuration, "m1periodicReporting"), (lM1Configuration, "IncludeBeamMeasurementsIndication"),
   (lM1Configuration, "BeamMeasurementsReportConfiguration"),
   (lTimeSyncAssistanceInfo, "timeDistributionIndication"),
   (lTimeSyncAssistanceInfo, "uUTimeSyncErrorBudget"),
   (lUEAppLayerMeasConfigInfo, "containerForAppLayerMeasConfig"),
   (lQosFlowItemWithDataForwarding, "dataForwardingAccepted"),
   (lSONConfigurationTransfer, "sONInformation"), (lSONConfigurationTransfer, "xnTNLConfigurationInfo"),
   (lHOReport, "handoverReportType"), (lHOReport, "reestablishmentcellCGI"),
   (lHOReport, "targetcellinE-UTRAN"),
   (lPDUSessionResourceSetupRequestTransfer, "PDUSessionAggregateMaximumBitRate"),
   (lPDUSessionResourceSetupRequestTransfer, "DataForwardingNotPossible"),
   (lPDUSessionResourceSetupRequestTransfer, "DirectForwardingPathAvailability"),
   (lQosFlowParametersItem, "CNPacketDelayBudgetDL"), (lQosFlowParametersItem, "CNPacketDelayBudgetUL")]

#guard layoutNames.all fun (L, n) => L.knows n

end FiveGLean.TS38413.General
