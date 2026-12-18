/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Message
import FiveGLean.TS38413.ApId
import FiveGLean.Core.Spec
import FiveGLean.TS38413.PduSession.Ids

/-!
# PDU session management procedures (TS 38.413 clause 8.2): domain types

The procedures of clause 8.2 exchange *transfer* IEs (`PDU Session Resource
Setup Request Transfer`, ...) that are OCTET STRINGs for the AMF (it forwards
them to the SMF unchanged) and are decoded by the NG-RAN node only. This model
therefore has two levels:

* the messages as `NgMsg`, where each PDU session item carries its transfer as
  opaque octets (`Octets`);
* the *content* of the transfers that the NG-RAN node reads or writes, as the
  structures below. They keep only what the behaviour of clause 8.2 depends on:
  identifiers, flags that say which optional IEs are present (`ReqIe`,
  `RespIe`), and abstract tokens for transport layer information (`Tnl`).
  A `Codec` turns the octets into these structures and back; it is a parameter
  of the NG-RAN machine (the PER encoding of the nested IEs is the business of
  the ASN.1 layer, not of the procedures).
-/

namespace FiveGLean.TS38413.PduSession

open FiveGLean.ASN1 FiveGLean.Spec

abbrev PsId := Nat
abbrev Qfi := Nat
/-- An abstract UP transport layer information (address and GTP-TEID). -/
abbrev Tnl := Nat
abbrev Octets := List UInt8

inductive PduType where
  | ipv4 | ipv6 | ipv4v6 | ethernet | unstructured
  deriving DecidableEq, Repr, Inhabited

/-- `IntegrityProtectionIndication` / `ConfidentialityProtectionIndication`. -/
inductive Indication where
  | required | preferred | notNeeded
  deriving DecidableEq, Repr, Inhabited

/-- The *Security Indication* IE; the two flags tell whether the maximum
integrity protected data rate IEs (downlink, uplink) are present. -/
structure SecInd where
  integrity : Indication
  confidentiality : Indication
  maxIntDl : Bool := false
  maxIntUl : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- *Allocation and Retention Priority*: priority level (1 is the highest
priority, 15 the lowest) and the two pre-emption indicators. -/
structure Arp where
  prio : Nat
  mayTrigger : Bool
  preemptable : Bool
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The optional IEs of the Setup and Modify Request Transfer IEs (and of the
items around them) whose presence makes the NG-RAN node do something. -/
inductive ReqIe where
  | addUlTnl                -- Additional UL NG-U UP TNL Information
  | networkInstance
  | commonNetworkInstance
  | redundantUlTnl
  | addRedundantUlTnl
  | redundantCommonNetworkInstance
  | tscTraffic              -- TSC Traffic Characteristics
  | burstArrival            -- Burst Arrival Time in TSC Assistance Information UL
  | ranFeedbackType
  | altQosParamSet          -- Alternative QoS Parameters Set List
  | additionalQosFlowInfo
  | redundantQosFlowIndicator   -- present and set to "true"
  | redundantQosFlowIndicatorFalse -- present and set to "false"
  | qosMonitoringRequest
  | qosMonitoringFrequency
  | availableBitrateMonitoring
  | pduSetQosParams
  | dlPduSetMarkingSupport  -- DL PDU Set Information Marking Support Indication = true
  | ecnRequest
  | mappedERabId
  | redundantPduSession
  | pduSessionPairId
  | expectedUeActivity
  | dlTlContainer
  | mmsid
  | bitrateAdaptation
  | ulTnlModifyList         -- UL NG-U UP TNL Modify List (Modify only)
  | userPlaneFailureIndication
  | flowUlTnl                -- UL NG-U UP TNL Information of a QoS flow (Modify only)
  deriving DecidableEq, Repr, Inhabited

/-- The optional IEs the NG-RAN node puts in a response transfer. -/
inductive RespIe where
  | redundantDlQosFlowPerTnl
  | integrityProtectionResult
  | confidentialityProtectionResult
  | uplinkTlContainer
  | pduSetBasedHandlingIndicator
  | globalRanNodeIdSecondary
  | currentQosParaSetIndex
  | anPdbUplink
  | tscFeedback
  | ecnStatus
  | upFailureReportReleased   -- "QoS flows and tunnel to be released"
  | upFailureReportMoved      -- "QoS flows to be moved"
  | upFailureReportNewAddress -- "new transport address allocated"
  deriving DecidableEq, Repr, Inhabited

/-- A QoS flow of a request (content of the QoS Flow Level QoS Parameters IE
and of the GBR QoS Flow Information IE that the procedures look at). -/
structure QosFlow where
  qfi : Qfi
  gbr : Bool
  /-- GBR QoS Flow Information IE present. -/
  gbrInfo : Bool := true
  /-- Delay Critical IE of the Dynamic 5QI Descriptor is "delay critical". -/
  delayCritical : Bool := false
  /-- Maximum Data Burst Volume IE present in the Dynamic 5QI Descriptor. -/
  mdbvDyn : Bool := true
  /-- Maximum Data Burst Volume IE present in the Alternative QoS Parameters Set List. -/
  mdbvAlt : Bool := true
  /-- The flow is for IMS voice. -/
  imsVoice : Bool := false
  /-- The flow is associated with an MBS QoS flow. -/
  mbs : Bool := false
  arp : Arp := ⟨8, false, true⟩
  ies : List ReqIe := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Setup Request Transfer* IE. -/
structure SetupTransfer where
  ulTnl : Tnl
  pduType : PduType := .ipv4
  /-- PDU Session Aggregate Maximum Bit Rate IE present. -/
  aggMbr : Bool := true
  security : Option SecInd := none
  /-- QoS Flow Setup Request List. -/
  flows : List QosFlow
  ies : List ReqIe := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Modify Request Transfer* IE. -/
structure ModTransfer where
  aggMbr : Bool := false
  security : Option SecInd := none
  /-- QoS Flow Add or Modify Request List. -/
  add : List QosFlow := []
  /-- QoS Flow to Release List. -/
  release : List Qfi := []
  /-- New UL transport layer information of the bearer (UL NG-U UP TNL Modify List). -/
  ulTnlNew : Option Tnl := none
  ies : List ReqIe := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Release Command Transfer* IE. -/
structure RelCmdTransfer where
  dlTlContainer : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A NG-U transport bearer: a DL transport layer information and the QoS
flows associated with it (*QoS Flow per TNL Information*). -/
structure Bearer where
  tnl : Tnl
  flows : List Qfi
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Setup Response Transfer* IE. The first
bearer is the *QoS Flow per TNL Information* IE, the others the *Additional DL
QoS Flow per TNL Information* IE. -/
structure SetupRes where
  bearers : List Bearer
  failed : List (Qfi × Cause)
  ies : List RespIe
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Modify Response Transfer* IE. -/
structure ModRes where
  /-- New or additional DL NG-U UP TNL information with their flows. -/
  bearers : List Bearer
  /-- *QoS Flow Add or Modify Response List*. -/
  accepted : List Qfi
  /-- *QoS Flow Failed to Add or Modify List*. -/
  failed : List (Qfi × Cause)
  ies : List RespIe
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Release Response Transfer* IE. -/
structure RelRes where
  ulTlContainer : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A GBR QoS flow reported in the *QoS Flow Notify List*. -/
structure NotifyFlow where
  qfi : Qfi
  fulfilled : Bool
  /-- Current QoS Parameters Set Index IE (only for a flow not fulfilled). -/
  altIndex : Bool := false
  /-- TSC Traffic Characteristics Feedback IE (only for a flow not fulfilled). -/
  tscFeedback : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Notify Transfer* IE. -/
structure NotifyTr where
  released : List (Qfi × Cause) := []
  notify : List NotifyFlow := []
  /-- *QoS Flow Feedback List* (flows whose updated QoS could not be accepted). -/
  feedback : List Qfi := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Notify Released Transfer* IE. -/
structure NotifyRel where
  cause : Cause
  gtpuErrorIndication : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Modify Indication Transfer* IE: the DL
QoS flow per TNL information (first bearer) and the additional ones, the
optional IEs the SMF takes into account (security result, ECN status, global RAN
node ID of the secondary node, secondary RAT usage information).
The SMF accepts or refuses the new DL transport layer addresses and, if
accepted, answers with the UL transport layer information of the Modify
Confirm Transfer. -/
@[req "REQ-38413-8.2.5.2-002" "REQ-38413-8.2.5.2-003" "REQ-38413-8.2.5.2-005"
  "REQ-38413-8.2.5.2-006" "REQ-38413-8.2.5.2-007" "REQ-38413-8.2.5.2-008"
  "REQ-38413-8.2.5.2-009" "REQ-38413-8.2.5.2-010" "REQ-38413-8.2.5.2-022"]
structure ModIndTr where
  bearers : List Bearer
  ies : List RespIe := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Content of the *PDU Session Resource Modify Confirm Transfer* IE. -/
structure ModCfmTr where
  modified : List Qfi
  failed : List (Qfi × Cause) := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Translation between the transfer octets and their content. -/
structure Codec where
  decSetup : Octets → Option SetupTransfer
  decMod : Octets → Option ModTransfer
  decRel : Octets → Option RelCmdTransfer
  decCfm : Octets → Option ModCfmTr
  decModIndUnsucc : Octets → Option Cause
  encSetupRes : SetupRes → Octets
  encSetupUnsucc : Cause → Octets
  encModRes : ModRes → Octets
  encModUnsucc : Cause → Octets
  encRelRes : RelRes → Octets
  encNotify : NotifyTr → Octets
  encNotifyRel : NotifyRel → Octets
  encModInd : ModIndTr → Octets

end FiveGLean.TS38413.PduSession
