/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29571.Subscription

/-!
# TS 29.512 common data model

Data structures shared by the models of the Npcf_SMPolicyControl service.
Only the attributes used by the modelled behaviour are present.
Values whose internal format is defined elsewhere (identities, addresses,
time stamps) are kept as strings or natural numbers.
-/

namespace FiveGLean.TS29512

/-- Negotiated supported features, by the names used in clause 5.8. -/
abbrev Features := List String

/-- Whether a named feature of clause 5.8 is supported. -/
def Features.has (f : Features) (name : String) : Bool := f.contains name

export FiveGLean.TS29571 (AccessType)

export FiveGLean.TS29571 (PduSessionType)

/-- Whether the PDU session type carries IP traffic. -/
def _root_.FiveGLean.TS29571.PduSessionType.isIp : PduSessionType → Bool
  | .ipv4 | .ipv6 | .ipv4v6 => true
  | _ => false

/-- Usage required or authorized for the default QoS flow. -/
inductive QosFlowUsage where
  | general | imsSig
  deriving DecidableEq, Repr

/-- MA PDU session indication. -/
inductive MaPduIndication where
  | request | networkUpgradeAllowed
  deriving DecidableEq, Repr

/-- ATSSS capability values of the "atsssCapab" attribute. -/
inductive AtsssCapability where
  | atsssLl
  | mptcpAtsssLl
  | mptcpAtsssLlAsModeUl
  | mptcpAtsssLlExSdModeDlAsModeUl
  | mptcpAtsssLlAsModeDlUl
  | mpquicAtsssLl
  | mpquicAtsssLlAsModeUl
  | mpquicAtsssLlExSdModeDlAsModeUl
  | mpquicAtsssLlAsModeDlUl
  | mptcpMpquicAtsssLl
  | mptcpMpquicAtsssLlAsModeUl
  | mptcpMpquicAtsssLlExSdModeDlAsModeUl
  | mptcpMpquicAtsssLlAsModeDlUl
  deriving DecidableEq, Repr

/-- Aggregate maximum bit rate, in bits per second. -/
structure Ambr where
  uplink : Nat
  downlink : Nat
  deriving DecidableEq, Repr

/-- Componentwise minimum of two AMBR values. -/
def Ambr.cap (a b : Ambr) : Ambr :=
  { uplink := min a.uplink b.uplink, downlink := min a.downlink b.downlink }

/-- Componentwise order on AMBR values. -/
def Ambr.le (a b : Ambr) : Prop := a.uplink ≤ b.uplink ∧ a.downlink ≤ b.downlink

/-- Allocation and retention priority. -/
structure Arp where
  priorityLevel : Nat
  preemptCap : Bool
  preemptVuln : Bool
  deriving DecidableEq, Repr

/-- Default QoS of a PDU session. -/
structure DefaultQos where
  fiveQi : Nat
  arp : Arp
  /-- 5QI priority level, when different from the standardized default. -/
  priorityLevel : Option Nat := none
  maxBitRate : Option Ambr := none
  guaranteedBitRate : Option Ambr := none
  deriving DecidableEq, Repr

/-- Charging information: CHF addresses, instance and set identifiers. -/
structure ChargingInformation where
  primaryChfAddress : String
  secondaryChfAddress : Option String := none
  primaryChfInstanceId : Option String := none
  primaryChfSetId : Option String := none
  secondaryChfInstanceId : Option String := none
  secondaryChfSetId : Option String := none
  deriving DecidableEq, Repr

/-- The known identifiers of the secondary CHF are given when "CHFsetSupport" is not supported,
and may be omitted otherwise. -/
@[req "REQ-29512-5.6.2.17-005" "REQ-29512-5.6.2.17-006"
  "REQ-29512-5.6.2.17-007" "REQ-29512-5.6.2.17-008"]
def ChargingInformation.secondaryIdsOk (chfSetSupport : Bool) (instanceId setId : Option String)
    (c : ChargingInformation) : Bool :=
  chfSetSupport ||
    (c.secondaryChfInstanceId == instanceId && c.secondaryChfSetId == setId)

/-- Access network charging identifier of the default QoS flow. -/
structure AccNetChId where
  /-- Value within the Uint32 range ("accNetChaIdValue"). -/
  accNetChaIdValue : Option Nat := none
  /-- String encoding ("accNetChargId"). -/
  accNetChargId : Option String := none
  sessionChScope : Bool := true
  deriving DecidableEq, Repr

/-- Part of a PCC rule used by the session level procedures. -/
structure PccRule where
  pccRuleId : String
  /-- Service the rule belongs to. -/
  service : String := ""
  /-- Service data flow filters, opaque. -/
  flows : List String := []
  fiveQi : Option Nat := none
  precedence : Nat := 0
  /-- Whether ATSSS restricts the traffic of the rule to non-3GPP access. -/
  non3GppOnly : Bool := false
  /-- Signalling protocol between the UE and the AF ("afSigProtocol"). -/
  afSigProtocol : Option String := none
  deriving DecidableEq, Repr

/-- Information about a Provisioning Server used for onboarding. -/
structure PvsInfo where
  addresses : List String := []
  fqdns : List String := []
  deriving DecidableEq, Repr

/-- The "SmPolicyContextData" data structure (request of the Create operation). -/
structure SmPolicyContextData where
  /-- Features of the SMF; only when feature negotiation takes place. -/
  suppFeat : Option Features := none
  supi : Option String := none
  invalidSupi : Bool := false
  gpsi : Option String := none
  pei : Option String := none
  interGrpIds : List String := []
  pduSessionId : Option Nat := none
  dnn : Option String := none
  dnnSelMode : Option String := none
  notificationUri : Option String := none
  pduSessionType : Option PduSessionType := none
  accessType : Option AccessType := none
  ratType : Option String := none
  addAccessInfo : Option (AccessType × String) := none
  ipv4Address : Option String := none
  ipv6AddressPrefix : Option String := none
  ipDomain : Option String := none
  ueTimeZone : Option String := none
  subsSessAmbr : Option Ambr := none
  authProfIndex : Option String := none
  subsDefQos : Option DefaultQos := none
  vplmnQos : Option (Option Ambr × Option DefaultQos) := none
  numOfPackFilter : Option Nat := none
  online : Option Bool := none
  offline : Option Bool := none
  chargingCharacteristics : Option String := none
  accNetChId : Option AccNetChId := none
  chargEntityAddr : Option String := none
  threeGppPsDataOffStatus : Bool := false
  refQosIndication : Bool := false
  userLocationInfo : Option String := none
  sliceInfo : Option String := none
  altSliceInfo : Option String := none
  qosFlowUsage : Option QosFlowUsage := none
  maPduInd : Option MaPduIndication := none
  atsssCapab : Option AtsssCapability := none
  servingNetwork : Option String := none
  ipv4FrameRouteList : List String := []
  ipv6FrameRouteList : List String := []
  servNfId : Option String := none
  onboardInd : Bool := false
  pvsInfo : List PvsInfo := []
  satBackhaulCategory : Option String := none
  pcfUeInfo : Option String := none
  urspEnfInfo : Option String := none
  sscMode : Option Nat := none
  ueReqDnn : Option String := none
  ueReqPduSessionType : Option PduSessionType := none
  traceReq : Option String := none
  nwdafDatas : List (String × List String) := []
  hrsboInd : Bool := false
  locOffloadInd : Bool := false
  trafficDescriptors : List String := []
  smfId : Option String := none
  recoveryTime : Option Nat := none
  mpxMediaInd : Bool := false
  deriving DecidableEq, Repr

/-- The "SmPolicyDecision" data structure, restricted to session level policies. -/
structure SmPolicyDecision where
  pccRules : List PccRule := []
  sessAmbr : Option Ambr := none
  authDefQos : Option DefaultQos := none
  policyCtrlReqTriggers : List String := []
  chargingInfo : Option ChargingInformation := none
  chfGroupId : Option String := none
  online : Option Bool := none
  offline : Option Bool := none
  offlineChOnly : Bool := false
  revalidationTime : Option Nat := none
  ipv4Index : Option Nat := none
  ipv6Index : Option Nat := none
  qosFlowUsage : Option QosFlowUsage := none
  redSessIndication : Option Bool := none
  sliceUsgCtrlInfo : Option Nat := none
  vplmnOffloadInfos : List String := []
  vplmnDlAmbr : Option Nat := none
  locOffloadInfos : List (String × Option String) := []
  suppFeat : Features := []
  /-- QoS monitoring capability types to report. -/
  qosMonCapRepoTypes : List String := []
  tscNotifUri : Option String := none
  tscNotifCorreId : Option String := none
  deriving DecidableEq, Repr

/-- The capability types are given when "QOS_MON_CAP_REPO" is subscribed. -/
@[req "REQ-29512-5.6.2.4-005"]
def SmPolicyDecision.capRepoTypesOk (d : SmPolicyDecision) : Bool :=
  !d.policyCtrlReqTriggers.contains "QOS_MON_CAP_REPO" || !d.qosMonCapRepoTypes.isEmpty

/-- A notification URI for TSC management information comes with its correlation identifier. -/
@[req "REQ-29512-5.6.2.4-007"]
def SmPolicyDecision.tscCorrelationOk (d : SmPolicyDecision) : Bool :=
  d.tscNotifUri.isNone || d.tscNotifCorreId.isSome

end FiveGLean.TS29512
