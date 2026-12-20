/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.NodeProc

/-!
# TS 29.244 PFCP Association messages (clause 7.4.4)

Computable message bodies, grouped information elements, presence-condition
validators, TLV framing helpers, receiver decision functions, state update
rules, and proved safety/acceptance/rejection properties for TS 29.244 clause
7.4.4:

- 7.4.4.1 PFCP Association Setup Request (incl. Tables 7.4.4.1-2 and 7.4.4.1-3)
- 7.4.4.1.2 Clock Drift Control Information grouped IE
- 7.4.4.1.3 GTP-U Path QoS Control Information grouped IE
- 7.4.4.1.4 N6 Delay Measurement Control Information and Protocol Specific
  Configuration Parameters grouped IEs
- 7.4.4.2 PFCP Association Setup Response
- 7.4.4.3 PFCP Association Update Request
- 7.4.4.3.1 UE IP Address Usage Information grouped IE
- 7.4.4.4 PFCP Association Update Response
- 7.4.4.5 PFCP Association Release Request
- 7.4.4.6 PFCP Association Release Response
- 7.4.4.7 PFCP Version Not Supported Response

Reuses header and IE framing (`Header`, `IE`, `Presence`, `ResponseCause`)
from `FiveGLean.TS29244.Header` and node/association state types (`NodeId`,
`EntityAddr`, `RecoveryTimestamp`, `SeqNum`, `UpFeatures`, `CpFeatures`,
`PfcpNodeState`, `Association`, `assocLookup`, `assocSetup`, `assocUpdate`,
`assocRelease`, `msgTypeAssoc*`) from `FiveGLean.TS29244.NodeProc`.
All declarations live in `FiveGLean.TS29244.AssocMsg` to avoid clashes with
sibling modules.
-/

namespace FiveGLean.TS29244.AssocMsg

open FiveGLean.Spec
open FiveGLean.TS29244

/-! ## Message types, PFCP version, and IE type codes (clauses 7.4.1 & 8.1.2) -/

/-- PFCP Version Not Supported Response message type (clause 7.4.1). -/
def msgTypeVersionNotSupportedResp : Nat := 11

/-- Current PFCP protocol version defined by TS 29.244 (octet 1, bits 6-8). -/
def pfcpCurrentVersion : Nat := 1

/-- IE type codes used by PFCP Association messages (Table 8.1.2-1). -/
def ieTypeCause : Nat := 19
def ieTypeNetworkInstance : Nat := 22
def ieTypeTransportLevelMarking : Nat := 30
def ieTypeUpFunctionFeatures : Nat := 43
def ieTypeSequenceNumber : Nat := 52
def ieTypeMetric : Nat := 53
def ieTypeTimer : Nat := 55
def ieTypeNodeId : Nat := 60
def ieTypeMeasurementPeriod : Nat := 64
def ieTypeCpFunctionFeatures : Nat := 89
def ieTypeRecoveryTimeStamp : Nat := 96
def ieTypeRemoteGtpuPeer : Nat := 103
def ieTypeAssocReleaseReq : Nat := 111
def ieTypeGracefulReleasePeriod : Nat := 112
def ieTypePfcpAuReqFlags : Nat := 162
def ieTypeUeIpPoolId : Nat := 177
def ieTypeAlternativeSmfIp : Nat := 178
def ieTypeSmfSetId : Nat := 180
def ieTypeSessionRetentionInfo : Nat := 183
def ieTypePfcpAsRspFlags : Nat := 184
def ieTypeCpEntityIpAddr : Nat := 185
def ieTypeClockDriftCtrlInfo : Nat := 203
def ieTypeReqClockDriftInfo : Nat := 204
def ieTypeTimeDomainNumber : Nat := 206
def ieTypeTimeOffsetThreshold : Nat := 207
def ieTypeCumRateRatioThreshold : Nat := 208
def ieTypeUeIpPoolInfo : Nat := 233
def ieTypeAvgPacketDelay : Nat := 234
def ieTypeMinPacketDelay : Nat := 235
def ieTypeMaxPacketDelay : Nat := 236
def ieTypeGtpuPathQosCtrlInfo : Nat := 238
def ieTypeNfInstanceId : Nat := 253
def ieTypeSnssai : Nat := 257
def ieTypeIpVersion : Nat := 258
def ieTypePfcpAsReqFlags : Nat := 259
def ieTypeUeIpUsageInfo : Nat := 267
def ieTypeNumUeIpAddresses : Nat := 268
def ieTypeValidityTimer : Nat := 269
def ieTypeConfiguredTimeDomain : Nat := 321
def ieTypeN6DelayMeasProtocols : Nat := 354
def ieTypeN6DelayMeasCtrlInfo : Nat := 355
def ieTypeMeasEndpointAddr : Nat := 358
def ieTypeOpConfigUpfCapability : Nat := 359
def ieTypePacketInspectionFunc : Nat := 360
def ieTypeMeasReportingType : Nat := 375
def ieTypeN6DelayMeasCtrlInfoId : Nat := 377
def ieTypeProtoSpecConfigParams : Nat := 378
def ieTypeMeasEndpointPort : Nat := 379
def ieTypeStampSecurityMode : Nat := 390
def ieTypeStampHmacKey : Nat := 391
def ieTypeOwampTwampSecurityMode : Nat := 392
def ieTypeOwampTwampKeyPair : Nat := 393
def ieTypeStampReflectorMode : Nat := 396
def ieTypeQosReportTrigger : Nat := 237

/-! ## Cause values (Table 8.2.1-1) -/

/-- PFCP Cause IE values relevant to association message handling. -/
inductive CauseValue where
  | requestAccepted
  | requestPartiallyAccepted
  | requestRejected
  | sessionContextNotFound
  | mandatoryIeMissing
  | conditionalIeMissing
  | invalidLength
  | mandatoryIeIncorrect
  | noEstablishedPfcpAssoc
  | pfcpEntityInCongestion
  | noResourcesAvailable
  | serviceNotSupported
  | systemFailure
  | redirectionRequested
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- Numeric wire value from TS 29.244 Table 8.2.1-1. -/
def CauseValue.toNat : CauseValue → Nat
  | .requestAccepted => 1
  | .requestPartiallyAccepted => 3
  | .requestRejected => 64
  | .sessionContextNotFound => 65
  | .mandatoryIeMissing => 66
  | .conditionalIeMissing => 67
  | .invalidLength => 68
  | .mandatoryIeIncorrect => 69
  | .noEstablishedPfcpAssoc => 72
  | .pfcpEntityInCongestion => 74
  | .noResourcesAvailable => 75
  | .serviceNotSupported => 76
  | .systemFailure => 77
  | .redirectionRequested => 78
  | .other code => code

/-- Whether a cause code represents acceptance (values 1..63). -/
def CauseValue.isAccepted (c : CauseValue) : Bool :=
  let n := c.toNat
  1 ≤ n && n ≤ 63

/-- Project a detailed `CauseValue` onto `Header.ResponseCause`. -/
def CauseValue.toResponseCause : CauseValue → ResponseCause
  | .sessionContextNotFound => .sessionContextNotFound
  | .mandatoryIeMissing => .mandatoryIeMissing
  | .conditionalIeMissing => .conditionalIeMissing
  | _ => .otherError

/-! ## Node role, extended feature sets, and common IE payload types -/

/-- Role of the sending or receiving PFCP node. -/
inductive NodeRole where
  | cp
  | up
  deriving DecidableEq, Repr

/-- Alternative (MB-)SMF or alternative PFCP entity address (IE 178). -/
structure AlternativeSmfAddr where
  /-- Optional IPv4 address. -/
  ipv4 : Option EntityAddr := none
  /-- Optional IPv6 address. -/
  ipv6 : Option EntityAddr := none
  deriving DecidableEq, Repr

/-- Check that an Alternative SMF IP Address IE carries at least one address. -/
def AlternativeSmfAddr.valid (a : AlternativeSmfAddr) : Bool :=
  a.ipv4.isSome || a.ipv6.isSome

/-- SMF Set Identifier (FQDN, IE 180). -/
abbrev SmfSetId := String

/-- Network Instance / DNN / APN identifier (IE 22). -/
abbrev NetworkInstance := String

/-- Single Network Slice Selection Assistance Information (IE 257). -/
abbrev Snssai := String

/-- NF / UPF Instance Identifier (IE 253). -/
abbrev NfInstanceId := String

/-- Operator Configurable UPF Capability identifier (IE 359). -/
abbrev OperatorUpfCapability := Nat

/-- Supported packet inspection functionality bitmask/code (IE 360). -/
abbrev PacketInspectionFunc := Nat

/-- IP version selector for UE IP Address Pool Information (IE 258). -/
inductive IpVersion where
  | ipv4
  | ipv6
  | ipv4v6
  deriving DecidableEq, Repr

/-- Extended UP Function Features reusing `NodeProc.UpFeatures` (IE 43). -/
structure AssocUpFeatures where
  /-- Base feature flags from `FiveGLean.TS29244.UpFeatures`. -/
  base : UpFeatures := {}
  /-- Support for N6 Delay Measurement (`UN6DM`). -/
  un6dm : Bool := false
  /-- Support for Enhanced PFCP Association Release (`EPFAR`). -/
  epfar : Bool := false
  /-- Support for UE IP Address Usage Reporting (`UEIP` usage reporting). -/
  ueIpUsageReporting : Bool := false
  /-- Support for per-slice UP resource management. -/
  perSliceUpResourceMgmt : Bool := false
  /-- True if any other feature bit defined in IE 43 is set. -/
  otherFeature : Bool := false
  deriving DecidableEq, Repr

/-- Whether the UP function supports at least one feature in IE 43. -/
def AssocUpFeatures.hasAny (f : AssocUpFeatures) : Bool :=
  f.base.pfdm || f.base.papfd || f.base.loadControl || f.base.overloadControl ||
    f.un6dm || f.epfar || f.ueIpUsageReporting || f.perSliceUpResourceMgmt ||
    f.otherFeature

/-- Extended CP Function Features reusing `NodeProc.CpFeatures` (IE 89). -/
structure AssocCpFeatures where
  /-- Base feature flags from `FiveGLean.TS29244.CpFeatures`. -/
  base : CpFeatures := {}
  /-- Support for SMF Set (`SSET`). -/
  sset : Bool := false
  /-- Support for Multiple PFCP Associations per SMF (`MPAS`). -/
  mpas : Bool := false
  /-- Support for Enhanced PFCP Association Release (`EPFAR`). -/
  epfar : Bool := false
  /-- Support for UE IP Address Usage Reporting. -/
  ueIpUsageReporting : Bool := false
  /-- True if any other feature bit defined in IE 89 is set. -/
  otherFeature : Bool := false
  deriving DecidableEq, Repr

/-- Whether the CP function supports at least one feature in IE 89. -/
def AssocCpFeatures.hasAny (f : AssocCpFeatures) : Bool :=
  f.base.papfd || f.base.loadControl || f.base.overloadControl ||
    f.sset || f.mpas || f.epfar || f.ueIpUsageReporting || f.otherFeature

/-- PFCPASReq-Flags IE (IE 259). -/
structure PfcpAsReqFlags where
  /-- UPF configured to be used for IPUPS (`UUPSI`). -/
  uupsi : Bool := false
  deriving DecidableEq, Repr

/-- True if at least one flag in `PFCPASReq-Flags` is set. -/
def PfcpAsReqFlags.anySet (f : PfcpAsReqFlags) : Bool := f.uupsi

/-- PFCPASRsp-Flags IE (IE 184). -/
structure PfcpAsRspFlags where
  /-- PFCP Session Retained Indication (`PSREI`). -/
  psrei : Bool := false
  /-- UPF configured to be used for IPUPS (`UUPSI`). -/
  uupsi : Bool := false
  deriving DecidableEq, Repr

/-- True if at least one flag in `PFCPASRsp-Flags` is set. -/
def PfcpAsRspFlags.anySet (f : PfcpAsRspFlags) : Bool := f.psrei || f.uupsi

/-- PFCPAUReq-Flags IE (IE 162). -/
structure PfcpAuReqFlags where
  /-- PFCP Association Release Preparation Start (`PARPS`). -/
  parps : Bool := false
  deriving DecidableEq, Repr

/-- True if at least one flag in `PFCPAUReq-Flags` is set. -/
def PfcpAuReqFlags.anySet (f : PfcpAuReqFlags) : Bool := f.parps

/-- N6 delay measurement protocols (IE 354). -/
inductive N6DelayProtocol where
  | stamp
  | owamp
  | twamp
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- Numeric encoding of an N6 delay measurement protocol. -/
def N6DelayProtocol.toNat : N6DelayProtocol → Nat
  | .stamp => 1
  | .owamp => 2
  | .twamp => 3
  | .other code => code

/-- Measurement reporting type (IE 375). -/
inductive MeasReportingType where
  | periodic
  | eventTriggered
  | immediate
  deriving DecidableEq, Repr

/-- Security mode for STAMP (IE 390). -/
structure StampSecurityMode where
  /-- Integrity protection enabled. -/
  integrityProtected : Bool := false
  /-- Confidentiality protection enabled. -/
  confidentialityProtected : Bool := false
  deriving DecidableEq, Repr

/-- Session Reflector mode for STAMP (IE 396, RFC 8762). -/
inductive StampReflectorMode where
  | stateless
  | stateful
  deriving DecidableEq, Repr

/-- Security mode value for OWAMP or TWAMP (IE 392). -/
inductive OwampTwampSecurityMode where
  | unauthenticated
  | authenticated
  | encrypted
  | mixed (mode : Nat)
  deriving DecidableEq, Repr

/-- Key ID and Shared Secret pair for OWAMP or TWAMP (IE 393). -/
structure KeyIdSharedSecret where
  /-- Key identifier string. -/
  keyId : String
  /-- Shared secret bytes. -/
  sharedSecret : List UInt8
  deriving DecidableEq, Repr

/-- Requested Clock Drift Information flags (IE 204). -/
structure ClockDriftReqFlags where
  /-- Request reporting of external vs 5GS time offset. -/
  timeOffsetReporting : Bool := false
  /-- Request reporting of cumulative rateRatio. -/
  cumulativeRateRatioReporting : Bool := false
  deriving DecidableEq, Repr

/-- QoS Report Trigger flags for GTP-U path monitoring (IE 237). -/
structure QosReportTrigger where
  /-- Periodic reporting trigger. -/
  periodic : Bool := false
  /-- Threshold-based reporting trigger. -/
  thresholdBased : Bool := false
  /-- Event-based reporting trigger. -/
  eventBased : Bool := false
  /-- Immediate reporting trigger. -/
  immediate : Bool := false
  deriving DecidableEq, Repr

/-! ## Sender context and validation result types -/

/-- Context describing the sending node and conditions needed to evaluate
conditional and optional IEs in clause 7.4.4 messages. -/
structure SenderContext where
  /-- Whether the sender acts as CP or UP function. -/
  role : NodeRole
  /-- Whether a UP sender supports at least one UP feature in IE 43. -/
  upSupportsAnyFeature : Bool := false
  /-- Whether a CP sender supports at least one CP feature in IE 89. -/
  cpSupportsAnyFeature : Bool := false
  /-- Whether a UP sender is a 5G UP function. -/
  is5gUp : Bool := false
  /-- Whether a UPF Instance ID is available at the UP sender. -/
  upfInstanceIdAvailable : Bool := false
  /-- Whether UE IP Address Pools are configured in the UP function. -/
  ueIpPoolsConfigured : Bool := false
  /-- Whether the UP function supports per-slice UP resource management. -/
  perSliceUpResourceMgmt : Bool := false
  /-- Whether the UP function supports Operator Configurable UPF Capabilities. -/
  supportsOpConfigCaps : Bool := false
  /-- Whether Operator Configurable UPF Capabilities changed since last message. -/
  opConfigCapsChanged : Bool := false
  /-- Whether the UPF supports the UN6DM feature. -/
  supportsUn6dm : Bool := false
  /-- Whether the UPF needs to signal a change in N6 delay measurement protocols. -/
  n6ProtocolsChanged : Bool := false
  /-- Whether the UP function requests association release in Update Request. -/
  requestsAssocRelease : Bool := false
  /-- Whether the UP function requests graceful release in Update Request. -/
  requestsGracefulRelease : Bool := false
  /-- Whether SMF Set ID changed since last message. -/
  smfSetIdChanged : Bool := false
  /-- Whether Clock Drift Control Information needs modification. -/
  clockDriftNeedsMod : Bool := false
  /-- Whether GTP-U Path QoS Control Information needs modification. -/
  gtpuQosNeedsMod : Bool := false
  /-- Whether N6 Delay Measurement Control Information needs add/mod/stop. -/
  n6DelayNeedsMod : Bool := false
  /-- Whether both CP and UP support UE IP Address Usage Reporting. -/
  bothSupportUeIpUsage : Bool := false
  /-- Whether both CP and UP support the EPFAR feature. -/
  bothSupportEpfar : Bool := false
  /-- Whether an association already existed for this Node ID. -/
  existingAssoc : Bool := false
  /-- Whether the UP function retained requested PFCP sessions. -/
  sessionsRetained : Bool := false
  /-- Whether the UPF is configured for IPUPS. -/
  configuredForIpups : Bool := false
  /-- Whether the receiver has sufficient information to check conditional IEs. -/
  hasSufficientInfo : Bool := true
  /-- Whether optional `[should]` recommendations are enforced as errors. -/
  enforceShould : Bool := true
  /-- Highest PFCP protocol version supported by the local entity. -/
  highestSupportedVersion : Nat := pfcpCurrentVersion
  deriving DecidableEq, Repr

/-- Structured validation error identifying the offending IE and error class. -/
inductive ValidationError where
  | missingMandatory (ieType : Nat)
  | missingConditional (ieType : Nat)
  | invalidLength (ieType : Nat)
  | invalidValue (ieType : Nat)
  | unexpectedIe (ieType : Nat)
  | versionNotSupported (highestVersion : Nat)
  deriving DecidableEq, Repr

/-- Map a validation error to the PFCP Cause value required by Table 8.2.1-1. -/
def ValidationError.toCause : ValidationError → CauseValue
  | .missingMandatory _ => .mandatoryIeMissing
  | .missingConditional _ => .conditionalIeMissing
  | .invalidLength _ => .invalidLength
  | .invalidValue _ => .mandatoryIeIncorrect
  | .unexpectedIe _ => .mandatoryIeIncorrect
  | .versionNotSupported _ => .requestRejected

/-- Computable outcome of a single IE or message validity check. -/
inductive CheckResult where
  | ok
  | err (e : ValidationError)
  deriving DecidableEq, Repr

/-- Combine two check results, returning the first error encountered. -/
def CheckResult.andThen (a : CheckResult) (b : Unit → CheckResult) : CheckResult :=
  match a with
  | .ok => b ()
  | .err e => .err e

/-- Infix sequencing operator for composable IE checks. -/
def seqCheck (a b : CheckResult) : CheckResult :=
  match a with
  | .ok => b
  | .err e => .err e

/-- Run a check on every item of a list, returning the first error. -/
def checkAll {α : Type} (f : α → CheckResult) : List α → CheckResult
  | [] => .ok
  | x :: xs => seqCheck (f x) (checkAll f xs)

/-- Lift `Header.checkPresence` into a `CheckResult`. -/
def presenceToCheck (ieType : Nat) (p : Presence) (sufficient condMet included : Bool) :
    CheckResult :=
  match checkPresence ieType p sufficient condMet included with
  | .ok => .ok
  | .abortMissingMandatory t => .err (.missingMandatory t)
  | .abortMissingConditional t => .err (.missingConditional t)

/-- Wrap an encoded string as UTF-8 bytes for compact IE encoding helpers. -/
private def strBytes (s : String) : List UInt8 := s.toUTF8.data.toList

/-- Build a TLV `IE` with no enterprise ID (standard 3GPP IE). -/
private def mkIe (kind : Nat) (content : List UInt8) : IE :=
  { kind := kind, content := content, enterprise := none }

/-! ## Grouped IEs: Session Retention & UE IP Pool (clause 7.4.4.1.1) -/

/-- PFCP Session Retention Information grouped IE (IE 183, Table 7.4.4.1-2). -/
structure SessionRetentionInfo where
  /-- CP PFCP Entity IP Addresses whose sessions are to be retained.
  Empty list means retain all existing PFCP sessions. -/
  cpEntityIpAddrs : List EntityAddr := []
  deriving DecidableEq, Repr

/-- Resolution of which existing PFCP sessions to retain. -/
inductive RetentionScope where
  /-- Retain all existing PFCP sessions for the peer Node ID. -/
  | allSessions
  /-- Retain only sessions belonging to the listed CP PFCP entity IP addresses. -/
  | specificEntities (ips : List EntityAddr)
  deriving DecidableEq, Repr

/-- Compute the session retention scope from `SessionRetentionInfo`. -/
@[req "REQ-29244-7.4.4.1.1-029" "REQ-29244-7.4.4.1.1-030" "REQ-29244-7.4.4.1.1-031"]
def resolveSessionRetention (info : SessionRetentionInfo) : RetentionScope :=
  match info.cpEntityIpAddrs with
  | [] => .allSessions
  | ips => .specificEntities ips

/-- TLV encoding of `SessionRetentionInfo` (IE type 183). -/
@[req "REQ-29244-7.4.4.1.1-029" "REQ-29244-7.4.4.1.1-030"]
def encodeSessionRetentionInfo (info : SessionRetentionInfo) : IE :=
  let sub := info.cpEntityIpAddrs.flatMap fun ip => (mkIe ieTypeCpEntityIpAddr (strBytes ip)).encode
  mkIe ieTypeSessionRetentionInfo sub

/-- UE IP Address Pool Information grouped IE (IE 233, Table 7.4.4.1-3). -/
structure UeIpPoolInfo where
  /-- Mandatory non-empty list of UE IP address Pool Identities (IE 177). -/
  poolIdentities : List String
  /-- Optional Network Instance / DNN / APN (IE 22). -/
  networkInstance : Option NetworkInstance := none
  /-- Optional list of S-NSSAIs (IE 257). -/
  snssais : List Snssai := []
  /-- Optional IP version indicator (IE 258). -/
  ipVersion : Option IpVersion := none
  deriving DecidableEq, Repr

/-- Check mandatory UE IP address Pool Identity list (at least one entry). -/
@[req "REQ-29244-7.4.4.1.1-032" "REQ-29244-7.4.4.1.1-033"]
def checkUeIpPoolIdentities (info : UeIpPoolInfo) : CheckResult :=
  if info.poolIdentities.isEmpty then .err (.missingMandatory ieTypeUeIpPoolId)
  else if info.poolIdentities.any (·.isEmpty) then .err (.invalidValue ieTypeUeIpPoolId)
  else .ok

/-- Check optional Network Instance field in UE IP address Pool Information. -/
@[req "REQ-29244-7.4.4.1.1-034"]
def checkUeIpPoolNetworkInstance (info : UeIpPoolInfo) : CheckResult :=
  match info.networkInstance with
  | none => .ok
  | some ni => if ni.isEmpty then .err (.invalidValue ieTypeNetworkInstance) else .ok

/-- Check optional S-NSSAI list in UE IP address Pool Information. -/
@[req "REQ-29244-7.4.4.1.1-035" "REQ-29244-7.4.4.1.1-036"]
def checkUeIpPoolSnssais (info : UeIpPoolInfo) : CheckResult :=
  if info.snssais.any (·.isEmpty) then .err (.invalidValue ieTypeSnssai) else .ok

/-- Encode optional IP version field (IE 258) in UE IP address Pool Information. -/
@[req "REQ-29244-7.4.4.1.1-037"]
def encodeUeIpPoolIpVersion (ipVersion : Option IpVersion) : List UInt8 :=
  match ipVersion with
  | none => []
  | some .ipv4 => (mkIe ieTypeIpVersion [1]).encode
  | some .ipv6 => (mkIe ieTypeIpVersion [2]).encode
  | some .ipv4v6 => (mkIe ieTypeIpVersion [3]).encode

/-- Validate a `UeIpPoolInfo` grouped IE. -/
def checkUeIpPoolInfo (info : UeIpPoolInfo) : CheckResult :=
  seqCheck (checkUeIpPoolIdentities info) <|
  seqCheck (checkUeIpPoolNetworkInstance info)
    (checkUeIpPoolSnssais info)

/-- TLV encoding of `UeIpPoolInfo` (IE type 233, Table 7.4.4.1-3). -/
def encodeUeIpPoolInfo (info : UeIpPoolInfo) : IE :=
  let idBytes := info.poolIdentities.flatMap fun pid => (mkIe ieTypeUeIpPoolId (strBytes pid)).encode
  let niBytes := match info.networkInstance with
    | none => []
    | some ni => (mkIe ieTypeNetworkInstance (strBytes ni)).encode
  let snBytes := info.snssais.flatMap fun s => (mkIe ieTypeSnssai (strBytes s)).encode
  let ipBytes := encodeUeIpPoolIpVersion info.ipVersion
  mkIe ieTypeUeIpPoolInfo (idBytes ++ niBytes ++ snBytes ++ ipBytes)

/-! ## Grouped IE: Clock Drift Control Information (clause 7.4.4.1.2) -/

/-- Clock Drift Control Information grouped IE (IE 203, Table 7.4.4.1.2-1). -/
structure ClockDriftControlInfo where
  /-- Mandatory Requested Clock Drift Information IE (IE 204). -/
  requestedInfo : Option ClockDriftReqFlags
  /-- Conditional Time Domain Numbers (IE 206); mutually exclusive with `configuredTimeDomain`. -/
  timeDomainNumbers : List Nat := []
  /-- Conditional Configured Time Domain indicator (IE 321); mutually exclusive with `timeDomainNumbers`. -/
  configuredTimeDomain : Option Bool := none
  /-- Conditional Time Offset Threshold (IE 207), required if time offset reporting is requested. -/
  timeOffsetThreshold : Option Nat := none
  /-- Conditional Cumulative rateRatio Threshold (IE 208), required if rateRatio reporting is requested. -/
  cumulativeRateRatioThreshold : Option Nat := none
  deriving DecidableEq, Repr

/-- Update directive for Clock Drift Control Information in Association Update Request.
`stopAll` corresponds to a null-length IE (clause 7.4.4.3). -/
inductive ClockDriftUpdate where
  | stopAll
  | replace (items : List ClockDriftControlInfo)
  deriving DecidableEq, Repr

/-- Check mandatory Requested Clock Drift Information IE. -/
@[req "REQ-29244-7.4.4.1.2-002"]
def checkClockDriftMandatory (info : ClockDriftControlInfo) : CheckResult :=
  presenceToCheck ieTypeReqClockDriftInfo .mandatory true true info.requestedInfo.isSome

/-- Check Time Domain Number IE (multiple allowed; excluded when Configured Time Domain is present). -/
@[req "REQ-29244-7.4.4.1.2-003" "REQ-29244-7.4.4.1.2-004" "REQ-29244-7.4.4.1.2-005"]
def checkClockDriftTimeDomainNumber (info : ClockDriftControlInfo) : CheckResult :=
  if !info.timeDomainNumbers.isEmpty && info.configuredTimeDomain.isSome then
    .err (.unexpectedIe ieTypeTimeDomainNumber)
  else
    .ok

/-- Check Configured Time Domain IE (excluded when Time Domain Number is present). -/
@[req "REQ-29244-7.4.4.1.2-006"]
def checkClockDriftConfiguredDomain (info : ClockDriftControlInfo) : CheckResult :=
  if info.configuredTimeDomain.isSome && !info.timeDomainNumbers.isEmpty then
    .err (.unexpectedIe ieTypeConfiguredTimeDomain)
  else
    .ok

/-- Check Time Offset Threshold presence when Time Offset Reporting is requested. -/
@[req "REQ-29244-7.4.4.1.2-007"]
def checkClockDriftTimeOffset (info : ClockDriftControlInfo) : CheckResult :=
  match info.requestedInfo with
  | some req =>
    presenceToCheck ieTypeTimeOffsetThreshold .conditional true
      req.timeOffsetReporting info.timeOffsetThreshold.isSome
  | none => .ok

/-- Check Cumulative rateRatio Threshold presence when Cumulative RateRatio Reporting is requested. -/
@[req "REQ-29244-7.4.4.1.2-009"]
def checkClockDriftRateRatio (info : ClockDriftControlInfo) : CheckResult :=
  match info.requestedInfo with
  | some req =>
    presenceToCheck ieTypeCumRateRatioThreshold .conditional true
      req.cumulativeRateRatioReporting info.cumulativeRateRatioThreshold.isSome
  | none => .ok

/-- Absolute difference between two natural numbers. -/
def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- Report time offset only when the delta from the previous report exceeds the threshold. -/
@[req "REQ-29244-7.4.4.1.2-008"]
def shouldReportTimeOffset (threshold prevVal currVal : Nat) : Bool :=
  absDiff prevVal currVal > threshold

/-- Report cumulative rateRatio only when the delta from the previous report exceeds the threshold. -/
@[req "REQ-29244-7.4.4.1.2-010"]
def shouldReportRateRatio (threshold prevVal currVal : Nat) : Bool :=
  absDiff prevVal currVal > threshold

/-- Validate a `ClockDriftControlInfo` grouped IE. -/
def checkClockDriftControlInfo (info : ClockDriftControlInfo) : CheckResult :=
  seqCheck (checkClockDriftMandatory info) <|
  seqCheck (checkClockDriftTimeDomainNumber info) <|
  seqCheck (checkClockDriftConfiguredDomain info) <|
  seqCheck (checkClockDriftTimeOffset info)
    (checkClockDriftRateRatio info)

/-- TLV encoding of `ClockDriftControlInfo` (IE type 203, Table 7.4.4.1.2-1). -/
@[req "REQ-29244-7.4.4.1.2-001"]
def encodeClockDriftControlInfo (info : ClockDriftControlInfo) : IE :=
  let reqBytes := match info.requestedInfo with
    | none => []
    | some r =>
      let b := (if r.timeOffsetReporting then 1 else 0) +
               (if r.cumulativeRateRatioReporting then 2 else 0)
      (mkIe ieTypeReqClockDriftInfo [UInt8.ofNat b]).encode
  let tdBytes := info.timeDomainNumbers.flatMap fun n =>
    (mkIe ieTypeTimeDomainNumber [UInt8.ofNat (n % 256)]).encode
  let ctdBytes := match info.configuredTimeDomain with
    | none => []
    | some b => (mkIe ieTypeConfiguredTimeDomain [if b then 1 else 0]).encode
  let totBytes := match info.timeOffsetThreshold with
    | none => []
    | some t => (mkIe ieTypeTimeOffsetThreshold (FiveGLean.Core.Bytes.beEncode 8 t)).encode
  let crrBytes := match info.cumulativeRateRatioThreshold with
    | none => []
    | some t => (mkIe ieTypeCumRateRatioThreshold (FiveGLean.Core.Bytes.beEncode 4 t)).encode
  mkIe ieTypeClockDriftCtrlInfo (reqBytes ++ tdBytes ++ ctdBytes ++ totBytes ++ crrBytes)

/-! ## Grouped IE: GTP-U Path QoS Control Information (clause 7.4.4.1.3) -/

/-- Remote GTP-U Peer entry (IE 103). -/
structure RemoteGtpuPeer where
  /-- IP address of the remote GTP-U peer. -/
  ipAddr : EntityAddr
  /-- Optional Network Instance used towards the remote GTP-U peer. -/
  networkInstance : Option NetworkInstance := none
  deriving DecidableEq, Repr

/-- GTP-U Path QoS Control Information grouped IE (IE 238, Table 7.4.4.1.3-1). -/
structure GtpuPathQosControlInfo where
  /-- Conditional list of remote GTP-U peers (IE 103). -/
  remotePeers : List RemoteGtpuPeer := []
  /-- Conditional GTP-U Path Interface Type. -/
  interfaceType : Option Nat := none
  /-- Mandatory QoS Report Trigger (IE 237). -/
  reportTrigger : Option QosReportTrigger
  /-- Conditional list of DSCP values in TOS/Traffic Class (0..63, IE 30). -/
  dscps : List Nat := []
  /-- Conditional Measurement Period for periodic reporting (IE 64). -/
  measurementPeriod : Option Nat := none
  /-- Conditional Average Packet Delay Threshold (IE 234). -/
  avgPacketDelayThreshold : Option Nat := none
  /-- Conditional Minimum Packet Delay Threshold (IE 235). -/
  minPacketDelayThreshold : Option Nat := none
  /-- Conditional Maximum Packet Delay Threshold (IE 236). -/
  maxPacketDelayThreshold : Option Nat := none
  /-- Conditional Minimum Waiting Time between consecutive reports (IE 55). -/
  minWaitingTime : Option Nat := none
  deriving DecidableEq, Repr

/-- Update directive for GTP-U Path QoS Control Information in Association Update Request.
`stopAll` corresponds to a null-length IE (clause 7.4.4.3). -/
inductive GtpuPathQosUpdate where
  | stopAll
  | replace (items : List GtpuPathQosControlInfo)
  deriving DecidableEq, Repr

/-- Check Remote GTP-U Peer list and GTP-U Path Interface Type (at least one present). -/
@[req "REQ-29244-7.4.4.1.3-002" "REQ-29244-7.4.4.1.3-003" "REQ-29244-7.4.4.1.3-004"]
def checkGtpuPeerAndInterface (info : GtpuPathQosControlInfo) : CheckResult :=
  if info.remotePeers.isEmpty && info.interfaceType.isNone then
    .err (.missingConditional ieTypeRemoteGtpuPeer)
  else if info.remotePeers.any (fun p => p.ipAddr.isEmpty) then
    .err (.invalidValue ieTypeRemoteGtpuPeer)
  else
    .ok

/-- Check mandatory QoS Report Trigger IE. -/
@[req "REQ-29244-7.4.4.1.3-005"]
def checkGtpuReportTrigger (info : GtpuPathQosControlInfo) : CheckResult :=
  presenceToCheck ieTypeQosReportTrigger .mandatory true true info.reportTrigger.isSome

/-- Check DSCP values (0..63; optional when unavailable; multiple allowed). -/
@[req "REQ-29244-7.4.4.1.3-006" "REQ-29244-7.4.4.1.3-007" "REQ-29244-7.4.4.1.3-008"]
def checkGtpuDscps (info : GtpuPathQosControlInfo) (dscpAvailable : Bool := false) : CheckResult :=
  if dscpAvailable && info.dscps.isEmpty then
    .err (.missingConditional ieTypeTransportLevelMarking)
  else if info.dscps.any (fun d => d > 63) then
    .err (.invalidValue ieTypeTransportLevelMarking)
  else
    .ok

/-- Check Measurement Period (required when QoS Report Trigger indicates periodic reporting). -/
@[req "REQ-29244-7.4.4.1.3-009" "REQ-29244-7.4.4.1.3-010"]
def checkGtpuMeasurementPeriod (info : GtpuPathQosControlInfo) : CheckResult :=
  match info.reportTrigger with
  | some trig =>
    let pres := presenceToCheck ieTypeMeasurementPeriod .conditional true
      trig.periodic info.measurementPeriod.isSome
    seqCheck pres <|
      match info.measurementPeriod with
      | some p => if p == 0 then .err (.invalidValue ieTypeMeasurementPeriod) else .ok
      | none => .ok
  | none => .ok

/-- Check threshold-based reporting optional fields (avg/min/max delay and min waiting time). -/
@[req "REQ-29244-7.4.4.1.3-011" "REQ-29244-7.4.4.1.3-012"
  "REQ-29244-7.4.4.1.3-013" "REQ-29244-7.4.4.1.3-014"]
def checkGtpuThresholds (info : GtpuPathQosControlInfo) : CheckResult :=
  let hasThresholdField :=
    info.avgPacketDelayThreshold.isSome || info.minPacketDelayThreshold.isSome ||
    info.maxPacketDelayThreshold.isSome || info.minWaitingTime.isSome
  match info.reportTrigger with
  | some trig =>
    if hasThresholdField && !trig.thresholdBased then
      .err (.unexpectedIe ieTypeAvgPacketDelay)
    else
      .ok
  | none => .ok

/-- Check whether a consecutive GTP-U QoS report is permitted by Minimum Waiting Time. -/
@[req "REQ-29244-7.4.4.1.3-015"]
def canEmitGtpuReport (minWaitingTime lastReportTime now : Nat) : Bool :=
  now ≥ lastReportTime + minWaitingTime

/-- Validate a `GtpuPathQosControlInfo` grouped IE. -/
def checkGtpuPathQosControlInfo (info : GtpuPathQosControlInfo)
    (dscpAvailable : Bool := false) : CheckResult :=
  seqCheck (checkGtpuPeerAndInterface info) <|
  seqCheck (checkGtpuReportTrigger info) <|
  seqCheck (checkGtpuDscps info dscpAvailable) <|
  seqCheck (checkGtpuMeasurementPeriod info)
    (checkGtpuThresholds info)

/-- TLV encoding of `GtpuPathQosControlInfo` (IE type 238, Table 7.4.4.1.3-1). -/
@[req "REQ-29244-7.4.4.1.3-001"]
def encodeGtpuPathQosControlInfo (info : GtpuPathQosControlInfo) : IE :=
  let peerBytes := info.remotePeers.flatMap fun p =>
    let niBytes := match p.networkInstance with | none => [] | some s => strBytes s
    (mkIe ieTypeRemoteGtpuPeer (strBytes p.ipAddr ++ niBytes)).encode
  let trigBytes := match info.reportTrigger with
    | none => []
    | some t =>
      let b := (if t.periodic then 1 else 0) + (if t.thresholdBased then 2 else 0) +
               (if t.eventBased then 4 else 0) + (if t.immediate then 8 else 0)
      (mkIe ieTypeQosReportTrigger [UInt8.ofNat b]).encode
  let dscpBytes := info.dscps.flatMap fun d =>
    (mkIe ieTypeTransportLevelMarking [UInt8.ofNat (d % 256), 0]).encode
  let periodBytes := match info.measurementPeriod with
    | none => []
    | some p => (mkIe ieTypeMeasurementPeriod (FiveGLean.Core.Bytes.beEncode 4 p)).encode
  let avgBytes := match info.avgPacketDelayThreshold with
    | none => []
    | some v => (mkIe ieTypeAvgPacketDelay (FiveGLean.Core.Bytes.beEncode 4 v)).encode
  let minBytes := match info.minPacketDelayThreshold with
    | none => []
    | some v => (mkIe ieTypeMinPacketDelay (FiveGLean.Core.Bytes.beEncode 4 v)).encode
  let maxBytes := match info.maxPacketDelayThreshold with
    | none => []
    | some v => (mkIe ieTypeMaxPacketDelay (FiveGLean.Core.Bytes.beEncode 4 v)).encode
  let waitBytes := match info.minWaitingTime with
    | none => []
    | some v => (mkIe ieTypeTimer [UInt8.ofNat (v % 256)]).encode
  mkIe ieTypeGtpuPathQosCtrlInfo
    (peerBytes ++ trigBytes ++ dscpBytes ++ periodBytes ++
      avgBytes ++ minBytes ++ maxBytes ++ waitBytes)

/-! ## Grouped IEs: N6 Delay Measurement Control Information (clause 7.4.4.1.4) -/

/-- Protocol Specific Configuration Parameters grouped IE (IE 378, Table 7.4.4.1.4-2). -/
structure ProtocolSpecificConfigParams where
  /-- Mandatory measurement protocol to which these parameters apply (IE 354). -/
  protocol : Option N6DelayProtocol
  /-- Optional measurement endpoint port number (IE 379, 0..65535). -/
  endpointPort : Option Nat := none
  /-- Optional STAMP security mode (IE 390). -/
  stampSecurityMode : Option StampSecurityMode := none
  /-- Optional STAMP HMAC key (IE 391). -/
  stampHmacKey : Option (List UInt8) := none
  /-- Optional STAMP session reflector mode (IE 396). -/
  stampReflectorMode : Option StampReflectorMode := none
  /-- Optional OWAMP/TWAMP security mode (IE 392). -/
  owampTwampSecurityMode : Option OwampTwampSecurityMode := none
  /-- Optional OWAMP/TWAMP Key ID and Shared Secret pairs (IE 393). -/
  owampTwampKeyPairs : List KeyIdSharedSecret := []
  deriving DecidableEq, Repr

/-- Check mandatory Measurement Protocol field in Table 7.4.4.1.4-2. -/
@[req "REQ-29244-7.4.4.1.4-017"]
def checkProtoConfigMandatory (p : ProtocolSpecificConfigParams) : CheckResult :=
  presenceToCheck ieTypeN6DelayMeasProtocols .mandatory true true p.protocol.isSome

/-- Check optional Measurement Endpoint Port Number (valid TCP/UDP port 0..65535). -/
@[req "REQ-29244-7.4.4.1.4-018"]
def checkProtoConfigPort (p : ProtocolSpecificConfigParams) : CheckResult :=
  match p.endpointPort with
  | none => .ok
  | some port => if port ≤ 65535 then .ok else .err (.invalidValue ieTypeMeasEndpointPort)

/-- Check optional STAMP Security Mode (allowed only when protocol is STAMP). -/
@[req "REQ-29244-7.4.4.1.4-019" "REQ-29244-7.4.4.1.4-020"]
def checkProtoConfigStampSecurity (p : ProtocolSpecificConfigParams) : CheckResult :=
  match p.stampSecurityMode, p.protocol with
  | none, _ => .ok
  | some _, some .stamp => .ok
  | some _, _ => .err (.unexpectedIe ieTypeStampSecurityMode)

/-- Check optional STAMP HMAC Key (allowed only when protocol is STAMP, non-empty). -/
@[req "REQ-29244-7.4.4.1.4-021" "REQ-29244-7.4.4.1.4-022"]
def checkProtoConfigStampHmacKey (p : ProtocolSpecificConfigParams) : CheckResult :=
  match p.stampHmacKey, p.protocol with
  | none, _ => .ok
  | some key, some .stamp =>
    if key.isEmpty then .err (.invalidLength ieTypeStampHmacKey) else .ok
  | some _, _ => .err (.unexpectedIe ieTypeStampHmacKey)

/-- Check optional STAMP Session Reflector Mode (allowed only when protocol is STAMP). -/
@[req "REQ-29244-7.4.4.1.4-023" "REQ-29244-7.4.4.1.4-024"]
def checkProtoConfigStampReflector (p : ProtocolSpecificConfigParams) : CheckResult :=
  match p.stampReflectorMode, p.protocol with
  | none, _ => .ok
  | some _, some .stamp => .ok
  | some _, _ => .err (.unexpectedIe ieTypeStampReflectorMode)

/-- Check optional OWAMP/TWAMP Security Mode (allowed only when protocol is OWAMP or TWAMP). -/
@[req "REQ-29244-7.4.4.1.4-025" "REQ-29244-7.4.4.1.4-026"]
def checkProtoConfigOwampSecurity (p : ProtocolSpecificConfigParams) : CheckResult :=
  match p.owampTwampSecurityMode, p.protocol with
  | none, _ => .ok
  | some _, some .owamp => .ok
  | some _, some .twamp => .ok
  | some _, _ => .err (.unexpectedIe ieTypeOwampTwampSecurityMode)

/-- Check optional OWAMP/TWAMP Key ID and Shared Secret pairs (allowed only for OWAMP/TWAMP). -/
@[req "REQ-29244-7.4.4.1.4-027" "REQ-29244-7.4.4.1.4-028" "REQ-29244-7.4.4.1.4-029"]
def checkProtoConfigOwampKeyPairs (p : ProtocolSpecificConfigParams) : CheckResult :=
  if p.owampTwampKeyPairs.isEmpty then .ok
  else
    match p.protocol with
    | some .owamp | some .twamp =>
      if p.owampTwampKeyPairs.any (fun kp => kp.keyId.isEmpty || kp.sharedSecret.isEmpty) then
        .err (.invalidValue ieTypeOwampTwampKeyPair)
      else .ok
    | _ => .err (.unexpectedIe ieTypeOwampTwampKeyPair)

/-- Validate a `ProtocolSpecificConfigParams` grouped IE. -/
def checkProtocolSpecificConfig (p : ProtocolSpecificConfigParams) : CheckResult :=
  seqCheck (checkProtoConfigMandatory p) <|
  seqCheck (checkProtoConfigPort p) <|
  seqCheck (checkProtoConfigStampSecurity p) <|
  seqCheck (checkProtoConfigStampHmacKey p) <|
  seqCheck (checkProtoConfigStampReflector p) <|
  seqCheck (checkProtoConfigOwampSecurity p)
    (checkProtoConfigOwampKeyPairs p)

/-- TLV encoding of `ProtocolSpecificConfigParams` (IE type 378, Table 7.4.4.1.4-2). -/
def encodeProtocolSpecificConfig (p : ProtocolSpecificConfigParams) : IE :=
  let protoBytes := match p.protocol with
    | none => []
    | some pr => (mkIe ieTypeN6DelayMeasProtocols [UInt8.ofNat pr.toNat]).encode
  let portBytes := match p.endpointPort with
    | none => []
    | some pt => (mkIe ieTypeMeasEndpointPort (FiveGLean.Core.Bytes.beEncode 2 pt)).encode
  let ssecBytes := match p.stampSecurityMode with
    | none => []
    | some m =>
      let b := (if m.integrityProtected then 1 else 0) + (if m.confidentialityProtected then 2 else 0)
      (mkIe ieTypeStampSecurityMode [UInt8.ofNat b]).encode
  let keyBytes := match p.stampHmacKey with
    | none => []
    | some k => (mkIe ieTypeStampHmacKey k).encode
  let reflBytes := match p.stampReflectorMode with
    | none => []
    | some .stateless => (mkIe ieTypeStampReflectorMode [0]).encode
    | some .stateful => (mkIe ieTypeStampReflectorMode [1]).encode
  let osecBytes := match p.owampTwampSecurityMode with
    | none => []
    | some .unauthenticated => (mkIe ieTypeOwampTwampSecurityMode [1]).encode
    | some .authenticated => (mkIe ieTypeOwampTwampSecurityMode [2]).encode
    | some .encrypted => (mkIe ieTypeOwampTwampSecurityMode [4]).encode
    | some (.mixed m) => (mkIe ieTypeOwampTwampSecurityMode [UInt8.ofNat (m % 256)]).encode
  let okpBytes := p.owampTwampKeyPairs.flatMap fun kp =>
    (mkIe ieTypeOwampTwampKeyPair (strBytes kp.keyId ++ kp.sharedSecret)).encode
  mkIe ieTypeProtoSpecConfigParams
    (protoBytes ++ portBytes ++ ssecBytes ++ keyBytes ++ reflBytes ++ osecBytes ++ okpBytes)

/-- N6 Delay Measurement Control Information grouped IE (IE 355, Table 7.4.4.1.4-1). -/
structure N6DelayMeasControlInfo where
  /-- Mandatory unique instance identifier (IE 377). -/
  controlId : Option Nat
  /-- Mandatory non-empty list of measurement endpoint IP addresses (IE 358). -/
  endpointAddrs : List EntityAddr
  /-- Mandatory Network Instance used to reach the endpoints (IE 22). -/
  networkInstance : Option NetworkInstance
  /-- Mandatory non-empty list of supported measurement protocols (IE 354). -/
  protocols : List N6DelayProtocol
  /-- Optional protocol-specific configuration parameters (IE 378). -/
  protocolParams : Option ProtocolSpecificConfigParams := none
  /-- Mandatory requested measurement reporting type (IE 375). -/
  reportingType : Option MeasReportingType
  /-- Conditional Measurement Period for periodic reporting (IE 64). -/
  measurementPeriod : Option Nat := none
  /-- Optional Average Packet Delay Threshold for event-triggered reporting (IE 234). -/
  avgPacketDelayThreshold : Option Nat := none
  /-- Optional Minimum Packet Delay Threshold for event-triggered reporting (IE 235). -/
  minPacketDelayThreshold : Option Nat := none
  /-- Optional Maximum Packet Delay Threshold for event-triggered reporting (IE 236). -/
  maxPacketDelayThreshold : Option Nat := none
  /-- Optional Minimum Waiting Time for event-triggered reporting (IE 55). -/
  minWaitingTime : Option Nat := none
  deriving DecidableEq, Repr

/-- Update directive for N6 Delay Measurement Control Information in Update Request.
`stopAll` corresponds to a null-length IE (clause 7.4.4.3). -/
inductive N6DelayMeasUpdate where
  | stopAll
  | replace (items : List N6DelayMeasControlInfo)
  deriving DecidableEq, Repr

/-- Check mandatory N6 Delay Measurement Control Information ID (IE 377). -/
@[req "REQ-29244-7.4.4.1.4-002"]
def checkN6CtrlId (info : N6DelayMeasControlInfo) : CheckResult :=
  presenceToCheck ieTypeN6DelayMeasCtrlInfoId .mandatory true true info.controlId.isSome

/-- Check mandatory Measurement Endpoint Address list (non-empty, non-empty strings). -/
@[req "REQ-29244-7.4.4.1.4-003" "REQ-29244-7.4.4.1.4-004"]
def checkN6EndpointAddrs (info : N6DelayMeasControlInfo) : CheckResult :=
  if info.endpointAddrs.isEmpty then .err (.missingMandatory ieTypeMeasEndpointAddr)
  else if info.endpointAddrs.any (·.isEmpty) then .err (.invalidValue ieTypeMeasEndpointAddr)
  else .ok

/-- Check mandatory Network Instance field (IE 22). -/
@[req "REQ-29244-7.4.4.1.4-005"]
def checkN6NetworkInstance (info : N6DelayMeasControlInfo) : CheckResult :=
  match info.networkInstance with
  | none => .err (.missingMandatory ieTypeNetworkInstance)
  | some ni => if ni.isEmpty then .err (.invalidValue ieTypeNetworkInstance) else .ok

/-- Check mandatory Measurement Protocols list (non-empty, multiple allowed). -/
@[req "REQ-29244-7.4.4.1.4-006" "REQ-29244-7.4.4.1.4-007"]
def checkN6MeasProtocols (info : N6DelayMeasControlInfo) : CheckResult :=
  if info.protocols.isEmpty then .err (.missingMandatory ieTypeN6DelayMeasProtocols)
  else .ok

/-- Check optional Protocol Specific Configuration Parameters grouped IE. -/
@[req "REQ-29244-7.4.4.1.4-008"]
def checkN6ProtoParamsField (info : N6DelayMeasControlInfo) : CheckResult :=
  match info.protocolParams with
  | none => .ok
  | some p => checkProtocolSpecificConfig p

/-- Check mandatory Measurement Reporting Type IE (IE 375). -/
@[req "REQ-29244-7.4.4.1.4-009"]
def checkN6ReportingType (info : N6DelayMeasControlInfo) : CheckResult :=
  presenceToCheck ieTypeMeasReportingType .mandatory true true info.reportingType.isSome

/-- Check Measurement Period (present if Measurement Reporting Type is periodic). -/
@[req "REQ-29244-7.4.4.1.4-010" "REQ-29244-7.4.4.1.4-011"]
def checkN6MeasPeriod (info : N6DelayMeasControlInfo) : CheckResult :=
  match info.reportingType with
  | some .periodic =>
    let pres := presenceToCheck ieTypeMeasurementPeriod .conditional true true
      info.measurementPeriod.isSome
    seqCheck pres <|
      match info.measurementPeriod with
      | some p => if p == 0 then .err (.invalidValue ieTypeMeasurementPeriod) else .ok
      | none => .ok
  | _ => .ok

/-- Check optional event-triggered threshold fields (avg/min/max delay and min waiting time). -/
@[req "REQ-29244-7.4.4.1.4-012" "REQ-29244-7.4.4.1.4-013"
  "REQ-29244-7.4.4.1.4-014" "REQ-29244-7.4.4.1.4-015"]
def checkN6EventThresholds (info : N6DelayMeasControlInfo) : CheckResult :=
  let hasThreshold :=
    info.avgPacketDelayThreshold.isSome || info.minPacketDelayThreshold.isSome ||
    info.maxPacketDelayThreshold.isSome || info.minWaitingTime.isSome
  match info.reportingType with
  | some .eventTriggered => .ok
  | some _ =>
    if hasThreshold then .err (.unexpectedIe ieTypeAvgPacketDelay) else .ok
  | none => .ok

/-- Check whether a consecutive N6 delay report is permitted by Minimum Waiting Time. -/
@[req "REQ-29244-7.4.4.1.4-016"]
def canEmitN6Report (minWaitingTime lastReportTime now : Nat) : Bool :=
  now ≥ lastReportTime + minWaitingTime

/-- Validate an `N6DelayMeasControlInfo` grouped IE. -/
def checkN6DelayMeasControlInfo (info : N6DelayMeasControlInfo) : CheckResult :=
  seqCheck (checkN6CtrlId info) <|
  seqCheck (checkN6EndpointAddrs info) <|
  seqCheck (checkN6NetworkInstance info) <|
  seqCheck (checkN6MeasProtocols info) <|
  seqCheck (checkN6ProtoParamsField info) <|
  seqCheck (checkN6ReportingType info) <|
  seqCheck (checkN6MeasPeriod info)
    (checkN6EventThresholds info)

/-- TLV encoding of `N6DelayMeasControlInfo` (IE type 355, Table 7.4.4.1.4-1). -/
@[req "REQ-29244-7.4.4.1.4-001"]
def encodeN6DelayMeasControlInfo (info : N6DelayMeasControlInfo) : IE :=
  let idBytes := match info.controlId with
    | none => []
    | some cid => (mkIe ieTypeN6DelayMeasCtrlInfoId (FiveGLean.Core.Bytes.beEncode 4 cid)).encode
  let epBytes := info.endpointAddrs.flatMap fun a => (mkIe ieTypeMeasEndpointAddr (strBytes a)).encode
  let niBytes := match info.networkInstance with
    | none => []
    | some ni => (mkIe ieTypeNetworkInstance (strBytes ni)).encode
  let prBytes := info.protocols.flatMap fun p =>
    (mkIe ieTypeN6DelayMeasProtocols [UInt8.ofNat p.toNat]).encode
  let ppBytes := match info.protocolParams with
    | none => []
    | some p => (encodeProtocolSpecificConfig p).encode
  let rtBytes := match info.reportingType with
    | none => []
    | some .periodic => (mkIe ieTypeMeasReportingType [1]).encode
    | some .eventTriggered => (mkIe ieTypeMeasReportingType [2]).encode
    | some .immediate => (mkIe ieTypeMeasReportingType [4]).encode
  let mpBytes := match info.measurementPeriod with
    | none => []
    | some p => (mkIe ieTypeMeasurementPeriod (FiveGLean.Core.Bytes.beEncode 4 p)).encode
  mkIe ieTypeN6DelayMeasCtrlInfo (idBytes ++ epBytes ++ niBytes ++ prBytes ++ ppBytes ++ rtBytes ++ mpBytes)

/-! ## Grouped IE: UE IP Address Usage Information (clause 7.4.4.3.1) -/

/-- UE IP Address Usage Information grouped IE (IE 267, Table 7.4.4.3.1-1). -/
structure UeIpUsageInfo where
  /-- Mandatory Sequence Number for collation and change detection (IE 52). -/
  seqNum : Option SeqNum
  /-- Mandatory usage ratio percentage in `[0, 100]` (IE 53). -/
  usageMetric : Option Nat
  /-- Mandatory validity timer duration (IE 269). -/
  validityTimer : Option Nat
  /-- Mandatory total number of configured UE IP addresses (IE 268). -/
  numUeIpAddresses : Option Nat
  /-- Mandatory associated Network Instance (IE 22). -/
  networkInstance : Option NetworkInstance
  /-- Optional associated UE IP Address Pool Identity (IE 177). -/
  poolId : Option String := none
  /-- Optional S-NSSAI when per-slice UP resource management is supported (IE 257). -/
  snssai : Option Snssai := none
  deriving DecidableEq, Repr

/-- Key identifying a UE IP Address Usage Information scope (Network Instance + optional pool). -/
abbrev UeIpUsageKey := NetworkInstance × Option String

/-- Check mandatory Sequence Number field (IE 52). -/
def checkUeIpUsageSeqNum (u : UeIpUsageInfo) : CheckResult :=
  presenceToCheck ieTypeSequenceNumber .mandatory true true u.seqNum.isSome

/-- Check mandatory UE IP Address Usage Metric (percentage 0..100). -/
@[req "REQ-29244-7.4.4.3.1-004" "REQ-29244-7.4.4.3.1-005"]
def checkUeIpUsageMetric (u : UeIpUsageInfo) : CheckResult :=
  match u.usageMetric with
  | none => .err (.missingMandatory ieTypeMetric)
  | some m => if m ≤ 100 then .ok else .err (.invalidValue ieTypeMetric)

/-- Whether usage has reached 100% (undesirable to receive new session establishments). -/
def ueIpUsageFull (u : UeIpUsageInfo) : Bool :=
  match u.usageMetric with
  | some m => m ≥ 100
  | none => false

/-- Check mandatory Validity Timer field (IE 269). -/
@[req "REQ-29244-7.4.4.3.1-006"]
def checkUeIpUsageValidityTimer (u : UeIpUsageInfo) : CheckResult :=
  presenceToCheck ieTypeValidityTimer .mandatory true true u.validityTimer.isSome

/-- Check whether stored UE IP Address Usage Information is still valid at time `now`. -/
def isUeIpUsageValidAt (receivedAt : Nat) (u : UeIpUsageInfo) (now : Nat) : Bool :=
  match u.validityTimer with
  | some vt => now < receivedAt + vt
  | none => false

/-- Check mandatory Number of UE IP Addresses field (IE 268). -/
@[req "REQ-29244-7.4.4.3.1-007"]
def checkUeIpUsageNumAddresses (u : UeIpUsageInfo) : CheckResult :=
  presenceToCheck ieTypeNumUeIpAddresses .mandatory true true u.numUeIpAddresses.isSome

/-- Check mandatory Network Instance field (IE 22). -/
@[req "REQ-29244-7.4.4.3.1-008"]
def checkUeIpUsageNetworkInstance (u : UeIpUsageInfo) : CheckResult :=
  match u.networkInstance with
  | none => .err (.missingMandatory ieTypeNetworkInstance)
  | some ni => if ni.isEmpty then .err (.invalidValue ieTypeNetworkInstance) else .ok

/-- Check optional UE IP Address Pool Id field (IE 177). -/
@[req "REQ-29244-7.4.4.3.1-009" "REQ-29244-7.4.4.3.1-010"]
def checkUeIpUsagePoolId (ctx : SenderContext) (u : UeIpUsageInfo) : CheckResult :=
  match u.poolId with
  | none => .ok
  | some pid =>
    if !ctx.ueIpPoolsConfigured then .err (.unexpectedIe ieTypeUeIpPoolId)
    else if pid.isEmpty then .err (.invalidValue ieTypeUeIpPoolId)
    else .ok

/-- Check optional S-NSSAI field (IE 257). -/
@[req "REQ-29244-7.4.4.3.1-011" "REQ-29244-7.4.4.3.1-012"]
def checkUeIpUsageSnssai (ctx : SenderContext) (u : UeIpUsageInfo) : CheckResult :=
  match u.snssai with
  | none => .ok
  | some s =>
    if !ctx.perSliceUpResourceMgmt then .err (.unexpectedIe ieTypeSnssai)
    else if s.isEmpty then .err (.invalidValue ieTypeSnssai)
    else .ok

/-- Validate a `UeIpUsageInfo` grouped IE. -/
def checkUeIpUsageInfo (ctx : SenderContext) (u : UeIpUsageInfo) : CheckResult :=
  seqCheck (checkUeIpUsageSeqNum u) <|
  seqCheck (checkUeIpUsageMetric u) <|
  seqCheck (checkUeIpUsageValidityTimer u) <|
  seqCheck (checkUeIpUsageNumAddresses u) <|
  seqCheck (checkUeIpUsageNetworkInstance u) <|
  seqCheck (checkUeIpUsagePoolId ctx u)
    (checkUeIpUsageSnssai ctx u)

/-- Collate incoming UE IP Address Usage Information by sequence number:
returns `(updatedTable, changed)`. Out-of-order/stale entries are ignored. -/
@[req "REQ-29244-7.4.4.3.1-002" "REQ-29244-7.4.4.3.1-003"]
def collateUeIpUsage (table : List (UeIpUsageKey × UeIpUsageInfo)) (incoming : UeIpUsageInfo) :
    List (UeIpUsageKey × UeIpUsageInfo) × Bool :=
  match incoming.networkInstance, incoming.seqNum with
  | some ni, some newSeq =>
    let key : UeIpUsageKey := (ni, incoming.poolId)
    match assocLookup table key with
    | none => (assocSet table key incoming, true)
    | some prev =>
      match prev.seqNum with
      | none => (assocSet table key incoming, true)
      | some oldSeq =>
        if newSeq > oldSeq then (assocSet table key incoming, true)
        else (table, false)
  | _, _ => (table, false)

/-- TLV encoding of `UeIpUsageInfo` (IE type 267, Table 7.4.4.3.1-1). -/
@[req "REQ-29244-7.4.4.3.1-001"]
def encodeUeIpUsageInfo (u : UeIpUsageInfo) : IE :=
  let snBytes := match u.seqNum with
    | none => []
    | some s => (mkIe ieTypeSequenceNumber (FiveGLean.Core.Bytes.beEncode 4 s)).encode
  let mBytes := match u.usageMetric with
    | none => []
    | some m => (mkIe ieTypeMetric [UInt8.ofNat (m % 256)]).encode
  let vtBytes := match u.validityTimer with
    | none => []
    | some v => (mkIe ieTypeValidityTimer (FiveGLean.Core.Bytes.beEncode 4 v)).encode
  let numBytes := match u.numUeIpAddresses with
    | none => []
    | some n => (mkIe ieTypeNumUeIpAddresses (FiveGLean.Core.Bytes.beEncode 4 n)).encode
  let niBytes := match u.networkInstance with
    | none => []
    | some ni => (mkIe ieTypeNetworkInstance (strBytes ni)).encode
  let pBytes := match u.poolId with
    | none => []
    | some p => (mkIe ieTypeUeIpPoolId (strBytes p)).encode
  let sBytes := match u.snssai with
    | none => []
    | some s => (mkIe ieTypeSnssai (strBytes s)).encode
  mkIe ieTypeUeIpUsageInfo (snBytes ++ mBytes ++ vtBytes ++ numBytes ++ niBytes ++ pBytes ++ sBytes)

/-! ## Message body structures (clauses 7.4.4.1–7.4.4.7) -/

/-- PFCP Association Setup Request message body (Table 7.4.4.1-1). -/
structure AssocSetupRequest where
  /-- Mandatory Node ID (IE 60). -/
  nodeId : Option NodeId := none
  /-- Mandatory Recovery Time Stamp (IE 96). -/
  recoveryTimestamp : Option RecoveryTimestamp := none
  /-- Conditional UP Function Features (IE 43). -/
  upFeatures : Option AssocUpFeatures := none
  /-- Conditional CP Function Features (IE 89). -/
  cpFeatures : Option AssocCpFeatures := none
  /-- Optional list of Alternative SMF IP Addresses (IE 178). -/
  altSmfAddrs : List AlternativeSmfAddr := []
  /-- Conditional SMF Set ID (IE 180). -/
  smfSetId : Option SmfSetId := none
  /-- Optional PFCP Session Retention Information (IE 183). -/
  sessionRetention : Option SessionRetentionInfo := none
  /-- Optional list of UE IP Address Pool Information (IE 233). -/
  ueIpPools : List UeIpPoolInfo := []
  /-- Conditional list of GTP-U Path QoS Control Information (IE 238). -/
  gtpuPathQos : List GtpuPathQosControlInfo := []
  /-- Optional list of Clock Drift Control Information (IE 203). -/
  clockDrift : List ClockDriftControlInfo := []
  /-- Conditional UPF Instance ID (IE 253). -/
  upfInstanceId : Option NfInstanceId := none
  /-- Optional PFCPASReq-Flags (IE 259). -/
  flags : Option PfcpAsReqFlags := none
  /-- Conditional list of N6 Delay Measurement Control Information (IE 355). -/
  n6DelayCtrl : List N6DelayMeasControlInfo := []
  /-- Conditional N6 Delay Measurement Protocols (IE 354). -/
  n6DelayProtocols : Option (List N6DelayProtocol) := none
  /-- Optional list of Operator Configurable UPF Capabilities (IE 359). -/
  opConfigCaps : List OperatorUpfCapability := []
  /-- Optional Packet Inspection functionality (IE 360). -/
  packetInspection : Option PacketInspectionFunc := none
  deriving DecidableEq, Repr

/-- PFCP Association Setup Response message body (Table 7.4.4.2-1). -/
structure AssocSetupResponse where
  /-- Mandatory Node ID (IE 60). -/
  nodeId : Option NodeId := none
  /-- Mandatory Cause (IE 19). -/
  cause : Option CauseValue := none
  /-- Mandatory Recovery Time Stamp (IE 96). -/
  recoveryTimestamp : Option RecoveryTimestamp := none
  /-- Conditional UP Function Features (IE 43). -/
  upFeatures : Option AssocUpFeatures := none
  /-- Conditional CP Function Features (IE 89). -/
  cpFeatures : Option AssocCpFeatures := none
  /-- Optional list of Alternative SMF IP Addresses (IE 178). -/
  altSmfAddrs : List AlternativeSmfAddr := []
  /-- Conditional SMF Set ID (IE 180). -/
  smfSetId : Option SmfSetId := none
  /-- Optional PFCPASRsp-Flags (IE 184). -/
  flags : Option PfcpAsRspFlags := none
  /-- Conditional list of Clock Drift Control Information (IE 203). -/
  clockDrift : List ClockDriftControlInfo := []
  /-- Optional list of UE IP Address Pool Information (IE 233). -/
  ueIpPools : List UeIpPoolInfo := []
  /-- Conditional list of GTP-U Path QoS Control Information (IE 238). -/
  gtpuPathQos : List GtpuPathQosControlInfo := []
  /-- Conditional UPF Instance ID (IE 253). -/
  upfInstanceId : Option NfInstanceId := none
  /-- Conditional list of N6 Delay Measurement Control Information (IE 355). -/
  n6DelayCtrl : List N6DelayMeasControlInfo := []
  /-- Conditional N6 Delay Measurement Protocols (IE 354). -/
  n6DelayProtocols : Option (List N6DelayProtocol) := none
  /-- Optional list of Operator Configurable UPF Capabilities (IE 359). -/
  opConfigCaps : List OperatorUpfCapability := []
  /-- Optional Packet Inspection functionality (IE 360). -/
  packetInspection : Option PacketInspectionFunc := none
  deriving DecidableEq, Repr

/-- PFCP Association Update Request message body (Table 7.4.4.3-1). -/
structure AssocUpdateRequest where
  /-- Mandatory Node ID (IE 60). -/
  nodeId : Option NodeId := none
  /-- Optional UP Function Features (IE 43). -/
  upFeatures : Option AssocUpFeatures := none
  /-- Optional CP Function Features (IE 89). -/
  cpFeatures : Option AssocCpFeatures := none
  /-- Conditional PFCP Association Release Request flag (IE 111). -/
  assocReleaseReq : Option Bool := none
  /-- Conditional Graceful Release Period (IE 112). -/
  gracefulReleasePeriod : Option Nat := none
  /-- Optional PFCPAUReq-Flags (IE 162). -/
  flags : Option PfcpAuReqFlags := none
  /-- Optional list of Alternative SMF IP Addresses (IE 178). -/
  altSmfAddrs : List AlternativeSmfAddr := []
  /-- Optional SMF Set ID (IE 180). -/
  smfSetId : Option SmfSetId := none
  /-- Conditional Clock Drift Control Information update (IE 203). -/
  clockDriftUpdate : Option ClockDriftUpdate := none
  /-- Optional list of UE IP Address Pool Information (IE 233). -/
  ueIpPools : List UeIpPoolInfo := []
  /-- Conditional GTP-U Path QoS Control Information update (IE 238). -/
  gtpuPathQosUpdate : Option GtpuPathQosUpdate := none
  /-- Optional list of UE IP Address Usage Information (IE 267). -/
  ueIpUsage : List UeIpUsageInfo := []
  /-- Conditional N6 Delay Measurement Control Information update (IE 355). -/
  n6DelayUpdate : Option N6DelayMeasUpdate := none
  /-- Conditional N6 Delay Measurement Protocols (IE 354). -/
  n6DelayProtocols : Option (List N6DelayProtocol) := none
  /-- Conditional list of Operator Configurable UPF Capabilities (IE 359). -/
  opConfigCaps : Option (List OperatorUpfCapability) := none
  /-- Optional Packet Inspection functionality (IE 360). -/
  packetInspection : Option PacketInspectionFunc := none
  deriving DecidableEq, Repr

/-- PFCP Association Update Response message body (Table 7.4.4.4-1). -/
structure AssocUpdateResponse where
  /-- Mandatory Node ID (IE 60). -/
  nodeId : Option NodeId := none
  /-- Mandatory Cause (IE 19). -/
  cause : Option CauseValue := none
  /-- Optional UP Function Features (IE 43). -/
  upFeatures : Option AssocUpFeatures := none
  /-- Optional CP Function Features (IE 89). -/
  cpFeatures : Option AssocCpFeatures := none
  /-- Optional list of UE IP Address Usage Information (IE 267). -/
  ueIpUsage : List UeIpUsageInfo := []
  /-- Optional N6 Delay Measurement Protocols (IE 354). -/
  n6DelayProtocols : Option (List N6DelayProtocol) := none
  /-- Conditional Operator Configurable UPF Capabilities (IE 359). -/
  opConfigCaps : Option (List OperatorUpfCapability) := none
  /-- Optional Packet Inspection functionality (IE 360). -/
  packetInspection : Option PacketInspectionFunc := none
  deriving DecidableEq, Repr

/-- PFCP Association Release Request message body (Table 7.4.4.5-1). -/
structure AssocReleaseRequest where
  /-- Mandatory Node ID (IE 60). -/
  nodeId : Option NodeId := none
  deriving DecidableEq, Repr

/-- PFCP Association Release Response message body (Table 7.4.4.6-1). -/
structure AssocReleaseResponse where
  /-- Mandatory Node ID (IE 60). -/
  nodeId : Option NodeId := none
  /-- Mandatory Cause (IE 19). -/
  cause : Option CauseValue := none
  deriving DecidableEq, Repr

/-- PFCP Version Not Supported Response message (clause 7.4.4.7). -/
structure VersionNotSupportedResp where
  /-- PFCP header (node-related, message type 11). -/
  header : Header
  /-- Highest PFCP version supported by the sending entity (encoded in header octet 1 bits 6-8). -/
  supportedVersion : Nat
  /-- Message body (must be empty). -/
  body : List UInt8 := []
  deriving DecidableEq, Repr

/-! ## Flag construction helpers -/

/-- Build `PFCPASReq-Flags`: include the IE iff at least one flag is set. -/
@[req "REQ-29244-7.4.4.1.1-020" "REQ-29244-7.4.4.1.1-021"]
def buildAssocSetupReqFlags (ctx : SenderContext) : Option PfcpAsReqFlags :=
  let uupsi := ctx.role == .up && ctx.configuredForIpups
  if uupsi then some { uupsi := true } else none

/-- Build `PFCPASRsp-Flags`: include the IE iff `PSREI` or `UUPSI` is set. -/
@[req "REQ-29244-7.4.4.2-012" "REQ-29244-7.4.4.2-013" "REQ-29244-7.4.4.2-014"]
def buildAssocSetupRespFlags (ctx : SenderContext) (reqHasRetention : Bool) :
    Option PfcpAsRspFlags :=
  let psrei := ctx.role == .up && reqHasRetention && ctx.existingAssoc && ctx.sessionsRetained
  let uupsi := ctx.role == .up && ctx.configuredForIpups
  if psrei || uupsi then some { psrei := psrei, uupsi := uupsi } else none

/-- Build `PFCPAUReq-Flags`: include the IE iff `PARPS` is set (requires mutual EPFAR). -/
@[req "REQ-29244-7.4.4.3-006" "REQ-29244-7.4.4.3-007"]
def buildAssocUpdateReqFlags (ctx : SenderContext) (startReleasePrep : Bool) :
    Option PfcpAuReqFlags :=
  if startReleasePrep && ctx.bothSupportEpfar then some { parps := true } else none

/-! ## Validators for PFCP Association Setup Request (clause 7.4.4.1.1) -/

/-- Check mandatory Node ID in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-001"]
def checkSetupReqNodeId (req : AssocSetupRequest) : CheckResult :=
  match req.nodeId with
  | none => .err (.missingMandatory ieTypeNodeId)
  | some nid => if nid.isEmpty then .err (.invalidValue ieTypeNodeId) else .ok

/-- Check mandatory Recovery Time Stamp in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-002"]
def checkSetupReqRecoveryTs (req : AssocSetupRequest) : CheckResult :=
  presenceToCheck ieTypeRecoveryTimeStamp .mandatory true true req.recoveryTimestamp.isSome

/-- Check conditional UP Function Features in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-003" "REQ-29244-7.4.4.1.1-004"]
def checkSetupReqUpFeatures (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  let cond := ctx.role == .up && ctx.upSupportsAnyFeature
  presenceToCheck ieTypeUpFunctionFeatures .conditional ctx.hasSufficientInfo cond
    req.upFeatures.isSome

/-- Check conditional CP Function Features in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-005" "REQ-29244-7.4.4.1.1-006"]
def checkSetupReqCpFeatures (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  let cond := ctx.role == .cp && ctx.cpSupportsAnyFeature
  presenceToCheck ieTypeCpFunctionFeatures .conditional ctx.hasSufficientInfo cond
    req.cpFeatures.isSome

/-- Check optional Alternative SMF IP Address list in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-007" "REQ-29244-7.4.4.1.1-008" "REQ-29244-7.4.4.1.1-009"]
def checkSetupReqAltSmfAddrs (req : AssocSetupRequest) : CheckResult :=
  if req.altSmfAddrs.isEmpty then .ok
  else
    let advertises := match req.cpFeatures with
      | some f => f.sset || f.mpas
      | none => false
    if !advertises then .err (.unexpectedIe ieTypeAlternativeSmfIp)
    else if req.altSmfAddrs.any (fun a => !a.valid) then .err (.invalidValue ieTypeAlternativeSmfIp)
    else .ok

/-- Check conditional SMF Set ID (mandatory when CP advertises MPAS). -/
@[req "REQ-29244-7.4.4.1.1-010" "REQ-29244-7.4.4.1.1-011"]
def checkSetupReqSmfSetId (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  let mpas := match req.cpFeatures with | some f => f.mpas | none => false
  let pres := presenceToCheck ieTypeSmfSetId .conditional ctx.hasSufficientInfo mpas
    req.smfSetId.isSome
  seqCheck pres <|
    match req.smfSetId with
    | some fqdn => if fqdn.isEmpty then .err (.invalidValue ieTypeSmfSetId) else .ok
    | none => .ok

/-- Check optional PFCP Session Retention Information. -/
@[req "REQ-29244-7.4.4.1.1-012"]
def checkSetupReqSessionRetention (req : AssocSetupRequest) : CheckResult :=
  match req.sessionRetention with
  | none => .ok
  | some info =>
    if info.cpEntityIpAddrs.any (·.isEmpty) then .err (.invalidValue ieTypeCpEntityIpAddr)
    else .ok

/-- Check optional UE IP Address Pool Information list in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-013" "REQ-29244-7.4.4.1.1-014"]
def checkSetupReqUeIpPools (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  if req.ueIpPools.isEmpty then .ok
  else if ctx.role != .up || !ctx.ueIpPoolsConfigured then .err (.unexpectedIe ieTypeUeIpPoolInfo)
  else checkAll checkUeIpPoolInfo req.ueIpPools

/-- Check conditional GTP-U Path QoS Control Information list in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-015" "REQ-29244-7.4.4.1.1-016"]
def checkSetupReqGtpuPathQos (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  if req.gtpuPathQos.isEmpty then .ok
  else if ctx.role != .cp then .err (.unexpectedIe ieTypeGtpuPathQosCtrlInfo)
  else checkAll checkGtpuPathQosControlInfo req.gtpuPathQos

/-- Check optional Clock Drift Control Information list in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-017" "REQ-29244-7.4.4.1.1-018"]
def checkSetupReqClockDrift (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  if req.clockDrift.isEmpty then .ok
  else if ctx.role != .cp then .err (.unexpectedIe ieTypeClockDriftCtrlInfo)
  else checkAll checkClockDriftControlInfo req.clockDrift

/-- Check conditional UPF Instance ID in Association Setup Request. -/
@[req "REQ-29244-7.4.4.1.1-019"]
def checkSetupReqUpfInstanceId (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  let cond := ctx.role == .up && ctx.is5gUp && ctx.upfInstanceIdAvailable
  let pres := presenceToCheck ieTypeNfInstanceId .conditional ctx.hasSufficientInfo cond
    req.upfInstanceId.isSome
  seqCheck pres <|
    match req.upfInstanceId with
    | some id => if id.isEmpty then .err (.invalidValue ieTypeNfInstanceId) else .ok
    | none => .ok

/-- Check PFCPASReq-Flags inclusion rule (present only if at least one flag is set). -/
@[req "REQ-29244-7.4.4.1.1-020" "REQ-29244-7.4.4.1.1-021"]
def checkSetupReqFlags (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  match req.flags with
  | none => .ok
  | some fl =>
    if !fl.anySet then .err (.invalidValue ieTypePfcpAsReqFlags)
    else if fl.uupsi && ctx.role != .up then .err (.unexpectedIe ieTypePfcpAsReqFlags)
    else .ok

/-- Check conditional N6 Delay Measurement Control Information list. -/
@[req "REQ-29244-7.4.4.1.1-022" "REQ-29244-7.4.4.1.1-023"]
def checkSetupReqN6DelayCtrl (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  if req.n6DelayCtrl.isEmpty then .ok
  else if ctx.role != .cp then .err (.unexpectedIe ieTypeN6DelayMeasCtrlInfo)
  else checkAll checkN6DelayMeasControlInfo req.n6DelayCtrl

/-- Check conditional N6 Delay Measurement Protocols (should be present if UPF signals UN6DM). -/
@[req "REQ-29244-7.4.4.1.1-024" "REQ-29244-7.4.4.1.1-025"]
def checkSetupReqN6Protocols (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  let upUn6dm := match req.upFeatures with | some f => f.un6dm | none => false
  let cond := ctx.role == .up && upUn6dm && ctx.enforceShould
  let pres := presenceToCheck ieTypeN6DelayMeasProtocols .conditional ctx.hasSufficientInfo cond
    req.n6DelayProtocols.isSome
  seqCheck pres <|
    match req.n6DelayProtocols with
    | some ps => if ps.isEmpty then .err (.invalidValue ieTypeN6DelayMeasProtocols) else .ok
    | none => .ok

/-- Check optional Operator Configurable UPF Capabilities list. -/
@[req "REQ-29244-7.4.4.1.1-026" "REQ-29244-7.4.4.1.1-027"]
def checkSetupReqOpConfigCaps (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  if req.opConfigCaps.isEmpty then .ok
  else if ctx.role != .up || !ctx.supportsOpConfigCaps then
    .err (.unexpectedIe ieTypeOpConfigUpfCapability)
  else .ok

/-- Check optional Packet Inspection functionality IE. -/
@[req "REQ-29244-7.4.4.1.1-028"]
def checkSetupReqPacketInspection (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  match req.packetInspection with
  | none => .ok
  | some _ =>
    if ctx.role != .up then .err (.unexpectedIe ieTypePacketInspectionFunc) else .ok

/-- Full validity check for a PFCP Association Setup Request. -/
def checkAssocSetupReq (ctx : SenderContext) (req : AssocSetupRequest) : CheckResult :=
  seqCheck (checkSetupReqNodeId req) <|
  seqCheck (checkSetupReqRecoveryTs req) <|
  seqCheck (checkSetupReqUpFeatures ctx req) <|
  seqCheck (checkSetupReqCpFeatures ctx req) <|
  seqCheck (checkSetupReqAltSmfAddrs req) <|
  seqCheck (checkSetupReqSmfSetId ctx req) <|
  seqCheck (checkSetupReqSessionRetention req) <|
  seqCheck (checkSetupReqUeIpPools ctx req) <|
  seqCheck (checkSetupReqGtpuPathQos ctx req) <|
  seqCheck (checkSetupReqClockDrift ctx req) <|
  seqCheck (checkSetupReqUpfInstanceId ctx req) <|
  seqCheck (checkSetupReqFlags ctx req) <|
  seqCheck (checkSetupReqN6DelayCtrl ctx req) <|
  seqCheck (checkSetupReqN6Protocols ctx req) <|
  seqCheck (checkSetupReqOpConfigCaps ctx req)
    (checkSetupReqPacketInspection ctx req)

/-! ## Validators for PFCP Association Setup Response (clause 7.4.4.2) -/

/-- Check mandatory Node ID in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-001"]
def checkSetupRespNodeId (resp : AssocSetupResponse) : CheckResult :=
  match resp.nodeId with
  | none => .err (.missingMandatory ieTypeNodeId)
  | some nid => if nid.isEmpty then .err (.invalidValue ieTypeNodeId) else .ok

/-- Check mandatory Cause IE in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-002"]
def checkSetupRespCause (resp : AssocSetupResponse) : CheckResult :=
  match resp.cause with
  | none => .err (.missingMandatory ieTypeCause)
  | some (.other 0) => .err (.invalidValue ieTypeCause)
  | some _ => .ok

/-- Check mandatory Recovery Time Stamp in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-003"]
def checkSetupRespRecoveryTs (resp : AssocSetupResponse) : CheckResult :=
  presenceToCheck ieTypeRecoveryTimeStamp .mandatory true true resp.recoveryTimestamp.isSome

/-- Check conditional UP Function Features in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-004" "REQ-29244-7.4.4.2-005"]
def checkSetupRespUpFeatures (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  let cond := ctx.role == .up && ctx.upSupportsAnyFeature
  presenceToCheck ieTypeUpFunctionFeatures .conditional ctx.hasSufficientInfo cond
    resp.upFeatures.isSome

/-- Check conditional CP Function Features in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-006"]
def checkSetupRespCpFeatures (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  let cond := ctx.role == .cp && ctx.cpSupportsAnyFeature
  presenceToCheck ieTypeCpFunctionFeatures .conditional ctx.hasSufficientInfo cond
    resp.cpFeatures.isSome

/-- Check optional Alternative SMF IP Address list in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-007" "REQ-29244-7.4.4.2-008" "REQ-29244-7.4.4.2-009"]
def checkSetupRespAltSmfAddrs (resp : AssocSetupResponse) : CheckResult :=
  if resp.altSmfAddrs.isEmpty then .ok
  else
    let advertises := match resp.cpFeatures with
      | some f => f.sset || f.mpas
      | none => false
    if !advertises then .err (.unexpectedIe ieTypeAlternativeSmfIp)
    else if resp.altSmfAddrs.any (fun a => !a.valid) then .err (.invalidValue ieTypeAlternativeSmfIp)
    else .ok

/-- Check conditional SMF Set ID in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-010" "REQ-29244-7.4.4.2-011"]
def checkSetupRespSmfSetId (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  let mpas := match resp.cpFeatures with | some f => f.mpas | none => false
  let cond := ctx.role == .cp && mpas
  let pres := presenceToCheck ieTypeSmfSetId .conditional ctx.hasSufficientInfo cond
    resp.smfSetId.isSome
  seqCheck pres <|
    match resp.smfSetId with
    | some fqdn => if fqdn.isEmpty then .err (.invalidValue ieTypeSmfSetId) else .ok
    | none => .ok

/-- Check PFCPASRsp-Flags inclusion rule (present iff PSREI or UUPSI is set). -/
@[req "REQ-29244-7.4.4.2-012" "REQ-29244-7.4.4.2-013" "REQ-29244-7.4.4.2-014"]
def checkSetupRespFlags (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  match resp.flags with
  | none => .ok
  | some fl =>
    if !fl.anySet then .err (.invalidValue ieTypePfcpAsRspFlags)
    else if ctx.role != .up then .err (.unexpectedIe ieTypePfcpAsRspFlags)
    else .ok

/-- Check conditional Clock Drift Control Information list in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-015" "REQ-29244-7.4.4.2-016"]
def checkSetupRespClockDrift (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  if resp.clockDrift.isEmpty then .ok
  else if ctx.role != .cp then .err (.unexpectedIe ieTypeClockDriftCtrlInfo)
  else checkAll checkClockDriftControlInfo resp.clockDrift

/-- Check optional UE IP Address Pool Information list in Association Setup Response (Table 7.4.4.1-3). -/
@[req "REQ-29244-7.4.4.2-017" "REQ-29244-7.4.4.2-018" "REQ-29244-7.4.4.2-019"]
def checkSetupRespUeIpPools (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  if resp.ueIpPools.isEmpty then .ok
  else if ctx.role != .up || !ctx.ueIpPoolsConfigured then .err (.unexpectedIe ieTypeUeIpPoolInfo)
  else checkAll checkUeIpPoolInfo resp.ueIpPools

/-- Check conditional GTP-U Path QoS Control Information list in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-020" "REQ-29244-7.4.4.2-021"]
def checkSetupRespGtpuPathQos (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  if resp.gtpuPathQos.isEmpty then .ok
  else if ctx.role != .cp then .err (.unexpectedIe ieTypeGtpuPathQosCtrlInfo)
  else checkAll checkGtpuPathQosControlInfo resp.gtpuPathQos

/-- Check conditional UPF Instance ID in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-022"]
def checkSetupRespUpfInstanceId (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  let cond := ctx.role == .up && ctx.is5gUp && ctx.upfInstanceIdAvailable
  let pres := presenceToCheck ieTypeNfInstanceId .conditional ctx.hasSufficientInfo cond
    resp.upfInstanceId.isSome
  seqCheck pres <|
    match resp.upfInstanceId with
    | some id => if id.isEmpty then .err (.invalidValue ieTypeNfInstanceId) else .ok
    | none => .ok

/-- Check conditional N6 Delay Measurement Control Information list in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-023" "REQ-29244-7.4.4.2-024"]
def checkSetupRespN6DelayCtrl (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  if resp.n6DelayCtrl.isEmpty then .ok
  else if ctx.role != .cp then .err (.unexpectedIe ieTypeN6DelayMeasCtrlInfo)
  else checkAll checkN6DelayMeasControlInfo resp.n6DelayCtrl

/-- Check conditional N6 Delay Measurement Protocols in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-025" "REQ-29244-7.4.4.2-026"]
def checkSetupRespN6Protocols (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  let upUn6dm := match resp.upFeatures with | some f => f.un6dm | none => false
  let cond := ctx.role == .up && upUn6dm && ctx.enforceShould
  let pres := presenceToCheck ieTypeN6DelayMeasProtocols .conditional ctx.hasSufficientInfo cond
    resp.n6DelayProtocols.isSome
  seqCheck pres <|
    match resp.n6DelayProtocols with
    | some ps => if ps.isEmpty then .err (.invalidValue ieTypeN6DelayMeasProtocols) else .ok
    | none => .ok

/-- Check optional Operator Configurable UPF Capabilities in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-027" "REQ-29244-7.4.4.2-028"]
def checkSetupRespOpConfigCaps (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  if resp.opConfigCaps.isEmpty then .ok
  else if ctx.role != .up || !ctx.supportsOpConfigCaps then
    .err (.unexpectedIe ieTypeOpConfigUpfCapability)
  else .ok

/-- Check optional Packet Inspection functionality in Association Setup Response. -/
@[req "REQ-29244-7.4.4.2-029"]
def checkSetupRespPacketInspection (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  match resp.packetInspection with
  | none => .ok
  | some _ =>
    if ctx.role != .up then .err (.unexpectedIe ieTypePacketInspectionFunc) else .ok

/-- Full validity check for a PFCP Association Setup Response. -/
def checkAssocSetupResp (ctx : SenderContext) (resp : AssocSetupResponse) : CheckResult :=
  seqCheck (checkSetupRespNodeId resp) <|
  seqCheck (checkSetupRespCause resp) <|
  seqCheck (checkSetupRespRecoveryTs resp) <|
  seqCheck (checkSetupRespUpFeatures ctx resp) <|
  seqCheck (checkSetupRespCpFeatures ctx resp) <|
  seqCheck (checkSetupRespAltSmfAddrs resp) <|
  seqCheck (checkSetupRespSmfSetId ctx resp) <|
  seqCheck (checkSetupRespFlags ctx resp) <|
  seqCheck (checkSetupRespClockDrift ctx resp) <|
  seqCheck (checkSetupRespUeIpPools ctx resp) <|
  seqCheck (checkSetupRespGtpuPathQos ctx resp) <|
  seqCheck (checkSetupRespUpfInstanceId ctx resp) <|
  seqCheck (checkSetupRespN6DelayCtrl ctx resp) <|
  seqCheck (checkSetupRespN6Protocols ctx resp) <|
  seqCheck (checkSetupRespOpConfigCaps ctx resp)
    (checkSetupRespPacketInspection ctx resp)

/-! ## Validators for PFCP Association Update Request (clause 7.4.4.3) -/

/-- Check mandatory Node ID in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-001"]
def checkUpdateReqNodeId (req : AssocUpdateRequest) : CheckResult :=
  match req.nodeId with
  | none => .err (.missingMandatory ieTypeNodeId)
  | some nid => if nid.isEmpty then .err (.invalidValue ieTypeNodeId) else .ok

/-- Check optional UP Function Features in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-002"]
def checkUpdateReqUpFeatures (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  match req.upFeatures with
  | none => .ok
  | some _ => if ctx.role != .up then .err (.unexpectedIe ieTypeUpFunctionFeatures) else .ok

/-- Check optional CP Function Features in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-003"]
def checkUpdateReqCpFeatures (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  match req.cpFeatures with
  | none => .ok
  | some _ => if ctx.role != .cp then .err (.unexpectedIe ieTypeCpFunctionFeatures) else .ok

/-- Check conditional PFCP Association Release Request flag (IE 111). -/
@[req "REQ-29244-7.4.4.3-004"]
def checkUpdateReqReleaseFlag (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let cond := ctx.role == .up && ctx.requestsAssocRelease
  presenceToCheck ieTypeAssocReleaseReq .conditional ctx.hasSufficientInfo cond
    req.assocReleaseReq.isSome

/-- Check conditional Graceful Release Period (IE 112). -/
@[req "REQ-29244-7.4.4.3-005"]
def checkUpdateReqGracefulRelease (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let cond := ctx.role == .up && ctx.requestsGracefulRelease
  presenceToCheck ieTypeGracefulReleasePeriod .conditional ctx.hasSufficientInfo cond
    req.gracefulReleasePeriod.isSome

/-- Check PFCPAUReq-Flags inclusion rule (present iff a flag is set; PARPS requires EPFAR). -/
@[req "REQ-29244-7.4.4.3-006" "REQ-29244-7.4.4.3-007"]
def checkUpdateReqFlags (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  match req.flags with
  | none => .ok
  | some fl =>
    if !fl.anySet then .err (.invalidValue ieTypePfcpAuReqFlags)
    else if fl.parps && !ctx.bothSupportEpfar then .err (.unexpectedIe ieTypePfcpAuReqFlags)
    else .ok

/-- Check optional Alternative SMF IP Address list in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-008" "REQ-29244-7.4.4.3-009" "REQ-29244-7.4.4.3-010"]
def checkUpdateReqAltSmfAddrs (req : AssocUpdateRequest) : CheckResult :=
  if req.altSmfAddrs.isEmpty then .ok
  else
    let advertises := match req.cpFeatures with
      | some f => f.sset || f.mpas
      | none => false
    if !advertises then .err (.unexpectedIe ieTypeAlternativeSmfIp)
    else if req.altSmfAddrs.any (fun a => !a.valid) then .err (.invalidValue ieTypeAlternativeSmfIp)
    else .ok

/-- Check optional SMF Set ID in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-011"]
def checkUpdateReqSmfSetId (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  match req.smfSetId with
  | none => .ok
  | some fqdn =>
    let mpas := match req.cpFeatures with | some f => f.mpas | none => false
    if ctx.role != .cp || !mpas || !ctx.smfSetIdChanged then .err (.unexpectedIe ieTypeSmfSetId)
    else if fqdn.isEmpty then .err (.invalidValue ieTypeSmfSetId)
    else .ok

/-- Check conditional Clock Drift Control Information update in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-012" "REQ-29244-7.4.4.3-013"]
def checkUpdateReqClockDrift (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let pres := presenceToCheck ieTypeClockDriftCtrlInfo .conditional ctx.hasSufficientInfo
    ctx.clockDriftNeedsMod req.clockDriftUpdate.isSome
  seqCheck pres <|
    match req.clockDriftUpdate with
    | none => .ok
    | some .stopAll => .ok
    | some (.replace items) => checkAll checkClockDriftControlInfo items

/-- Check optional UE IP Address Pool Information list in Association Update Request (Table 7.4.4.1-3). -/
@[req "REQ-29244-7.4.4.3-016" "REQ-29244-7.4.4.3-017" "REQ-29244-7.4.4.3-018"]
def checkUpdateReqUeIpPools (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  if req.ueIpPools.isEmpty then .ok
  else if ctx.role != .up || !ctx.ueIpPoolsConfigured then .err (.unexpectedIe ieTypeUeIpPoolInfo)
  else checkAll checkUeIpPoolInfo req.ueIpPools

/-- Check conditional GTP-U Path QoS Control Information update in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-019" "REQ-29244-7.4.4.3-020"]
def checkUpdateReqGtpuPathQos (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let pres := presenceToCheck ieTypeGtpuPathQosCtrlInfo .conditional ctx.hasSufficientInfo
    ctx.gtpuQosNeedsMod req.gtpuPathQosUpdate.isSome
  seqCheck pres <|
    match req.gtpuPathQosUpdate with
    | none => .ok
    | some .stopAll => .ok
    | some (.replace items) => checkAll checkGtpuPathQosControlInfo items

/-- Check optional UE IP Address Usage Information list in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-023" "REQ-29244-7.4.4.3-024"]
def checkUpdateReqUeIpUsage (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  if req.ueIpUsage.isEmpty then .ok
  else if ctx.role != .up || !ctx.bothSupportUeIpUsage then .err (.unexpectedIe ieTypeUeIpUsageInfo)
  else checkAll (checkUeIpUsageInfo ctx) req.ueIpUsage

/-- Check conditional N6 Delay Measurement Control Information update in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-025" "REQ-29244-7.4.4.3-026"]
def checkUpdateReqN6DelayCtrl (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let pres := presenceToCheck ieTypeN6DelayMeasCtrlInfo .conditional ctx.hasSufficientInfo
    ctx.n6DelayNeedsMod req.n6DelayUpdate.isSome
  seqCheck pres <|
    match req.n6DelayUpdate with
    | none => .ok
    | some .stopAll => .ok
    | some (.replace items) => checkAll checkN6DelayMeasControlInfo items

/-- Check conditional N6 Delay Measurement Protocols in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-028"]
def checkUpdateReqN6Protocols (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let cond := ctx.role == .up && ctx.n6ProtocolsChanged && ctx.enforceShould
  let pres := presenceToCheck ieTypeN6DelayMeasProtocols .conditional ctx.hasSufficientInfo cond
    req.n6DelayProtocols.isSome
  seqCheck pres <|
    match req.n6DelayProtocols with
    | some ps => if ps.isEmpty then .err (.invalidValue ieTypeN6DelayMeasProtocols) else .ok
    | none => .ok

/-- Check conditional Operator Configurable UPF Capabilities in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-030" "REQ-29244-7.4.4.3-031"]
def checkUpdateReqOpConfigCaps (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  let cond := ctx.role == .up && ctx.opConfigCapsChanged
  presenceToCheck ieTypeOpConfigUpfCapability .conditional ctx.hasSufficientInfo cond
    req.opConfigCaps.isSome

/-- Check optional Packet Inspection functionality in Association Update Request. -/
@[req "REQ-29244-7.4.4.3-033"]
def checkUpdateReqPacketInspection (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  match req.packetInspection with
  | none => .ok
  | some _ =>
    if ctx.role != .up then .err (.unexpectedIe ieTypePacketInspectionFunc) else .ok

/-- Full validity check for a PFCP Association Update Request. -/
def checkAssocUpdateReq (ctx : SenderContext) (req : AssocUpdateRequest) : CheckResult :=
  seqCheck (checkUpdateReqNodeId req) <|
  seqCheck (checkUpdateReqUpFeatures ctx req) <|
  seqCheck (checkUpdateReqCpFeatures ctx req) <|
  seqCheck (checkUpdateReqReleaseFlag ctx req) <|
  seqCheck (checkUpdateReqGracefulRelease ctx req) <|
  seqCheck (checkUpdateReqFlags ctx req) <|
  seqCheck (checkUpdateReqAltSmfAddrs req) <|
  seqCheck (checkUpdateReqSmfSetId ctx req) <|
  seqCheck (checkUpdateReqClockDrift ctx req) <|
  seqCheck (checkUpdateReqUeIpPools ctx req) <|
  seqCheck (checkUpdateReqGtpuPathQos ctx req) <|
  seqCheck (checkUpdateReqUeIpUsage ctx req) <|
  seqCheck (checkUpdateReqN6DelayCtrl ctx req) <|
  seqCheck (checkUpdateReqN6Protocols ctx req) <|
  seqCheck (checkUpdateReqOpConfigCaps ctx req)
    (checkUpdateReqPacketInspection ctx req)

/-! ## Validators for PFCP Association Update Response (clause 7.4.4.4) -/

/-- Check mandatory Node ID in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-001"]
def checkUpdateRespNodeId (resp : AssocUpdateResponse) : CheckResult :=
  match resp.nodeId with
  | none => .err (.missingMandatory ieTypeNodeId)
  | some nid => if nid.isEmpty then .err (.invalidValue ieTypeNodeId) else .ok

/-- Check mandatory Cause IE in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-002"]
def checkUpdateRespCause (resp : AssocUpdateResponse) : CheckResult :=
  match resp.cause with
  | none => .err (.missingMandatory ieTypeCause)
  | some (.other 0) => .err (.invalidValue ieTypeCause)
  | some _ => .ok

/-- Check optional UP Function Features in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-003"]
def checkUpdateRespUpFeatures (ctx : SenderContext) (resp : AssocUpdateResponse) : CheckResult :=
  match resp.upFeatures with
  | none => .ok
  | some _ => if ctx.role != .up then .err (.unexpectedIe ieTypeUpFunctionFeatures) else .ok

/-- Check optional CP Function Features in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-004"]
def checkUpdateRespCpFeatures (ctx : SenderContext) (resp : AssocUpdateResponse) : CheckResult :=
  match resp.cpFeatures with
  | none => .ok
  | some _ => if ctx.role != .cp then .err (.unexpectedIe ieTypeCpFunctionFeatures) else .ok

/-- Check optional UE IP Address Usage Information list in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-005" "REQ-29244-7.4.4.4-006"]
def checkUpdateRespUeIpUsage (ctx : SenderContext) (resp : AssocUpdateResponse) : CheckResult :=
  if resp.ueIpUsage.isEmpty then .ok
  else if ctx.role != .up || !ctx.bothSupportUeIpUsage then .err (.unexpectedIe ieTypeUeIpUsageInfo)
  else checkAll (checkUeIpUsageInfo ctx) resp.ueIpUsage

/-- Check optional N6 Delay Measurement Protocols in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-007"]
def checkUpdateRespN6Protocols (resp : AssocUpdateResponse) : CheckResult :=
  match resp.n6DelayProtocols with
  | none => .ok
  | some ps => if ps.isEmpty then .err (.invalidValue ieTypeN6DelayMeasProtocols) else .ok

/-- Check conditional Operator Configurable UPF Capabilities in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-008" "REQ-29244-7.4.4.4-009"]
def checkUpdateRespOpConfigCaps (ctx : SenderContext) (resp : AssocUpdateResponse) : CheckResult :=
  let cond := ctx.role == .up && ctx.opConfigCapsChanged
  presenceToCheck ieTypeOpConfigUpfCapability .conditional ctx.hasSufficientInfo cond
    resp.opConfigCaps.isSome

/-- Check optional Packet Inspection functionality in Association Update Response. -/
@[req "REQ-29244-7.4.4.4-011"]
def checkUpdateRespPacketInspection (ctx : SenderContext) (resp : AssocUpdateResponse) : CheckResult :=
  match resp.packetInspection with
  | none => .ok
  | some _ =>
    if ctx.role != .up then .err (.unexpectedIe ieTypePacketInspectionFunc) else .ok

/-- Full validity check for a PFCP Association Update Response. -/
def checkAssocUpdateResp (ctx : SenderContext) (resp : AssocUpdateResponse) : CheckResult :=
  seqCheck (checkUpdateRespNodeId resp) <|
  seqCheck (checkUpdateRespCause resp) <|
  seqCheck (checkUpdateRespUpFeatures ctx resp) <|
  seqCheck (checkUpdateRespCpFeatures ctx resp) <|
  seqCheck (checkUpdateRespUeIpUsage ctx resp) <|
  seqCheck (checkUpdateRespN6Protocols resp) <|
  seqCheck (checkUpdateRespOpConfigCaps ctx resp)
    (checkUpdateRespPacketInspection ctx resp)

/-! ## Validators for Release Request/Response and Version Not Supported (7.4.4.5–7.4.4.7) -/

/-- Check mandatory Node ID in Association Release Request. -/
@[req "REQ-29244-7.4.4.5-001"]
def checkAssocReleaseReq (req : AssocReleaseRequest) : CheckResult :=
  match req.nodeId with
  | none => .err (.missingMandatory ieTypeNodeId)
  | some nid => if nid.isEmpty then .err (.invalidValue ieTypeNodeId) else .ok

/-- Check mandatory Node ID in Association Release Response. -/
@[req "REQ-29244-7.4.4.6-001"]
def checkReleaseRespNodeId (resp : AssocReleaseResponse) : CheckResult :=
  match resp.nodeId with
  | none => .err (.missingMandatory ieTypeNodeId)
  | some nid => if nid.isEmpty then .err (.invalidValue ieTypeNodeId) else .ok

/-- Check mandatory Cause IE in Association Release Response. -/
@[req "REQ-29244-7.4.4.6-002"]
def checkReleaseRespCause (resp : AssocReleaseResponse) : CheckResult :=
  match resp.cause with
  | none => .err (.missingMandatory ieTypeCause)
  | some (.other 0) => .err (.invalidValue ieTypeCause)
  | some _ => .ok

/-- Full validity check for a PFCP Association Release Response. -/
def checkAssocReleaseResp (resp : AssocReleaseResponse) : CheckResult :=
  seqCheck (checkReleaseRespNodeId resp) (checkReleaseRespCause resp)

/-- Check that a PFCP Version Not Supported Response contains only the PFCP header (empty body). -/
@[req "REQ-29244-7.4.4.7-001"]
def checkVersionNotSupportedBody (resp : VersionNotSupportedResp) : CheckResult :=
  if resp.body.isEmpty then .ok
  else .err (.invalidLength 0)

/-- Construct a PFCP Version Not Supported Response carrying the highest supported version. -/
@[req "REQ-29244-7.4.4.7-002"]
def makeVersionNotSupported (reqSeq highestSupportedVersion : Nat) : VersionNotSupportedResp :=
  { header := { messageType := msgTypeVersionNotSupportedResp, seid := none, sequence := reqSeq },
    supportedVersion := highestSupportedVersion,
    body := [] }

/-- Encode a PFCP Version Not Supported Response header-only frame with the
highest supported version placed in bits 6-8 of octet 1. -/
@[req "REQ-29244-7.4.4.7-001" "REQ-29244-7.4.4.7-002"]
def encodeVersionNotSupported (resp : VersionNotSupportedResp) : List UInt8 :=
  let raw := resp.header.encode
  match raw with
  | _ :: rest =>
    let verOctet := UInt8.ofNat (((resp.supportedVersion % 8) * 32) % 256)
    verOctet :: rest
  | [] => []

/-! ## Association metadata and replacement/stop update semantics -/

/-- Companion per-association state carrying the fields updated by clause 7.4.4 messages. -/
structure AssocStoredInfo where
  /-- Active Clock Drift Control Information entries. -/
  clockDrift : List ClockDriftControlInfo := []
  /-- Active GTP-U Path QoS Control Information entries. -/
  gtpuPathQos : List GtpuPathQosControlInfo := []
  /-- Active N6 Delay Measurement Control Information entries. -/
  n6DelayCtrl : List N6DelayMeasControlInfo := []
  /-- Supported N6 delay measurement protocols advertised by the UPF. -/
  n6DelayProtocols : List N6DelayProtocol := []
  /-- Stored Operator Configurable UPF Capabilities for the peer UPF. -/
  opConfigCaps : List OperatorUpfCapability := []
  /-- Stored UE IP Address Usage Information keyed by `(NetworkInstance, Option PoolId)`. -/
  ueIpUsage : List (UeIpUsageKey × UeIpUsageInfo) := []
  /-- Stored Packet Inspection functionality code. -/
  packetInspection : Option PacketInspectionFunc := none
  deriving DecidableEq, Repr

/-- Apply a Clock Drift Control Information update: replace all entries, or clear on `stopAll`. -/
@[req "REQ-29244-7.4.4.3-014" "REQ-29244-7.4.4.3-015"]
def applyClockDriftUpdate (_current : List ClockDriftControlInfo) (upd : ClockDriftUpdate) :
    List ClockDriftControlInfo :=
  match upd with
  | .stopAll => []
  | .replace items => items

/-- Apply a GTP-U Path QoS Control Information update: replace all entries, or clear on `stopAll`. -/
@[req "REQ-29244-7.4.4.3-021" "REQ-29244-7.4.4.3-022"]
def applyGtpuPathQosUpdate (_current : List GtpuPathQosControlInfo) (upd : GtpuPathQosUpdate) :
    List GtpuPathQosControlInfo :=
  match upd with
  | .stopAll => []
  | .replace items => items

/-- Apply an N6 Delay Measurement Control Information update: replace entries, or clear on `stopAll`. -/
@[req "REQ-29244-7.4.4.3-027"]
def applyN6DelayUpdate (_current : List N6DelayMeasControlInfo) (upd : N6DelayMeasUpdate) :
    List N6DelayMeasControlInfo :=
  match upd with
  | .stopAll => []
  | .replace items => items

/-- Replace stored N6 delay measurement protocols when the IE is present. -/
@[req "REQ-29244-7.4.4.3-029"]
def applyN6ProtocolsReplace (current : List N6DelayProtocol)
    (incoming : Option (List N6DelayProtocol)) : List N6DelayProtocol :=
  match incoming with
  | none => current
  | some ps => ps

/-- Replace stored Operator Configurable UPF Capabilities when the IE is present (Update Request). -/
@[req "REQ-29244-7.4.4.3-032"]
def applyOpConfigCapsReplace (current : List OperatorUpfCapability)
    (incoming : Option (List OperatorUpfCapability)) : List OperatorUpfCapability :=
  match incoming with
  | none => current
  | some caps => caps

/-- Replace stored Operator Configurable UPF Capabilities when the IE is present (Update Response). -/
@[req "REQ-29244-7.4.4.4-010"]
def applyUpdateRespOpConfigCaps (current : List OperatorUpfCapability)
    (incoming : Option (List OperatorUpfCapability)) : List OperatorUpfCapability :=
  match incoming with
  | none => current
  | some caps => caps

/-- Apply all replacement/stop updates from an accepted Association Update Request. -/
def applyUpdateReqToStored (stored : AssocStoredInfo) (req : AssocUpdateRequest) :
    AssocStoredInfo :=
  let cd := match req.clockDriftUpdate with
    | none => stored.clockDrift
    | some u => applyClockDriftUpdate stored.clockDrift u
  let gq := match req.gtpuPathQosUpdate with
    | none => stored.gtpuPathQos
    | some u => applyGtpuPathQosUpdate stored.gtpuPathQos u
  let n6 := match req.n6DelayUpdate with
    | none => stored.n6DelayCtrl
    | some u => applyN6DelayUpdate stored.n6DelayCtrl u
  let usage := req.ueIpUsage.foldl (fun acc u => (collateUeIpUsage acc u).1) stored.ueIpUsage
  { clockDrift := cd
    gtpuPathQos := gq
    n6DelayCtrl := n6
    n6DelayProtocols := applyN6ProtocolsReplace stored.n6DelayProtocols req.n6DelayProtocols
    opConfigCaps := applyOpConfigCapsReplace stored.opConfigCaps req.opConfigCaps
    ueIpUsage := usage
    packetInspection := req.packetInspection.orElse (fun _ => stored.packetInspection) }

/-! ## Receiver decision functions -/

/-- Handle an incoming PFCP Association Setup Request.
Rejects with the cause corresponding to the first validation error (without
modifying node state), or accepts with `requestAccepted` and establishes the
association via `NodeProc.assocSetup`. -/
def recvAssocSetupRequest (state : PfcpNodeState) (stored : AssocStoredInfo)
    (senderCtx : SenderContext) (localCtx : SenderContext) (req : AssocSetupRequest) :
    PfcpNodeState × AssocStoredInfo × AssocSetupResponse :=
  let baseResp : AssocSetupResponse :=
    { nodeId := some state.nodeId
      recoveryTimestamp := some state.recoveryTimestamp }
  match checkAssocSetupReq senderCtx req with
  | .err e =>
    (state, stored, { baseResp with cause := some e.toCause })
  | .ok =>
    let peerId := req.nodeId.getD ""
    let peerRt := req.recoveryTimestamp.getD 0
    let peerPapfd := match req.upFeatures, req.cpFeatures with
      | some uf, _ => uf.base.papfd
      | none, some cf => cf.base.papfd
      | none, none => false
    let state' := assocSetup state peerId [] peerRt peerPapfd
    let stored' : AssocStoredInfo :=
      { stored with
        clockDrift := if req.clockDrift.isEmpty then stored.clockDrift else req.clockDrift
        gtpuPathQos := if req.gtpuPathQos.isEmpty then stored.gtpuPathQos else req.gtpuPathQos
        n6DelayCtrl := if req.n6DelayCtrl.isEmpty then stored.n6DelayCtrl else req.n6DelayCtrl
        n6DelayProtocols := applyN6ProtocolsReplace stored.n6DelayProtocols req.n6DelayProtocols
        opConfigCaps := if req.opConfigCaps.isEmpty then stored.opConfigCaps else req.opConfigCaps
        packetInspection := req.packetInspection.orElse (fun _ => stored.packetInspection) }
    let flags := buildAssocSetupRespFlags localCtx req.sessionRetention.isSome
    (state', stored', { baseResp with cause := some .requestAccepted, flags := flags })

/-- Handle an incoming PFCP Association Update Request.
Rejects invalid requests with the validation cause; rejects unassociated peers
with `noEstablishedPfcpAssoc`; otherwise applies updates and replies `requestAccepted`. -/
def recvAssocUpdateRequest (state : PfcpNodeState) (stored : AssocStoredInfo)
    (senderCtx : SenderContext) (req : AssocUpdateRequest) :
    PfcpNodeState × AssocStoredInfo × AssocUpdateResponse :=
  let baseResp : AssocUpdateResponse := { nodeId := some state.nodeId }
  match checkAssocUpdateReq senderCtx req with
  | .err e =>
    (state, stored, { baseResp with cause := some e.toCause })
  | .ok =>
    let peerId := req.nodeId.getD ""
    if !state.isAssociated peerId then
      (state, stored, { baseResp with cause := some .noEstablishedPfcpAssoc })
    else
      let newPapfd := match req.upFeatures, req.cpFeatures with
        | some uf, _ => some uf.base.papfd
        | none, some cf => some cf.base.papfd
        | none, none => none
      let state' := assocUpdate state peerId none newPapfd
      let stored' := applyUpdateReqToStored stored req
      (state', stored', { baseResp with cause := some .requestAccepted })

/-- Handle an incoming PFCP Association Release Request.
Rejects missing Node ID with `mandatoryIeMissing`; rejects unassociated peers
with `noEstablishedPfcpAssoc`; otherwise releases the association and replies
`requestAccepted`. -/
def recvAssocReleaseRequest (state : PfcpNodeState) (req : AssocReleaseRequest) :
    PfcpNodeState × AssocReleaseResponse :=
  let baseResp : AssocReleaseResponse := { nodeId := some state.nodeId }
  match checkAssocReleaseReq req with
  | .err e =>
    (state, { baseResp with cause := some e.toCause })
  | .ok =>
    let peerId := req.nodeId.getD ""
    if !state.isAssociated peerId then
      (state, { baseResp with cause := some .noEstablishedPfcpAssoc })
    else
      (assocRelease state peerId, { baseResp with cause := some .requestAccepted })

/-- Check an incoming PFCP protocol version and emit a Version Not Supported
Response if it exceeds the local node's highest supported version. -/
def checkVersionOrVns (reqVersion reqSeq localHighestVersion : Nat) :
    Option VersionNotSupportedResp :=
  if reqVersion > localHighestVersion then
    some (makeVersionNotSupported reqSeq localHighestVersion)
  else
    none

/-! ## Proved properties -/

/-- A Setup Request missing Node ID is rejected with `mandatoryIeMissing` and leaves state unchanged. -/
theorem assocSetupReq_missing_nodeId_rejected (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx lCtx : SenderContext) (req : AssocSetupRequest) (h : req.nodeId = none) :
    let (s', st', resp) := recvAssocSetupRequest state stored sCtx lCtx req
    s' = state ∧ st' = stored ∧ resp.cause = some .mandatoryIeMissing := by
  simp [recvAssocSetupRequest, checkAssocSetupReq, checkSetupReqNodeId, h, seqCheck,
    ValidationError.toCause]

/-- A Setup Request missing Recovery Time Stamp is rejected with `mandatoryIeMissing`. -/
theorem assocSetupReq_missing_recoveryTs_rejected (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx lCtx : SenderContext) (req : AssocSetupRequest) (nid : NodeId)
    (hn : req.nodeId = some nid) (hne : nid.isEmpty = false) (hr : req.recoveryTimestamp = none) :
    let (s', st', resp) := recvAssocSetupRequest state stored sCtx lCtx req
    s' = state ∧ st' = stored ∧ resp.cause = some .mandatoryIeMissing := by
  simp [recvAssocSetupRequest, checkAssocSetupReq, checkSetupReqNodeId,
    checkSetupReqRecoveryTs, presenceToCheck, checkPresence, hn, hne, hr, seqCheck,
    ValidationError.toCause]

/-- A Setup Response missing Node ID fails validation with `mandatoryIeMissing`. -/
theorem assocSetupResp_missing_nodeId_rejected (ctx : SenderContext) (resp : AssocSetupResponse)
    (h : resp.nodeId = none) :
    checkAssocSetupResp ctx resp = .err (.missingMandatory ieTypeNodeId) := by
  simp [checkAssocSetupResp, checkSetupRespNodeId, h, seqCheck]

/-- A Setup Response missing Cause fails validation with `mandatoryIeMissing`. -/
theorem assocSetupResp_missing_cause_rejected (ctx : SenderContext) (resp : AssocSetupResponse)
    (nid : NodeId) (hn : resp.nodeId = some nid) (hne : nid.isEmpty = false)
    (hc : resp.cause = none) :
    checkAssocSetupResp ctx resp = .err (.missingMandatory ieTypeCause) := by
  simp [checkAssocSetupResp, checkSetupRespNodeId, checkSetupRespCause, hn, hne, hc, seqCheck]

/-- A Setup Response missing Recovery Time Stamp fails validation with `mandatoryIeMissing`. -/
theorem assocSetupResp_missing_recoveryTs_rejected (ctx : SenderContext) (resp : AssocSetupResponse)
    (nid : NodeId) (c : CauseValue) (hn : resp.nodeId = some nid) (hne : nid.isEmpty = false)
    (hc : resp.cause = some c) (hc0 : c ≠ .other 0) (hr : resp.recoveryTimestamp = none) :
    checkAssocSetupResp ctx resp = .err (.missingMandatory ieTypeRecoveryTimeStamp) := by
  cases c <;> simp_all [checkAssocSetupResp, checkSetupRespNodeId, checkSetupRespCause,
    checkSetupRespRecoveryTs, presenceToCheck, checkPresence, seqCheck]

/-- An Update Request missing Node ID is rejected with `mandatoryIeMissing` and leaves state unchanged. -/
theorem assocUpdateReq_missing_nodeId_rejected (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx : SenderContext) (req : AssocUpdateRequest) (h : req.nodeId = none) :
    let (s', st', resp) := recvAssocUpdateRequest state stored sCtx req
    s' = state ∧ st' = stored ∧ resp.cause = some .mandatoryIeMissing := by
  simp [recvAssocUpdateRequest, checkAssocUpdateReq, checkUpdateReqNodeId, h, seqCheck,
    ValidationError.toCause]

/-- An Update Response missing Node ID fails validation with `mandatoryIeMissing`. -/
theorem assocUpdateResp_missing_nodeId_rejected (ctx : SenderContext) (resp : AssocUpdateResponse)
    (h : resp.nodeId = none) :
    checkAssocUpdateResp ctx resp = .err (.missingMandatory ieTypeNodeId) := by
  simp [checkAssocUpdateResp, checkUpdateRespNodeId, h, seqCheck]

/-- An Update Response missing Cause fails validation with `mandatoryIeMissing`. -/
theorem assocUpdateResp_missing_cause_rejected (ctx : SenderContext) (resp : AssocUpdateResponse)
    (nid : NodeId) (hn : resp.nodeId = some nid) (hne : nid.isEmpty = false)
    (hc : resp.cause = none) :
    checkAssocUpdateResp ctx resp = .err (.missingMandatory ieTypeCause) := by
  simp [checkAssocUpdateResp, checkUpdateRespNodeId, checkUpdateRespCause, hn, hne, hc, seqCheck]

/-- A Release Request missing Node ID is rejected with `mandatoryIeMissing` and leaves state unchanged. -/
theorem assocReleaseReq_missing_nodeId_rejected (state : PfcpNodeState) (req : AssocReleaseRequest)
    (h : req.nodeId = none) :
    let (s', resp) := recvAssocReleaseRequest state req
    s' = state ∧ resp.cause = some .mandatoryIeMissing := by
  simp [recvAssocReleaseRequest, checkAssocReleaseReq, h, ValidationError.toCause]

/-- A Release Response missing Node ID fails validation with `mandatoryIeMissing`. -/
theorem assocReleaseResp_missing_nodeId_rejected (resp : AssocReleaseResponse)
    (h : resp.nodeId = none) :
    checkAssocReleaseResp resp = .err (.missingMandatory ieTypeNodeId) := by
  simp [checkAssocReleaseResp, checkReleaseRespNodeId, h, seqCheck]

/-- A Release Response missing Cause fails validation with `mandatoryIeMissing`. -/
theorem assocReleaseResp_missing_cause_rejected (resp : AssocReleaseResponse)
    (nid : NodeId) (hn : resp.nodeId = some nid) (hne : nid.isEmpty = false)
    (hc : resp.cause = none) :
    checkAssocReleaseResp resp = .err (.missingMandatory ieTypeCause) := by
  simp [checkAssocReleaseResp, checkReleaseRespNodeId, checkReleaseRespCause, hn, hne, hc, seqCheck]

/-- A valid Setup Request is accepted with `requestAccepted` and establishes the association. -/
theorem assocSetupReq_valid_accepted (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx lCtx : SenderContext) (req : AssocSetupRequest) (peer : NodeId)
    (hval : checkAssocSetupReq sCtx req = .ok) (hn : req.nodeId = some peer) :
    let (s', _, resp) := recvAssocSetupRequest state stored sCtx lCtx req
    resp.cause = some .requestAccepted ∧ s'.isAssociated peer = true := by
  simp [recvAssocSetupRequest, hval, hn, assocSetup_establishes]

/-- A valid Update Request from an associated peer is accepted with `requestAccepted`. -/
theorem assocUpdateReq_valid_accepted (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx : SenderContext) (req : AssocUpdateRequest) (peer : NodeId)
    (hval : checkAssocUpdateReq sCtx req = .ok) (hn : req.nodeId = some peer)
    (hass : state.isAssociated peer = true) :
    let (_, _, resp) := recvAssocUpdateRequest state stored sCtx req
    resp.cause = some .requestAccepted := by
  simp [recvAssocUpdateRequest, hval, hn, hass]

/-- An Update Request from an unassociated peer is rejected with `noEstablishedPfcpAssoc`. -/
theorem assocUpdateReq_unassociated_rejected (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx : SenderContext) (req : AssocUpdateRequest) (peer : NodeId)
    (hval : checkAssocUpdateReq sCtx req = .ok) (hn : req.nodeId = some peer)
    (hno : state.isAssociated peer = false) :
    let (s', st', resp) := recvAssocUpdateRequest state stored sCtx req
    s' = state ∧ st' = stored ∧ resp.cause = some .noEstablishedPfcpAssoc := by
  simp [recvAssocUpdateRequest, hval, hn, hno]

/-- A valid Release Request from an associated peer is accepted and removes the association. -/
theorem assocReleaseReq_valid_accepted (state : PfcpNodeState) (req : AssocReleaseRequest)
    (peer : NodeId) (hval : checkAssocReleaseReq req = .ok) (hn : req.nodeId = some peer)
    (hass : state.isAssociated peer = true) (hnd : (state.associations.map Prod.fst).Nodup) :
    let (s', resp) := recvAssocReleaseRequest state req
    resp.cause = some .requestAccepted ∧ s'.isAssociated peer = false := by
  simp [recvAssocReleaseRequest, hval, hn, hass, assocRelease_removes _ _ hnd]

/-- A Release Request from an unassociated peer is rejected with `noEstablishedPfcpAssoc`. -/
theorem assocReleaseReq_unassociated_rejected (state : PfcpNodeState) (req : AssocReleaseRequest)
    (peer : NodeId) (hval : checkAssocReleaseReq req = .ok) (hn : req.nodeId = some peer)
    (hno : state.isAssociated peer = false) :
    let (s', resp) := recvAssocReleaseRequest state req
    s' = state ∧ resp.cause = some .noEstablishedPfcpAssoc := by
  simp [recvAssocReleaseRequest, hval, hn, hno]

/-- A rejected Setup Request never alters `PfcpNodeState` or `AssocStoredInfo`. -/
theorem assocSetupReq_rejected_preserves_state (state : PfcpNodeState) (stored : AssocStoredInfo)
    (sCtx lCtx : SenderContext) (req : AssocSetupRequest) (e : ValidationError)
    (herr : checkAssocSetupReq sCtx req = .err e) :
    let (s', st', resp) := recvAssocSetupRequest state stored sCtx lCtx req
    s' = state ∧ st' = stored ∧ resp.cause = some e.toCause := by
  simp [recvAssocSetupRequest, herr]

/-- Conditional UP Function Features missing on a UP sender triggers `conditionalIeMissing`. -/
theorem checkSetupReqUpFeatures_missing_conditional (ctx : SenderContext) (req : AssocSetupRequest)
    (hrole : ctx.role = .up) (hsup : ctx.upSupportsAnyFeature = true)
    (hsuff : ctx.hasSufficientInfo = true) (hnone : req.upFeatures = none) :
    checkSetupReqUpFeatures ctx req = .err (.missingConditional ieTypeUpFunctionFeatures) := by
  simp [checkSetupReqUpFeatures, hrole, hsup, hsuff, hnone, presenceToCheck, checkPresence]

/-- Conditional SMF Set ID missing when MPAS is advertised triggers `conditionalIeMissing`. -/
theorem checkSetupReqSmfSetId_mpas_missing (ctx : SenderContext) (req : AssocSetupRequest)
    (f : AssocCpFeatures) (hf : req.cpFeatures = some f) (hmpas : f.mpas = true)
    (hsuff : ctx.hasSufficientInfo = true) (hnone : req.smfSetId = none) :
    checkSetupReqSmfSetId ctx req = .err (.missingConditional ieTypeSmfSetId) := by
  simp [checkSetupReqSmfSetId, hf, hmpas, hsuff, hnone, presenceToCheck, checkPresence, seqCheck]

/-- Empty `SessionRetentionInfo` retains all existing PFCP sessions. -/
@[req "REQ-29244-7.4.4.1.1-031"]
theorem sessionRetention_empty_retains_all :
    resolveSessionRetention { cpEntityIpAddrs := [] } = .allSessions := rfl

/-- Null-length (stopAll) Clock Drift update clears all stored entries. -/
@[req "REQ-29244-7.4.4.3-015"]
theorem clockDriftUpdate_stopAll_clears (curr : List ClockDriftControlInfo) :
    applyClockDriftUpdate curr .stopAll = [] := rfl

/-- Null-length (stopAll) GTP-U Path QoS update clears all stored entries. -/
@[req "REQ-29244-7.4.4.3-022"]
theorem gtpuPathQosUpdate_stopAll_clears (curr : List GtpuPathQosControlInfo) :
    applyGtpuPathQosUpdate curr .stopAll = [] := rfl

/-- Null-length (stopAll) N6 Delay update clears all stored entries. -/
@[req "REQ-29244-7.4.4.3-027"]
theorem n6DelayUpdate_stopAll_clears (curr : List N6DelayMeasControlInfo) :
    applyN6DelayUpdate curr .stopAll = [] := rfl

/-- Non-empty `N6DelayProtocols` replaces the previously stored list. -/
theorem n6Protocols_replace_overwrites (curr next : List N6DelayProtocol) :
    applyN6ProtocolsReplace curr (some next) = next := rfl

/-- Non-empty `OpConfigCaps` replaces the previously stored list. -/
theorem opConfigCaps_replace_overwrites (curr next : List OperatorUpfCapability) :
    applyOpConfigCapsReplace curr (some next) = next := rfl

/-- A UE IP Address Usage Metric greater than 100 is rejected. -/
theorem ueIpUsage_rejects_over_100 (u : UeIpUsageInfo) (m : Nat)
    (hm : u.usageMetric = some m) (hgt : m > 100) :
    checkUeIpUsageMetric u = .err (.invalidValue ieTypeMetric) := by
  have hnot : ¬(m ≤ 100) := Nat.not_le_of_gt hgt
  simp [checkUeIpUsageMetric, hm, hnot]

/-- Collation ignores stale or duplicate sequence numbers for UE IP Address Usage Info. -/
theorem collateUeIpUsage_ignores_stale (table : List (UeIpUsageKey × UeIpUsageInfo))
    (ni : NetworkInstance) (prev inc : UeIpUsageInfo) (oldS newS : SeqNum)
    (hni : inc.networkInstance = some ni) (hnewS : inc.seqNum = some newS)
    (hold : assocLookup table (ni, inc.poolId) = some prev)
    (holdS : prev.seqNum = some oldS) (hle : newS ≤ oldS) :
    collateUeIpUsage table inc = (table, false) := by
  have hnot : ¬(newS > oldS) := Nat.not_lt_of_ge hle
  simp [collateUeIpUsage, hni, hnewS, hold, holdS, hnot]

/-- Collation updates and signals change when a strictly newer sequence number arrives. -/
theorem collateUeIpUsage_accepts_newer (table : List (UeIpUsageKey × UeIpUsageInfo))
    (ni : NetworkInstance) (prev inc : UeIpUsageInfo) (oldS newS : SeqNum)
    (hni : inc.networkInstance = some ni) (hnewS : inc.seqNum = some newS)
    (hold : assocLookup table (ni, inc.poolId) = some prev)
    (holdS : prev.seqNum = some oldS) (hgt : newS > oldS) :
    (collateUeIpUsage table inc).2 = true ∧
    assocLookup (collateUeIpUsage table inc).1 (ni, inc.poolId) = some inc := by
  simp [collateUeIpUsage, hni, hnewS, hold, holdS, hgt, assocLookup_set_self]

/-- Version Not Supported Response has an empty body and carries the highest supported version. -/
@[req "REQ-29244-7.4.4.7-001" "REQ-29244-7.4.4.7-002"]
theorem versionNotSupported_header_only (reqSeq highest : Nat) :
    let resp := makeVersionNotSupported reqSeq highest
    checkVersionNotSupportedBody resp = .ok ∧
    resp.body = [] ∧
    resp.supportedVersion = highest ∧
    resp.header.messageType = msgTypeVersionNotSupportedResp := by
  simp [makeVersionNotSupported, checkVersionNotSupportedBody]

/-- `PFCPASRsp-Flags` sets `PSREI` iff UP role, session retention requested,
existing association present, and sessions retained. -/
@[req "REQ-29244-7.4.4.2-013"]
theorem assocSetupResp_psrei_iff (ctx : SenderContext) (reqRet : Bool) :
    ((buildAssocSetupRespFlags ctx reqRet).map (·.psrei)).getD false =
      (ctx.role == .up && reqRet && ctx.existingAssoc && ctx.sessionsRetained) := by
  unfold buildAssocSetupRespFlags
  by_cases h1 : (ctx.role == .up && reqRet && ctx.existingAssoc && ctx.sessionsRetained) = true <;>
    by_cases h2 : (ctx.role == .up && ctx.configuredForIpups) = true <;>
    simp [h1, h2]

end FiveGLean.TS29244.AssocMsg
