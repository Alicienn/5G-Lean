/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.NodeProc

/-!
# TS 29.244 PFCP node-related message formats and validation

Computable message body structures, presence checks, receiver decision functions,
and formal proofs for PFCP node-related messages other than association
procedures:

- Clause 7.4.2: Heartbeat Request and Response
- Clause 7.4.3: PFCP PFD Management Request and Response
- Clause 7.4.5: PFCP Node Report Request and Response
- Clause 7.4.6: PFCP Session Set Deletion Request and Response

Reuses `Header` from `FiveGLean.TS29244.Header` and node/PFD helpers (`NodeId`,
`EntityAddr`, `AppId`, `RecoveryTimestamp`, `PfdEntry`, `AppPfds`,
`PfdMgmtRequest`, `assocLookup`, `assocSet`, `assocErase`,
`msgTypeHeartbeatReq`, `msgTypeHeartbeatResp`, `msgTypePfdMgmtReq`,
`msgTypePfdMgmtResp`) from `FiveGLean.TS29244.NodeProc`.
All declarations live in `FiveGLean.TS29244.NodeMsg` to avoid clashes with
sibling modules in `FiveGLean/TS29244/`.
-/

namespace FiveGLean.TS29244.NodeMsg

open FiveGLean.Spec
open FiveGLean.TS29244

/-! ## Message types, IE types, cause codes, interfaces, and roles -/

/-- PFCP Node Report Request message type (Table 7.3-1). -/
def msgTypeNodeReportReq : Nat := 12

/-- PFCP Node Report Response message type (Table 7.3-1). -/
def msgTypeNodeReportResp : Nat := 13

/-- PFCP Session Set Deletion Request message type (Table 7.3-1). -/
def msgTypeSessionSetDelReq : Nat := 14

/-- PFCP Session Set Deletion Response message type (Table 7.3-1). -/
def msgTypeSessionSetDelResp : Nat := 15

/-- IE type: Cause (clause 8.1.2 / 8.2.1). -/
def ieTypeCause : Nat := 19
/-- IE type: Network Instance (clause 8.1.2). -/
def ieTypeNetworkInstance : Nat := 22
/-- IE type: Application ID (clause 8.1.2). -/
def ieTypeApplicationId : Nat := 24
/-- IE type: Transport Level Marking / DSCP (clause 8.1.2). -/
def ieTypeTransportLevelMarking : Nat := 30
/-- IE type: Offending IE (clause 8.1.2). -/
def ieTypeOffendingIe : Nat := 40
/-- IE type: Application ID's PFDs (Table 7.4.3.1-2). -/
def ieTypeAppIdsPfds : Nat := 58
/-- IE type: PFD context (Table 7.4.3.1-3). -/
def ieTypePfdContext : Nat := 59
/-- IE type: Node ID (clause 8.1.2). -/
def ieTypeNodeId : Nat := 60
/-- IE type: PFD Contents (clause 8.1.2). -/
def ieTypePfdContents : Nat := 61
/-- IE type: FQ-CSID (clause 8.1.2). -/
def ieTypeFqCsid : Nat := 65
/-- IE type: Start Time (clause 8.1.2). -/
def ieTypeStartTime : Nat := 75
/-- IE type: Recovery Time Stamp (clause 8.1.2). -/
def ieTypeRecoveryTimeStamp : Nat := 96
/-- IE type: Node Report Type (clause 8.2.69). -/
def ieTypeNodeReportType : Nat := 101
/-- IE type: User Plane Path Failure Report (Table 7.4.5.1.2-1). -/
def ieTypeUserPlanePathFailureReport : Nat := 102
/-- IE type: Remote GTP-U Peer (clause 8.1.2). -/
def ieTypeRemoteGtpuPeer : Nat := 103
/-- IE type: Time Stamp (clause 8.1.2). -/
def ieTypeTimeStamp : Nat := 156
/-- IE type: APN/DNN (clause 8.1.2). -/
def ieTypeApnDnn : Nat := 159
/-- IE type: User Plane Path Recovery Report (Table 7.4.5.1.3-1). -/
def ieTypeUserPlanePathRecoveryReport : Nat := 187
/-- IE type: Source IP Address (clause 8.1.2). -/
def ieTypeSourceIpAddress : Nat := 192
/-- IE type: Clock Drift Report (Table 7.4.5.1.4-1). -/
def ieTypeClockDriftReport : Nat := 205
/-- IE type: Time Domain Number (clause 8.1.2). -/
def ieTypeTimeDomainNumber : Nat := 206
/-- IE type: Time Offset Measurement (clause 8.1.2). -/
def ieTypeTimeOffsetMeas : Nat := 209
/-- IE type: Cumulative rateRatio Measurement (clause 8.1.2). -/
def ieTypeCumulativeRateRatioMeas : Nat := 210
/-- IE type: Average Packet Delay (clause 8.1.2). -/
def ieTypeAveragePacketDelay : Nat := 234
/-- IE type: Minimum Packet Delay (clause 8.1.2). -/
def ieTypeMinimumPacketDelay : Nat := 235
/-- IE type: Maximum Packet Delay (clause 8.1.2). -/
def ieTypeMaximumPacketDelay : Nat := 236
/-- IE type: QoS Report Trigger (clause 8.1.2). -/
def ieTypeQosReportTrigger : Nat := 237
/-- IE type: GTP-U Path QoS Report (Table 7.4.5.1.5-1). -/
def ieTypeGtpuPathQosReport : Nat := 239
/-- IE type: QoS Information in GTP-U Path QoS Report (Table 7.4.5.1.6-1). -/
def ieTypeQosInformation : Nat := 240
/-- IE type: GTP-U Path Interface Type (clause 8.1.2). -/
def ieTypeGtpuPathInterfaceType : Nat := 241
/-- IE type: S-NSSAI (clause 8.1.2). -/
def ieTypeSNssai : Nat := 257
/-- IE type: Peer UP Restart Report (Table 7.4.5.1.7-1). -/
def ieTypePeerUpRestartReport : Nat := 315
/-- IE type: Vendor-Specific Node Report Type (clause 8.1.2). -/
def ieTypeVendorSpecificNodeReportType : Nat := 320
/-- IE type: N6 Delay Measurement Report (Table 7.4.5.1.8-1). -/
def ieTypeN6DelayMeasReport : Nat := 356
/-- IE type: N6 Delay Measurement Information (clause 8.1.2). -/
def ieTypeN6DelayMeasInfo : Nat := 357
/-- IE type: Measurement Endpoint Address (clause 8.1.2). -/
def ieTypeMeasEndpointAddress : Nat := 358
/-- IE type: Measurement Reporting Type (clause 8.1.2). -/
def ieTypeMeasReportingType : Nat := 375
/-- IE type: N6 Delay Measurement Failure Information (clause 8.1.2). -/
def ieTypeN6DelayMeasFailureInfo : Nat := 376
/-- IE type: Measurement Endpoint Port Number (clause 8.1.2). -/
def ieTypeMeasEndpointPortNumber : Nat := 379
/-- IE type: PFD Partial Failure Information (Table 7.4.3.2-2). -/
def ieTypePfdPartialFailureInfo : Nat := 397

/-- PFCP Cause values relevant to node-related messages (Table 8.2.1-1). -/
inductive CauseCode where
  /-- Request accepted (success) = 1. -/
  | requestAccepted
  /-- Request partially accepted = 3. -/
  | requestPartiallyAccepted
  /-- Request rejected (reason not specified) = 64. -/
  | requestRejected
  /-- Mandatory IE missing = 66. -/
  | mandatoryIeMissing
  /-- Conditional IE missing = 67. -/
  | conditionalIeMissing
  /-- Invalid length = 68. -/
  | invalidLength
  /-- Mandatory IE incorrect = 69. -/
  | mandatoryIeIncorrect
  /-- No established PFCP Association = 72. -/
  | noEstablishedPfcpAssociation
  /-- Service not supported = 76. -/
  | serviceNotSupported
  /-- PFD Contents Syntax Error = 90. -/
  | pfdContentsSyntaxError
  /-- PFD Contents Semantics Error = 91. -/
  | pfdContentsSemanticsError
  /-- PFD Application Id Unknown = 92. -/
  | pfdAppIdUnknown
  deriving DecidableEq, Repr

/-- Wire encoding of a `CauseCode` (Table 8.2.1-1). -/
def CauseCode.toNat : CauseCode → Nat
  | .requestAccepted => 1
  | .requestPartiallyAccepted => 3
  | .requestRejected => 64
  | .mandatoryIeMissing => 66
  | .conditionalIeMissing => 67
  | .invalidLength => 68
  | .mandatoryIeIncorrect => 69
  | .noEstablishedPfcpAssociation => 72
  | .serviceNotSupported => 76
  | .pfdContentsSyntaxError => 90
  | .pfdContentsSemanticsError => 91
  | .pfdAppIdUnknown => 92

/-- Whether a rejection cause indicates a missing or faulty mandatory or
conditional IE, requiring the Offending IE to be included in the response. -/
def CauseCode.requiresOffendingIe : CauseCode → Bool
  | .mandatoryIeMissing => true
  | .conditionalIeMissing => true
  | .invalidLength => true
  | .mandatoryIeIncorrect => true
  | _ => false

/-- PFCP reference points (Table 7.3-1). -/
inductive NodeMsgInterface where
  | sxa
  | sxb
  | sxc
  | n4
  | n4mb
  deriving DecidableEq, Repr

/-- Role of a PFCP node sending or receiving a node-related message. -/
inductive NodeRole where
  | cp
  | up
  deriving DecidableEq, Repr

/-- Validation outcome for a PFCP message body or grouped IE. -/
inductive CheckResult where
  | ok
  | err (cause : CauseCode) (offendingIe : Nat)
  deriving DecidableEq, Repr

/-- Check whether a `CheckResult` succeeded. -/
def CheckResult.isOk : CheckResult → Bool
  | .ok => true
  | .err _ _ => false

/-! ## Clause 7.4.2: Heartbeat Messages -/

/-- Heartbeat Request message body (Table 7.4.2.1-1).
`recoveryTimeStamp` is Mandatory (M); `sourceIpAddress` is Optional (O). -/
structure HeartbeatReqBody where
  /-- Recovery Time Stamp IE (M), entity start timestamp (TS 23.007 clause 19A). -/
  recoveryTimeStamp : Option RecoveryTimestamp
  /-- Source IP Address IE (O), optionally included when NAT is deployed. -/
  sourceIpAddress : Option EntityAddr := none
  deriving DecidableEq, Repr

/-- Heartbeat Response message body (Table 7.4.2.2-1).
`recoveryTimeStamp` is Mandatory (M). -/
structure HeartbeatRespBody where
  /-- Recovery Time Stamp IE (M), responder entity start timestamp (TS 23.007 clause 19A). -/
  recoveryTimeStamp : Option RecoveryTimestamp
  deriving DecidableEq, Repr

/-- Outcome of handling an incoming Heartbeat Request body. -/
inductive HeartbeatOutcome where
  | reply (resp : HeartbeatRespBody)
  | discard
  deriving DecidableEq, Repr

/-- Validate a Heartbeat Request body (Table 7.4.2.1-1).
Requires `recoveryTimeStamp`; `sourceIpAddress` is optional (may be present
when NAT is deployed). -/
def validateHeartbeatReq (req : HeartbeatReqBody) : CheckResult :=
  match req.recoveryTimeStamp with
  | none => .err .mandatoryIeMissing ieTypeRecoveryTimeStamp
  | some _ => .ok

/-- Validate a Heartbeat Response body (Table 7.4.2.2-1).
Requires `recoveryTimeStamp`. -/
def validateHeartbeatResp (resp : HeartbeatRespBody) : CheckResult :=
  match resp.recoveryTimeStamp with
  | none => .err .mandatoryIeMissing ieTypeRecoveryTimeStamp
  | some _ => .ok

/-- Receiver decision for an incoming Heartbeat Request body.
A request without `recoveryTimeStamp` is discarded: clause 7.6.6 excepts the Heartbeat Request from
the "Mandatory IE missing" response, and the Heartbeat Response has no Cause IE. Otherwise the
reply carries the local node's recovery timestamp. -/
def handleHeartbeatReq (localRecovery : RecoveryTimestamp) (req : HeartbeatReqBody) :
    HeartbeatOutcome :=
  match validateHeartbeatReq req with
  | .err _ _ => .discard
  | .ok => .reply { recoveryTimeStamp := some localRecovery }

/-- Convert a validated Heartbeat Request body and header to `NodeProc.HeartbeatRequest`. -/
def HeartbeatReqBody.toNodeProcReq (hdr : Header) (body : HeartbeatReqBody) :
    Option HeartbeatRequest :=
  body.recoveryTimeStamp.map fun rt => { header := hdr, recoveryTimestamp := rt }

/-- Convert a `NodeProc.HeartbeatResponse` to `HeartbeatRespBody`. -/
def HeartbeatRespBody.ofNodeProcResp (resp : HeartbeatResponse) : HeartbeatRespBody :=
  { recoveryTimeStamp := some resp.recoveryTimestamp }

/-! ## Clause 7.4.3: PFCP PFD Management -/

/-- PFD context grouped IE (IE Type 59, Table 7.4.3.1-3).
Contains one or more PFD Contents IEs. -/
structure PfdContextIE where
  /-- One or more PFD Contents IEs (M; multiple allowed for this PFD). -/
  pfdContents : List (List UInt8)
  deriving DecidableEq, Repr

/-- Application ID's PFDs grouped IE (IE Type 58, Table 7.4.3.1-2).
Contains a mandatory Application ID and zero or more PFD context IEs. -/
structure AppIdsPfdsIE where
  /-- Application ID IE (M). -/
  applicationId : Option AppId
  /-- PFD context IEs (C; absent deletes all stored PFDs for this Application ID). -/
  pfdContexts : List PfdContextIE := []
  deriving DecidableEq, Repr

/-- Check whether an `AppIdsPfdsIE` requests deletion of all PFDs for its
Application ID (PFD context IE absent). -/
def AppIdsPfdsIE.isDeleteApp (a : AppIdsPfdsIE) : Bool :=
  a.pfdContexts.isEmpty

/-- PFCP PFD Management Request message body (Table 7.4.3.1-1). -/
structure PfdMgmtReqBody where
  /-- Application ID's PFDs IEs (C; empty deletes all PFDs for all Application IDs). -/
  appIdsPfds : List AppIdsPfdsIE := []
  /-- Node ID IE (O), unique identifier of the sending node when present. -/
  nodeId : Option NodeId := none
  deriving DecidableEq, Repr

/-- Check whether a `PfdMgmtReqBody` requests deletion of all stored PFDs for
all Application IDs (Application ID's PFDs IE absent). -/
def PfdMgmtReqBody.isDeleteAll (req : PfdMgmtReqBody) : Bool :=
  req.appIdsPfds.isEmpty

/-- PFD Partial Failure Information grouped IE (IE Type 397, Table 7.4.3.2-2). -/
structure PfdPartialFailureInfoIE where
  /-- Application ID IE (M), failed Application ID. -/
  applicationId : Option AppId
  /-- Failure Cause IE (M), reason provisioning failed. -/
  failureCause : Option CauseCode
  deriving DecidableEq, Repr

/-- PFCP PFD Management Response message body (Table 7.4.3.2-1). -/
structure PfdMgmtRespBody where
  /-- Cause IE (M): acceptance, partial acceptance, or rejection. -/
  cause : Option CauseCode
  /-- Offending IE (C): present when rejection is due to missing/faulty IE. -/
  offendingIe : Option Nat := none
  /-- Node ID IE (O): unique identifier of the sending node when present. -/
  nodeId : Option NodeId := none
  /-- PFD Partial Failure Information IEs (C): present on partial acceptance. -/
  partialFailures : List PfdPartialFailureInfoIE := []
  deriving DecidableEq, Repr

/-- Check whether PFCP PFD Management is applicable on `iface` (Table 7.4.3.1-1). -/
def pfdMgmtInterfaceAllowed : NodeMsgInterface → Bool
  | .sxb | .sxc | .n4 => true
  | .sxa | .n4mb => false

/-- Validate a PFD context IE: at least one PFD Contents IE must be present. -/
@[req "REQ-29244-7.4.3.1-011"]
def validatePfdContext (ctx : PfdContextIE) : CheckResult :=
  match ctx.pfdContents with
  | [] => .err .mandatoryIeMissing ieTypePfdContents
  | _ :: _ => .ok

/-- Validate a list of PFD context IEs. -/
def validatePfdContexts : List PfdContextIE → CheckResult
  | [] => .ok
  | c :: rest =>
    match validatePfdContext c with
    | .err cause off => .err cause off
    | .ok => validatePfdContexts rest

/-- Validate an Application ID's PFDs IE: `applicationId` is mandatory and
every present PFD context must be valid. An empty `pfdContexts` list is valid
and requests deletion of all PFDs for that Application ID. -/
def validateAppIdsPfds (a : AppIdsPfdsIE) : CheckResult :=
  match a.applicationId with
  | none => .err .mandatoryIeMissing ieTypeApplicationId
  | some _ => validatePfdContexts a.pfdContexts

/-- Validate a list of Application ID's PFDs IEs. -/
def validateAppIdsPfdsList : List AppIdsPfdsIE → CheckResult
  | [] => .ok
  | a :: rest =>
    match validateAppIdsPfds a with
    | .err cause off => .err cause off
    | .ok => validateAppIdsPfdsList rest

/-- Validate a PFCP PFD Management Request body (Table 7.4.3.1-1).
An empty `appIdsPfds` list is valid and deletes all PFDs; an optional `nodeId`
when present must be non-empty. -/
@[req "REQ-29244-7.4.3.1-002"]
def validatePfdMgmtReq (req : PfdMgmtReqBody) : CheckResult :=
  match req.nodeId with
  | some "" => .err .mandatoryIeIncorrect ieTypeNodeId
  | _ => validateAppIdsPfdsList req.appIdsPfds

/-- Convert an `AppIdsPfdsIE` into `NodeProc.AppPfds` when `applicationId` is present. -/
def AppIdsPfdsIE.toAppPfds (a : AppIdsPfdsIE) : Option AppPfds :=
  a.applicationId.map fun aid =>
    let entries := a.pfdContexts.zipIdx.map fun (ctx, idx) =>
      ({ pfdId := s!"pfd-{idx}", content := ctx.pfdContents.flatten } : PfdEntry)
    { appId := aid, pfds := entries }

/-- Convert a validated `PfdMgmtReqBody` into `NodeProc.PfdMgmtRequest`. -/
def PfdMgmtReqBody.toNodeProcReq (req : PfdMgmtReqBody) : PfdMgmtRequest :=
  { appPfds := req.appIdsPfds.filterMap AppIdsPfdsIE.toAppPfds }

/-- Apply one `AppIdsPfdsIE` to a PFD table: delete the entry when
`pfdContexts` is empty, otherwise store the provisioned PFD entries. -/
@[req "REQ-29244-7.4.3.1-009"]
def applyAppIdsPfdsEntry (table : List (AppId × List PfdEntry)) (a : AppIdsPfdsIE) :
    List (AppId × List PfdEntry) :=
  match a.applicationId with
  | none => table
  | some aid =>
    if a.pfdContexts.isEmpty then
      assocErase table aid
    else
      let entries := a.pfdContexts.zipIdx.map fun (ctx, idx) =>
        ({ pfdId := s!"pfd-{idx}", content := ctx.pfdContents.flatten } : PfdEntry)
      assocSet table aid entries

/-- Apply a list of `AppIdsPfdsIE` entries to a PFD table. -/
def applyAppIdsPfdsList (table : List (AppId × List PfdEntry)) :
    List AppIdsPfdsIE → List (AppId × List PfdEntry)
  | [] => table
  | a :: rest => applyAppIdsPfdsList (applyAppIdsPfdsEntry table a) rest

/-- The PFD Management Request with its optional Node ID treated as absent when it is invalid
(clause 7.6.8). -/
def discardInvalidPfdMgmtReq (req : PfdMgmtReqBody) : PfdMgmtReqBody :=
  { req with nodeId := req.nodeId.filter (· != "") }

/-- Receiver decision for an incoming PFCP PFD Management Request.
- Silently discards a request on an interface for which it is not defined (clause 7.6.5).
- Ignores an invalid Node ID, which is optional (clause 7.6.8).
- Rejects on missing/invalid IEs leaving `table` unchanged.
- Clears all stored PFDs when `appIdsPfds` is empty.
- Deletes PFDs for an Application ID when its `pfdContexts` list is empty.
- Partitions valid vs failed entries using `checkApp`: with mutual PAPFD
  support and at least one valid entry, applies the valid entries and replies
  `requestPartiallyAccepted` with `PfdPartialFailureInfoIE` entries; otherwise
  leaves `table` unchanged and replies with the first failure cause. -/
@[req "REQ-29244-7.4.3.1-003" "REQ-29244-7.4.3.2-001"
  "REQ-29244-7.4.3.2-002" "REQ-29244-7.4.3.2-004"]
def handlePfdMgmtReq (localNodeId : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry))
    (upSupportsPapfd cpSupportsPapfd : Bool)
    (checkApp : AppIdsPfdsIE → Option CauseCode)
    (req : PfdMgmtReqBody) :
    List (AppId × List PfdEntry) × Option PfdMgmtRespBody :=
  if !pfdMgmtInterfaceAllowed iface then
    (table, none)
  else
    match validatePfdMgmtReq (discardInvalidPfdMgmtReq req) with
    | .err cause off =>
      (table, some { cause := some cause, offendingIe := some off, nodeId := some localNodeId })
    | .ok =>
      match req.appIdsPfds with
      | [] =>
        ([], some { cause := some .requestAccepted, nodeId := some localNodeId })
      | entries =>
        let valid := entries.filter (fun a => (checkApp a).isNone)
        let failures := entries.filterMap fun a =>
          (checkApp a).map fun c =>
            ({ applicationId := a.applicationId, failureCause := some c } :
              PfdPartialFailureInfoIE)
        match failures with
        | [] =>
          (applyAppIdsPfdsList table entries,
            some { cause := some .requestAccepted, nodeId := some localNodeId })
        | firstFail :: _ =>
          if upSupportsPapfd && cpSupportsPapfd && !valid.isEmpty then
            (applyAppIdsPfdsList table valid,
              some { cause := some .requestPartiallyAccepted,
                     nodeId := some localNodeId,
                     partialFailures := failures })
          else
            (table,
              some { cause := firstFail.failureCause,
                     nodeId := some localNodeId })

/-- Validate a PFD Partial Failure Information IE (Table 7.4.3.2-2). -/
def validatePfdPartialFailureInfo (info : PfdPartialFailureInfoIE) : CheckResult :=
  match info.applicationId with
  | none => .err .mandatoryIeMissing ieTypeApplicationId
  | some _ =>
    match info.failureCause with
    | none => .err .mandatoryIeMissing ieTypeCause
    | some _ => .ok

/-- Validate a list of PFD Partial Failure Information IEs. -/
def validatePfdPartialFailureInfos : List PfdPartialFailureInfoIE → CheckResult
  | [] => .ok
  | i :: rest =>
    match validatePfdPartialFailureInfo i with
    | .err cause off => .err cause off
    | .ok => validatePfdPartialFailureInfos rest

/-- Validate a PFCP PFD Management Response body (Table 7.4.3.2-1). Its Node ID is optional, so an
invalid value of it is ignored (clause 7.6.8). -/
def validatePfdMgmtResp (resp : PfdMgmtRespBody) : CheckResult :=
  match resp.cause with
  | none => .err .mandatoryIeMissing ieTypeCause
  | some c =>
    if c.requiresOffendingIe && resp.offendingIe.isNone then
      .err .conditionalIeMissing ieTypeOffendingIe
    else if c == .requestPartiallyAccepted && resp.partialFailures.isEmpty then
      .err .conditionalIeMissing ieTypePfdPartialFailureInfo
    else
      validatePfdPartialFailureInfos resp.partialFailures

/-! ## Clause 7.4.5: PFCP Node Report Procedure -/

/-- Node Report Type flags (clause 8.2.69, IE Type 101). -/
structure NodeReportType where
  /-- Bit 1 (UPFR): User Plane Path Failure Report. -/
  upfr : Bool := false
  /-- Bit 2 (UPRR): User Plane Path Recovery Report. -/
  uprr : Bool := false
  /-- Bit 3 (CKDR): Clock Drift Report. -/
  ckdr : Bool := false
  /-- Bit 4 (GPQR): GTP-U Path QoS Report. -/
  gpqr : Bool := false
  /-- Bit 5 (PURR): Peer GTP-U entity Restart Report. -/
  purr : Bool := false
  /-- Bit 6 (VSR): Vendor-Specific Report. -/
  vsr : Bool := false
  /-- Bit 7 (N6DR): N6 Delay Measurement Report. -/
  n6dr : Bool := false
  deriving DecidableEq, Repr

/-- At least one bit in Node Report Type shall be set to 1 (clause 8.2.69). -/
def NodeReportType.hasAnyBit (t : NodeReportType) : Bool :=
  t.upfr || t.uprr || t.ckdr || t.gpqr || t.purr || t.vsr || t.n6dr

/-- Remote GTP-U Peer IE (IE Type 103). -/
structure RemoteGtpuPeerIE where
  /-- IP address of the remote GTP-U peer (mandatory inside Remote GTP-U Peer). -/
  ipAddress : Option EntityAddr
  /-- Optional Network Instance used towards the remote GTP-U peer. -/
  networkInstance : Option String := none
  deriving DecidableEq, Repr

/-- Validate a Remote GTP-U Peer IE. -/
def validateRemoteGtpuPeer (p : RemoteGtpuPeerIE) : CheckResult :=
  match p.ipAddress with
  | none => .err .mandatoryIeMissing ieTypeRemoteGtpuPeer
  | some "" => .err .mandatoryIeIncorrect ieTypeRemoteGtpuPeer
  | some _ => .ok

/-- Validate a non-empty list of Remote GTP-U Peer IEs. -/
def validateRemoteGtpuPeers : List RemoteGtpuPeerIE → CheckResult
  | [] => .ok
  | p :: rest =>
    match validateRemoteGtpuPeer p with
    | .err cause off => .err cause off
    | .ok => validateRemoteGtpuPeers rest

/-- User Plane Path Failure Report grouped IE (IE Type 102, Table 7.4.5.1.2-1). -/
structure UserPlanePathFailureReportIE where
  /-- Remote GTP-U Peer IEs (M; multiple allowed). -/
  remoteGtpuPeers : List RemoteGtpuPeerIE
  deriving DecidableEq, Repr

/-- Validate a User Plane Path Failure Report IE. -/
@[req "REQ-29244-7.4.5.1.2-001" "REQ-29244-7.4.5.1.2-002"]
def validatePathFailureReport (r : UserPlanePathFailureReportIE) : CheckResult :=
  match r.remoteGtpuPeers with
  | [] => .err .mandatoryIeMissing ieTypeRemoteGtpuPeer
  | _ :: _ => validateRemoteGtpuPeers r.remoteGtpuPeers

/-- User Plane Path Recovery Report grouped IE (IE Type 187, Table 7.4.5.1.3-1). -/
structure UserPlanePathRecoveryReportIE where
  /-- Remote GTP-U Peer IEs (M; multiple allowed). -/
  remoteGtpuPeers : List RemoteGtpuPeerIE
  deriving DecidableEq, Repr

/-- Validate a User Plane Path Recovery Report IE. -/
@[req "REQ-29244-7.4.5.1.3-002"]
def validatePathRecoveryReport (r : UserPlanePathRecoveryReportIE) : CheckResult :=
  match r.remoteGtpuPeers with
  | [] => .err .mandatoryIeMissing ieTypeRemoteGtpuPeer
  | _ :: _ => validateRemoteGtpuPeers r.remoteGtpuPeers

/-- Availability flags for conditional IEs in Clock Drift Report (Table 7.4.5.1.4-1). -/
structure ClockDriftAvail where
  /-- Whether Network Instance is available. -/
  networkInstanceAvail : Bool := false
  /-- Whether APN/DNN is available. -/
  apnDnnAvail : Bool := false
  /-- Whether S-NSSAI is available. -/
  sNssaiAvail : Bool := false
  deriving DecidableEq, Repr

/-- Clock Drift Report grouped IE (IE Type 205, Table 7.4.5.1.4-1). -/
structure ClockDriftReportIE where
  /-- Time Domain Number IE (M). -/
  timeDomainNumber : Option Nat
  /-- Time Offset Measurement IE (O). -/
  timeOffsetMeas : Option Int := none
  /-- Cumulative rateRatio Measurement IE (O). -/
  cumulativeRateRatioMeas : Option Int := none
  /-- Time Stamp IE (O). -/
  timeStamp : Option RecoveryTimestamp := none
  /-- Network Instance IE (C, when available). -/
  networkInstance : Option String := none
  /-- APN/DNN IE (C, when available). -/
  apnDnn : Option String := none
  /-- S-NSSAI IE (C, when available). -/
  sNssai : Option String := none
  deriving DecidableEq, Repr

/-- Validate a Clock Drift Report IE against availability of its conditional IEs. -/
@[req "REQ-29244-7.4.5.1.4-005" "REQ-29244-7.4.5.1.4-006" "REQ-29244-7.4.5.1.4-007"]
def validateClockDriftReport (avail : ClockDriftAvail) (r : ClockDriftReportIE) : CheckResult :=
  match r.timeDomainNumber with
  | none => .err .mandatoryIeMissing ieTypeTimeDomainNumber
  | some _ =>
    if avail.networkInstanceAvail && r.networkInstance.isNone then
      .err .conditionalIeMissing ieTypeNetworkInstance
    else if avail.apnDnnAvail && r.apnDnn.isNone then
      .err .conditionalIeMissing ieTypeApnDnn
    else if avail.sNssaiAvail && r.sNssai.isNone then
      .err .conditionalIeMissing ieTypeSNssai
    else
      .ok

/-- Validate a list of Clock Drift Report IEs. -/
def validateClockDriftReports (avail : ClockDriftAvail) : List ClockDriftReportIE → CheckResult
  | [] => .ok
  | r :: rest =>
    match validateClockDriftReport avail r with
    | .err cause off => .err cause off
    | .ok => validateClockDriftReports avail rest

/-- Availability flags for conditional IEs in QoS Information (Table 7.4.5.1.6-1). -/
structure QosInfoAvail where
  /-- Whether Minimum Packet Delay is available. -/
  minDelayAvail : Bool := false
  /-- Whether Maximum Packet Delay is available. -/
  maxDelayAvail : Bool := false
  /-- Whether DSCP is available. -/
  dscpAvail : Bool := false
  deriving DecidableEq, Repr

/-- QoS Information grouped IE inside GTP-U Path QoS Report (IE Type 240, Table 7.4.5.1.6-1). -/
structure QosInfoIE where
  /-- Average Packet Delay IE (M). -/
  averagePacketDelay : Option Nat
  /-- Minimum Packet Delay IE (C, if available). -/
  minimumPacketDelay : Option Nat := none
  /-- Maximum Packet Delay IE (C, if available). -/
  maximumPacketDelay : Option Nat := none
  /-- DSCP / Transport Level Marking IE (C, if available; 6-bit value < 64). -/
  dscp : Option Nat := none
  deriving DecidableEq, Repr

/-- Validate a DSCP value when present (must fit in 6 bits, `< 64`). -/
def validateDscpValue (d : Option Nat) : CheckResult :=
  match d with
  | none => .ok
  | some v => if v < 64 then .ok else .err .mandatoryIeIncorrect ieTypeTransportLevelMarking

/-- Validate a QoS Information IE (Table 7.4.5.1.6-1). -/
@[req "REQ-29244-7.4.5.1.6-002" "REQ-29244-7.4.5.1.6-003" "REQ-29244-7.4.5.1.6-004"]
def validateQosInfo (avail : QosInfoAvail) (q : QosInfoIE) : CheckResult :=
  match q.averagePacketDelay with
  | none => .err .mandatoryIeMissing ieTypeAveragePacketDelay
  | some _ =>
    if avail.minDelayAvail && q.minimumPacketDelay.isNone then
      .err .conditionalIeMissing ieTypeMinimumPacketDelay
    else if avail.maxDelayAvail && q.maximumPacketDelay.isNone then
      .err .conditionalIeMissing ieTypeMaximumPacketDelay
    else if avail.dscpAvail && q.dscp.isNone then
      .err .conditionalIeMissing ieTypeTransportLevelMarking
    else
      validateDscpValue q.dscp

/-- Validate a list of QoS Information IEs. -/
def validateQosInfoList (avail : QosInfoAvail) : List QosInfoIE → CheckResult
  | [] => .ok
  | q :: rest =>
    match validateQosInfo avail q with
    | .err cause off => .err cause off
    | .ok => validateQosInfoList avail rest

/-- Availability flags for conditional IEs in GTP-U Path QoS Report (Table 7.4.5.1.5-1). -/
structure GtpuPathQosAvail where
  /-- Whether GTP-U Path Interface Type is available. -/
  interfaceTypeAvail : Bool := false
  /-- Whether Start Time is required. -/
  startTimeRequired : Bool := false
  /-- Conditional IE availability for nested QoS Information IEs. -/
  qosInfoAvail : QosInfoAvail := {}
  deriving DecidableEq, Repr

/-- GTP-U Path QoS Report grouped IE (IE Type 239, Table 7.4.5.1.5-1). -/
structure GtpuPathQosReportIE where
  /-- Remote GTP-U Peer IE (M; IP address plus optional network instance). -/
  remoteGtpuPeer : Option RemoteGtpuPeerIE
  /-- GTP-U Path Interface Type IE (C, if available). -/
  gtpuPathInterfaceType : Option Nat := none
  /-- QoS Report Trigger IE (M). -/
  qosReportTrigger : Option Nat
  /-- Time Stamp IE (M), timestamp when collection was generated. -/
  timeStamp : Option RecoveryTimestamp
  /-- Start Time IE (C), timestamp when collection was started. -/
  startTime : Option RecoveryTimestamp := none
  /-- QoS Information IEs (M; multiple allowed). -/
  qosInfo : List QosInfoIE
  deriving DecidableEq, Repr

/-- Validate a GTP-U Path QoS Report IE (Table 7.4.5.1.5-1). -/
@[req "REQ-29244-7.4.5.1.5-008" "REQ-29244-7.4.5.1.5-002"]
def validateGtpuPathQosReport (avail : GtpuPathQosAvail) (r : GtpuPathQosReportIE) : CheckResult :=
  match r.remoteGtpuPeer with
  | none => .err .mandatoryIeMissing ieTypeRemoteGtpuPeer
  | some peer =>
    match validateRemoteGtpuPeer peer with
    | .err cause off => .err cause off
    | .ok =>
      if avail.interfaceTypeAvail && r.gtpuPathInterfaceType.isNone then
        .err .conditionalIeMissing ieTypeGtpuPathInterfaceType
      else
        match r.qosReportTrigger with
        | none => .err .mandatoryIeMissing ieTypeQosReportTrigger
        | some _ =>
          match r.timeStamp with
          | none => .err .mandatoryIeMissing ieTypeTimeStamp
          | some _ =>
            if avail.startTimeRequired && r.startTime.isNone then
              .err .conditionalIeMissing ieTypeStartTime
            else
              match r.qosInfo with
              | [] => .err .mandatoryIeMissing ieTypeQosInformation
              | _ :: _ => validateQosInfoList avail.qosInfoAvail r.qosInfo

/-- Validate a list of GTP-U Path QoS Report IEs. -/
def validateGtpuPathQosReports (avail : GtpuPathQosAvail) :
    List GtpuPathQosReportIE → CheckResult
  | [] => .ok
  | r :: rest =>
    match validateGtpuPathQosReport avail r with
    | .err cause off => .err cause off
    | .ok => validateGtpuPathQosReports avail rest

/-- Peer UP Restart Report grouped IE (IE Type 315, Table 7.4.5.1.7-1). -/
structure PeerUpRestartReportIE where
  /-- Remote GTP-U Peer IEs (M; multiple allowed). -/
  remoteGtpuPeers : List RemoteGtpuPeerIE
  deriving DecidableEq, Repr

/-- Validate a Peer UP Restart Report IE. -/
@[req "REQ-29244-7.4.5.1.7-001" "REQ-29244-7.4.5.1.7-002"]
def validatePeerUpRestartReport (r : PeerUpRestartReportIE) : CheckResult :=
  match r.remoteGtpuPeers with
  | [] => .err .mandatoryIeMissing ieTypeRemoteGtpuPeer
  | _ :: _ => validateRemoteGtpuPeers r.remoteGtpuPeers

/-- Measurement Reporting Type values for N6 Delay Measurement Report (Table 7.4.5.1.8-1). -/
inductive MeasReportingType where
  | periodic
  | eventTriggered
  | immediate
  deriving DecidableEq, Repr

/-- Context flags for conditional IEs in N6 Delay Measurement Report (Table 7.4.5.1.8-1). -/
structure N6DelayMeasCtx where
  /-- Whether Start Time is required. -/
  startTimeRequired : Bool := false
  /-- True if N6 delay measurements are being reported; false if they cannot be performed. -/
  measurementSucceeded : Bool := true
  deriving DecidableEq, Repr

/-- N6 Delay Measurement Report grouped IE (IE Type 356, Table 7.4.5.1.8-1). -/
structure N6DelayMeasReportIE where
  /-- Measurement EndPoint Address IE (M). -/
  endpointAddress : Option EntityAddr
  /-- Network Instance IE (M). -/
  networkInstance : Option String
  /-- Measurement Reporting Type IE (M). -/
  reportingType : Option MeasReportingType
  /-- Time Stamp IE (M), timestamp when collection was generated. -/
  timeStamp : Option RecoveryTimestamp
  /-- Start Time IE (C), timestamp when collection was started. -/
  startTime : Option RecoveryTimestamp := none
  /-- N6 Delay Measurement Information IE (C, when measurements are reported). -/
  measurementInfo : Option (List UInt8) := none
  /-- N6 Delay Measurement Failure Information IE (C, when measurements fail). -/
  failureInfo : Option (List UInt8) := none
  /-- Measurement EndPoint Port Number IE (O, 16-bit port number < 65536). -/
  endpointPort : Option Nat := none
  deriving DecidableEq, Repr

/-- Validate an N6 Delay Measurement Report IE (Table 7.4.5.1.8-1). -/
@[req "REQ-29244-7.4.5.1.8-006" "REQ-29244-7.4.5.1.8-008" "REQ-29244-7.4.5.1.8-001"]
def validateN6DelayMeasReport (ctx : N6DelayMeasCtx) (r : N6DelayMeasReportIE) : CheckResult :=
  match r.endpointAddress with
  | none => .err .mandatoryIeMissing ieTypeMeasEndpointAddress
  | some "" => .err .mandatoryIeIncorrect ieTypeMeasEndpointAddress
  | some _ =>
    match r.networkInstance with
    | none => .err .mandatoryIeMissing ieTypeNetworkInstance
    | some _ =>
      match r.reportingType with
      | none => .err .mandatoryIeMissing ieTypeMeasReportingType
      | some _ =>
        match r.timeStamp with
        | none => .err .mandatoryIeMissing ieTypeTimeStamp
        | some _ =>
          if ctx.startTimeRequired && r.startTime.isNone then
            .err .conditionalIeMissing ieTypeStartTime
          else if ctx.measurementSucceeded && r.measurementInfo.isNone then
            .err .conditionalIeMissing ieTypeN6DelayMeasInfo
          else if !ctx.measurementSucceeded && r.failureInfo.isNone then
            .err .conditionalIeMissing ieTypeN6DelayMeasFailureInfo
          else
            match r.endpointPort with
            | some p =>
              if p < 65536 then .ok
              else .err .mandatoryIeIncorrect ieTypeMeasEndpointPortNumber
            | none => .ok

/-- Check presence of measurement/failure payloads inside an N6 Delay Measurement Report. -/
def n6DelayMeasPayloadPresent (r : N6DelayMeasReportIE) : Bool :=
  r.measurementInfo.isSome || r.failureInfo.isSome

/-- Validate a list of N6 Delay Measurement Report IEs. -/
def validateN6DelayMeasReports (ctx : N6DelayMeasCtx) : List N6DelayMeasReportIE → CheckResult
  | [] => .ok
  | r :: rest =>
    match validateN6DelayMeasReport ctx r with
    | .err cause off => .err cause off
    | .ok => validateN6DelayMeasReports ctx rest

/-- Context parameters for validating conditional IEs inside PFCP Node Report Request. -/
structure NodeReportCtx where
  clockDriftAvail : ClockDriftAvail := {}
  gtpuPathQosAvail : GtpuPathQosAvail := {}
  n6DelayMeasCtx : N6DelayMeasCtx := {}
  deriving DecidableEq, Repr

/-- PFCP Node Report Request message body (Table 7.4.5.1.1-1). -/
structure NodeReportReqBody where
  /-- Node ID IE (M), unique identifier of the sending node. -/
  nodeId : Option NodeId
  /-- Node Report Type IE (M). -/
  nodeReportType : Option NodeReportType
  /-- Vendor-Specific Node Report Type IE (C, when VSR bit is set). -/
  vendorSpecificNodeReportType : Option Nat := none
  /-- User Plane Path Failure Report IE (C, when UPFR bit is set). -/
  userPlanePathFailureReport : Option UserPlanePathFailureReportIE := none
  /-- User Plane Path Recovery Report IE (C, when UPRR bit is set). -/
  userPlanePathRecoveryReport : Option UserPlanePathRecoveryReportIE := none
  /-- Clock Drift Report IEs (C, when CKDR bit is set; multiple allowed). -/
  clockDriftReports : List ClockDriftReportIE := []
  /-- GTP-U Path QoS Report IEs (C, when GPQR bit is set; multiple allowed). -/
  gtpuPathQosReports : List GtpuPathQosReportIE := []
  /-- Peer UP Restart Report IE (C, when PURR bit is set). -/
  peerUpRestartReport : Option PeerUpRestartReportIE := none
  /-- N6 Delay Measurement Report IEs (C, when N6DR bit is set; multiple allowed). -/
  n6DelayMeasReports : List N6DelayMeasReportIE := []
  deriving DecidableEq, Repr

/-- PFCP Node Report Response message body (Table 7.4.5.2.1-1). -/
structure NodeReportRespBody where
  /-- Node ID IE (M), unique identifier of the sending node. -/
  nodeId : Option NodeId
  /-- Cause IE (M), acceptance or rejection of the request. -/
  cause : Option CauseCode
  /-- Offending IE (C), included if rejection is due to missing or faulty IE. -/
  offendingIe : Option Nat := none
  deriving DecidableEq, Repr

/-- Check allowed direction for PFCP Node Report Request (UP to CP over all 5 interfaces). -/
def nodeReportReqDirectionAllowed (_iface : NodeMsgInterface)
    (sender receiver : NodeRole) : Bool :=
  sender == .up && receiver == .cp

/-- Check allowed direction for PFCP Node Report Response (CP to UP over all 5 interfaces). -/
def nodeReportRespDirectionAllowed (_iface : NodeMsgInterface)
    (sender receiver : NodeRole) : Bool :=
  sender == .cp && receiver == .up

/-- Check the conditional presence of Vendor-Specific, Path Failure, Path Recovery,
and Peer UP Restart reports against `nodeReportType`. -/
@[req "REQ-29244-7.4.5.1.1-004" "REQ-29244-7.4.5.1.1-006"
  "REQ-29244-7.4.5.1.1-007" "REQ-29244-7.4.5.1.1-012"]
def checkNodeReportSingleConds (t : NodeReportType) (req : NodeReportReqBody) : CheckResult :=
  if t.vsr && req.vendorSpecificNodeReportType.isNone then
    .err .conditionalIeMissing ieTypeVendorSpecificNodeReportType
  else if t.upfr && req.userPlanePathFailureReport.isNone then
    .err .conditionalIeMissing ieTypeUserPlanePathFailureReport
  else if t.uprr && req.userPlanePathRecoveryReport.isNone then
    .err .conditionalIeMissing ieTypeUserPlanePathRecoveryReport
  else if t.purr && req.peerUpRestartReport.isNone then
    .err .conditionalIeMissing ieTypePeerUpRestartReport
  else
    .ok

/-- Check the conditional presence of repeatable Clock Drift, GTP-U Path QoS,
and N6 Delay Measurement reports against `nodeReportType`. -/
@[req "REQ-29244-7.4.5.1.1-008" "REQ-29244-7.4.5.1.1-010"
  "REQ-29244-7.4.5.1.1-013"]
def checkNodeReportListConds (t : NodeReportType) (req : NodeReportReqBody) : CheckResult :=
  if t.ckdr && req.clockDriftReports.isEmpty then
    .err .conditionalIeMissing ieTypeClockDriftReport
  else if t.gpqr && req.gtpuPathQosReports.isEmpty then
    .err .conditionalIeMissing ieTypeGtpuPathQosReport
  else if t.n6dr && req.n6DelayMeasReports.isEmpty then
    .err .conditionalIeMissing ieTypeN6DelayMeasReport
  else
    .ok

/-- Validate nested report payloads present in a Node Report Request. -/
@[req "REQ-29244-7.4.5.1.1-009" "REQ-29244-7.4.5.1.1-011" "REQ-29244-7.4.5.1.1-014"]
def validateNodeReportPayloads (ctx : NodeReportCtx) (req : NodeReportReqBody) : CheckResult :=
  let r1 : CheckResult := match req.userPlanePathFailureReport with
    | none => .ok
    | some r => validatePathFailureReport r
  match r1 with
  | .err cause off => .err cause off
  | .ok =>
    let r2 : CheckResult := match req.userPlanePathRecoveryReport with
      | none => .ok
      | some r => validatePathRecoveryReport r
    match r2 with
    | .err cause off => .err cause off
    | .ok =>
      match validateClockDriftReports ctx.clockDriftAvail req.clockDriftReports with
      | .err cause off => .err cause off
      | .ok =>
        match validateGtpuPathQosReports ctx.gtpuPathQosAvail req.gtpuPathQosReports with
        | .err cause off => .err cause off
        | .ok =>
          let r5 : CheckResult := match req.peerUpRestartReport with
            | none => .ok
            | some r => validatePeerUpRestartReport r
          match r5 with
          | .err cause off => .err cause off
          | .ok => validateN6DelayMeasReports ctx.n6DelayMeasCtx req.n6DelayMeasReports

/-- Validate a PFCP Node Report Request body (Table 7.4.5.1.1-1). -/
@[req "REQ-29244-7.4.5.1.1-003"]
def validateNodeReportReq (ctx : NodeReportCtx) (req : NodeReportReqBody) : CheckResult :=
  match req.nodeId with
  | none => .err .mandatoryIeMissing ieTypeNodeId
  | some "" => .err .mandatoryIeIncorrect ieTypeNodeId
  | some _ =>
    match req.nodeReportType with
    | none => .err .mandatoryIeMissing ieTypeNodeReportType
    | some t =>
      if !t.hasAnyBit then
        .err .mandatoryIeIncorrect ieTypeNodeReportType
      else
        match checkNodeReportSingleConds t req with
        | .err cause off => .err cause off
        | .ok =>
          match checkNodeReportListConds t req with
          | .err cause off => .err cause off
          | .ok => validateNodeReportPayloads ctx req

/-- Receiver decision for an incoming PFCP Node Report Request: none when the request comes in the
wrong direction, which is silently discarded (clause 7.6.5). -/
@[req "REQ-29244-7.4.5.2.1-002" "REQ-29244-7.4.5.2.1-003" "REQ-29244-7.4.5.2.1-004"]
def handleNodeReportReq (localNodeId : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (ctx : NodeReportCtx)
    (req : NodeReportReqBody) : Option NodeReportRespBody :=
  if !nodeReportReqDirectionAllowed iface sender receiver then
    none
  else
    match validateNodeReportReq ctx req with
    | .err cause off =>
      some { nodeId := some localNodeId, cause := some cause, offendingIe := some off }
    | .ok =>
      some { nodeId := some localNodeId, cause := some .requestAccepted }

/-- Validate a PFCP Node Report Response body (Table 7.4.5.2.1-1). -/
def validateNodeReportResp (resp : NodeReportRespBody) : CheckResult :=
  match resp.nodeId with
  | none => .err .mandatoryIeMissing ieTypeNodeId
  | some "" => .err .mandatoryIeIncorrect ieTypeNodeId
  | some _ =>
    match resp.cause with
    | none => .err .mandatoryIeMissing ieTypeCause
    | some c =>
      if c.requiresOffendingIe && resp.offendingIe.isNone then
        .err .conditionalIeMissing ieTypeOffendingIe
      else
        .ok

/-! ## Clause 7.4.6: PFCP Session Set Deletion -/

/-- FQ-CSID IE payload (IE Type 65). -/
structure FqCsidIE where
  /-- Node identifier owning the CSIDs. -/
  nodeId : NodeId
  /-- Connection Set Identifiers (CSIDs) affected by partial failure. -/
  csids : List Nat
  deriving DecidableEq, Repr

/-- PFCP Session Set Deletion Request message body (Table 7.4.6.1-1).
External inclusion rules for the six FQ-CSID fields are specified in
TS 23.007 clause 23 and TS 23.527 clause 4.6 (see `WaiversNodeMsg.md`). -/
structure SessionSetDelReqBody where
  /-- Node ID IE (M), node identity of the originating node. -/
  nodeId : Option NodeId
  /-- SGW-C FQ-CSID IE (C; Sxa, Sxb). -/
  sgwcFqCsid : Option FqCsidIE := none
  /-- PGW-C/SMF FQ-CSID IE (C; Sxa, Sxb, N4). -/
  pgwcSmfFqCsid : Option FqCsidIE := none
  /-- PGW-U/SGW-U/UPF FQ-CSID IE (C; Sxa, Sxb, N4). -/
  pgwuSgwuUpfFqCsid : Option FqCsidIE := none
  /-- TWAN FQ-CSID IE (C; Sxb). -/
  twanFqCsid : Option FqCsidIE := none
  /-- ePDG FQ-CSID IE (C; Sxb). -/
  epdgFqCsid : Option FqCsidIE := none
  /-- MME FQ-CSID IE (C; Sxa, Sxb). -/
  mmeFqCsid : Option FqCsidIE := none
  deriving DecidableEq, Repr

/-- Parameterized presence conditions for the six FQ-CSID IEs (supplied by the
caller from TS 23.007 clause 23 / TS 23.527 clause 4.6). -/
structure SessionSetDelConds where
  requireSgwc : Bool := false
  requirePgwcSmf : Bool := false
  requirePgwuSgwuUpf : Bool := false
  requireTwan : Bool := false
  requireEpdg : Bool := false
  requireMme : Bool := false
  deriving DecidableEq, Repr

/-- PFCP Session Set Deletion Response message body (Table 7.4.6.2-1). -/
structure SessionSetDelRespBody where
  /-- Node ID IE (M), unique identifier of the sending node. -/
  nodeId : Option NodeId
  /-- Cause IE (M), acceptance or rejection of the request. -/
  cause : Option CauseCode
  /-- Offending IE (C), included if rejection is due to missing or faulty IE. -/
  offendingIe : Option Nat := none
  deriving DecidableEq, Repr

/-- Interfaces supporting PFCP Session Set Deletion (Sxa, Sxb, N4; Table 7.3-1). -/
def sessionSetDelInterfaceAllowed : NodeMsgInterface → Bool
  | .sxa | .sxb | .n4 => true
  | .sxc | .n4mb => false

/-- Allowed directions for PFCP Session Set Deletion Request: CP to UP or UP to CP
over Sxa, Sxb, or N4. -/
def sessionSetDelReqDirectionAllowed (iface : NodeMsgInterface)
    (sender receiver : NodeRole) : Bool :=
  sessionSetDelInterfaceAllowed iface &&
    ((sender == .cp && receiver == .up) || (sender == .up && receiver == .cp))

/-- Allowed directions for PFCP Session Set Deletion Response: UP to CP or CP to UP
over Sxa, Sxb, or N4. -/
def sessionSetDelRespDirectionAllowed (iface : NodeMsgInterface)
    (sender receiver : NodeRole) : Bool :=
  sessionSetDelInterfaceAllowed iface &&
    ((sender == .up && receiver == .cp) || (sender == .cp && receiver == .up))

/-- Validate a PFCP Session Set Deletion Request body (Table 7.4.6.1-1). -/
def validateSessionSetDelReq (conds : SessionSetDelConds)
    (req : SessionSetDelReqBody) : CheckResult :=
  match req.nodeId with
  | none => .err .mandatoryIeMissing ieTypeNodeId
  | some "" => .err .mandatoryIeIncorrect ieTypeNodeId
  | some _ =>
    if conds.requireSgwc && req.sgwcFqCsid.isNone then
      .err .conditionalIeMissing ieTypeFqCsid
    else if conds.requirePgwcSmf && req.pgwcSmfFqCsid.isNone then
      .err .conditionalIeMissing ieTypeFqCsid
    else if conds.requirePgwuSgwuUpf && req.pgwuSgwuUpfFqCsid.isNone then
      .err .conditionalIeMissing ieTypeFqCsid
    else if conds.requireTwan && req.twanFqCsid.isNone then
      .err .conditionalIeMissing ieTypeFqCsid
    else if conds.requireEpdg && req.epdgFqCsid.isNone then
      .err .conditionalIeMissing ieTypeFqCsid
    else if conds.requireMme && req.mmeFqCsid.isNone then
      .err .conditionalIeMissing ieTypeFqCsid
    else
      .ok

/-- Receiver decision for an incoming PFCP Session Set Deletion Request: none when the request comes
on an interface or in a direction for which it is not defined, which is silently discarded
(clause 7.6.5). -/
@[req "REQ-29244-7.4.6.2-002"]
def handleSessionSetDelReq (localNodeId : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (conds : SessionSetDelConds)
    (req : SessionSetDelReqBody) : Option SessionSetDelRespBody :=
  if !sessionSetDelReqDirectionAllowed iface sender receiver then
    none
  else
    match validateSessionSetDelReq conds req with
    | .err cause off =>
      some { nodeId := some localNodeId, cause := some cause, offendingIe := some off }
    | .ok =>
      some { nodeId := some localNodeId, cause := some .requestAccepted }

/-- Validate a PFCP Session Set Deletion Response body (Table 7.4.6.2-1). -/
def validateSessionSetDelResp (resp : SessionSetDelRespBody) : CheckResult :=
  match resp.nodeId with
  | none => .err .mandatoryIeMissing ieTypeNodeId
  | some "" => .err .mandatoryIeIncorrect ieTypeNodeId
  | some _ =>
    match resp.cause with
    | none => .err .mandatoryIeMissing ieTypeCause
    | some c =>
      if c.requiresOffendingIe && resp.offendingIe.isNone then
        .err .conditionalIeMissing ieTypeOffendingIe
      else
        .ok

/-! ## Proved properties -/

/-- A Heartbeat Request missing the mandatory Recovery Time Stamp IE is not answered. -/
theorem hbReq_missing_recoveryTimeStamp_discarded (localRt : RecoveryTimestamp)
    (srcIp : Option EntityAddr) :
    handleHeartbeatReq localRt { recoveryTimeStamp := none, sourceIpAddress := srcIp } =
      .discard := by
  rfl

/-- A valid Heartbeat Request is accepted and receives a response carrying the
responder's Recovery Time Stamp (regardless of optional Source IP Address). -/
theorem hbReq_valid_replies_local_timestamp (localRt peerRt : RecoveryTimestamp)
    (srcIp : Option EntityAddr) :
    handleHeartbeatReq localRt { recoveryTimeStamp := some peerRt, sourceIpAddress := srcIp } =
      .reply { recoveryTimeStamp := some localRt } := by
  rfl

/-- Every Heartbeat Response produced by `handleHeartbeatReq` is valid. -/
theorem hbReq_reply_valid (localRt peerRt : RecoveryTimestamp) (srcIp : Option EntityAddr) :
    validateHeartbeatResp { recoveryTimeStamp := some localRt } = .ok ∧
    handleHeartbeatReq localRt { recoveryTimeStamp := some peerRt, sourceIpAddress := srcIp } =
      .reply { recoveryTimeStamp := some localRt } := by
  exact ⟨rfl, rfl⟩

/-- A Heartbeat Response missing Recovery Time Stamp fails validation with Mandatory IE missing. -/
theorem hbResp_missing_recoveryTimeStamp_invalid :
    validateHeartbeatResp { recoveryTimeStamp := none } =
      .err .mandatoryIeMissing ieTypeRecoveryTimeStamp := rfl

/-- An empty PFD Management Request deletes all stored PFDs and returns Request accepted. -/
@[req "REQ-29244-7.4.3.1-003" "REQ-29244-6.2.5.3-005"]
theorem pfdMgmtReq_empty_deletes_all (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry)) (upP cpP : Bool)
    (checkApp : AppIdsPfdsIE → Option CauseCode) (reqNid : Option NodeId)
    (hif : pfdMgmtInterfaceAllowed iface = true) :
    handlePfdMgmtReq localNid iface table upP cpP checkApp
      { appIdsPfds := [], nodeId := reqNid } =
      ([], some { cause := some .requestAccepted, nodeId := some localNid }) := by
  have hv : validatePfdMgmtReq (discardInvalidPfdMgmtReq { appIdsPfds := [], nodeId := reqNid })
      = .ok := by
    unfold validatePfdMgmtReq discardInvalidPfdMgmtReq
    cases reqNid with
    | none => rfl
    | some s =>
      by_cases h : s = ""
      · simp [h, Option.filter, validateAppIdsPfdsList]
      · simp only [Option.filter, bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte]
        split <;> simp_all [validateAppIdsPfdsList]
  simp [handlePfdMgmtReq, hif, hv]

/-- An `AppIdsPfdsIE` with absent PFD context deletes the Application ID's PFDs. -/
@[req "REQ-29244-7.4.3.1-009"]
theorem applyAppIdsPfdsEntry_empty_deletes_app (table : List (AppId × List PfdEntry))
    (aid : AppId) :
    applyAppIdsPfdsEntry table { applicationId := some aid, pfdContexts := [] } =
      assocErase table aid := rfl

/-- An `AppIdsPfdsIE` missing its mandatory Application ID is rejected with
Mandatory IE missing. -/
theorem appIdsPfds_missing_appId_rejected (ctxs : List PfdContextIE) :
    validateAppIdsPfds { applicationId := none, pfdContexts := ctxs } =
      .err .mandatoryIeMissing ieTypeApplicationId := rfl

/-- A `PfdContextIE` missing mandatory PFD Contents is rejected with Mandatory IE missing. -/
theorem pfdContext_empty_rejected :
    validatePfdContext { pfdContents := [] } =
      .err .mandatoryIeMissing ieTypePfdContents := rfl

/-- Any PFD Management Request rejected by validation returns the offending IE
and leaves the PFD table unchanged. -/
theorem pfdMgmtReq_invalid_leaves_table_unchanged (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry)) (upP cpP : Bool)
    (checkApp : AppIdsPfdsIE → Option CauseCode) (req : PfdMgmtReqBody)
    (c : CauseCode) (off : Nat)
    (hif : pfdMgmtInterfaceAllowed iface = true)
    (herr : validatePfdMgmtReq (discardInvalidPfdMgmtReq req) = .err c off) :
    handlePfdMgmtReq localNid iface table upP cpP checkApp req =
      (table, some { cause := some c, offendingIe := some off, nodeId := some localNid }) := by
  simp [handlePfdMgmtReq, hif, herr]

/-- A valid PFD Management Request whose entries all pass `checkApp` is accepted. -/
theorem pfdMgmtReq_valid_accepted (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry)) (upP cpP : Bool)
    (checkApp : AppIdsPfdsIE → Option CauseCode) (req : PfdMgmtReqBody)
    (hif : pfdMgmtInterfaceAllowed iface = true)
    (hv : validatePfdMgmtReq (discardInvalidPfdMgmtReq req) = .ok)
    (hall : req.appIdsPfds.all (fun a => (checkApp a).isNone) = true) :
    (handlePfdMgmtReq localNid iface table upP cpP checkApp req).2.map (·.cause) =
      some (some .requestAccepted) := by
  unfold handlePfdMgmtReq
  simp only [hif, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv]
  cases he : req.appIdsPfds with
  | nil => rfl
  | cons a rest =>
    have hf : (a :: rest).filterMap (fun x =>
        (checkApp x).map fun c =>
          ({ applicationId := x.applicationId, failureCause := some c } :
            PfdPartialFailureInfoIE)) = [] := by
      have ha : ∀ x ∈ (a :: rest), (checkApp x).isNone = true := by
        intro x hx
        rw [he] at hall
        exact List.all_eq_true.mp hall x hx
      apply List.filterMap_eq_nil_iff.mpr
      intro x hx
      cases hc : checkApp x with
      | none => rfl
      | some c =>
        have := ha x hx
        simp [hc] at this
    simp [hf]

/-- A PFD Management Response missing Cause fails validation. -/
theorem pfdMgmtResp_missing_cause_invalid (off : Option Nat) (nid : Option NodeId)
    (pf : List PfdPartialFailureInfoIE) :
    validatePfdMgmtResp { cause := none, offendingIe := off, nodeId := nid,
                          partialFailures := pf } =
      .err .mandatoryIeMissing ieTypeCause := rfl

/-- A PFD Management Response indicating partial acceptance without any
PFD Partial Failure Information IE fails validation. -/
theorem pfdMgmtResp_partial_without_info_invalid (off : Option Nat) :
    validatePfdMgmtResp { cause := some .requestPartiallyAccepted, offendingIe := off,
                          nodeId := some "upf1", partialFailures := [] } =
      .err .conditionalIeMissing ieTypePfdPartialFailureInfo := rfl

/-- A Node Report Request missing its mandatory Node ID IE is rejected with
cause Mandatory IE missing and offending IE Node ID. -/
theorem nodeReportReq_missing_nodeId_rejected (localNid : NodeId) (iface : NodeMsgInterface)
    (ctx : NodeReportCtx) (req : NodeReportReqBody) (hnone : req.nodeId = none) :
    handleNodeReportReq localNid iface .up .cp ctx req =
      some { nodeId := some localNid, cause := some .mandatoryIeMissing,
             offendingIe := some ieTypeNodeId } := by
  simp [handleNodeReportReq, nodeReportReqDirectionAllowed, validateNodeReportReq, hnone]

/-- A Node Report Request missing its mandatory Node Report Type IE is rejected
with cause Mandatory IE missing and offending IE Node Report Type. -/
theorem nodeReportReq_missing_reportType_rejected (localNid : NodeId) (iface : NodeMsgInterface)
    (ctx : NodeReportCtx) (req : NodeReportReqBody) (nid : NodeId)
    (hnid : req.nodeId = some nid) (hne : nid ≠ "")
    (hnone : req.nodeReportType = none) :
    handleNodeReportReq localNid iface .up .cp ctx req =
      some { nodeId := some localNid, cause := some .mandatoryIeMissing,
             offendingIe := some ieTypeNodeReportType } := by
  unfold handleNodeReportReq nodeReportReqDirectionAllowed validateNodeReportReq
  simp only [hnid, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hnone]

/-- A valid Node Report Request sent UP-to-CP is accepted with cause Request accepted. -/
theorem nodeReportReq_valid_accepted (localNid : NodeId) (iface : NodeMsgInterface)
    (ctx : NodeReportCtx) (req : NodeReportReqBody)
    (hv : validateNodeReportReq ctx req = .ok) :
    handleNodeReportReq localNid iface .up .cp ctx req =
      some { nodeId := some localNid, cause := some .requestAccepted } := by
  simp [handleNodeReportReq, nodeReportReqDirectionAllowed, hv]

/-- Setting UPFR without User Plane Path Failure Report fails validation with
Conditional IE missing. -/
theorem nodeReport_upfr_missing_report_rejected (req : NodeReportReqBody)
    (hnone : req.userPlanePathFailureReport = none) :
    checkNodeReportSingleConds { upfr := true, vsr := false } req =
      .err .conditionalIeMissing ieTypeUserPlanePathFailureReport := by
  simp [checkNodeReportSingleConds, hnone]

/-- Setting VSR without Vendor-Specific Node Report Type fails validation with
Conditional IE missing. -/
theorem nodeReport_vsr_missing_rejected (req : NodeReportReqBody)
    (hnone : req.vendorSpecificNodeReportType = none) :
    checkNodeReportSingleConds { vsr := true } req =
      .err .conditionalIeMissing ieTypeVendorSpecificNodeReportType := by
  simp [checkNodeReportSingleConds, hnone]

/-- Setting UPRR without User Plane Path Recovery Report fails validation with
Conditional IE missing. -/
theorem nodeReport_uprr_missing_rejected (req : NodeReportReqBody)
    (hnone : req.userPlanePathRecoveryReport = none) :
    checkNodeReportSingleConds { uprr := true } req =
      .err .conditionalIeMissing ieTypeUserPlanePathRecoveryReport := by
  simp [checkNodeReportSingleConds, hnone]

/-- Setting PURR without Peer UP Restart Report fails validation with
Conditional IE missing. -/
theorem nodeReport_purr_missing_rejected (req : NodeReportReqBody)
    (hnone : req.peerUpRestartReport = none) :
    checkNodeReportSingleConds { purr := true } req =
      .err .conditionalIeMissing ieTypePeerUpRestartReport := by
  simp [checkNodeReportSingleConds, hnone]

/-- A Node Report Type with no bits set is rejected with Mandatory IE incorrect. -/
theorem nodeReport_no_bits_rejected (localNid : NodeId) (iface : NodeMsgInterface)
    (ctx : NodeReportCtx) (req : NodeReportReqBody) (nid : NodeId)
    (hnid : req.nodeId = some nid) (hne : nid ≠ "")
    (ht : req.nodeReportType = some {}) :
    handleNodeReportReq localNid iface .up .cp ctx req =
      some { nodeId := some localNid, cause := some .mandatoryIeIncorrect,
             offendingIe := some ieTypeNodeReportType } := by
  unfold handleNodeReportReq nodeReportReqDirectionAllowed validateNodeReportReq
  simp only [hnid, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ht, NodeReportType.hasAnyBit, Bool.or_self, Bool.not_false]

/-- A Node Report Request sent in the wrong direction (CP to UP) is silently discarded. -/
theorem nodeReportReq_cp_to_up_discarded (localNid : NodeId) (iface : NodeMsgInterface)
    (ctx : NodeReportCtx) (req : NodeReportReqBody) :
    handleNodeReportReq localNid iface .cp .up ctx req = none := rfl

/-- A PFD Management Request whose first entry fails while a later one passes returns,
under mutual PAPFD, cause Request partially accepted and populates `partialFailures`. -/
theorem pfdMgmtReq_papfd_partial (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry))
    (checkApp : AppIdsPfdsIE → Option CauseCode) (req : PfdMgmtReqBody)
    (firstBad : AppIdsPfdsIE) (rest : List AppIdsPfdsIE) (c : CauseCode)
    (hif : pfdMgmtInterfaceAllowed iface = true)
    (hv : validatePfdMgmtReq (discardInvalidPfdMgmtReq req) = .ok)
    (he : req.appIdsPfds = firstBad :: rest)
    (hbad : checkApp firstBad = some c)
    (good : AppIdsPfdsIE) (hgood : good ∈ rest) (hok : checkApp good = none) :
    ∃ resp, (handlePfdMgmtReq localNid iface table true true checkApp req).2 = some resp ∧
      resp.cause = some .requestPartiallyAccepted ∧ resp.partialFailures ≠ [] := by
  have hex : ∃ x, x ∈ rest ∧ checkApp x = none := ⟨good, hgood, hok⟩
  simp [handlePfdMgmtReq, hif, hv, he, hbad, hex]

/-- A PFD Management Request with a failure and without mutual PAPFD leaves the
PFD table unchanged and returns the failure cause. -/
theorem pfdMgmtReq_no_papfd_leaves_table (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry))
    (upP cpP : Bool) (hnopapfd : (upP && cpP) = false)
    (checkApp : AppIdsPfdsIE → Option CauseCode) (req : PfdMgmtReqBody)
    (firstBad : AppIdsPfdsIE) (rest : List AppIdsPfdsIE) (c : CauseCode)
    (hif : pfdMgmtInterfaceAllowed iface = true)
    (hv : validatePfdMgmtReq (discardInvalidPfdMgmtReq req) = .ok)
    (he : req.appIdsPfds = firstBad :: rest)
    (hbad : checkApp firstBad = some c) :
    let (table', resp) := handlePfdMgmtReq localNid iface table upP cpP checkApp req
    table' = table ∧ resp.map (·.cause) = some (some c) := by
  simp [handlePfdMgmtReq, hif, hv, he, hbad, hnopapfd]

/-- With PAPFD supported by both functions, and at least one good and one bad entry, the UP
function installs the good ones, answers "Request partially accepted" and identifies every failed
application with the cause of its failure. -/
@[req "REQ-29244-5.42-002" "REQ-29244-5.42-003"]
theorem pfdMgmtReq_partial_identifies_failures (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry))
    (checkApp : AppIdsPfdsIE → Option CauseCode) (req : PfdMgmtReqBody)
    (hif : pfdMgmtInterfaceAllowed iface = true)
    (hv : validatePfdMgmtReq (discardInvalidPfdMgmtReq req) = .ok)
    (hgood : ∃ a ∈ req.appIdsPfds, checkApp a = none)
    (hbad : ∃ a ∈ req.appIdsPfds, (checkApp a).isSome = true) :
    let r := handlePfdMgmtReq localNid iface table true true checkApp req
    r.1 = applyAppIdsPfdsList table (req.appIdsPfds.filter fun a => (checkApp a).isNone) ∧
      ∃ resp, r.2 = some resp ∧ resp.cause = some .requestPartiallyAccepted ∧
        ∀ a ∈ req.appIdsPfds, ∀ c, checkApp a = some c →
          ({ applicationId := a.applicationId, failureCause := some c } :
            PfdPartialFailureInfoIE) ∈ resp.partialFailures := by
  obtain ⟨g, hg, hgn⟩ := hgood
  obtain ⟨b, hb, hbs⟩ := hbad
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hbs
  cases he : req.appIdsPfds with
  | nil => simp [he] at hg
  | cons x xs =>
    rw [he] at hg hb
    have hvalid : ((x :: xs).filter fun a => (checkApp a).isNone).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hg, by simp [hgn]⟩)
    have hmem : ∀ a ∈ x :: xs, ∀ c, checkApp a = some c →
        ({ applicationId := a.applicationId, failureCause := some c } :
          PfdPartialFailureInfoIE) ∈ (x :: xs).filterMap fun a =>
            (checkApp a).map fun c =>
              ({ applicationId := a.applicationId, failureCause := some c } :
                PfdPartialFailureInfoIE) := by
      intro a ha c hac
      exact List.mem_filterMap.2 ⟨a, ha, by simp [hac]⟩
    cases hf : (x :: xs).filterMap fun a =>
        (checkApp a).map fun c =>
          ({ applicationId := a.applicationId, failureCause := some c } :
            PfdPartialFailureInfoIE) with
    | nil =>
      have h := hmem b hb c hc
      rw [hf] at h
      cases h
    | cons f fs =>
      rw [hf] at hmem
      simp only [handlePfdMgmtReq, hif, hv, he, hf, hvalid, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Bool.and_self, Bool.not_false]
      exact ⟨trivial, _, rfl, rfl, hmem⟩

/-- When the CP function or the UP function does not support PAPFD, a request with at least one
failing entry is rejected with the cause of a failure and nothing is installed. -/
@[req "REQ-29244-5.42-005"]
theorem pfdMgmtReq_no_papfd_rejects_any_failure (localNid : NodeId) (iface : NodeMsgInterface)
    (table : List (AppId × List PfdEntry))
    (upP cpP : Bool) (hnopapfd : (upP && cpP) = false)
    (checkApp : AppIdsPfdsIE → Option CauseCode) (req : PfdMgmtReqBody)
    (hif : pfdMgmtInterfaceAllowed iface = true)
    (hv : validatePfdMgmtReq (discardInvalidPfdMgmtReq req) = .ok)
    (hbad : ∃ a ∈ req.appIdsPfds, (checkApp a).isSome = true) :
    let r := handlePfdMgmtReq localNid iface table upP cpP checkApp req
    r.1 = table ∧ ∃ a ∈ req.appIdsPfds, ∃ c, checkApp a = some c ∧
      r.2.map (·.cause) = some (some c) := by
  obtain ⟨b, hb, hbs⟩ := hbad
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hbs
  cases he : req.appIdsPfds with
  | nil => simp [he] at hb
  | cons x xs =>
    rw [he] at hb
    cases hf : (x :: xs).filterMap fun a =>
        (checkApp a).map fun c =>
          ({ applicationId := a.applicationId, failureCause := some c } :
            PfdPartialFailureInfoIE) with
    | nil =>
      have h : ({ applicationId := b.applicationId, failureCause := some c } :
          PfdPartialFailureInfoIE) ∈ (x :: xs).filterMap fun a =>
            (checkApp a).map fun c =>
              ({ applicationId := a.applicationId, failureCause := some c } :
                PfdPartialFailureInfoIE) :=
        List.mem_filterMap.2 ⟨b, hb, by simp [hc]⟩
      rw [hf] at h
      cases h
    | cons f fs =>
      have hfm : f ∈ (x :: xs).filterMap fun a =>
          (checkApp a).map fun c =>
            ({ applicationId := a.applicationId, failureCause := some c } :
              PfdPartialFailureInfoIE) := by
        rw [hf]
        exact List.mem_cons_self
      obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.1 hfm
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 hfa
      simp only [handlePfdMgmtReq, hif, hv, he, hf, hnopapfd, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Bool.false_and]
      exact ⟨trivial, a, ha, c', hc', rfl⟩

/-- Setting CKDR with an empty Clock Drift Report list fails validation with
Conditional IE missing. -/
theorem nodeReport_ckdr_empty_rejected (req : NodeReportReqBody)
    (hempty : req.clockDriftReports = []) :
    checkNodeReportListConds { ckdr := true } req =
      .err .conditionalIeMissing ieTypeClockDriftReport := by
  simp [checkNodeReportListConds, hempty]

/-- Setting GPQR with an empty GTP-U Path QoS Report list fails validation with
Conditional IE missing. -/
theorem nodeReport_gpqr_empty_rejected (req : NodeReportReqBody)
    (hempty : req.gtpuPathQosReports = []) :
    checkNodeReportListConds { gpqr := true } req =
      .err .conditionalIeMissing ieTypeGtpuPathQosReport := by
  simp [checkNodeReportListConds, hempty]

/-- Setting N6DR with an empty N6 Delay Measurement Report list fails validation
with Conditional IE missing. -/
theorem nodeReport_n6dr_empty_rejected (req : NodeReportReqBody)
    (hempty : req.n6DelayMeasReports = []) :
    checkNodeReportListConds { n6dr := true } req =
      .err .conditionalIeMissing ieTypeN6DelayMeasReport := by
  simp [checkNodeReportListConds, hempty]

/-- A Node Report Response rejecting for Mandatory IE missing without Offending IE
fails validation. -/
theorem nodeReportResp_missing_offendingIe_invalid :
    validateNodeReportResp { nodeId := some "smf1", cause := some .mandatoryIeMissing,
                             offendingIe := none } =
      .err .conditionalIeMissing ieTypeOffendingIe := rfl

/-- A Session Set Deletion Request missing its mandatory Node ID IE is rejected
with cause Mandatory IE missing and offending IE Node ID. -/
theorem sessionSetDelReq_missing_nodeId_rejected (localNid : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (conds : SessionSetDelConds) (req : SessionSetDelReqBody)
    (hdir : sessionSetDelReqDirectionAllowed iface sender receiver = true)
    (hnone : req.nodeId = none) :
    handleSessionSetDelReq localNid iface sender receiver conds req =
      some { nodeId := some localNid, cause := some .mandatoryIeMissing,
             offendingIe := some ieTypeNodeId } := by
  simp [handleSessionSetDelReq, hdir, validateSessionSetDelReq, hnone]

/-- A valid Session Set Deletion Request on Sxa, Sxb, or N4 (in either CP-to-UP
or UP-to-CP direction) is accepted with cause Request accepted. -/
theorem sessionSetDelReq_valid_accepted (localNid : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (conds : SessionSetDelConds) (req : SessionSetDelReqBody)
    (hdir : sessionSetDelReqDirectionAllowed iface sender receiver = true)
    (hv : validateSessionSetDelReq conds req = .ok) :
    handleSessionSetDelReq localNid iface sender receiver conds req =
      some { nodeId := some localNid, cause := some .requestAccepted } := by
  simp [handleSessionSetDelReq, hdir, hv]

/-- A Session Set Deletion Request on Sxc or N4mb is silently discarded. -/
theorem sessionSetDelReq_unsupported_interface_discarded (localNid : NodeId)
    (sender receiver : NodeRole) (conds : SessionSetDelConds) (req : SessionSetDelReqBody) :
    handleSessionSetDelReq localNid .sxc sender receiver conds req = none ∧
    handleSessionSetDelReq localNid .n4mb sender receiver conds req = none := by
  exact ⟨rfl, rfl⟩

/-- A Session Set Deletion Response rejecting for Conditional IE missing without
Offending IE fails validation. -/
theorem sessionSetDelResp_missing_offendingIe_invalid :
    validateSessionSetDelResp { nodeId := some "upf1", cause := some .conditionalIeMissing,
                                offendingIe := none } =
      .err .conditionalIeMissing ieTypeOffendingIe := rfl

/-- A Session Set Deletion Response that rejects a request for a missing or faulty IE
carries the Offending IE: every rejection the receiver builds is of that kind. -/
@[req "REQ-29244-7.4.6.2-004"]
theorem sessionSetDelRejection_offendingIe (localNid : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (conds : SessionSetDelConds) (req : SessionSetDelReqBody)
    (r : SessionSetDelRespBody)
    (h : handleSessionSetDelReq localNid iface sender receiver conds req = some r)
    (hrej : r.cause ≠ some .requestAccepted) : r.offendingIe.isSome = true := by
  unfold handleSessionSetDelReq at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h; exact absurd rfl hrej

end FiveGLean.TS29244.NodeMsg
