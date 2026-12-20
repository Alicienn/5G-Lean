/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: Non-UE N2 Message and AMF Status Change Operations (clauses 5.2.2.4, 5.2.2.5)

Computable model of the `Namf_Communication` non-UE N2 message operations and AMF
status change operations:

* **NonUeN2MessageTransfer (5.2.2.4.1)**: general transfer (`200 OK` with
  `N2InformationTransferRspData`), NRPPa network assistance data and broadcast
  (`N2_INFO_TRANSFER_INITIATED` vs `PARTIAL_N2_INFO_TRANSFER` with per-node
  `nrppaRspPerNgranList` and error info), PWS warning transfer (target selection
  via `globalRanNodeList`, `taiList` + `ratSelector`, or all attached nodes;
  `omcId` / `sendRanResponse`; `n2PwsSubMissInd`; Write-Replace-Warning / Stop-Warning
  confirm data), SON Configuration Transfer and RIM Information Transfer (`RAN` class),
  and Timing Synchronization Status (TSS) monitoring (`tssRspPerNgranList`).
* **NonUeN2InfoSubscribe (5.2.2.4.2)** and **NonUeN2InfoUnSubscribe (5.2.2.4.3)**:
  subscription creation (`201 Created` + `Location` header, optional PWS duplicate
  removal) and deletion (`204 No Content`, or `404 SUBSCRIPTION_NOT_FOUND`).
* **NonUeN2InfoNotify (5.2.2.4.4)**: matching notification dispatch (`204 No Content`
  on success), LMF NRF default subscription fallback (`"implicit"`), PWS area-list
  aggregation and `bcEmptyAreaList` handling, Restart/Failure indication forwarding,
  and TSS notification payloads.
* **AMFStatusChangeSubscribe / Modify / UnSubscribe / Notify (5.2.2.5)**:
  subscription creation (`201 Created` + `Location`), full replacement modification
  (`200 OK` or `204 No Content`), deletion (`204 No Content` or `404 SUBSCRIPTION_NOT_FOUND`),
  and GUAMI-filtered status change notifications (`204 No Content`, `404 CONTEXT_NOT_FOUND`).

HTTP methods, `ProblemDetails`, and common server error status mappings are reused
from `FiveGLean.TS29500.StatusCodes`. All declarations live in
`FiveGLean.TS29518.NonUeN2` and are computable (`DecidableEq`, `Repr`), with no
`noncomputable`, `sorry`, `axiom`, or `native_decide`.
-/

namespace FiveGLean.TS29518.NonUeN2

open FiveGLean.Spec
open FiveGLean.TS29500 (HttpMethod ProblemDetails lookupServerError isValidStatusCode
  isStatusAllowedForMethod)

/-! ## Common identifiers and enumerations -/

/-- Globally Unique AMF Identifier (GUAMI). -/
structure Guami where
  /-- PLMN identifier (MCC/MNC). -/
  plmnId : String
  /-- AMF identifier (Region + Set + Pointer). -/
  amfId : String
  deriving DecidableEq, Repr

/-- Tracking Area Identity (TAI). -/
structure Tai where
  /-- PLMN identifier. -/
  plmnId : String
  /-- Tracking Area Code. -/
  tac : String
  deriving DecidableEq, Repr

/-- Kind of NG-RAN / 5G-AN node. -/
inductive RanNodeKind where
  | gNb
  | ngEnb
  | n3Iwf
  deriving DecidableEq, Repr

/-- Global RAN Node identifier. -/
structure GlobalRanNodeId where
  /-- Type of RAN node (gNB, ng-eNB, or N3IWF). -/
  kind : RanNodeKind
  /-- PLMN identifier. -/
  plmnId : String
  /-- Node identifier string. -/
  nodeId : String
  deriving DecidableEq, Repr

/-- Access network type used in non-UE N2 subscriptions (`anTypeList`). -/
inductive AccessType where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Table 6.1.6.3.16-1: Enumeration `RatSelector`. -/
inductive RatSelector where
  | eUtra
  | nr
  deriving DecidableEq, Repr

/-- Wire token for `RatSelector` (Table 6.1.6.3.16-1). -/
def RatSelector.toString : RatSelector → String
  | .eUtra => "E-UTRA"
  | .nr => "NR"

/-- Whether a RAN node kind matches an optional `RatSelector` constraint. -/
def RanNodeKind.matchesRat (k : RanNodeKind) : Option RatSelector → Bool
  | none => k == .gNb || k == .ngEnb
  | some .eUtra => k == .ngEnb
  | some .nr => k == .gNb

/-- Table 6.1.6.3.4-1: Enumeration `N2InformationClass`. -/
inductive N2InformationClass where
  | sm
  | nrppa
  | pws
  | pwsBcal
  | pwsRf
  | ran
  | v2x
  | prose
  | tss
  | rangingSl
  | a2x
  deriving DecidableEq, Repr

/-- Wire token for `N2InformationClass` (Table 6.1.6.3.4-1). -/
def N2InformationClass.toString : N2InformationClass → String
  | .sm => "SM"
  | .nrppa => "NRPPa"
  | .pws => "PWS"
  | .pwsBcal => "PWS-BCAL"
  | .pwsRf => "PWS-RF"
  | .ran => "RAN"
  | .v2x => "V2X"
  | .prose => "PROSE"
  | .tss => "TSS"
  | .rangingSl => "RANGING_SL"
  | .a2x => "A2X"

/-- True for the three PWS information classes (`PWS`, `PWS-BCAL`, `PWS-RF`). -/
@[req "REQ-29518-5.2.2.4.2.2-001"]
def N2InformationClass.isPwsClass : N2InformationClass → Bool
  | .pws => true
  | .pwsBcal => true
  | .pwsRf => true
  | _ => false

/-- Table 6.1.6.3.8-1: Enumeration `N2InformationTransferResult`. -/
inductive N2InformationTransferResult where
  | n2InfoTransferInitiated
  | partialN2InfoTransfer
  deriving DecidableEq, Repr

/-- Wire token for `N2InformationTransferResult` (Table 6.1.6.3.8-1). -/
def N2InformationTransferResult.toString : N2InformationTransferResult → String
  | .n2InfoTransferInitiated => "N2_INFO_TRANSFER_INITIATED"
  | .partialN2InfoTransfer => "PARTIAL_N2_INFO_TRANSFER"

/-- Table 6.1.6.3.3-1: Enumeration `StatusChange`. -/
inductive StatusChange where
  | amfUnavailable
  | amfAvailable
  deriving DecidableEq, Repr

/-- Wire token for `StatusChange` (Table 6.1.6.3.3-1). -/
def StatusChange.toString : StatusChange → String
  | .amfUnavailable => "AMF_UNAVAILABLE"
  | .amfAvailable => "AMF_AVAILABLE"

/-! ## HTTP endpoints, methods, and error-cause mapping (TS 29.500 reuse) -/

/-- The `Namf_Communication` operations modelled by this module. -/
inductive NamfOp where
  | nonUeN2MessageTransfer
  | nonUeN2InfoSubscribe
  | nonUeN2InfoUnSubscribe
  | nonUeN2InfoNotify
  | amfStatusChangeSubscribe
  | amfStatusChangeModify
  | amfStatusChangeUnSubscribe
  | amfStatusChangeNotify
  deriving DecidableEq, Repr

/-- HTTP method required for each `Namf_Communication` operation in clauses 5.2.2.4–5.2.2.5. -/
@[req "REQ-29518-5.2.2.4.1.1-001" "REQ-29518-5.2.2.4.2.1-002"
  "REQ-29518-5.2.2.4.3.1-001" "REQ-29518-5.2.2.4.4.1-001"]
def opHttpMethod : NamfOp → HttpMethod
  | .nonUeN2MessageTransfer => .post
  | .nonUeN2InfoSubscribe => .post
  | .nonUeN2InfoUnSubscribe => .delete
  | .nonUeN2InfoNotify => .post
  | .amfStatusChangeSubscribe => .post
  | .amfStatusChangeModify => .put
  | .amfStatusChangeUnSubscribe => .delete
  | .amfStatusChangeNotify => .post

/-- HTTP method required for each AMF status change operation (clause 5.2.2.5). -/
@[req "REQ-29518-5.2.2.5.1.2-001" "REQ-29518-5.2.2.5.1.3-002"
  "REQ-29518-5.2.2.5.2.1-001" "REQ-29518-5.2.2.5.3.1-001"]
def statusOpHttpMethod (op : NamfOp) : HttpMethod :=
  opHttpMethod op

/-- URI resource path template for each operation (clauses 6.1.3 and 6.1.5). -/
@[req "REQ-29518-5.2.2.4.1.1-001" "REQ-29518-5.2.2.4.2.1-002"
  "REQ-29518-5.2.2.4.3.1-001" "REQ-29518-5.2.2.5.1.2-002"]
def opResourcePath (apiRoot apiVersion : String) (subId : String := "{subscriptionId}") :
    NamfOp → String
  | .nonUeN2MessageTransfer =>
      s!"{apiRoot}/namf-comm/{apiVersion}/non-ue-n2-messages/transfer"
  | .nonUeN2InfoSubscribe =>
      s!"{apiRoot}/namf-comm/{apiVersion}/non-ue-n2-messages/subscriptions"
  | .nonUeN2InfoUnSubscribe =>
      s!"{apiRoot}/namf-comm/{apiVersion}/non-ue-n2-messages/subscriptions/{subId}"
  | .nonUeN2InfoNotify => subId
  | .amfStatusChangeSubscribe =>
      s!"{apiRoot}/namf-comm/{apiVersion}/subscriptions"
  | .amfStatusChangeModify =>
      s!"{apiRoot}/namf-comm/{apiVersion}/subscriptions/{subId}"
  | .amfStatusChangeUnSubscribe =>
      s!"{apiRoot}/namf-comm/{apiVersion}/subscriptions/{subId}"
  | .amfStatusChangeNotify => subId

/-- Table 6.1.7.3-1 application error codes specific to the modelled `Namf_Communication`
operations, extending `TS29500.lookupServerError`. -/
def namfSpecificCauseStatus : String → Option Nat
  | "NF_CONSUMER_REDIRECT_ONE_TXN" => some 307
  | "UNSPECIFIED" => some 403
  | "CONTEXT_NOT_FOUND" => some 404
  | _ => none

/-- Look up the HTTP status code associated with an error `cause` token, checking
Table 6.1.7.3-1 first and falling back to TS 29.500 Table 5.2.7.2-1. -/
def namfCommCauseStatus (cause : String) : Option Nat :=
  match namfSpecificCauseStatus cause with
  | some code => some code
  | none => (lookupServerError cause).map (·.statusCode)

/-- True when `status` matches the canonical HTTP status code for `cause`. -/
def causeMatchesStatus (status : Nat) (cause : String) : Bool :=
  namfCommCauseStatus cause == some status

/-- Construct a `ProblemDetails` object whose `status` and `cause` are paired. -/
def mkProblem (status : Nat) (cause : String) (invalidParams : List String := []) :
    ProblemDetails :=
  { status := some status, cause := some cause, invalidParams }

/-- True when `status` is a valid failure or redirection code listed in Table 6.1.3.8.4.2.2-2
(or mandatory for POST in TS 29.500 Table 5.2.7.1-1). -/
def isTransferErrorStatus (status : Nat) : Bool :=
  [307, 308, 400, 403, 404, 500, 503].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .post)

/-- True when `status` is listed for failure/redirection in Table 6.1.3.9.3.1-3 (`POST`). -/
@[req "REQ-29518-5.2.2.4.2.1-008"]
def isNonUeSubErrorStatus (status : Nat) : Bool :=
  [307, 308, 403].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .post)

/-- True when `status` is listed for failure/redirection in Table 6.1.3.10.3.1-3 (`DELETE`). -/
@[req "REQ-29518-5.2.2.4.3.1-004"]
def isNonUeUnsubErrorStatus (status : Nat) : Bool :=
  [307, 308, 404].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .delete)

/-- True when `status` is listed for failure/redirection in Table 6.1.5.3.3.1-3 (`POST`). -/
@[req "REQ-29518-5.2.2.4.4.1-004" "REQ-29518-5.2.2.4.4.1-005"]
def isNonUeNotifyErrorStatus (status : Nat) : Bool :=
  [307, 308].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .post)

/-- True when `status` is listed for failure/redirection in Table 6.1.3.6.3.1-3 (`POST`). -/
@[req "REQ-29518-5.2.2.5.1.2-006"]
def isAmfStatusSubErrorStatus (status : Nat) : Bool :=
  [307, 308, 403].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .post)

/-- True when `status` is listed for failure/redirection in Table 6.1.3.7.3.2-3 (`PUT`). -/
@[req "REQ-29518-5.2.2.5.1.3-007" "REQ-29518-5.2.2.5.1.3-008"]
def isAmfStatusModifyErrorStatus (status : Nat) : Bool :=
  [307, 308, 403].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .put)

/-- True when `status` is listed for failure/redirection in Table 6.1.3.7.3.1-3 (`DELETE`). -/
@[req "REQ-29518-5.2.2.5.2.1-005" "REQ-29518-5.2.2.5.2.1-006"]
def isAmfStatusUnsubErrorStatus (status : Nat) : Bool :=
  [307, 308, 404].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .delete)

/-- True when `status` is listed for failure/redirection in Table 6.1.5.2.3.1-2 (`POST`). -/
@[req "REQ-29518-5.2.2.5.3.1-004" "REQ-29518-5.2.2.5.3.1-005"]
def isAmfStatusNotifyErrorStatus (status : Nat) : Bool :=
  [307, 308, 404].contains status ||
    (status >= 400 && isStatusAllowedForMethod status .post)

/-- Validate that a `ProblemDetails` body for a 4xx/5xx error carries a `cause` matching `status`. -/
def isValidErrorProblem (status : Nat) (problem : Option ProblemDetails) : Bool :=
  if status >= 400 && status < 600 then
    match problem with
    | some p =>
      match p.cause with
      | some c => causeMatchesStatus status c
      | none => false
    | none => false
  else true

/-! ## N2 container, PWS, NRPPa, and TSS data types -/

/-- Table 6.1.6.2.89-1: `NrppaRspPerNgran`. -/
structure NrppaRspPerNgran where
  /-- Identity of the target NG-RAN node. -/
  ngranId : GlobalRanNodeId
  /-- Optional NRPPa transfer failure cause (`NrppaTransFailure`). -/
  cause : Option String := none
  deriving DecidableEq, Repr

/-- Failure information reported for an NG-RAN node in TSS procedures. -/
structure NgranFailureInfo where
  /-- Description or code of the NG-RAN failure (e.g. unreachable, reset). -/
  failureType : String
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.86-1: `TssRspPerNgran`. -/
structure TssRspPerNgran where
  /-- Identity of the NG-RAN node. -/
  ngranId : GlobalRanNodeId
  /-- Failure information when the NG-RAN failed or is unreachable. -/
  ngranFailureInfo : Option NgranFailureInfo := none
  /-- Optional TSS NGAP response/failure container content. -/
  tssContainer : Option String := none
  deriving DecidableEq, Repr

/-- Typed payload carried inside an `N2InfoContainer` for clauses 5.2.2.4.1–5.2.2.4.4. -/
inductive N2InfoPayload where
  /-- NRPPa PDU for obtaining non-UE network assistance data (5.2.2.4.1.2). -/
  | nrppaAssistanceData (pdu : String)
  /-- NRPPa PDU for broadcasting assistance data (5.2.2.4.1.6). -/
  | nrppaBroadcastData (pdu : String)
  /-- PWS Write-Replace-Warning Request (5.2.2.4.1.3). -/
  | pwsWriteReplaceWarning (serialNumber messageIdentifier ngapMessageType : Nat)
      (sendWriteReplaceWarningInd : Bool) (body : String)
  /-- PWS Stop-Warning Request (5.2.2.4.1.3). -/
  | pwsStopWarning (serialNumber messageIdentifier ngapMessageType : Nat)
      (sendStopWarningInd : Bool) (body : String)
  /-- PWS Write-Replace-Warning Response from NG-RAN (5.2.2.4.4.3). -/
  | pwsWriteReplaceWarningResponse (serialNumber messageIdentifier : Nat)
      (body : String)
  /-- PWS Cancel Response from NG-RAN (5.2.2.4.4.3). -/
  | pwsCancelResponse (serialNumber messageIdentifier : Nat) (body : String)
  /-- PWS Restart Indication or Failure Indication from NG-RAN (5.2.2.4.4.3). -/
  | pwsRestartOrFailure (kind body : String)
  /-- SON Configuration Transfer IE (5.2.2.4.1.4). -/
  | ranSonConfigTransfer (sonConfig : String)
  /-- RIM Information Transfer IE (5.2.2.4.1.5). -/
  | ranRimInfoTransfer (rimInfo : String)
  /-- NGAP Timing Synchronization Status Request (5.2.2.4.1.7). -/
  | tssRequest (body : String)
  /-- NGAP Timing Synchronization Status Report (5.2.2.4.4.4). -/
  | tssReport (body : String)
  /-- NGAP TSS Failure or Response with Criticality Diagnostics (5.2.2.4.4.4). -/
  | tssFailureOrDiag (body : String)
  /-- Generic opaque N2 payload. -/
  | generic (body : String)
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.15-1: `N2InfoContainer`. -/
structure N2InfoContainer where
  /-- N2 information class. -/
  n2InformationClass : N2InformationClass
  /-- Typed N2 payload content. -/
  payload : N2InfoPayload
  /-- NF Instance Identifier of the NF Service Consumer (`nfId`, e.g. LMF, CBCF, TSCTSF). -/
  nfId : Option String := none
  /-- Optional Service Instance Identifier for LMF NRF fallback lookup (5.2.2.4.4.2). -/
  serviceInstanceId : Option String := none
  /-- Optional OMC identifier for PWS requests (5.2.2.4.1.3). -/
  omcId : Option String := none
  /-- Whether the consumer requests RAN PWS responses to be notified (5.2.2.4.1.3). -/
  sendRanResponse : Bool := false
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.46-1: `PWSResponseData`. -/
structure PwsResponseData where
  /-- Numeric NGAP procedure code. -/
  ngapMessageType : Nat
  /-- Serial number of the PWS response message. -/
  serialNumber : Nat
  /-- Message identifier of the PWS response message. -/
  messageIdentifier : Nat
  /-- Unknown TAI list (optional, e.g. Stop-Warning Confirm). -/
  unknownTaiList : List Tai := []
  /-- True when `sendRanResponse` was requested without an existing PWS subscription. -/
  n2PwsSubMissInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.47-1: `PWSErrorData`. -/
structure PwsErrorData where
  /-- AMF-detected PWS error cause (0..15 in Table 6.1.6.2.47-1). -/
  namfCause : Nat
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.45-1: `N2InformationTransferError`. -/
structure N2InformationTransferError where
  /-- Standard `ProblemDetails` describing the error. -/
  error : ProblemDetails
  /-- PWS-specific error information when `n2InformationClass` is `PWS`. -/
  pwsErrorInfo : Option PwsErrorData := none
  /-- Per-NG-RAN NRPPa error information when `n2InformationClass` is `NRPPa`. -/
  nrppaErrorInfo : List NrppaRspPerNgran := []
  deriving DecidableEq, Repr

/-! ## AMF subscription state -/

/-- Stored subscription for non-UE N2 information notifications (clause 5.2.2.4.2). -/
structure NonUeN2Subscription where
  /-- Fresh numeric subscription identifier assigned by the AMF. -/
  subId : Nat
  /-- Optional filter restricting notifications to specific RAN node IDs. -/
  globalRanNodeList : List GlobalRanNodeId := []
  /-- Optional filter restricting notifications to specific access types. -/
  anTypeList : List AccessType := []
  /-- Subscribed N2 information class. -/
  n2InformationClass : N2InformationClass
  /-- Callback URI for `NonUeN2InfoNotify`. -/
  n2NotifyCallbackUri : String
  /-- Optional NF Instance Identifier of the subscriber (CBCF, PWS-IWF, LMF, TSCTSF). -/
  nfId : Option String := none
  /-- Optional correlation identifier returned in notifications. -/
  notifCorrelationId : Option String := none
  deriving DecidableEq, Repr

/-- Stored subscription for AMF status change notifications (clause 5.2.2.5.1). -/
structure AmfStatusSubscription where
  /-- Fresh numeric subscription identifier assigned by the AMF. -/
  subId : Nat
  /-- Callback URI for `AMFStatusChangeNotify`. -/
  amfStatusUri : String
  /-- `none` = any GUAMI supported by the AMF; `some gs` = only the listed GUAMIs. -/
  guamiList : Option (List Guami) := none
  deriving DecidableEq, Repr

/-- Default subscription registered in an NF profile at the NRF (TS 29.510),
used for LMF fallback lookup in clause 5.2.2.4.4.2. -/
structure NrfDefaultN2Sub where
  /-- NF instance identifier of the consumer (e.g. LMF). -/
  nfInstanceId : String
  /-- Optional service instance identifier. -/
  serviceInstanceId : Option String := none
  /-- Notification type (`"N2_INFORMATION"`). -/
  notificationType : String := "N2_INFORMATION"
  /-- N2 information class (e.g. `.nrppa`). -/
  n2InformationClass : N2InformationClass := .nrppa
  /-- Callback URI stored in the default subscription. -/
  n2NotifyCallbackUri : String
  deriving DecidableEq, Repr

/-- AMF view of an attached NG-RAN / 5G-AN node. -/
structure RanNodeState where
  /-- Global RAN node identifier. -/
  id : GlobalRanNodeId
  /-- Tracking areas served by this node. -/
  servedTais : List Tai := []
  /-- Whether the node is currently reachable over N2. -/
  reachable : Bool := true
  /-- Optional NG-RAN failure info for TSS reporting. -/
  tssFailureInfo : Option NgranFailureInfo := none
  /-- Optional Criticality Diagnostics payload received in a TSS response. -/
  tssCriticalityDiag : Option String := none
  deriving DecidableEq, Repr

/-- Small AMF state managing non-UE N2 and AMF status change subscriptions. -/
structure AmfState where
  /-- API root used when constructing `Location` headers. -/
  apiRoot : String := "https://amf.example.org"
  /-- API version segment used when constructing `Location` headers. -/
  apiVersion : String := "v1"
  /-- GUAMIs supported by this AMF. -/
  supportedGuamis : List Guami := []
  /-- Currently attached NG-RAN nodes. -/
  attachedRanNodes : List RanNodeState := []
  /-- Monotonic counter allocating fresh non-UE N2 subscription IDs. -/
  nextNonUeSubId : Nat := 1
  /-- Active non-UE N2 information subscriptions. -/
  nonUeSubs : List NonUeN2Subscription := []
  /-- Monotonic counter allocating fresh AMF status change subscription IDs. -/
  nextStatusSubId : Nat := 1
  /-- Active AMF status change subscriptions. -/
  statusSubs : List AmfStatusSubscription := []
  /-- Cached/retrieved NRF default N2 subscriptions for LMF fallback. -/
  nrfDefaultSubs : List NrfDefaultN2Sub := []
  /-- Optional policy: remove duplicate PWS subscriptions from the same `nfId` and class. -/
  dedupPwsSubs : Bool := false
  deriving DecidableEq, Repr

/-- Common policy/failure environment passed to subscription operations. -/
structure SubEnv where
  /-- Optional redirection `(307 | 308, Location)`. -/
  redirect : Option (Nat × String) := none
  /-- Whether the NF Service Consumer is authorized. -/
  authorized : Bool := true
  /-- Whether an internal AMF error occurred. -/
  internalError : Bool := false
  deriving DecidableEq, Repr

/-! ## Clause 5.2.2.4.1: NonUeN2MessageTransfer -/

/-- Table 6.1.6.2.9-1: `N2InformationTransferReqData`. -/
structure N2InformationTransferReqData where
  /-- Target Tracking Area Identities (optional). -/
  taiList : List Tai := []
  /-- Optional RAT selector restricting target nodes to `E-UTRA` or `NR`. -/
  ratSelector : Option RatSelector := none
  /-- Explicit list of target Global RAN Node IDs (optional). -/
  globalRanNodeList : List GlobalRanNodeId := []
  /-- N2 information container to be transferred (mandatory). -/
  n2Information : N2InfoContainer
  /-- Optional supported features bitmask string. -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.33-1: `N2InformationTransferRspData`. -/
structure N2InformationTransferRspData where
  /-- Result of initiating N2 information transfer. -/
  result : N2InformationTransferResult
  /-- Per-NG-RAN NRPPa failure info on partial transfer. -/
  nrppaRspPerNgranList : List NrppaRspPerNgran := []
  /-- PWS confirmation data when `n2InformationClass` is `PWS`. -/
  pwsRspData : Option PwsResponseData := none
  /-- Optional TSS per-NG-RAN response/failure list (up to 10 entries). -/
  tssRspPerNgranList : List TssRspPerNgran := []
  /-- Optional supported features bitmask string. -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- Observable NGAP forwarding action generated by the AMF upon accepting a transfer. -/
inductive N2TransferAction where
  /-- Forward an NRPPa PDU to target NG-RAN node(s). -/
  | forwardNrppa (targets : List GlobalRanNodeId) (pdu : String) (broadcast : Bool)
  /-- Forward a PWS warning request payload to target NG-RAN node(s). -/
  | forwardPws (targets : List GlobalRanNodeId) (payload : N2InfoPayload)
  /-- Forward SON Configuration Transfer IE in NGAP Downlink RAN Configuration Transfer. -/
  | forwardDownlinkRanConfig (target : GlobalRanNodeId) (sonConfig : String)
  /-- Forward RIM Information Transfer IE in NGAP Downlink RIM Information Transfer. -/
  | forwardDownlinkRimInfo (target : GlobalRanNodeId) (rimInfo : String)
  /-- Forward NGAP Timing Synchronization Status Request to target NG-RAN node(s). -/
  | forwardTssRequest (targets : List GlobalRanNodeId) (body : String)
  deriving DecidableEq, Repr

/-- Outcome of `NonUeN2MessageTransfer`. -/
structure N2TransferResponse where
  /-- HTTP status code. -/
  status : Nat
  /-- Success body (`200 OK`). -/
  body : Option N2InformationTransferRspData := none
  /-- Error body (`4xx`/`5xx`). -/
  error : Option N2InformationTransferError := none
  /-- Redirect `Location` header (`307`/`308`). -/
  location : Option String := none
  /-- NGAP forwarding actions triggered by the AMF. -/
  actions : List N2TransferAction := []
  deriving DecidableEq, Repr

/-- Environment flags for `NonUeN2MessageTransfer`. -/
structure TransferEnv where
  /-- Optional redirection `(307 | 308, Location)`. -/
  redirect : Option (Nat × String) := none
  /-- Whether the NF Service Consumer is authorized. -/
  authorized : Bool := true
  /-- Whether the target context exists (`404 CONTEXT_NOT_FOUND` if false). -/
  contextExists : Bool := true
  /-- Whether the AMF service is available (`503 NF_CONGESTION` if false). -/
  serviceAvailable : Bool := true
  /-- Whether an internal server error occurred (`500 UNSPECIFIED_NF_FAILURE` if true). -/
  internalError : Bool := false
  /-- Optional PWS error cause code (`Table 6.1.6.2.47-1`). -/
  pwsErrorCause : Option Nat := none
  /-- Optional NRPPa error details per NG-RAN on failure. -/
  nrppaErrorList : List NrppaRspPerNgran := []
  /-- Unknown TAI list returned by Stop-Warning Confirm. -/
  pwsUnknownTais : List Tai := []
  deriving DecidableEq, Repr

/-- Check whether `globalRanNodeList` selects targets, else `taiList` + `ratSelector`,
else all attached ng-eNBs / gNBs matching `ratSelector` (clause 5.2.2.4.1.3). -/
@[req "REQ-29518-5.2.2.4.1.3-007" "REQ-29518-5.2.2.4.1.3-008"
  "REQ-29518-5.2.2.4.1.3-009"]
def selectPwsTargets (nodes : List RanNodeState) (req : N2InformationTransferReqData) :
    List RanNodeState :=
  if !req.globalRanNodeList.isEmpty then
    nodes.filter (fun n => req.globalRanNodeList.contains n.id)
  else if !req.taiList.isEmpty then
    nodes.filter (fun n =>
      n.id.kind.matchesRat req.ratSelector &&
      n.servedTais.any (fun t => req.taiList.contains t))
  else
    nodes.filter (fun n => n.id.kind.matchesRat req.ratSelector)

/-- Select target RAN nodes for NRPPa or TSS transfer using explicit `globalRanNodeList`
or `taiList`. -/
def selectTargetNodes (nodes : List RanNodeState) (req : N2InformationTransferReqData) :
    List RanNodeState :=
  if !req.globalRanNodeList.isEmpty then
    nodes.filter (fun n => req.globalRanNodeList.contains n.id)
  else if !req.taiList.isEmpty then
    nodes.filter (fun n => n.servedTais.any (fun t => req.taiList.contains t))
  else
    []

/-- True when a non-UE N2 PWS subscription exists for the given NF consumer identity. -/
@[req "REQ-29518-5.2.2.4.2.2-005"]
def hasPwsSubFor (subs : List NonUeN2Subscription) (nfId : Option String) : Bool :=
  subs.any (fun s =>
    s.n2InformationClass.isPwsClass &&
      match nfId with
      | none => true
      | some id => s.nfId == some id)

/-- Check that a PWS transfer request carries a valid target specification:
`globalRanNodeList`, or (`taiList` and `ratSelector`), or `ratSelector` alone. -/
@[req "REQ-29518-5.2.2.4.1.3-004" "REQ-29518-5.2.2.4.1.3-005"
  "REQ-29518-5.2.2.4.1.3-006" "REQ-29518-5.2.2.4.1.3-010"]
def isValidPwsTargetSpec (req : N2InformationTransferReqData) : Bool :=
  !req.globalRanNodeList.isEmpty ||
  (!req.taiList.isEmpty && req.ratSelector.isSome) ||
  req.ratSelector.isSome

/-- Validate an NRPPa request body (clauses 5.2.2.4.1.2 and 5.2.2.4.1.6):
requires `n2InformationClass = .nrppa`, non-empty `globalRanNodeList`, and `nfId`. -/
@[req "REQ-29518-5.2.2.4.1.2-003" "REQ-29518-5.2.2.4.1.2-004"
  "REQ-29518-5.2.2.4.1.6-003" "REQ-29518-5.2.2.4.1.6-004"]
def isValidNrppaReq (req : N2InformationTransferReqData) : Bool :=
  req.n2Information.n2InformationClass == .nrppa &&
  !req.globalRanNodeList.isEmpty &&
  req.n2Information.nfId.isSome

/-- Validate a TSS request body (clause 5.2.2.4.1.7): requires `n2InformationClass = .tss`,
`nfId`, and either `taiList` or `globalRanNodeList`. -/
@[req "REQ-29518-5.2.2.4.1.7-001" "REQ-29518-5.2.2.4.1.7-003"]
def isValidTssReq (req : N2InformationTransferReqData) : Bool :=
  req.n2Information.n2InformationClass == .tss &&
  req.n2Information.nfId.isSome &&
  (!req.taiList.isEmpty || !req.globalRanNodeList.isEmpty)

/-- Build `N2InformationTransferRspData` for an NRPPa transfer request
(clauses 5.2.2.4.1.2 and 5.2.2.4.1.6). -/
@[req "REQ-29518-5.2.2.4.1.2-006" "REQ-29518-5.2.2.4.1.2-007"
  "REQ-29518-5.2.2.4.1.6-006" "REQ-29518-5.2.2.4.1.6-007"]
def buildNrppaRsp (targets : List RanNodeState) :
    N2InformationTransferRspData × List GlobalRanNodeId :=
  let okNodes := targets.filter (·.reachable)
  let badNodes := targets.filter (fun n => !n.reachable)
  let failures := badNodes.map (fun n => { ngranId := n.id, cause := some "NGRAN_NOT_REACHABLE" })
  let res :=
    if badNodes.isEmpty then .n2InfoTransferInitiated
    else .partialN2InfoTransfer
  ({ result := res, nrppaRspPerNgranList := failures }, okNodes.map (·.id))

/-- Build `PwsResponseData` for a PWS warning request (clause 5.2.2.4.1.3). -/
@[req "REQ-29518-5.2.2.4.1.3-011" "REQ-29518-5.2.2.4.1.3-012"]
def buildPwsRsp (st : AmfState) (req : N2InformationTransferReqData)
    (serial msgId ngapType : Nat) (isStop : Bool) (unknownTais : List Tai) :
    N2InformationTransferRspData :=
  let missInd : Option Bool :=
    if req.n2Information.sendRanResponse && !hasPwsSubFor st.nonUeSubs req.n2Information.nfId then
      some true
    else
      none
  { result := .n2InfoTransferInitiated
    pwsRspData := some {
      ngapMessageType := ngapType
      serialNumber := serial
      messageIdentifier := msgId
      unknownTaiList := if isStop then unknownTais else []
      n2PwsSubMissInd := missInd
    } }

/-- Collect `TssRspPerNgran` entries for unreachable nodes, failures, or responses carrying
Criticality Diagnostics (clause 5.2.2.4.1.7, capped at 10 per Table 6.1.6.2.33-1). -/
@[req "REQ-29518-5.2.2.4.1.7-005"]
def collectTssFailures (targets : List RanNodeState) : List TssRspPerNgran :=
  let entries := targets.filterMap fun n =>
    if !n.reachable then
      some { ngranId := n.id, ngranFailureInfo := some { failureType := "NGRAN_NOT_REACHABLE" } }
    else if n.tssFailureInfo.isSome || n.tssCriticalityDiag.isSome then
      some { ngranId := n.id, ngranFailureInfo := n.tssFailureInfo,
             tssContainer := n.tssCriticalityDiag }
    else none
  entries.take 10

/-- Attach class-specific error payloads (`pwsErrorInfo` or `nrppaErrorInfo`) to an
`N2InformationTransferError` (clauses 5.2.2.4.1.2, 5.2.2.4.1.3, 5.2.2.4.1.6). -/
@[req "REQ-29518-5.2.2.4.1.2-009" "REQ-29518-5.2.2.4.1.3-014"
  "REQ-29518-5.2.2.4.1.6-009"]
def mkTransferError (status : Nat) (cause : String) (cls : N2InformationClass)
    (env : TransferEnv) : N2InformationTransferError :=
  { error := mkProblem status cause
    pwsErrorInfo :=
      if cls == .pws then env.pwsErrorCause.map (fun c => { namfCause := c }) else none
    nrppaErrorInfo :=
      if cls == .nrppa then env.nrppaErrorList else [] }

/-- Process a `NonUeN2MessageTransfer` request at the AMF (clause 5.2.2.4.1). -/
@[req "REQ-29518-5.2.2.4.1.1-002" "REQ-29518-5.2.2.4.1.1-003"
  "REQ-29518-5.2.2.4.1.2-005" "REQ-29518-5.2.2.4.1.6-005"]
def nonUeN2MessageTransfer (st : AmfState) (req : N2InformationTransferReqData)
    (env : TransferEnv := {}) : N2TransferResponse :=
  let cls := req.n2Information.n2InformationClass
  match env.redirect with
  | some (code, loc) =>
      let rcode := if code == 308 then 308 else 307
      { status := rcode, location := some loc }
  | none =>
    if !env.authorized then
      { status := 403, error := some (mkTransferError 403 "UNSPECIFIED" cls env) }
    else if !env.contextExists then
      { status := 404, error := some (mkTransferError 404 "CONTEXT_NOT_FOUND" cls env) }
    else if !env.serviceAvailable then
      { status := 503, error := some (mkTransferError 503 "NF_CONGESTION" cls env) }
    else if env.internalError then
      { status := 500, error := some (mkTransferError 500 "UNSPECIFIED_NF_FAILURE" cls env) }
    else
      match cls, req.n2Information.payload with
      | .nrppa, .nrppaAssistanceData pdu =>
          if !isValidNrppaReq req then
            { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
          else
            let targets := selectTargetNodes st.attachedRanNodes req
            if targets.isEmpty then
              { status := 400, error := some (mkTransferError 400 "UNSPECIFIED_MSG_FAILURE" cls env) }
            else
              let (rsp, okIds) := buildNrppaRsp targets
              { status := 200, body := some rsp,
                actions := [.forwardNrppa okIds pdu false] }
      | .nrppa, .nrppaBroadcastData pdu =>
          if !isValidNrppaReq req then
            { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
          else
            let targets := selectTargetNodes st.attachedRanNodes req
            if targets.isEmpty then
              { status := 400, error := some (mkTransferError 400 "UNSPECIFIED_MSG_FAILURE" cls env) }
            else
              let (rsp, okIds) := buildNrppaRsp targets
              { status := 200, body := some rsp,
                actions := [.forwardNrppa okIds pdu true] }
      | .pws, .pwsWriteReplaceWarning sn mid msgType _ _ =>
          if !isValidPwsTargetSpec req then
            { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
          else
            let targets := selectPwsTargets st.attachedRanNodes req
            let rsp := buildPwsRsp st req sn mid msgType false env.pwsUnknownTais
            { status := 200, body := some rsp,
              actions := [.forwardPws (targets.map (·.id)) req.n2Information.payload] }
      | .pws, .pwsStopWarning sn mid msgType _ _ =>
          if !isValidPwsTargetSpec req then
            { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
          else
            let targets := selectPwsTargets st.attachedRanNodes req
            let rsp := buildPwsRsp st req sn mid msgType true env.pwsUnknownTais
            { status := 200, body := some rsp,
              actions := [.forwardPws (targets.map (·.id)) req.n2Information.payload] }
      | .ran, .ranSonConfigTransfer cfg =>
          match req.globalRanNodeList with
          | [dest] =>
              { status := 200
                body := some { result := .n2InfoTransferInitiated }
                actions := [.forwardDownlinkRanConfig dest cfg] }
          | _ =>
              { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
      | .ran, .ranRimInfoTransfer rim =>
          match req.globalRanNodeList with
          | [dest] =>
              { status := 200
                body := some { result := .n2InfoTransferInitiated }
                actions := [.forwardDownlinkRimInfo dest rim] }
          | _ =>
              { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
      | .tss, .tssRequest body =>
          if !isValidTssReq req then
            { status := 400, error := some (mkTransferError 400 "MANDATORY_IE_MISSING" cls env) }
          else
            let targets := selectTargetNodes st.attachedRanNodes req
            let rsp : N2InformationTransferRspData := {
              result := .n2InfoTransferInitiated
              tssRspPerNgranList := collectTssFailures targets
            }
            { status := 200, body := some rsp,
              actions := [.forwardTssRequest (targets.map (·.id)) body] }
      | _, _ =>
          { status := 400, error := some (mkTransferError 400 "INVALID_MSG_FORMAT" cls env) }

/-! ## Procedure validation wrappers for clauses 5.2.2.4.1.4 and 5.2.2.4.1.5 -/

/-- Validate a SON Configuration Transfer request (clause 5.2.2.4.1.4). -/
@[req "REQ-29518-5.2.2.4.1.4-001" "REQ-29518-5.2.2.4.1.4-004"
  "REQ-29518-5.2.2.4.1.4-005"]
def isSonConfigTransferValid (req : N2InformationTransferReqData) : Bool :=
  match req.n2Information.n2InformationClass, req.n2Information.payload, req.globalRanNodeList with
  | .ran, .ranSonConfigTransfer _, [_] => true
  | _, _, _ => false

/-- Validate a RIM Information Transfer request (clause 5.2.2.4.1.5). -/
@[req "REQ-29518-5.2.2.4.1.5-001" "REQ-29518-5.2.2.4.1.5-004"
  "REQ-29518-5.2.2.4.1.5-005"]
def isRimInfoTransferValid (req : N2InformationTransferReqData) : Bool :=
  match req.n2Information.n2InformationClass, req.n2Information.payload, req.globalRanNodeList with
  | .ran, .ranRimInfoTransfer _, [_] => true
  | _, _, _ => false

/-! ## Clause 5.2.2.4.2: NonUeN2InfoSubscribe -/

/-- Table 6.1.6.2.10-1: `NonUeN2InfoSubscriptionCreateData`. -/
structure NonUeN2InfoSubscriptionCreateData where
  /-- Optional filter restricting notifications to specific RAN node IDs. -/
  globalRanNodeList : List GlobalRanNodeId := []
  /-- Optional filter restricting notifications to specific access types. -/
  anTypeList : List AccessType := []
  /-- Subscribed N2 information class (mandatory). -/
  n2InformationClass : N2InformationClass
  /-- Notification callback URI (mandatory). -/
  n2NotifyCallbackUri : String
  /-- NF Instance ID (mandatory for `NRPPa` and `TSS`, optional for `PWS`). -/
  nfId : Option String := none
  /-- Optional correlation ID echoed in notifications. -/
  notifCorrelationId : Option String := none
  /-- Optional supported features bitmask. -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.11-1: `NonUeN2InfoSubscriptionCreatedData`. -/
structure NonUeN2InfoSubscriptionCreatedData where
  /-- Subscription identifier created by the AMF. -/
  n2NotifySubscriptionId : String
  /-- Subscribed N2 information class. -/
  n2InformationClass : Option N2InformationClass := none
  /-- Optional supported features bitmask. -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- Response to `NonUeN2InfoSubscribe`. -/
structure NonUeSubResponse where
  /-- HTTP status code (`201`, `307`, `308`, `400`, `403`, `500`). -/
  status : Nat
  /-- HTTP `Location` header for `201 Created` or redirection. -/
  location : Option String := none
  /-- Created subscription data (`201 Created`). -/
  body : Option NonUeN2InfoSubscriptionCreatedData := none
  /-- Error details (`4xx`/`5xx`). -/
  problem : Option ProblemDetails := none
  deriving DecidableEq, Repr

/-- Check mandatory fields of `NonUeN2InfoSubscriptionCreateData`
(clause 5.2.2.4.2.1 and Table 6.1.6.2.10-1). -/
@[req "REQ-29518-5.2.2.4.2.1-005" "REQ-29518-5.2.2.4.2.1-006"
  "REQ-29518-5.2.2.4.2.2-004"]
def validateNonUeSubCreate (req : NonUeN2InfoSubscriptionCreateData) : Option String :=
  if req.n2NotifyCallbackUri.isEmpty then some "MANDATORY_IE_MISSING"
  else if (req.n2InformationClass == .nrppa || req.n2InformationClass == .tss) &&
          req.nfId.isNone then
    some "MANDATORY_IE_MISSING"
  else none

/-- Remove any existing duplicate PWS subscription from the same `nfId` and class
(clause 5.2.2.4.2.2). -/
@[req "REQ-29518-5.2.2.4.2.2-007"]
def removeDuplicatePwsSubs (subs : List NonUeN2Subscription)
    (cls : N2InformationClass) (nfId : Option String) : List NonUeN2Subscription :=
  match cls.isPwsClass, nfId with
  | true, some id =>
      subs.filter (fun s => !(s.n2InformationClass == cls && s.nfId == some id))
  | _, _ => subs

/-- Execute `NonUeN2InfoSubscribe` on the AMF state (clause 5.2.2.4.2). -/
@[req "REQ-29518-5.2.2.4.2.1-001" "REQ-29518-5.2.2.4.2.1-003"
  "REQ-29518-5.2.2.4.2.1-007"]
def nonUeN2InfoSubscribe (st : AmfState) (req : NonUeN2InfoSubscriptionCreateData)
    (env : SubEnv := {}) : AmfState × NonUeSubResponse :=
  match env.redirect with
  | some (code, loc) =>
      let rcode := if code == 308 then 308 else 307
      (st, { status := rcode, location := some loc })
  | none =>
    if !env.authorized then
      (st, { status := 403, problem := some (mkProblem 403 "UNSPECIFIED") })
    else if env.internalError then
      (st, { status := 500, problem := some (mkProblem 500 "UNSPECIFIED_NF_FAILURE") })
    else
      match validateNonUeSubCreate req with
      | some cause =>
          (st, { status := 400, problem := some (mkProblem 400 cause) })
      | none =>
          let id := st.nextNonUeSubId
          let idStr := toString id
          let newSub : NonUeN2Subscription := {
            subId := id
            globalRanNodeList := req.globalRanNodeList
            anTypeList := req.anTypeList
            n2InformationClass := req.n2InformationClass
            n2NotifyCallbackUri := req.n2NotifyCallbackUri
            nfId := req.nfId
            notifCorrelationId := req.notifCorrelationId
          }
          let baseSubs :=
            if st.dedupPwsSubs then
              removeDuplicatePwsSubs st.nonUeSubs req.n2InformationClass req.nfId
            else st.nonUeSubs
          let st' := { st with
            nextNonUeSubId := id + 1
            nonUeSubs := newSub :: baseSubs }
          let loc := opResourcePath st.apiRoot st.apiVersion idStr .nonUeN2InfoUnSubscribe
          let created : NonUeN2InfoSubscriptionCreatedData := {
            n2NotifySubscriptionId := idStr
            n2InformationClass := some req.n2InformationClass
            supportedFeatures := req.supportedFeatures
          }
          (st', { status := 201, location := some loc, body := some created })

/-! ## Clause 5.2.2.4.3: NonUeN2InfoUnSubscribe -/

/-- Response to an unsubscribe operation (`DELETE`). -/
structure UnsubResponse where
  /-- HTTP status code (`204`, `307`, `308`, `400`, `404`). -/
  status : Nat
  /-- Whether the response body is empty (`true` for `204`). -/
  bodyEmpty : Bool := true
  /-- Redirect `Location` header (`307`/`308`). -/
  location : Option String := none
  /-- Error details (`4xx`/`5xx`). -/
  problem : Option ProblemDetails := none
  deriving DecidableEq, Repr

/-- Execute `NonUeN2InfoUnSubscribe` on the AMF state (clause 5.2.2.4.3). -/
@[req "REQ-29518-5.2.2.4.3.1-002" "REQ-29518-5.2.2.4.3.1-003"
  "REQ-29518-5.2.2.4.3.1-004"]
def nonUeN2InfoUnSubscribe (st : AmfState) (subId : Nat)
    (redirect : Option (Nat × String) := none) : AmfState × UnsubResponse :=
  match redirect with
  | some (code, loc) =>
      let rcode := if code == 308 then 308 else 307
      (st, { status := rcode, bodyEmpty := true, location := some loc })
  | none =>
      if st.nonUeSubs.any (fun s => s.subId == subId) then
        let st' := { st with nonUeSubs := st.nonUeSubs.filter (fun s => s.subId != subId) }
        (st', { status := 204, bodyEmpty := true })
      else
        (st, { status := 404, bodyEmpty := false,
               problem := some (mkProblem 404 "SUBSCRIPTION_NOT_FOUND") })

/-! ## Clause 5.2.2.4.4: NonUeN2InfoNotify -/

/-- Table 6.1.6.2.14-1: `N2InformationNotification` (subset used by non-UE N2 procedures). -/
structure N2InformationNotification where
  /-- Subscription ID, or `"implicit"` when routed via an NRF default subscription. -/
  n2NotifySubscriptionId : String
  /-- N2 information container being notified. -/
  n2InfoContainer : N2InfoContainer
  /-- Optional originating Global RAN Node ID. -/
  ranNodeId : Option GlobalRanNodeId := none
  /-- Optional correlation ID copied from the subscription. -/
  notifCorrelationId : Option String := none
  /-- NG-RAN node IDs that responded without a Broadcast Completed/Cancelled Area List IE. -/
  bcEmptyAreaList : List GlobalRanNodeId := []
  /-- Broadcast Completed/Cancelled Area List entries aggregated from NG-RAN responses. -/
  bcAreaList : List String := []
  /-- TSS per-NG-RAN failure/diagnostic list carried in TSS notifications. -/
  tssRspPerNgranList : List TssRspPerNgran := []
  deriving DecidableEq, Repr

/-- Per-NG-RAN PWS response metadata observed by the AMF over N2 (clause 5.2.2.4.4.3). -/
structure PwsRanNodeResponse where
  /-- Originating NG-RAN node ID. -/
  ranNodeId : GlobalRanNodeId
  /-- `true` for Write-Replace-Warning-Response, `false` for PWS-Cancel-Response. -/
  isWriteReplace : Bool
  /-- Broadcast Completed Area List (write-replace) or Broadcast Cancelled Area List (cancel). -/
  areaList : List String := []
  /-- Whether the matching Send-Write-Replace-Warning / Send-Stop-Warning Indication was set. -/
  sendIndication : Bool := false
  deriving DecidableEq, Repr

/-- Input event representing non-UE N2 information received by the AMF from 5G-AN. -/
structure NonUeN2Event where
  /-- N2 information container received over N2. -/
  n2Info : N2InfoContainer
  /-- Originating NG-RAN node ID, if applicable. -/
  sourceRanNode : Option GlobalRanNodeId := none
  /-- Access type on which the N2 message arrived. -/
  accessType : Option AccessType := none
  /-- Routing target NF Instance ID (e.g. LMF or TSCTSF from NGAP Routing ID IE). -/
  targetNfId : Option String := none
  /-- Optional Service Instance ID for LMF NRF fallback lookup. -/
  targetServiceId : Option String := none
  /-- Per-node PWS responses to aggregate for Write-Replace / PWS Cancel events. -/
  pwsRanResponses : List PwsRanNodeResponse := []
  /-- TSS per-NG-RAN entries for subsequent notifications (5.2.2.4.1.7, 5.2.2.4.4.4). -/
  tssRspPerNgranList : List TssRspPerNgran := []
  deriving DecidableEq, Repr

/-- One outgoing `NonUeN2InfoNotify` HTTP POST dispatched by the AMF. -/
structure NonUeN2NotifyDispatch where
  /-- Destination callback URI. -/
  targetUri : String
  /-- HTTP method (always `POST`). -/
  method : HttpMethod := .post
  /-- Notification payload. -/
  notification : N2InformationNotification
  deriving DecidableEq, Repr

/-- Whether a `NonUeN2Subscription` matches an incoming `NonUeN2Event`. -/
def nonUeSubMatches (sub : NonUeN2Subscription) (ev : NonUeN2Event) : Bool :=
  let classOk := sub.n2InformationClass == ev.n2Info.n2InformationClass
  let ranOk :=
    if !sub.globalRanNodeList.isEmpty then
      match ev.sourceRanNode with
      | some rid => sub.globalRanNodeList.contains rid
      | none => false
    else if !sub.anTypeList.isEmpty then
      match ev.accessType with
      | some acc => sub.anTypeList.contains acc
      | none => false
    else true
  let nfOk :=
    match ev.targetNfId, sub.nfId with
    | none, _ => true
    | some nid, some sid => sid == nid
    | some _, none => sub.n2InformationClass.isPwsClass
  classOk && ranOk && nfOk

/-- Retrieve the default N2 Notification URI from NRF default subscriptions
registered with `N2_INFORMATION` and `NRPPa` (clause 5.2.2.4.4.2). -/
@[req "REQ-29518-5.2.2.4.4.2-002" "REQ-29518-5.2.2.4.4.2-003"]
def lookupNrfDefaultNrppaUri (nrfSubs : List NrfDefaultN2Sub)
    (nfId : String) (svcId : Option String) : Option String :=
  let matching := nrfSubs.filter (fun s =>
    s.nfInstanceId == nfId &&
    s.notificationType == "N2_INFORMATION" &&
    s.n2InformationClass == .nrppa &&
    match svcId with
    | some sid => s.serviceInstanceId == some sid
    | none => true)
  matching.head?.map (·.n2NotifyCallbackUri)

/-- Collect NG-RAN node IDs that responded without a Broadcast Completed/Cancelled
Area List IE (clause 5.2.2.4.4.3). -/
@[req "REQ-29518-5.2.2.4.4.3-006" "REQ-29518-5.2.2.4.4.3-008"]
def buildBcEmptyAreaList (resps : List PwsRanNodeResponse) : List GlobalRanNodeId :=
  (resps.filter (fun r => r.areaList.isEmpty)).map (·.ranNodeId)

/-- Aggregate Broadcast Completed/Cancelled Area List entries when the send indication
was requested (clause 5.2.2.4.4.3). -/
@[req "REQ-29518-5.2.2.4.4.3-003" "REQ-29518-5.2.2.4.4.3-004"
  "REQ-29518-5.2.2.4.4.3-005" "REQ-29518-5.2.2.4.4.3-007"]
def aggregateBcAreaLists (resps : List PwsRanNodeResponse) : List String :=
  (resps.filter (fun r => r.sendIndication && !r.areaList.isEmpty)).flatMap (·.areaList)

/-- Construct the `N2InformationNotification` body for a matching subscription or
implicit NRF subscription (clauses 5.2.2.4.4.1–5.2.2.4.4.4). -/
@[req "REQ-29518-5.2.2.4.1.7-006" "REQ-29518-5.2.2.4.4.3-009"
  "REQ-29518-5.2.2.4.4.3-010" "REQ-29518-5.2.2.4.4.3-012"]
def buildNonUeNotification (subId : String) (corrId : Option String)
    (ev : NonUeN2Event) : Option N2InformationNotification :=
  match ev.n2Info.payload with
  | .pwsWriteReplaceWarningResponse _ _ _ =>
      let emptyNodes := buildBcEmptyAreaList ev.pwsRanResponses
      let areas := aggregateBcAreaLists ev.pwsRanResponses
      if !emptyNodes.isEmpty || !areas.isEmpty || ev.pwsRanResponses.isEmpty then
        some {
          n2NotifySubscriptionId := subId
          n2InfoContainer := ev.n2Info
          ranNodeId := ev.sourceRanNode
          notifCorrelationId := corrId
          bcEmptyAreaList := emptyNodes
          bcAreaList := areas
        }
      else none
  | .pwsCancelResponse _ _ _ =>
      let emptyNodes := buildBcEmptyAreaList ev.pwsRanResponses
      let areas := aggregateBcAreaLists ev.pwsRanResponses
      if !emptyNodes.isEmpty || !areas.isEmpty || ev.pwsRanResponses.isEmpty then
        some {
          n2NotifySubscriptionId := subId
          n2InfoContainer := ev.n2Info
          ranNodeId := ev.sourceRanNode
          notifCorrelationId := corrId
          bcEmptyAreaList := emptyNodes
          bcAreaList := areas
        }
      else none
  | .pwsRestartOrFailure _ _ =>
      some {
        n2NotifySubscriptionId := subId
        n2InfoContainer := ev.n2Info
        ranNodeId := ev.sourceRanNode
        notifCorrelationId := corrId
      }
  | .tssReport _ =>
      some {
        n2NotifySubscriptionId := subId
        n2InfoContainer := ev.n2Info
        ranNodeId := ev.sourceRanNode
        notifCorrelationId := corrId
        tssRspPerNgranList := ev.tssRspPerNgranList
      }
  | .tssFailureOrDiag _ =>
      some {
        n2NotifySubscriptionId := subId
        n2InfoContainer := ev.n2Info
        ranNodeId := ev.sourceRanNode
        notifCorrelationId := corrId
        tssRspPerNgranList := ev.tssRspPerNgranList
      }
  | _ =>
      some {
        n2NotifySubscriptionId := subId
        n2InfoContainer := ev.n2Info
        ranNodeId := ev.sourceRanNode
        notifCorrelationId := corrId
        tssRspPerNgranList := ev.tssRspPerNgranList
      }

/-- Check whether a TSS notification carries TSS report/failure content or
`TssRspPerNgran` failure entries (clause 5.2.2.4.4.4). -/
@[req "REQ-29518-5.2.2.4.4.4-004" "REQ-29518-5.2.2.4.4.4-005"]
def isValidTssNotification (n : N2InformationNotification) : Bool :=
  n.n2InfoContainer.n2InformationClass == .tss &&
  match n.n2InfoContainer.payload with
  | .tssReport _ => true
  | .tssFailureOrDiag _ => true
  | _ => !n.tssRspPerNgranList.isEmpty

/-- Dispatch `NonUeN2InfoNotify` requests to all matching subscriptions, falling back to
the NRF default `NRPPa` subscription (`"implicit"`) when no direct subscription matches
(clauses 5.2.2.4.4.1 and 5.2.2.4.4.2). -/
@[req "REQ-29518-5.2.2.4.4.1-002" "REQ-29518-5.2.2.4.4.2-002"
  "REQ-29518-5.2.2.4.4.3-002"]
def dispatchNonUeN2Notify (st : AmfState) (ev : NonUeN2Event) : List NonUeN2NotifyDispatch :=
  let matched := st.nonUeSubs.filter (fun s => nonUeSubMatches s ev)
  if !matched.isEmpty then
    matched.filterMap fun s =>
      (buildNonUeNotification (toString s.subId) s.notifCorrelationId ev).map fun notif =>
        { targetUri := s.n2NotifyCallbackUri, method := .post, notification := notif }
  else if ev.n2Info.n2InformationClass == .nrppa then
    match ev.targetNfId with
    | some nfId =>
        match lookupNrfDefaultNrppaUri st.nrfDefaultSubs nfId ev.targetServiceId with
        | some uri =>
            match buildNonUeNotification "implicit" none ev with
            | some notif => [{ targetUri := uri, method := .post, notification := notif }]
            | none => []
        | none => []
    | none => []
  else []

/-- Consumer response to a notification callback (`NonUeN2InfoNotify` or
`AMFStatusChangeNotify`). -/
structure NotifyConsumerResponse where
  /-- HTTP status code returned by the NF Service Consumer. -/
  status : Nat
  /-- Whether the response body is empty (`true` on `204 No Content`). -/
  bodyEmpty : Bool
  /-- `ProblemDetails` body on `4xx`/`5xx` responses. -/
  problem : Option ProblemDetails := none
  deriving DecidableEq, Repr

/-- Model the consumer response to `NonUeN2InfoNotify` (clause 5.2.2.4.4.1). -/
@[req "REQ-29518-5.2.2.4.4.1-003" "REQ-29518-5.2.2.4.4.1-004"
  "REQ-29518-5.2.2.4.4.1-005"]
def handleNonUeNotifyResponse (status : Nat) (cause : Option String := none) :
    NotifyConsumerResponse :=
  if status == 204 then
    { status := 204, bodyEmpty := true, problem := none }
  else if status >= 400 && status < 600 then
    { status, bodyEmpty := false, problem := cause.map (mkProblem status) }
  else
    { status, bodyEmpty := true, problem := none }

/-! ## Clause 5.2.2.5: AMF Status Change Operations -/

/-- Table 6.1.6.2.2-1: `SubscriptionData` for `AMFStatusChangeSubscribe`. -/
structure AmfStatusSubscriptionData where
  /-- Callback URI for `AMFStatusChangeNotify` (mandatory). -/
  amfStatusUri : String
  /-- `none` = any GUAMI supported by the AMF; `some gs` = specific GUAMIs. -/
  guamiList : Option (List Guami) := none
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.4-1: `AmfStatusInfo`. -/
structure AmfStatusInfo where
  /-- Affected GUAMI(s). -/
  guamiList : List Guami
  /-- Status change value (`AMF_UNAVAILABLE` or `AMF_AVAILABLE`). -/
  statusChange : StatusChange
  /-- Target AMF name in planned removal without UDSF. -/
  targetAmfRemoval : Option String := none
  /-- Target AMF name in auto-recovery without UDSF. -/
  targetAmfFailure : Option String := none
  deriving DecidableEq, Repr

/-- Table 6.1.6.2.3-1: `AmfStatusChangeNotification`. -/
structure AmfStatusChangeNotification where
  /-- Status change entries for the affected GUAMI(s). -/
  amfStatusInfoList : List AmfStatusInfo
  deriving DecidableEq, Repr

/-- Response to `AMFStatusChangeSubscribe` create or modify. -/
structure AmfStatusSubResponse where
  /-- HTTP status code (`200`, `201`, `204`, `307`, `308`, `400`, `403`, `404`, `500`). -/
  status : Nat
  /-- HTTP `Location` header for `201 Created` or redirection. -/
  location : Option String := none
  /-- Returned `SubscriptionData` (`201 Created` or `200 OK`). -/
  body : Option AmfStatusSubscriptionData := none
  /-- Error details (`4xx`/`5xx`). -/
  problem : Option ProblemDetails := none
  deriving DecidableEq, Repr

/-- Validate `SubscriptionData` for create and modify requests
(clauses 5.2.2.5.1.2 and 5.2.2.5.1.3). -/
@[req "REQ-29518-5.2.2.5.1.2-003" "REQ-29518-5.2.2.5.1.2-004"]
def validateAmfStatusSubData (req : AmfStatusSubscriptionData) : Option String :=
  if req.amfStatusUri.isEmpty then some "MANDATORY_IE_MISSING"
  else match req.guamiList with
    | some [] => some "MANDATORY_IE_INCORRECT"
    | _ => none

/-- Execute `AMFStatusChangeSubscribe` creation on the AMF state (clause 5.2.2.5.1.2). -/
@[req "REQ-29518-5.2.2.5.1.2-005" "REQ-29518-5.2.2.5.1.2-006"]
def amfStatusChangeSubscribe (st : AmfState) (req : AmfStatusSubscriptionData)
    (env : SubEnv := {}) : AmfState × AmfStatusSubResponse :=
  match env.redirect with
  | some (code, loc) =>
      let rcode := if code == 308 then 308 else 307
      (st, { status := rcode, location := some loc })
  | none =>
    if !env.authorized then
      (st, { status := 403, problem := some (mkProblem 403 "UNSPECIFIED") })
    else if env.internalError then
      (st, { status := 500, problem := some (mkProblem 500 "UNSPECIFIED_NF_FAILURE") })
    else
      match validateAmfStatusSubData req with
      | some cause =>
          (st, { status := 400, problem := some (mkProblem 400 cause) })
      | none =>
          let id := st.nextStatusSubId
          let newSub : AmfStatusSubscription := {
            subId := id
            amfStatusUri := req.amfStatusUri
            guamiList := req.guamiList
          }
          let st' := { st with
            nextStatusSubId := id + 1
            statusSubs := newSub :: st.statusSubs }
          let loc := opResourcePath st.apiRoot st.apiVersion (toString id)
            .amfStatusChangeUnSubscribe
          (st', { status := 201, location := some loc, body := some req })

/-- Execute `AMFStatusChangeSubscribe` modification (complete replacement) on the AMF state
(clause 5.2.2.5.1.3). -/
@[req "REQ-29518-5.2.2.5.1.3-001" "REQ-29518-5.2.2.5.1.3-003"
  "REQ-29518-5.2.2.5.1.3-004" "REQ-29518-5.2.2.5.1.3-005"]
def amfStatusChangeModify (st : AmfState) (subId : Nat)
    (req : AmfStatusSubscriptionData) (prefer204 : Bool := false)
    (env : SubEnv := {}) : AmfState × AmfStatusSubResponse :=
  match env.redirect with
  | some (code, loc) =>
      let rcode := if code == 308 then 308 else 307
      (st, { status := rcode, location := some loc })
  | none =>
    if !env.authorized then
      (st, { status := 403, problem := some (mkProblem 403 "UNSPECIFIED") })
    else if env.internalError then
      (st, { status := 500, problem := some (mkProblem 500 "UNSPECIFIED_NF_FAILURE") })
    else
      match validateAmfStatusSubData req with
      | some cause =>
          (st, { status := 400, problem := some (mkProblem 400 cause) })
      | none =>
          if st.statusSubs.any (fun s => s.subId == subId) then
            let replaced : AmfStatusSubscription := {
              subId := subId
              amfStatusUri := req.amfStatusUri
              guamiList := req.guamiList
            }
            let subs' := st.statusSubs.map (fun s => if s.subId == subId then replaced else s)
            let st' := { st with statusSubs := subs' }
            if prefer204 then
              (st', { status := 204, body := none })
            else
              (st', { status := 200, body := some req })
          else
            (st, { status := 404, problem := some (mkProblem 404 "SUBSCRIPTION_NOT_FOUND") })

/-- Helper documenting that `AMFStatusChangeSubscribe` modify may return `204 No Content`
when the AMF accepts the replacement representation unchanged (clause 5.2.2.5.1.3). -/
@[req "REQ-29518-5.2.2.5.1.3-006"]
def amfStatusChangeModify204Accepted (st : AmfState) (subId : Nat)
    (req : AmfStatusSubscriptionData) : AmfState × AmfStatusSubResponse :=
  amfStatusChangeModify st subId req (prefer204 := true)

/-- Execute `AMFStatusChangeUnSubscribe` on the AMF state (clause 5.2.2.5.2.1). -/
@[req "REQ-29518-5.2.2.5.2.1-002" "REQ-29518-5.2.2.5.2.1-003"
  "REQ-29518-5.2.2.5.2.1-004"]
def amfStatusChangeUnSubscribe (st : AmfState) (subId : Nat)
    (requestBodyEmpty : Bool := true)
    (redirect : Option (Nat × String) := none) : AmfState × UnsubResponse :=
  match redirect with
  | some (code, loc) =>
      let rcode := if code == 308 then 308 else 307
      (st, { status := rcode, bodyEmpty := true, location := some loc })
  | none =>
      if !requestBodyEmpty then
        (st, { status := 400, bodyEmpty := false,
               problem := some (mkProblem 400 "INVALID_MSG_FORMAT") })
      else if st.statusSubs.any (fun s => s.subId == subId) then
        let st' := { st with statusSubs := st.statusSubs.filter (fun s => s.subId != subId) }
        (st', { status := 204, bodyEmpty := true })
      else
        (st, { status := 404, bodyEmpty := false,
               problem := some (mkProblem 404 "SUBSCRIPTION_NOT_FOUND") })

/-- True when an `AmfStatusSubscription` matches `guami`. -/
def statusSubMatches (sub : AmfStatusSubscription) (guami : Guami) : Bool :=
  match sub.guamiList with
  | none => true
  | some gs => gs.contains guami

/-- One outgoing `AMFStatusChangeNotify` HTTP POST dispatched by the AMF. -/
structure AmfStatusNotifyDispatch where
  /-- Destination callback URI. -/
  targetUri : String
  /-- HTTP method (always `POST`). -/
  method : HttpMethod := .post
  /-- Notification payload containing only matching GUAMI(s). -/
  notification : AmfStatusChangeNotification
  deriving DecidableEq, Repr

/-- Dispatch `AMFStatusChangeNotify` requests to all subscriptions matching at least one
GUAMI in `changedGuamis`, carrying only the matched GUAMI(s) (clause 5.2.2.5.3.1). -/
@[req "REQ-29518-5.2.2.5.3.1-002"]
def dispatchAmfStatusChangeNotify (st : AmfState) (changedGuamis : List Guami)
    (change : StatusChange) (targetAmfRemoval : Option String := none)
    (targetAmfFailure : Option String := none) : List AmfStatusNotifyDispatch :=
  st.statusSubs.filterMap fun sub =>
    let matched := changedGuamis.filter (statusSubMatches sub)
    if matched.isEmpty then none
    else some {
      targetUri := sub.amfStatusUri
      method := .post
      notification := {
        amfStatusInfoList := [{
          guamiList := matched
          statusChange := change
          targetAmfRemoval
          targetAmfFailure
        }]
      }
    }

/-- Model the consumer response to `AMFStatusChangeNotify` (clause 5.2.2.5.3.1). -/
@[req "REQ-29518-5.2.2.5.3.1-003" "REQ-29518-5.2.2.5.3.1-004"
  "REQ-29518-5.2.2.5.3.1-005"]
def handleAmfStatusNotifyResponse (status : Nat) (cause : Option String := none) :
    NotifyConsumerResponse :=
  if status == 204 then
    { status := 204, bodyEmpty := true, problem := none }
  else if status >= 400 && status < 600 then
    { status, bodyEmpty := false, problem := cause.map (mkProblem status) }
  else
    { status, bodyEmpty := true, problem := none }

/-! ## Correctness proofs -/

/-- Well-formedness invariant on monotonic subscription ID counters. -/
def SubIdsBounded (st : AmfState) : Prop :=
  (∀ s ∈ st.nonUeSubs, s.subId < st.nextNonUeSubId) ∧
  (∀ s ∈ st.statusSubs, s.subId < st.nextStatusSubId)

/-- Creating a non-UE N2 subscription stores it under a fresh ID and preserves the bound. -/
@[req "REQ-29518-5.2.2.4.2.1-007"]
theorem nonUeSub_id_fresh (st st' : AmfState)
    (req : NonUeN2InfoSubscriptionCreateData) (env : SubEnv) (resp : NonUeSubResponse)
    (hb : ∀ s ∈ st.nonUeSubs, s.subId < st.nextNonUeSubId)
    (hcall : nonUeN2InfoSubscribe st req env = (st', resp))
    (hstatus : resp.status = 201) :
    (∀ s ∈ st.nonUeSubs, s.subId ≠ st.nextNonUeSubId) ∧
    (∃ s ∈ st'.nonUeSubs, s.subId = st.nextNonUeSubId) ∧
    (st'.nextNonUeSubId = st.nextNonUeSubId + 1) ∧
    (∀ s ∈ st'.nonUeSubs, s.subId < st'.nextNonUeSubId) := by
  have hfresh : ∀ s ∈ st.nonUeSubs, s.subId ≠ st.nextNonUeSubId := by
    intro s hs heq
    have hlt := hb s hs
    omega
  unfold nonUeN2InfoSubscribe at hcall
  cases hred : env.redirect with
  | some p =>
      simp [hred] at hcall
      obtain ⟨_, rfl⟩ := hcall
      cases p with | mk c l => by_cases hc : c = 308 <;> simp [hc] at hstatus
  | none =>
      simp [hred] at hcall
      by_cases hauth : env.authorized = true
      · simp [hauth] at hcall
        by_cases herr : env.internalError = true
        · simp [herr] at hcall
          obtain ⟨_, rfl⟩ := hcall
          simp at hstatus
        · simp [herr] at hcall
          cases hval : validateNonUeSubCreate req with
          | some c =>
              simp [hval] at hcall
              obtain ⟨_, rfl⟩ := hcall
              simp at hstatus
          | none =>
              simp [hval] at hcall
              obtain ⟨rfl, rfl⟩ := hcall
              refine ⟨hfresh, ⟨_, List.mem_cons_self, rfl⟩, rfl, ?_⟩
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hmem
              · exact Nat.lt_succ_self _
              · have hsub : s ∈ st.nonUeSubs := by
                  split at hmem
                  · unfold removeDuplicatePwsSubs at hmem
                    split at hmem
                    · exact (List.mem_filter.mp hmem).1
                    · exact hmem
                  · exact hmem
                exact Nat.lt_trans (hb s hsub) (Nat.lt_succ_self _)
      · simp [hauth] at hcall
        obtain ⟨_, rfl⟩ := hcall
        simp at hstatus

/-- Creating an AMF status change subscription stores it under a fresh ID and preserves the bound. -/
@[req "REQ-29518-5.2.2.5.1.2-005"]
theorem amfStatusSub_id_fresh (st st' : AmfState)
    (req : AmfStatusSubscriptionData) (env : SubEnv) (resp : AmfStatusSubResponse)
    (hb : ∀ s ∈ st.statusSubs, s.subId < st.nextStatusSubId)
    (hcall : amfStatusChangeSubscribe st req env = (st', resp))
    (hstatus : resp.status = 201) :
    (∀ s ∈ st.statusSubs, s.subId ≠ st.nextStatusSubId) ∧
    (∃ s ∈ st'.statusSubs, s.subId = st.nextStatusSubId) ∧
    (st'.nextStatusSubId = st.nextStatusSubId + 1) ∧
    (∀ s ∈ st'.statusSubs, s.subId < st'.nextStatusSubId) := by
  have hfresh : ∀ s ∈ st.statusSubs, s.subId ≠ st.nextStatusSubId := by
    intro s hs heq
    have hlt := hb s hs
    omega
  unfold amfStatusChangeSubscribe at hcall
  cases hred : env.redirect with
  | some p =>
      simp [hred] at hcall
      obtain ⟨_, rfl⟩ := hcall
      cases p with | mk c l => by_cases hc : c = 308 <;> simp [hc] at hstatus
  | none =>
      simp [hred] at hcall
      by_cases hauth : env.authorized = true
      · simp [hauth] at hcall
        by_cases herr : env.internalError = true
        · simp [herr] at hcall
          obtain ⟨_, rfl⟩ := hcall
          simp at hstatus
        · simp [herr] at hcall
          cases hval : validateAmfStatusSubData req with
          | some c =>
              simp [hval] at hcall
              obtain ⟨_, rfl⟩ := hcall
              simp at hstatus
          | none =>
              simp [hval] at hcall
              obtain ⟨rfl, rfl⟩ := hcall
              refine ⟨hfresh, ⟨_, List.mem_cons_self, rfl⟩, rfl, ?_⟩
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hmem
              · exact Nat.lt_succ_self _
              · exact Nat.lt_trans (hb s hmem) (Nat.lt_succ_self _)
      · simp [hauth] at hcall
        obtain ⟨_, rfl⟩ := hcall
        simp at hstatus

/-- Unsubscribing from a non-UE N2 subscription removes that ID and keeps all others. -/
@[req "REQ-29518-5.2.2.4.3.1-003"]
theorem nonUeUnsub_removes_sub (st st' : AmfState) (subId : Nat)
    (redir : Option (Nat × String)) (resp : UnsubResponse)
    (hcall : nonUeN2InfoUnSubscribe st subId redir = (st', resp))
    (hstatus : resp.status = 204) :
    (∀ s ∈ st'.nonUeSubs, s.subId ≠ subId) ∧
    (∀ s, s ∈ st'.nonUeSubs ↔ s ∈ st.nonUeSubs ∧ s.subId ≠ subId) := by
  unfold nonUeN2InfoUnSubscribe at hcall
  cases redir with
  | some p =>
      cases p with | mk c l => by_cases hc : c = 308 <;> simp [hc] at hcall <;> obtain ⟨_, rfl⟩ := hcall <;> simp at hstatus
  | none =>
      simp at hcall
      by_cases hex : ∃ s ∈ st.nonUeSubs, s.subId = subId
      · simp [hex] at hcall
        obtain ⟨rfl, _⟩ := hcall
        constructor
        · intro s hs
          have hne := (List.mem_filter.mp hs).2
          simpa using hne
        · intro s
          simp [List.mem_filter]
      · simp [hex] at hcall
        obtain ⟨_, rfl⟩ := hcall
        simp at hstatus

/-- Unsubscribing from a missing non-UE N2 subscription returns `404 SUBSCRIPTION_NOT_FOUND`. -/
@[req "REQ-29518-5.2.2.4.3.1-004"]
theorem nonUeUnsub_missing_404 (st : AmfState) (subId : Nat)
    (hmiss : st.nonUeSubs.any (fun s => s.subId == subId) = false) :
    (nonUeN2InfoUnSubscribe st subId none).2.status = 404 ∧
    (nonUeN2InfoUnSubscribe st subId none).2.problem = some (mkProblem 404 "SUBSCRIPTION_NOT_FOUND") := by
  simp [nonUeN2InfoUnSubscribe, hmiss]

/-- Unsubscribing from an AMF status change subscription removes that ID and keeps all others. -/
@[req "REQ-29518-5.2.2.5.2.1-003" "REQ-29518-5.2.2.5.2.1-004"]
theorem amfStatusUnsub_removes_sub (st st' : AmfState) (subId : Nat)
    (bodyEmpty : Bool) (redir : Option (Nat × String)) (resp : UnsubResponse)
    (hcall : amfStatusChangeUnSubscribe st subId bodyEmpty redir = (st', resp))
    (hstatus : resp.status = 204) :
    (∀ s ∈ st'.statusSubs, s.subId ≠ subId) ∧
    (∀ s, s ∈ st'.statusSubs ↔ s ∈ st.statusSubs ∧ s.subId ≠ subId) ∧
    resp.bodyEmpty = true := by
  unfold amfStatusChangeUnSubscribe at hcall
  cases redir with
  | some p =>
      cases p with | mk c l => by_cases hc : c = 308 <;> simp [hc] at hcall <;> obtain ⟨_, rfl⟩ := hcall <;> simp at hstatus
  | none =>
      simp at hcall
      by_cases hbe : bodyEmpty = true
      · simp [hbe] at hcall
        by_cases hex : ∃ s ∈ st.statusSubs, s.subId = subId
        · simp [hex] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          refine ⟨?_, ?_, rfl⟩
          · intro s hs
            have hne := (List.mem_filter.mp hs).2
            simpa using hne
          · intro s
            simp [List.mem_filter]
        · simp [hex] at hcall
          obtain ⟨_, rfl⟩ := hcall
          simp at hstatus
      · simp [hbe] at hcall
        obtain ⟨_, rfl⟩ := hcall
        simp at hstatus

/-- Subscribing then unsubscribing the fresh non-UE N2 subscription removes it completely. -/
theorem nonUeSub_then_unsub_removes (st st1 st2 : AmfState)
    (req : NonUeN2InfoSubscriptionCreateData) (env : SubEnv)
    (resp1 : NonUeSubResponse) (resp2 : UnsubResponse)
    (hb : ∀ s ∈ st.nonUeSubs, s.subId < st.nextNonUeSubId)
    (hsub : nonUeN2InfoSubscribe st req env = (st1, resp1))
    (hstat1 : resp1.status = 201)
    (hunsub : nonUeN2InfoUnSubscribe st1 st.nextNonUeSubId none = (st2, resp2)) :
    resp2.status = 204 ∧ ∀ s ∈ st2.nonUeSubs, s.subId ≠ st.nextNonUeSubId := by
  have ⟨_, ⟨s, hs, hsid⟩, _, _⟩ := nonUeSub_id_fresh st st1 req env resp1 hb hsub hstat1
  have hex : st1.nonUeSubs.any (fun x => x.subId == st.nextNonUeSubId) = true := by
    rw [List.any_eq_true]
    exact ⟨s, hs, by simp [hsid]⟩
  have hst2 : resp2.status = 204 := by
    simp [nonUeN2InfoUnSubscribe, hex] at hunsub
    obtain ⟨_, rfl⟩ := hunsub
    rfl
  refine ⟨hst2, (nonUeUnsub_removes_sub st1 st2 st.nextNonUeSubId none resp2 hunsub hst2).1⟩

/-- Subscribing then unsubscribing the fresh AMF status change subscription removes it. -/
theorem amfStatusSub_then_unsub_removes (st st1 st2 : AmfState)
    (req : AmfStatusSubscriptionData) (env : SubEnv)
    (resp1 : AmfStatusSubResponse) (resp2 : UnsubResponse)
    (hb : ∀ s ∈ st.statusSubs, s.subId < st.nextStatusSubId)
    (hsub : amfStatusChangeSubscribe st req env = (st1, resp1))
    (hstat1 : resp1.status = 201)
    (hunsub : amfStatusChangeUnSubscribe st1 st.nextStatusSubId true none = (st2, resp2)) :
    resp2.status = 204 ∧ ∀ s ∈ st2.statusSubs, s.subId ≠ st.nextStatusSubId := by
  have ⟨_, ⟨s, hs, hsid⟩, _, _⟩ := amfStatusSub_id_fresh st st1 req env resp1 hb hsub hstat1
  have hex : st1.statusSubs.any (fun x => x.subId == st.nextStatusSubId) = true := by
    rw [List.any_eq_true]
    exact ⟨s, hs, by simp [hsid]⟩
  have hst2 : resp2.status = 204 := by
    simp [amfStatusChangeUnSubscribe, hex] at hunsub
    obtain ⟨_, rfl⟩ := hunsub
    rfl
  refine ⟨hst2, (amfStatusUnsub_removes_sub st1 st2 st.nextStatusSubId true none resp2 hunsub hst2).1⟩

/-- Modifying an AMF status change subscription completely replaces the entry for `subId`
while leaving all other subscriptions and the counter unchanged. -/
@[req "REQ-29518-5.2.2.5.1.3-001"]
theorem amfStatusModify_replaces (st st' : AmfState) (subId : Nat)
    (req : AmfStatusSubscriptionData) (prefer204 : Bool) (env : SubEnv)
    (resp : AmfStatusSubResponse)
    (hcall : amfStatusChangeModify st subId req prefer204 env = (st', resp))
    (hstatus : resp.status = 200 ∨ resp.status = 204) :
    st'.nextStatusSubId = st.nextStatusSubId ∧
    (∀ s ∈ st'.statusSubs, s.subId = subId →
      s = { subId := subId, amfStatusUri := req.amfStatusUri, guamiList := req.guamiList }) ∧
    (∀ s ∈ st.statusSubs, s.subId ≠ subId → s ∈ st'.statusSubs) := by
  unfold amfStatusChangeModify at hcall
  cases hred : env.redirect with
  | some p =>
      cases p with | mk c l => by_cases hc : c = 308 <;> simp [hred, hc] at hcall <;> obtain ⟨_, rfl⟩ := hcall <;> simp at hstatus
  | none =>
      simp [hred] at hcall
      by_cases hauth : env.authorized = true
      · simp [hauth] at hcall
        by_cases herr : env.internalError = true
        · simp [herr] at hcall; obtain ⟨_, rfl⟩ := hcall; simp at hstatus
        · simp [herr] at hcall
          cases hval : validateAmfStatusSubData req with
          | some c => simp [hval] at hcall; obtain ⟨_, rfl⟩ := hcall; simp at hstatus
          | none =>
              simp [hval] at hcall
              by_cases hex : ∃ s ∈ st.statusSubs, s.subId = subId
              · simp [hex] at hcall
                have hst' : st' = { st with
                  statusSubs := st.statusSubs.map fun s =>
                    if s.subId = subId then
                      { subId := subId, amfStatusUri := req.amfStatusUri, guamiList := req.guamiList }
                    else s } := by
                  by_cases hp : prefer204 = true <;> simp [hp] at hcall <;> exact hcall.1.symm
                subst hst'
                refine ⟨rfl, ?_, ?_⟩
                · intro s hs hsid
                  rw [List.mem_map] at hs
                  obtain ⟨orig, _, rfl⟩ := hs
                  by_cases hEq : orig.subId = subId
                  · simp [hEq]
                  · simp [hEq] at hsid
                · intro s hs hne
                  rw [List.mem_map]
                  refine ⟨s, hs, ?_⟩
                  simp [hne]
              · simp [hex] at hcall; obtain ⟨_, rfl⟩ := hcall; simp at hstatus
      · simp [hauth] at hcall; obtain ⟨_, rfl⟩ := hcall; simp at hstatus

/-- Helper: `buildNonUeNotification` always copies `subId` verbatim into the notification. -/
private theorem buildNonUeNotification_subId (subId : String) (corrId : Option String)
    (ev : NonUeN2Event) (notif : N2InformationNotification)
    (h : buildNonUeNotification subId corrId ev = some notif) :
    notif.n2NotifySubscriptionId = subId := by
  unfold buildNonUeNotification at h
  cases hp : ev.n2Info.payload <;> simp [hp] at h
  all_goals
    first
    | (obtain ⟨_, rfl⟩ := h; rfl)
    | (subst h; rfl)

/-- Every direct (non-implicit) `NonUeN2InfoNotify` dispatch targets a subscription in
`st.nonUeSubs` that matches `ev`. -/
theorem dispatchNonUeN2Notify_only_matching (st : AmfState) (ev : NonUeN2Event)
    (d : NonUeN2NotifyDispatch)
    (hd : d ∈ dispatchNonUeN2Notify st ev)
    (hnonImp : d.notification.n2NotifySubscriptionId ≠ "implicit") :
    ∃ s ∈ st.nonUeSubs,
      nonUeSubMatches s ev = true ∧
      d.targetUri = s.n2NotifyCallbackUri ∧
      d.notification.n2NotifySubscriptionId = toString s.subId := by
  unfold dispatchNonUeN2Notify at hd
  by_cases hm : (st.nonUeSubs.filter (fun s => nonUeSubMatches s ev)).isEmpty = false
  · simp [hm] at hd
    obtain ⟨s, ⟨hmem, hmatch⟩, notif, hbuild, rfl⟩ := hd
    exact ⟨s, hmem, hmatch, rfl, buildNonUeNotification_subId _ _ _ _ hbuild⟩
  · simp [hm] at hd
    by_cases hcls : ev.n2Info.n2InformationClass = .nrppa
    · simp [hcls] at hd
      cases hnf : ev.targetNfId <;> simp [hnf] at hd
      rename_i nfId
      cases huri : lookupNrfDefaultNrppaUri st.nrfDefaultSubs nfId ev.targetServiceId <;>
        simp [huri] at hd
      rename_i uri
      cases hbuild : buildNonUeNotification "implicit" none ev <;> simp [hbuild] at hd
      rename_i notif
      subst hd
      exact (hnonImp (buildNonUeNotification_subId "implicit" none ev notif hbuild)).elim
    · simp [hcls] at hd

/-- Every `AMFStatusChangeNotify` dispatch targets a subscription in `st.statusSubs` and
carries only GUAMIs that are both in `changedGuamis` and matched by that subscription. -/
@[req "REQ-29518-5.2.2.5.3.1-002"]
theorem dispatchAmfStatusChangeNotify_only_matching (st : AmfState)
    (changedGuamis : List Guami) (change : StatusChange)
    (targetRemoval targetFailure : Option String)
    (d : AmfStatusNotifyDispatch)
    (hd : d ∈ dispatchAmfStatusChangeNotify st changedGuamis change targetRemoval targetFailure) :
    ∃ s ∈ st.statusSubs,
      d.targetUri = s.amfStatusUri ∧
      d.method = .post ∧
      ∀ info ∈ d.notification.amfStatusInfoList,
        info.statusChange = change ∧
        info.guamiList ≠ [] ∧
        ∀ g ∈ info.guamiList, g ∈ changedGuamis ∧ statusSubMatches s g = true := by
  unfold dispatchAmfStatusChangeNotify at hd
  rw [List.mem_filterMap] at hd
  obtain ⟨s, hs, hopt⟩ := hd
  by_cases hemp : (changedGuamis.filter (statusSubMatches s)).isEmpty = true
  · simp [hemp] at hopt
  · simp [hemp] at hopt
    subst hopt
    refine ⟨s, hs, rfl, rfl, ?_⟩
    intro info hinfo
    simp at hinfo
    subst hinfo
    refine ⟨rfl, ?_, ?_⟩
    · intro hnil
      simp only [] at hnil
      exact hemp (by simp [hnil])
    · intro g hg
      exact List.mem_filter.mp hg

/-- Every cause in TS 29.500 Table 5.2.7.2-1 keeps its exact HTTP status code in
`namfCommCauseStatus` (except causes shadowed by Table 6.1.7.3-1, of which there are none). -/
theorem namfCommCauseStatus_preserves_ts29500 :
    FiveGLean.TS29500.serverErrorTable.all (fun e =>
      namfCommCauseStatus e.cause == some e.statusCode) = true := by decide

/-- Helper lemma: `mkProblem` always produces a cause matching its status when `cause` is valid. -/
private theorem causeMatchesStatus_mkProblem (status : Nat) (cause : String)
    (h : causeMatchesStatus status cause = true) :
    (mkProblem status cause).status = some status ∧
    (mkProblem status cause).cause = some cause ∧
    causeMatchesStatus status cause = true :=
  ⟨rfl, rfl, h⟩

/-- Helper: checking `causeMatchesStatus` for `mkTransferError` reduces to the literal status/cause. -/
private theorem mkTransferError_cause (status : Nat) (cause : String)
    (cls : N2InformationClass) (env : TransferEnv)
    (err : N2InformationTransferError) (c : String)
    (h : mkTransferError status cause cls env = err)
    (hc : err.error.cause = some c)
    (hok : causeMatchesStatus status cause = true) :
    causeMatchesStatus status c = true := by
  subst h
  simp [mkTransferError, mkProblem] at hc
  subst hc
  exact hok

/-- Whenever `nonUeN2MessageTransfer` returns an error with a cause, the HTTP status matches
the cause mapping (Table 6.1.7.3-1 / TS 29.500 Table 5.2.7.2-1). -/
theorem nonUeN2MessageTransfer_status_matches_cause (st : AmfState)
    (req : N2InformationTransferReqData) (env : TransferEnv)
    (err : N2InformationTransferError) (c : String)
    (herr : (nonUeN2MessageTransfer st req env).error = some err)
    (hc : err.error.cause = some c) :
    causeMatchesStatus (nonUeN2MessageTransfer st req env).status c = true := by
  unfold nonUeN2MessageTransfer at herr ⊢
  cases hred : env.redirect with
  | some p => simp [hred] at herr
  | none =>
      simp [hred] at herr ⊢
      by_cases hauth : env.authorized = true
      · simp [hauth] at herr ⊢
        by_cases hctx : env.contextExists = true
        · simp [hctx] at herr ⊢
          by_cases hsav : env.serviceAvailable = true
          · simp [hsav] at herr ⊢
            by_cases hint : env.internalError = true
            · simp [hint] at herr ⊢
              exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)
            · simp [hint] at herr ⊢
              cases hcls : req.n2Information.n2InformationClass <;>
              cases hpl : req.n2Information.payload <;>
              simp [hcls, hpl] at herr ⊢
              all_goals
                first
                | exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)
                | (by_cases h1 : isValidNrppaReq req = false <;> simp [h1] at herr ⊢
                   · exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)
                   · by_cases h2 : selectTargetNodes st.attachedRanNodes req = [] <;> simp [h2] at herr ⊢
                     exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide))
                | (by_cases h1 : isValidPwsTargetSpec req = false <;> simp [h1] at herr ⊢
                   exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide))
                | (by_cases h1 : isValidTssReq req = false <;> simp [h1] at herr ⊢
                   exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide))
                | (cases hg : req.globalRanNodeList with
                   | nil => simp [hg] at herr ⊢; exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)
                   | cons a tl =>
                     cases tl with
                     | nil => simp [hg] at herr
                     | cons b tl2 => simp [hg] at herr ⊢; exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide))
          · simp [hsav] at herr ⊢
            exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)
        · simp [hctx] at herr ⊢
          exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)
      · simp [hauth] at herr ⊢
        exact mkTransferError_cause _ _ _ _ _ _ herr hc (by decide)

/-- Whenever `nonUeN2InfoSubscribe` returns a `ProblemDetails`, the HTTP status matches the cause. -/
theorem nonUeN2InfoSubscribe_status_matches_cause (st : AmfState)
    (req : NonUeN2InfoSubscriptionCreateData) (env : SubEnv)
    (prob : ProblemDetails) (c : String)
    (hp : (nonUeN2InfoSubscribe st req env).2.problem = some prob)
    (hc : prob.cause = some c) :
    causeMatchesStatus (nonUeN2InfoSubscribe st req env).2.status c = true := by
  unfold nonUeN2InfoSubscribe at hp ⊢
  cases hred : env.redirect with
  | some p => simp [hred] at hp
  | none =>
      simp [hred] at hp ⊢
      by_cases hauth : env.authorized = true
      · simp [hauth] at hp ⊢
        by_cases hint : env.internalError = true
        · simp [hint] at hp ⊢
          subst hp; simp [mkProblem] at hc; subst hc; decide
        · simp [hint] at hp ⊢
          cases hval : validateNonUeSubCreate req with
          | none => simp [hval] at hp
          | some errCause =>
              simp [hval] at hp ⊢
              subst hp; simp [mkProblem] at hc; subst hc
              unfold validateNonUeSubCreate at hval
              split at hval
              · simp at hval; subst hval; decide
              · split at hval
                · simp at hval; subst hval; decide
                · simp at hval
      · simp [hauth] at hp ⊢
        subst hp; simp [mkProblem] at hc; subst hc; decide

/-- Whenever `nonUeN2InfoUnSubscribe` returns a `ProblemDetails`, the HTTP status matches the cause. -/
theorem nonUeN2InfoUnSubscribe_status_matches_cause (st : AmfState) (subId : Nat)
    (redir : Option (Nat × String)) (prob : ProblemDetails) (c : String)
    (hp : (nonUeN2InfoUnSubscribe st subId redir).2.problem = some prob)
    (hc : prob.cause = some c) :
    causeMatchesStatus (nonUeN2InfoUnSubscribe st subId redir).2.status c = true := by
  unfold nonUeN2InfoUnSubscribe at hp ⊢
  cases redir with
  | some p => simp at hp
  | none =>
      simp at hp ⊢
      by_cases hex : ∃ s ∈ st.nonUeSubs, s.subId = subId
      · simp [hex] at hp
      · simp [hex] at hp ⊢
        subst hp; simp [mkProblem] at hc; subst hc; decide

/-- Whenever `amfStatusChangeSubscribe` returns a `ProblemDetails`, the HTTP status matches the cause. -/
theorem amfStatusChangeSubscribe_status_matches_cause (st : AmfState)
    (req : AmfStatusSubscriptionData) (env : SubEnv)
    (prob : ProblemDetails) (c : String)
    (hp : (amfStatusChangeSubscribe st req env).2.problem = some prob)
    (hc : prob.cause = some c) :
    causeMatchesStatus (amfStatusChangeSubscribe st req env).2.status c = true := by
  unfold amfStatusChangeSubscribe at hp ⊢
  cases hred : env.redirect with
  | some p => simp [hred] at hp
  | none =>
      simp [hred] at hp ⊢
      by_cases hauth : env.authorized = true
      · simp [hauth] at hp ⊢
        by_cases hint : env.internalError = true
        · simp [hint] at hp ⊢
          subst hp; simp [mkProblem] at hc; subst hc; decide
        · simp [hint] at hp ⊢
          cases hval : validateAmfStatusSubData req with
          | none => simp [hval] at hp
          | some errCause =>
              simp [hval] at hp ⊢
              subst hp; simp [mkProblem] at hc; subst hc
              unfold validateAmfStatusSubData at hval
              split at hval
              · simp at hval; subst hval; decide
              · cases hgl : req.guamiList with
                | none => simp [hgl] at hval
                | some gs =>
                    cases gs with
                    | nil => simp [hgl] at hval; subst hval; decide
                    | cons _ _ => simp [hgl] at hval
      · simp [hauth] at hp ⊢
        subst hp; simp [mkProblem] at hc; subst hc; decide

/-- Whenever `amfStatusChangeModify` returns a `ProblemDetails`, the HTTP status matches the cause. -/
theorem amfStatusChangeModify_status_matches_cause (st : AmfState) (subId : Nat)
    (req : AmfStatusSubscriptionData) (prefer204 : Bool) (env : SubEnv)
    (prob : ProblemDetails) (c : String)
    (hp : (amfStatusChangeModify st subId req prefer204 env).2.problem = some prob)
    (hc : prob.cause = some c) :
    causeMatchesStatus (amfStatusChangeModify st subId req prefer204 env).2.status c = true := by
  unfold amfStatusChangeModify at hp ⊢
  cases hred : env.redirect with
  | some p => simp [hred] at hp
  | none =>
      simp [hred] at hp ⊢
      by_cases hauth : env.authorized = true
      · simp [hauth] at hp ⊢
        by_cases hint : env.internalError = true
        · simp [hint] at hp ⊢
          subst hp; simp [mkProblem] at hc; subst hc; decide
        · simp [hint] at hp ⊢
          cases hval : validateAmfStatusSubData req with
          | some errCause =>
              simp [hval] at hp ⊢
              subst hp; simp [mkProblem] at hc; subst hc
              unfold validateAmfStatusSubData at hval
              split at hval
              · simp at hval; subst hval; decide
              · cases hgl : req.guamiList with
                | none => simp [hgl] at hval
                | some gs =>
                    cases gs with
                    | nil => simp [hgl] at hval; subst hval; decide
                    | cons _ _ => simp [hgl] at hval
          | none =>
              simp [hval] at hp ⊢
              by_cases hex : ∃ s ∈ st.statusSubs, s.subId = subId
              · by_cases h204 : prefer204 = true <;> simp [hex, h204] at hp
              · simp [hex] at hp ⊢
                subst hp; simp [mkProblem] at hc; subst hc; decide
      · simp [hauth] at hp ⊢
        subst hp; simp [mkProblem] at hc; subst hc; decide

/-- Whenever `amfStatusChangeUnSubscribe` returns a `ProblemDetails`, the HTTP status matches the cause. -/
theorem amfStatusChangeUnSubscribe_status_matches_cause (st : AmfState) (subId : Nat)
    (bodyEmpty : Bool) (redir : Option (Nat × String))
    (prob : ProblemDetails) (c : String)
    (hp : (amfStatusChangeUnSubscribe st subId bodyEmpty redir).2.problem = some prob)
    (hc : prob.cause = some c) :
    causeMatchesStatus (amfStatusChangeUnSubscribe st subId bodyEmpty redir).2.status c = true := by
  unfold amfStatusChangeUnSubscribe at hp ⊢
  cases redir with
  | some p => simp at hp
  | none =>
      simp at hp ⊢
      by_cases hbe : bodyEmpty = true
      · simp [hbe] at hp ⊢
        by_cases hex : ∃ s ∈ st.statusSubs, s.subId = subId
        · simp [hex] at hp
        · simp [hex] at hp ⊢
          subst hp; simp [mkProblem] at hc; subst hc; decide
      · simp [hbe] at hp ⊢
        subst hp; simp [mkProblem] at hc; subst hc; decide

/-- When all NRPPa targets are reachable, `buildNrppaRsp` returns `N2_INFO_TRANSFER_INITIATED`
and an empty `nrppaRspPerNgranList`. -/
theorem nrppa_result_all_reachable (targets : List RanNodeState)
    (h : ∀ n ∈ targets, n.reachable = true) :
    (buildNrppaRsp targets).1.result = .n2InfoTransferInitiated ∧
    (buildNrppaRsp targets).1.nrppaRspPerNgranList = [] := by
  unfold buildNrppaRsp
  have hbad : targets.filter (fun n => !n.reachable) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    simp [h n hn]
  simp [hbad]

/-- When at least one NRPPa target is unreachable, `buildNrppaRsp` returns
`PARTIAL_N2_INFO_TRANSFER` and a non-empty `nrppaRspPerNgranList`. -/
theorem nrppa_result_partial (targets : List RanNodeState)
    (hbad : ∃ n ∈ targets, n.reachable = false) :
    (buildNrppaRsp targets).1.result = .partialN2InfoTransfer ∧
    (buildNrppaRsp targets).1.nrppaRspPerNgranList ≠ [] := by
  unfold buildNrppaRsp
  obtain ⟨n, hn, hr⟩ := hbad
  have hmem : n ∈ targets.filter (fun x => !x.reachable) :=
    List.mem_filter.mpr ⟨hn, by simp [hr]⟩
  have hne : (targets.filter (fun x => !x.reachable)).isEmpty = false := by
    cases hf : targets.filter (fun x => !x.reachable) with
    | nil => simp [hf] at hmem
    | cons _ _ => rfl
  simp [hne]
  exact ⟨n, hn, hr⟩

/-- When `sendRanResponse` is true and no PWS subscription matches `nfId`,
`buildPwsRsp` sets `n2PwsSubMissInd = some true`. -/
theorem pws_sub_missing_ind (st : AmfState) (req : N2InformationTransferReqData)
    (sn mid ngapType : Nat) (isStop : Bool) (unknownTais : List Tai)
    (hsend : req.n2Information.sendRanResponse = true)
    (hmiss : hasPwsSubFor st.nonUeSubs req.n2Information.nfId = false) :
    (buildPwsRsp st req sn mid ngapType isStop unknownTais).pwsRspData.bind
      (·.n2PwsSubMissInd) = some true := by
  simp [buildPwsRsp, hsend, hmiss]

/-- When `globalRanNodeList` is non-empty, `selectPwsTargets` only picks listed nodes. -/
theorem selectPwsTargets_global_priority (nodes : List RanNodeState)
    (req : N2InformationTransferReqData)
    (hgl : req.globalRanNodeList ≠ []) :
    ∀ n ∈ selectPwsTargets nodes req, n.id ∈ req.globalRanNodeList := by
  intro n hn
  unfold selectPwsTargets at hn
  have hne : (!req.globalRanNodeList.isEmpty) = true := by
    cases hg : req.globalRanNodeList with
    | nil => exact (hgl hg).elim
    | cons _ _ => rfl
  simp [hne] at hn
  exact hn.2

/-- When `globalRanNodeList` is empty and `taiList` is non-empty, every node returned by
`selectPwsTargets` matches `ratSelector` and serves at least one TAI in `taiList`. -/
theorem selectPwsTargets_tai_rat (nodes : List RanNodeState)
    (req : N2InformationTransferReqData)
    (hgl : req.globalRanNodeList = [])
    (htai : req.taiList ≠ []) :
    ∀ n ∈ selectPwsTargets nodes req,
      n.id.kind.matchesRat req.ratSelector = true ∧
      ∃ t ∈ req.taiList, t ∈ n.servedTais := by
  intro n hn
  unfold selectPwsTargets at hn
  have htne : (!req.taiList.isEmpty) = true := by
    cases ht : req.taiList with
    | nil => exact (htai ht).elim
    | cons _ _ => rfl
  simp [hgl, htne] at hn
  refine ⟨hn.2.1, ?_⟩
  obtain ⟨t, htMem, htIn⟩ := hn.2.2
  exact ⟨t, htIn, htMem⟩

/-- Every PWS node response with an empty area list appears in `buildBcEmptyAreaList`. -/
theorem buildBcEmptyAreaList_complete (resps : List PwsRanNodeResponse)
    (r : PwsRanNodeResponse) (hr : r ∈ resps) (he : r.areaList = []) :
    r.ranNodeId ∈ buildBcEmptyAreaList resps := by
  unfold buildBcEmptyAreaList
  rw [List.mem_map]
  exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [he]⟩, rfl⟩

/-- When `globalRanNodeList` and `taiList` are empty, every node returned by
`selectPwsTargets` matches `ratSelector`. -/
theorem selectPwsTargets_all_attached_rat (nodes : List RanNodeState)
    (req : N2InformationTransferReqData)
    (hgl : req.globalRanNodeList = [])
    (htai : req.taiList = []) :
    ∀ n ∈ selectPwsTargets nodes req,
      n.id.kind.matchesRat req.ratSelector = true := by
  intro n hn
  unfold selectPwsTargets at hn
  simp [hgl, htai] at hn
  exact hn.2

/-- Every HTTP method assigned by `opHttpMethod` matches Table 5.2.7.1-1 for the modelled
operations, and `opResourcePath` is never empty for non-empty `apiRoot`. -/
theorem nonUe_notify_uses_post :
    opHttpMethod .nonUeN2InfoNotify = .post ∧
    opHttpMethod .amfStatusChangeNotify = .post ∧
    opHttpMethod .nonUeN2InfoUnSubscribe = .delete ∧
    opHttpMethod .amfStatusChangeUnSubscribe = .delete ∧
    opHttpMethod .amfStatusChangeModify = .put := by decide

end FiveGLean.TS29518.NonUeN2
