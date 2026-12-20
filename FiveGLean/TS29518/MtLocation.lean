/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: Namf_MT and Namf_Location Services (clauses 5.4 and 5.5)

Computable model of the 5GC AMF Mobile Terminated (`Namf_MT`, clause 5.4) and
Location (`Namf_Location`, clause 5.5) SBI services, reusing HTTP status codes
and `ProblemDetails` from `FiveGLean.TS29500.StatusCodes`:

* `Namf_MT` operations (clause 5.4):
  - `EnableUEReachability` (5.4.2.2.1, PUT `ueReachInd`, Table 6.3.3.2.3.1-3),
    including SMF re-send rules and AMF QoS flow paging storage;
  - `ProvideDomainSelectionInfo` (5.4.2.3.1, GET `UeContext?info-class=TADS`,
    Table 6.3.3.3.3.1-3);
  - `EnableGroupReachability` (5.4.2.4.1, POST `enable-group-reachability`,
    Table 6.3.3.4.4.2.2-2);
  - `UEReachabilityInfoNotify` (5.4.2.5.1, POST notification URI);
* `Namf_Location` operations (clause 5.5):
  - Ranging and sidelink positioning group request (5.5.1);
  - `ProvidePositioningInfo` (5.5.2.2.1, POST `provide-pos-info`,
    Table 6.4.3.2.4.2.2-2);
  - `EventNotify` (5.5.2.3.1, POST callback URI);
  - `ProvideLocationInfo` (5.5.2.4.1, POST `provide-loc-info`,
    Table 6.4.3.2.4.3.2-2);
  - `CancelLocation` (5.5.2.5.1, POST `cancel-pos-info`,
    Table 6.4.3.2.4.4.2-2);
* Computable AMF state (`AmfState`) tracking UE RM/CM states, eDRX modes,
  locations, paging flags, QoS flow paging info, and active deferred location
  sessions;
* Proofs that CM-IDLE requests trigger paging, rejected requests leave AMF state
  unchanged with no side effects, response status codes match their error
  causes, and each operation obeys its clause-specific invariants.
-/

namespace FiveGLean.TS29518.MtLocation

open FiveGLean.Spec FiveGLean.TS29500

/-! ## Core identifiers, states, and HTTP helpers -/

/-- Access network type. -/
inductive AccessType where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Radio access technology type. -/
inductive RatType where
  | nr
  | eutra
  | wlan
  | other (name : String)
  deriving DecidableEq, Repr

/-- 5GMM Registration Management state of a UE at the AMF. -/
inductive RmState where
  | deregistered
  | registered
  deriving DecidableEq, Repr

/-- 5GMM Connection Management state of a UE at the AMF. -/
inductive CmState where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- Extended DRX RRC-INACTIVE mode for CN-based MT communication handling. -/
inductive RrcInactiveMode where
  | none
  | edrxCnMtHandling
  deriving DecidableEq, Repr

/-- Extended DRX mode while in CM-IDLE state. -/
inductive EdrxIdleMode where
  | none
  | edrxCmIdle
  deriving DecidableEq, Repr

/-- Service area status of the UE. -/
inductive AreaStatus where
  | allowed
  | nonAllowed
  deriving DecidableEq, Repr

/-- Paging restriction status for a UE. -/
inductive PagingRestriction where
  | unrestricted
  | restricted
  | ueRejectedPage
  deriving DecidableEq, Repr

/-- Reachability status of a UE when the AMF evaluates MICO / eDRX windows. -/
inductive ReachabilityWindow where
  | reachable
  | unreachable (estimatedMaxWaitTime : Nat)
  deriving DecidableEq, Repr

/-- Consumer NF types invoking `Namf_MT` or `Namf_Location` operations. -/
inductive NfConsumerKind where
  | smf
  | smsf
  | udm
  | gmlc
  | other (name : String)
  deriving DecidableEq, Repr

/-- Per-QoS-flow paging parameters supplied by the SMF during RRC-INACTIVE
connection resume with CN-based MT communication handling. -/
@[req "REQ-29518-5.4.2.2.1-004"]
structure QoSFlowPagingInfo where
  /-- PDU Session identifier. -/
  pduSessionId : Nat
  /-- Paging Policy Indicator. -/
  ppi : Nat
  /-- Allocation and Retention Priority level (lower value = higher priority). -/
  arp : Nat
  /-- QoS Flow Identifier. -/
  qfi : Nat
  /-- 5G QoS Identifier. -/
  fiveQi : Nat
  /-- Downlink data size in bytes of the received DL packets for this QoS flow. -/
  dlDataSize : Nat
  deriving DecidableEq, Repr

/-- Active deferred (periodic or event-triggered) location session tracked by the AMF. -/
structure DeferredLocSession where
  /-- Identifier of the location session. -/
  sessionId : String
  /-- GMLC callback URI for `EventNotify`. -/
  callbackUri : String
  /-- Whether periodic estimates are based on NRPPa periodic measurement. -/
  nrppaPeriodicInd : Bool := false
  /-- Serving LMF identifier if assigned. -/
  servingLmfId : Option String := none
  deriving DecidableEq, Repr

/-- Abstract HTTP request envelope for service operation validation. -/
structure ServiceHttpReq where
  /-- HTTP method from `FiveGLean.TS29500`. -/
  method : HttpMethod
  /-- Request URI path (excluding query string). -/
  path : String
  /-- Optional query parameters as `(name, value)` pairs. -/
  queryParams : List (String × String) := []
  /-- Whether a body matching the required schema is present. -/
  hasBody : Bool := false
  deriving DecidableEq, Repr

/-- Look up a query parameter value in a `ServiceHttpReq`. -/
def ServiceHttpReq.queryParam (req : ServiceHttpReq) (name : String) : Option String :=
  (req.queryParams.find? (fun p => p.1 == name)).map (·.2)

/-- Extended `ProblemDetails` wrapper carrying TS 29.518 error extensions. -/
structure MtProblemDetails where
  /-- Core RFC 9457 / TS 29.571 `ProblemDetails` object. -/
  base : ProblemDetails
  /-- Optional `detail` field carrying application error text where specified. -/
  detail : Option String := none
  /-- Estimated maximum wait time in seconds (`ProblemDetailsEnableUeReachability`). -/
  estimatedMaxWaitTime : Option Nat := none
  /-- Target MME name/realm on handover to EPS (`ProblemDetailsProvidePosInfo`). -/
  targetMme : Option String := none
  deriving DecidableEq, Repr

/-- Generic HTTP response returned by an AMF `Namf_MT` or `Namf_Location` operation. -/
structure AmfHttpResponse (α : Type) where
  /-- Numeric HTTP status code (`FiveGLean.TS29500`). -/
  status : Nat
  /-- Response payload on success. -/
  body : Option α := none
  /-- Structured problem details on 4xx/5xx error responses. -/
  problem : Option MtProblemDetails := none
  /-- Redirect target URI on 307/308 responses. -/
  redirectLocation : Option String := none
  deriving DecidableEq, Repr

/-- Look up an application error cause in an operation-specific error table. -/
def lookupCauseIn (tbl : List ErrorCauseEntry) (cause : String) : Option ErrorCauseEntry :=
  tbl.find? (fun e => e.cause == cause)

/-- Check that `cause` is listed in `tbl` with HTTP status code `status`. -/
def causeMatchesStatus (tbl : List ErrorCauseEntry) (status : Nat) (cause : String) : Bool :=
  match lookupCauseIn tbl cause with
  | some e => e.statusCode == status
  | none => false

/-- Check that a response satisfies error-table rules for 4xx/5xx or 307/308 outcomes. -/
def checkOpErrorResponse {α : Type} (tbl : List ErrorCauseEntry)
    (resp : AmfHttpResponse α) : Bool :=
  if resp.status == 307 || resp.status == 308 then
    resp.redirectLocation.isSome
  else if isErrorStatusCode resp.status then
    match resp.problem with
    | some p =>
      match p.base.cause with
      | some c => causeMatchesStatus tbl resp.status c
      | none => (lookupStatusEntry resp.status).isSome
    | none => false
  else
    isValidStatusCode resp.status

/-- Side effects emitted by the AMF when processing a service request. -/
inductive AmfSideEffect where
  /-- Initiate CN paging over 3GPP access for `ueId`. -/
  | cnPage (ueId : String)
  /-- Send N2 RAN paging request for an RRC-INACTIVE UE with optional QoS flow info. -/
  | ranPage (ueId : String) (qosFlows : List QoSFlowPagingInfo)
  /-- Send NG-RAN Location Reporting Control with `direct` event type. -/
  | ngRanDirectLocationReport (ueId : String)
  /-- Send cancel location procedure toward the UE. -/
  | cancelLocTowardUe (ueId : String) (sessionId : String)
  /-- Skip cancel location procedure toward the UE (NRPPa periodic location). -/
  | skipCancelLocTowardUe (ueId : String) (sessionId : String)
  /-- Invoke `UEReachabilityInfoNotify` toward a notification URI. -/
  | notifyUeReachability (notifyUri : String) (reachable : List String) (failed : List String)
  /-- Invoke `EventNotify` toward a GMLC callback URI. -/
  | sendLocationEventNotify (callbackUri : String) (ueId : String) (nrppaPeriodicInd : Bool)
  deriving DecidableEq, Repr

/-! ## AMF State -/

/-- Per-UE context maintained by the AMF for MT reachability and location services. -/
structure UeContextEntry where
  /-- Subscriber identifier (SUPI). -/
  ueId : String
  /-- Optional PEI for `EventNotify`. -/
  pei : Option String := none
  /-- Optional GPSI for `EventNotify`. -/
  gpsi : Option String := none
  /-- 5GMM RM state over 3GPP access. -/
  rmState : RmState := .registered
  /-- 5GMM CM state over 3GPP access. -/
  cmState3gpp : CmState := .connected
  /-- 5GMM RM state over non-3GPP access. -/
  rmStateNon3gpp : RmState := .deregistered
  /-- 5GMM CM state over non-3GPP access. -/
  cmStateNon3gpp : CmState := .idle
  /-- Extended DRX RRC-INACTIVE mode. -/
  rrcInactiveMode : RrcInactiveMode := .none
  /-- Extended DRX CM-IDLE mode. -/
  edrxIdleMode : EdrxIdleMode := .none
  /-- Reachability status under MICO / eDRX. -/
  reachability : ReachabilityWindow := .reachable
  /-- Current area status (Allowed vs Non-Allowed Area). -/
  areaStatus : AreaStatus := .allowed
  /-- Paging restriction status. -/
  pagingRestriction : PagingRestriction := .unrestricted
  /-- Whether a Registration procedure is currently ongoing. -/
  registrationOngoing : Bool := false
  /-- IMS voice over PS session support indication. -/
  imsVoiceOverPsSupported : Bool := true
  /-- Timestamp of last radio contact with the UE. -/
  lastRadioContactTs : Nat := 0
  /-- Current access type. -/
  currentAccessType : AccessType := .threeGpp
  /-- Current RAT type. -/
  currentRatType : RatType := .nr
  /-- Current 3GPP location information (if available). -/
  currentLoc3gpp : Option String := none
  /-- Last known 3GPP location information. -/
  lastKnownLoc3gpp : Option String := none
  /-- Timestamp of the last known 3GPP location. -/
  lastKnownLocTs : Nat := 0
  /-- Latest non-3GPP access location information. -/
  latestLocNon3gpp : Option String := none
  /-- Stored per-QoS-flow paging info received before UE becomes reachable. -/
  pendingQosPaging : List QoSFlowPagingInfo := []
  /-- Active deferred location reporting sessions. -/
  activeLocSessions : List DeferredLocSession := []
  /-- Whether CN paging is currently in progress for this UE. -/
  isPagingInProgress : Bool := false
  /-- Whether N2 RAN paging is currently in progress for this UE. -/
  isRanPagingInProgress : Bool := false
  /-- Whether positioning is permitted for this UE. -/
  positioningAllowed : Bool := true
  /-- Target AMF node ID if a handover is in progress. -/
  handoverTargetAmfId : Option String := none
  /-- Target MME name/realm if a handover to EPS occurred. -/
  hoToEpsTargetMme : Option String := none
  deriving DecidableEq, Repr

/-- AMF state shared by `Namf_MT` and `Namf_Location` service operations. -/
structure AmfState where
  /-- UE contexts hosted by the AMF. -/
  ues : List UeContextEntry := []
  /-- LMF identifiers reachable by this AMF. -/
  availableLmfIds : List String := []
  /-- Optional backup LMF identifier configured at the AMF. -/
  backupLmfId : Option String := none
  /-- Locally provisioned GMLC URI for emergency event notifications. -/
  localGmlcUri : Option String := none
  /-- GMLC notification URI discovered via NRF, if registered. -/
  nrfGmlcUri : Option String := none
  /-- Whether the AMF supports deferred location requests. -/
  supportDeferredLoc : Bool := true
  /-- Whether the AMF supports LMF-to-GMLC direct reporting. -/
  directReportSupported : Bool := true
  /-- Whether the AMF is temporarily overloaded (503). -/
  overloaded : Bool := false
  deriving DecidableEq, Repr

/-- Look up a UE context by identifier. -/
def AmfState.findUe (st : AmfState) (ueId : String) : Option UeContextEntry :=
  st.ues.find? (fun u => u.ueId == ueId)

/-- Replace an existing UE context entry matching `updated.ueId`. -/
def AmfState.updateUe (st : AmfState) (updated : UeContextEntry) : AmfState :=
  { st with ues := st.ues.map (fun u => if u.ueId == updated.ueId then updated else u) }

/-- Generic outcome of an AMF service operation. -/
structure OpOutcome (α : Type) where
  /-- Updated AMF state. -/
  state : AmfState
  /-- HTTP response returned to the consumer. -/
  response : AmfHttpResponse α
  /-- Side effects triggered by the operation. -/
  actions : List AmfSideEffect := []
  deriving DecidableEq, Repr

/-- Build an error outcome that leaves `st` unchanged and emits no side effects. -/
private def rejectOutcome {α : Type} (st : AmfState) (status : Nat) (cause : String)
    (detail : Option String := none)
    (estimatedMaxWaitTime : Option Nat := none)
    (targetMme : Option String := none) : OpOutcome α :=
  { state := st
  , response :=
      { status := status
      , problem := some
          { base := { status := some status, cause := some cause }
          , detail := detail
          , estimatedMaxWaitTime := estimatedMaxWaitTime
          , targetMme := targetMme } }
  , actions := [] }

/-! ## Error tables (TS 29.518 clauses 6.3.3 and 6.4.3) -/

/-- Table 6.3.3.2.3.1-3: Application error codes for `EnableUEReachability`. -/
@[req "REQ-29518-5.4.2.2.1-018" "REQ-29518-5.4.2.2.1-019"]
def enableUeReachErrorTable : List ErrorCauseEntry :=
  [ { cause := "UNABLE_TO_PAGE_UE", statusCode := 403 }
  , { cause := "UNSPECIFIED", statusCode := 403 }
  , { cause := "UE_IN_NON_ALLOWED_AREA", statusCode := 403 }
  , { cause := "CONTEXT_NOT_FOUND", statusCode := 404 }
  , { cause := "REJECTION_DUE_TO_PAGING_RESTRICTION", statusCode := 409 }
  , { cause := "NF_CONGESTION", statusCode := 503, isOverloadRelated := true }
  , { cause := "UE_NOT_RESPONDING", statusCode := 504 }
  , { cause := "UE_NOT_REACHABLE", statusCode := 504 }
  ]

/-- Table 6.3.3.3.3.1-3: Application error codes for `ProvideDomainSelectionInfo`. -/
@[req "REQ-29518-5.4.2.3.1-008" "REQ-29518-5.4.2.3.1-009"]
def provideDomainSelErrorTable : List ErrorCauseEntry :=
  [ { cause := "UNABLE_TO_PAGE_UE", statusCode := 403 }
  , { cause := "UE_DEREGISTERED", statusCode := 403 }
  , { cause := "UNSPECIFIED", statusCode := 403 }
  , { cause := "CONTEXT_NOT_FOUND", statusCode := 404 }
  , { cause := "TEMPORARY_REJECT_REGISTRATION_ONGOING", statusCode := 409 }
  ]

/-- Table 6.3.3.4.4.2.2-2: Application error codes for `EnableGroupReachability`. -/
@[req "REQ-29518-5.4.2.4.1-008" "REQ-29518-5.4.2.4.1-009"]
def enableGroupReachErrorTable : List ErrorCauseEntry :=
  [ { cause := "CONTEXT_NOT_FOUND", statusCode := 404 }
  , { cause := "NF_CONGESTION", statusCode := 503, isOverloadRelated := true }
  ]

/-- Table 6.4.3.2.4.2.2-2: Application error codes for `ProvidePositioningInfo`. -/
@[req "REQ-29518-5.5.2.2.1-022" "REQ-29518-5.5.2.2.1-023" "REQ-29518-5.5.2.2.1-025"]
def providePosInfoErrorTable : List ErrorCauseEntry :=
  [ { cause := "USER_UNKNOWN", statusCode := 403 }
  , { cause := "DETACHED_USER", statusCode := 403 }
  , { cause := "POSITIONING_DENIED", statusCode := 403 }
  , { cause := "UNSPECIFIED", statusCode := 403 }
  , { cause := "REQUESTED_LMF_NOT_AVAILABLE", statusCode := 403 }
  , { cause := "HO_TO_EPS", statusCode := 409 }
  , { cause := "POSITIONING_FAILED", statusCode := 500 }
  , { cause := "UNREACHABLE_USER", statusCode := 504 }
  , { cause := "PEER_NOT_RESPONDING", statusCode := 504 }
  ]

/-- Table 6.4.3.2.4.3.2-2: Application error codes for `ProvideLocationInfo`. -/
@[req "REQ-29518-5.5.2.4.1-012" "REQ-29518-5.5.2.4.1-013"]
def provideLocInfoErrorTable : List ErrorCauseEntry :=
  [ { cause := "UNSPECIFIED", statusCode := 403 }
  , { cause := "CONTEXT_NOT_FOUND", statusCode := 404 }
  ]

/-- Table 6.4.3.2.4.4.2-2: Application error codes for `CancelLocation`. -/
@[req "REQ-29518-5.5.2.5.1-006" "REQ-29518-5.5.2.5.1-007"]
def cancelLocationErrorTable : List ErrorCauseEntry :=
  [ { cause := "USER_UNKNOWN", statusCode := 403 }
  , { cause := "LOCATION_SESSION_UNKNOWN", statusCode := 403 }
  , { cause := "UNSPECIFIED", statusCode := 403 }
  , { cause := "UNREACHABLE_USER", statusCode := 504 }
  , { cause := "PEER_NOT_RESPONDING", statusCode := 504 }
  ]

/-! ## 5.4.2.2 EnableUEReachability -/

/-- Request body (`EnableUeReachabilityReqData`) for `EnableUEReachability`. -/
@[req "REQ-29518-5.4.2.2.1-001" "REQ-29518-5.4.2.2.1-003"]
structure EnableUeReachReqData where
  /-- Invoking NF service consumer (e.g. SMSF or SMF). -/
  consumer : NfConsumerKind := .smf
  /-- Target UE identifier. -/
  ueId : String
  /-- Target reachability indicator (`true` = UE Reachable). -/
  reachabilityInd : Bool := true
  /-- Access type over which the NAS message or data is to be sent. -/
  accessType : AccessType := .threeGpp
  /-- Whether the request is for a regulatory prioritized service. -/
  regulatoryPrioritized : Bool := false
  /-- Optional per-QoS-flow paging information included by SMF. -/
  qosFlowPagingInfo : List QoSFlowPagingInfo := []
  deriving DecidableEq, Repr

/-- Response body (`EnableUeReachabilityRspData`) for `EnableUEReachability`. -/
structure EnableUeReachRspData where
  /-- Confirmed reachability state (`true` = UE Reachable). -/
  reachabilityInd : Bool := true
  /-- Optional QoS flow paging info forwarded or acknowledged. -/
  qosFlowPagingInfo : List QoSFlowPagingInfo := []
  deriving DecidableEq, Repr

/-- Validate that an `EnableUEReachability` HTTP request uses PUT on a `ueReachInd` resource
with a request body. -/
@[req "REQ-29518-5.4.2.2.1-002" "REQ-29518-5.4.2.2.1-003"]
def checkEnableUeReachHttpReq (req : ServiceHttpReq) : Bool :=
  req.method == .put && req.path.endsWith "ueReachInd" && req.hasBody

/-- State of an SMF waiting on or retrying `EnableUEReachability` for RRC-INACTIVE resume. -/
structure SmfReachWaitState where
  /-- Lowest ARP priority level number sent in the previous request (lower = higher priority). -/
  previousArp : Nat
  /-- Paging Policy Indicator derived in the previous request. -/
  previousPpi : Nat
  /-- True while waiting for AMF response or after receiving Estimated Maximum Wait time. -/
  waitingOrMaxWaitRejected : Bool
  /-- Whether DL data is buffered at the UPF (`true`) or SMF (`false`). -/
  bufferedAtUpf : Bool
  deriving DecidableEq, Repr

/-- Whether an additional Data Notification (UPF buffering) or DL data packet (SMF buffering)
obliges the SMF to send a new `EnableUEReachability` request. -/
@[req "REQ-29518-5.4.2.2.1-005" "REQ-29518-5.4.2.2.1-006"
  "REQ-29518-5.4.2.2.1-007" "REQ-29518-5.4.2.2.1-008"]
def smfMustResendEnableUeReach (ws : SmfReachWaitState) (newArp newPpi : Nat)
    (fromUpfDataNotif fromSmfDlPacket : Bool) : Bool :=
  let eventMatches := if ws.bufferedAtUpf then fromUpfDataNotif else fromSmfDlPacket
  ws.waitingOrMaxWaitRejected && eventMatches &&
    (newArp < ws.previousArp || newPpi != ws.previousPpi)

/-- Whether local configuration allows the SMF to send a new `EnableUEReachability` request
for same or lower priority data (higher or equal ARP number). -/
@[req "REQ-29518-5.4.2.2.1-009" "REQ-29518-5.4.2.2.1-010" "REQ-29518-5.4.2.2.1-011"]
def smfMayResendEnableUeReach (ws : SmfReachWaitState) (localConfigEnabled : Bool)
    (newArp : Nat) (fromUpfDataNotif fromSmfDlPacket : Bool) : Bool :=
  let eventMatches := if ws.bufferedAtUpf then fromUpfDataNotif else fromSmfDlPacket
  localConfigEnabled && eventMatches && newArp ≥ ws.previousArp

/-- Merge or update stored per-QoS-flow paging entries keyed by `(pduSessionId, qfi)`. -/
@[req "REQ-29518-5.4.2.2.1-012"]
def upsertQosFlowPaging (existing incoming : List QoSFlowPagingInfo) : List QoSFlowPagingInfo :=
  incoming.foldl (fun acc info =>
    let replaced := acc.any (fun e => e.pduSessionId == info.pduSessionId && e.qfi == info.qfi)
    if replaced then
      acc.map (fun e => if e.pduSessionId == info.pduSessionId && e.qfi == info.qfi then info else e)
    else
      acc ++ [info]) existing

/-- Immediate 200 OK handler when the UE is already in CM-CONNECTED state. -/
@[req "REQ-29518-5.4.2.2.1-013"]
def handleEnableUeReachConnected (st : AmfState) (req : EnableUeReachReqData) :
    OpOutcome EnableUeReachRspData :=
  { state := st
  , response :=
      { status := 200
      , body := some { reachabilityInd := true, qosFlowPagingInfo := req.qosFlowPagingInfo } }
  , actions := [] }

/-- Handle a CM-IDLE UE over 3GPP access when paging is not restricted (normal CN paging). -/
@[req "REQ-29518-5.4.2.2.1-014"]
def handleEnableUeReachIdle (st : AmfState) (ue : UeContextEntry)
    (req : EnableUeReachReqData) : OpOutcome EnableUeReachRspData :=
  let merged := upsertQosFlowPaging ue.pendingQosPaging req.qosFlowPagingInfo
  let ue' := { ue with isPagingInProgress := true, pendingQosPaging := merged }
  { state := st.updateUe ue'
  , response := { status := 200, body := some { reachabilityInd := true, qosFlowPagingInfo := merged } }
  , actions := [.cnPage ue.ueId] }

/-- Handle a UE in Extended DRX for CM-IDLE when the AMF determines it is reachable. -/
@[req "REQ-29518-5.4.2.2.1-026"]
def handleEnableUeReachEdrxIdle (st : AmfState) (ue : UeContextEntry)
    (req : EnableUeReachReqData) : OpOutcome EnableUeReachRspData :=
  let merged := upsertQosFlowPaging ue.pendingQosPaging req.qosFlowPagingInfo
  let ue' := { ue with isPagingInProgress := true, pendingQosPaging := merged }
  { state := st.updateUe ue'
  , response := { status := 200, body := some { reachabilityInd := true, qosFlowPagingInfo := merged } }
  , actions := [.cnPage ue.ueId] }

/-- Handle a UE in Extended DRX for RRC-INACTIVE with CN-based MT handling when reachable:
sends an N2 RAN paging request carrying the received QoS flow information. -/
@[req "REQ-29518-5.4.2.2.1-016" "REQ-29518-5.4.2.2.1-025"]
def handleEnableUeReachRrcInactive (st : AmfState) (ue : UeContextEntry)
    (req : EnableUeReachReqData) : OpOutcome EnableUeReachRspData :=
  let merged := upsertQosFlowPaging ue.pendingQosPaging req.qosFlowPagingInfo
  let ue' := { ue with isRanPagingInProgress := true, pendingQosPaging := merged }
  { state := st.updateUe ue'
  , response := { status := 200, body := some { reachabilityInd := true, qosFlowPagingInfo := merged } }
  , actions := [.ranPage ue.ueId merged] }

/-- Complete a pending CN paging operation when the UE transitions to CM-CONNECTED. -/
@[req "REQ-29518-5.4.2.2.1-015"]
def completeEnableUeReachPaging (st : AmfState) (ueId : String) (ueRejectedPage : Bool) :
    OpOutcome EnableUeReachRspData :=
  match st.findUe ueId with
  | none => rejectOutcome st 404 "CONTEXT_NOT_FOUND"
  | some ue =>
    if ueRejectedPage then
      rejectOutcome st 409 "REJECTION_DUE_TO_PAGING_RESTRICTION"
    else
      let ue' := { ue with cmState3gpp := .connected, isPagingInProgress := false,
                           pagingRestriction := .unrestricted }
      { state := st.updateUe ue'
      , response := { status := 200, body := some { reachabilityInd := true,
                                                    qosFlowPagingInfo := ue.pendingQosPaging } }
      , actions := [] }

/-- Complete a pending N2 RAN paging operation when an N2 Notification arrives indicating
RRC-CONNECTED or reachability in an MT Communication Handling request. -/
@[req "REQ-29518-5.4.2.2.1-017"]
def completeEnableUeReachRrcInactive (st : AmfState) (ueId : String)
    (n2IndicatesReachable : Bool) : OpOutcome EnableUeReachRspData :=
  match st.findUe ueId with
  | none => rejectOutcome st 404 "CONTEXT_NOT_FOUND"
  | some ue =>
    if n2IndicatesReachable then
      let ue' := { ue with cmState3gpp := .connected, rrcInactiveMode := .none,
                           isRanPagingInProgress := false }
      { state := st.updateUe ue'
      , response := { status := 200, body := some { reachabilityInd := true,
                                                    qosFlowPagingInfo := ue.pendingQosPaging } }
      , actions := [] }
    else
      rejectOutcome st 504 "UE_NOT_RESPONDING"

/-- Main AMF decision function for `EnableUEReachability` (clause 5.4.2.2.1).
Note: TS 29.518 clause 5.4.2.2.1 refers to the PUT response body as "POST response body"
in its 403/409/504 paragraphs; the HTTP method is PUT (Table 6.3.3.2.3.1-3). -/
@[req "REQ-29518-5.4.2.2.1-020" "REQ-29518-5.4.2.2.1-021"
  "REQ-29518-5.4.2.2.1-022" "REQ-29518-5.4.2.2.1-023"]
def decideEnableUeReachability (st : AmfState) (req : EnableUeReachReqData) :
    OpOutcome EnableUeReachRspData :=
  if st.overloaded then
    rejectOutcome st 503 "NF_CONGESTION"
  else
    match st.findUe req.ueId with
    | none => rejectOutcome st 404 "CONTEXT_NOT_FOUND"
    | some ue =>
      if ue.areaStatus == .nonAllowed && !req.regulatoryPrioritized then
        rejectOutcome st 403 "UE_IN_NON_ALLOWED_AREA"
      else if ue.pagingRestriction != .unrestricted then
        rejectOutcome st 409 "REJECTION_DUE_TO_PAGING_RESTRICTION"
      else
        match ue.reachability with
        | .unreachable maxWait =>
          rejectOutcome st 504 "UE_NOT_REACHABLE" (estimatedMaxWaitTime := some maxWait)
        | .reachable =>
          if ue.cmState3gpp == .connected && ue.rrcInactiveMode == .none then
            handleEnableUeReachConnected st req
          else if ue.rrcInactiveMode == .edrxCnMtHandling then
            handleEnableUeReachRrcInactive st ue req
          else if req.accessType == .threeGpp && ue.edrxIdleMode == .edrxCmIdle then
            handleEnableUeReachEdrxIdle st ue req
          else if req.accessType == .threeGpp then
            handleEnableUeReachIdle st ue req
          else
            rejectOutcome st 403 "UNABLE_TO_PAGE_UE"

/-- Dedicated marker lemma encoding the 504 `UE_NOT_REACHABLE` wait-time requirement. -/
@[req "REQ-29518-5.4.2.2.1-024"]
def isValidUnreachableRejection (resp : AmfHttpResponse EnableUeReachRspData) : Bool :=
  resp.status == 504 &&
    match resp.problem with
    | some p => p.base.cause == some "UE_NOT_REACHABLE" && p.estimatedMaxWaitTime.isSome
    | none => false

/-! ## 5.4.2.3 ProvideDomainSelectionInfo -/

/-- UE information returned for terminating domain selection of IMS voice (TADS). -/
@[req "REQ-29518-5.4.2.3.1-001" "REQ-29518-5.4.2.3.1-002"
  "REQ-29518-5.4.2.3.1-003" "REQ-29518-5.4.2.3.1-004"]
structure DomainSelectionInfo where
  /-- Whether IMS voice over PS session is supported. -/
  imsVoiceOverPsSupported : Bool
  /-- Timestamp of the last radio contact with the UE. -/
  lastRadioContactTs : Nat
  /-- Current access type. -/
  currentAccessType : AccessType
  /-- Current RAT type. -/
  currentRatType : RatType
  deriving DecidableEq, Repr

/-- `UeContextInfo` response payload carrying domain selection information. -/
structure UeContextInfoRsp where
  /-- Target UE identifier. -/
  ueId : String
  /-- Terminating domain selection information. -/
  tadsInfo : DomainSelectionInfo
  deriving DecidableEq, Repr

/-- Validate that a `ProvideDomainSelectionInfo` request uses HTTP GET on `UeContext`
with query parameter `info-class=TADS`. -/
@[req "REQ-29518-5.4.2.3.1-005" "REQ-29518-5.4.2.3.1-006"]
def checkProvideDomainSelHttpReq (req : ServiceHttpReq) : Bool :=
  req.method == .get && req.path.endsWith "UeContext" && req.queryParam "info-class" == some "TADS"

/-- Whether the NF service consumer should repeat `ProvideDomainSelectionInfo` after a delay. -/
@[req "REQ-29518-5.4.2.3.1-011"]
def domainSelConsumerShouldRetry (resp : AmfHttpResponse UeContextInfoRsp) : Bool :=
  resp.status == 409 &&
    match resp.problem with
    | some p => p.base.cause == some "TEMPORARY_REJECT_REGISTRATION_ONGOING"
    | none => false

/-- AMF decision function for `ProvideDomainSelectionInfo` (clause 5.4.2.3.1).
Read-only: never modifies `AmfState` or emits side effects. -/
@[req "REQ-29518-5.4.2.3.1-007" "REQ-29518-5.4.2.3.1-010" "REQ-29518-5.4.2.3.1-012"]
def decideProvideDomainSelectionInfo (st : AmfState) (ueId : String) :
    OpOutcome UeContextInfoRsp :=
  match st.findUe ueId with
  | none => rejectOutcome st 404 "CONTEXT_NOT_FOUND" (detail := some "CONTEXT_NOT_FOUND")
  | some ue =>
    if ue.registrationOngoing then
      rejectOutcome st 409 "TEMPORARY_REJECT_REGISTRATION_ONGOING"
        (detail := some "TEMPORARY_REJECT_REGISTRATION_ONGOING")
    else if ue.rmState == .deregistered then
      rejectOutcome st 403 "UE_DEREGISTERED" (detail := some "UE_DEREGISTERED")
    else
      { state := st
      , response :=
          { status := 200
          , body := some
              { ueId := ue.ueId
              , tadsInfo :=
                  { imsVoiceOverPsSupported := ue.imsVoiceOverPsSupported
                  , lastRadioContactTs := ue.lastRadioContactTs
                  , currentAccessType := ue.currentAccessType
                  , currentRatType := ue.currentRatType } } }
      , actions := [] }

/-! ## 5.4.2.4 EnableGroupReachability -/

/-- Request body (`EnableGroupReachabilityReqData`) for an MBS session UE list. -/
@[req "REQ-29518-5.4.2.4.1-001" "REQ-29518-5.4.2.4.1-004"]
structure EnableGroupReachReqData where
  /-- Invoking NF service consumer (e.g. SMF). -/
  consumer : NfConsumerKind := .smf
  /-- Temporary Mobile Group Identity (TMGI) identifying the MBS session. -/
  tmgi : String
  /-- List of UE identifiers involved in the MBS session. -/
  ueIds : List String
  /-- Notification URI for subsequent `UEReachabilityInfoNotify` callbacks. -/
  notifyUri : String
  deriving DecidableEq, Repr

/-- Response body (`EnableGroupReachabilityRspData`). -/
structure EnableGroupReachRspData where
  /-- UEs from the request that are already in CM-CONNECTED state. -/
  connectedUeIds : List String
  deriving DecidableEq, Repr

/-- Validate that an `EnableGroupReachability` HTTP request uses POST on the
`enable-group-reachability` custom operation of `UeContexts` with a body. -/
@[req "REQ-29518-5.4.2.4.1-002" "REQ-29518-5.4.2.4.1-003" "REQ-29518-5.4.2.4.1-004"]
def checkEnableGroupReachHttpReq (req : ServiceHttpReq) : Bool :=
  req.method == .post && req.path.endsWith "enable-group-reachability" && req.hasBody

/-- Partition requested UEs into `(foundConnected, foundIdle)`. -/
def partitionGroupUes (st : AmfState) (ueIds : List String) : List String × List String :=
  ueIds.foldl (fun (conn, idle) id =>
    match st.findUe id with
    | none => (conn, idle)
    | some ue =>
      if ue.cmState3gpp == .connected then (conn ++ [id], idle)
      else (conn, idle ++ [id])) ([], [])

/-- Mark the listed UEs as paging-in-progress inside `AmfState`. -/
def markGroupPaging (st : AmfState) (idleIds : List String) : AmfState :=
  { st with ues := st.ues.map (fun u =>
      if idleIds.contains u.ueId then { u with isPagingInProgress := true } else u) }

/-- AMF decision function for `EnableGroupReachability` (clause 5.4.2.4.1). -/
@[req "REQ-29518-5.4.2.4.1-005" "REQ-29518-5.4.2.4.1-006" "REQ-29518-5.4.2.4.1-007"]
def decideEnableGroupReachability (st : AmfState) (req : EnableGroupReachReqData) :
    OpOutcome EnableGroupReachRspData :=
  if st.overloaded then
    rejectOutcome st 503 "NF_CONGESTION"
  else
    let (conn, idle) := partitionGroupUes st req.ueIds
    if conn.isEmpty && idle.isEmpty then
      rejectOutcome st 404 "CONTEXT_NOT_FOUND"
    else
      let st' := markGroupPaging st idle
      let pageActions := idle.map AmfSideEffect.cnPage
      { state := st'
      , response := { status := 200, body := some { connectedUeIds := conn } }
      , actions := pageActions }

/-! ## 5.4.2.5 UEReachabilityInfoNotify -/

/-- Payload of a `UEReachabilityInfoNotify` callback sent by the AMF. -/
@[req "REQ-29518-5.4.2.5.1-001"]
structure UeReachInfoNotifyData where
  /-- UE identifiers that became reachable. -/
  reachableUeIds : List String
  /-- UE identifiers that did not respond to paging. -/
  unresponsiveUeIds : List String
  deriving DecidableEq, Repr

/-- Outgoing HTTP POST request built by the AMF for `UEReachabilityInfoNotify`. -/
structure NotifyHttpReq (α : Type) where
  /-- HTTP method (always POST). -/
  method : HttpMethod := .post
  /-- Target notification/callback URI. -/
  targetUri : String
  /-- Notification payload. -/
  body : α
  deriving DecidableEq, Repr

/-- Build the `UEReachabilityInfoNotify` HTTP POST request toward the URI supplied
in `EnableGroupReachability`. -/
@[req "REQ-29518-5.4.2.5.1-002" "REQ-29518-5.4.2.5.1-003"]
def buildUeReachInfoNotifyReq (notifyUri : String) (payload : UeReachInfoNotifyData) :
    NotifyHttpReq UeReachInfoNotifyData :=
  { method := .post, targetUri := notifyUri, body := payload }

/-- Consumer-side HTTP response to `UEReachabilityInfoNotify`. -/
@[req "REQ-29518-5.4.2.5.1-004" "REQ-29518-5.4.2.5.1-005"]
def handleUeReachInfoNotifyConsumer (accepted : Bool) (errorStatus : Nat := 403)
    (errorCause : Option String := none) : AmfHttpResponse Unit :=
  if accepted then
    { status := 204 }
  else
    let code := if isErrorStatusCode errorStatus || errorStatus == 307 || errorStatus == 308
      then errorStatus else 403
    { status := code
    , problem := errorCause.map (fun c => { base := { status := some code, cause := some c } }) }

/-! ## 5.5.1 Ranging and sidelink positioning -/

/-- Requested ranging and sidelink positioning location result types for a group of UEs. -/
inductive RangingSlResultType where
  | absoluteLocations
  | relativeLocations
  | distanceAndDirections
  deriving DecidableEq, Repr

/-- Ranging and sidelink positioning request for a group of `n ≥ 2` UEs. -/
@[req "REQ-29518-5.5.1-001"]
structure RangingSlGroupRequest where
  /-- Identifiers of the UEs in the group. -/
  ueIds : List String
  /-- Requested result types (absolute, relative, distance and directions). -/
  requestedResults : List RangingSlResultType
  deriving DecidableEq, Repr

/-- A ranging/SL group request is valid only when at least 2 UEs are included. -/
def RangingSlGroupRequest.valid (r : RangingSlGroupRequest) : Bool :=
  r.ueIds.length ≥ 2

/-! ## 5.5.2.2 ProvidePositioningInfo -/

/-- Classification of the positioning client. -/
inductive PosClientType where
  | emergencyServices
  | commercialServices
  deriving DecidableEq, Repr

/-- Related UE descriptor for ranging and sidelink positioning. -/
structure RelatedUeInfo where
  /-- Application layer identifier of the related UE. -/
  appLayerId : String
  /-- Related UE type label. -/
  relatedUeType : String
  deriving DecidableEq, Repr

/-- Client type, QoS, and GAD shape parameters for `ProvidePositioningInfo`. -/
@[req "REQ-29518-5.5.2.2.1-004" "REQ-29518-5.5.2.2.1-005"
  "REQ-29518-5.5.2.2.1-006" "REQ-29518-5.5.2.2.1-007"]
structure PosClientQoSParams where
  /-- Emergency or commercial services client indication. -/
  clientType : Option PosClientType := none
  /-- Required location QoS specification. -/
  locationQoS : Option String := none
  /-- Mapped location QoS applicable to EPS when multiple QoS is required. -/
  mappedEpsLocationQoS : Option String := none
  /-- Supported GAD shapes. -/
  supportedGadShapes : List String := []
  deriving DecidableEq, Repr

/-- Timing, privacy, and LMF selection hints for `ProvidePositioningInfo`. -/
@[req "REQ-29518-5.5.2.2.1-008" "REQ-29518-5.5.2.2.1-009"
  "REQ-29518-5.5.2.2.1-010" "REQ-29518-5.5.2.2.1-011"]
structure PosTimingAndLmfParams where
  /-- Scheduled location time. -/
  scheduledLocationTime : Option Nat := none
  /-- Reliable UE location request indicator. -/
  reliableUeLocReq : Bool := false
  /-- UE unaware indication. -/
  ueUnawareInd : Bool := false
  /-- Preferred LMF ID to select. -/
  requestedLmfId : Option String := none
  deriving DecidableEq, Repr

/-- Reporting, integrity, and ranging/SL parameters for `ProvidePositioningInfo`. -/
@[req "REQ-29518-5.5.2.2.1-012" "REQ-29518-5.5.2.2.1-013"
  "REQ-29518-5.5.2.2.1-014" "REQ-29518-5.5.2.2.1-015"]
structure PosReportingAndSlParams where
  /-- Reporting indication. -/
  reportingInd : Option String := none
  /-- Integrity requirements. -/
  integrityRequirements : Option String := none
  /-- Requested ranging/SL location result kinds. -/
  rangingSlResults : List RangingSlResultType := []
  /-- Related UEs for ranging/SL positioning. -/
  relatedUes : List RelatedUeInfo := []
  deriving DecidableEq, Repr

/-- Optional parameters for 5GC-MT-LR multiple location regulatory service requests. -/
@[req "REQ-29518-5.5.2.2.1-016"]
structure RegulatoryMultiLocParams where
  /-- Indication of acceptance for intermediate responses. -/
  acceptIntermediateRsp : Bool := false
  /-- Maximum response time in seconds. -/
  maxResponseTime : Option Nat := none
  /-- GMLC callback address. -/
  gmlcCallbackUri : Option String := none
  /-- LIR reference number. -/
  lirRefNumber : Option String := none
  deriving DecidableEq, Repr

/-- Location estimate carried in `ProvidePositioningInfo` responses. -/
structure PosLocationEstimate where
  /-- Geodetic location string. -/
  geodetic : Option String := none
  /-- Optional local location string. -/
  localLoc : Option String := none
  /-- Optional civic location string. -/
  civic : Option String := none
  /-- Age of location estimate in seconds. -/
  age : Option Nat := none
  /-- Accuracy descriptor. -/
  accuracy : Option Nat := none
  /-- Positioning method used. -/
  positioningMethod : Option String := none
  deriving DecidableEq, Repr

/-- Request body (`RequestPosInfo`) for `ProvidePositioningInfo`. -/
@[req "REQ-29518-5.5.2.2.1-001"]
structure ProvidePosInfoReqData where
  /-- Invoking NF service consumer (e.g. GMLC). -/
  consumer : NfConsumerKind := .gmlc
  /-- Target UE identifier. -/
  ueId : String
  /-- Whether this is a deferred location request. -/
  isDeferred : Bool := false
  /-- Session ID assigned to a deferred location request. -/
  deferredSessionId : Option String := none
  /-- Optional callback URI for `EventNotify`. -/
  callbackUri : Option String := none
  /-- Whether LMF reports directly to GMLC. -/
  directReportRequested : Bool := false
  /-- Optional NRPPa periodic measurement flag for deferred requests. -/
  nrppaPeriodicInd : Bool := false
  /-- Client type, QoS, and GAD shape parameters. -/
  qosParams : PosClientQoSParams := {}
  /-- Timing, privacy, and LMF selection parameters. -/
  timingAndLmf : PosTimingAndLmfParams := {}
  /-- Reporting, integrity, and ranging/SL parameters. -/
  reportingAndSl : PosReportingAndSlParams := {}
  /-- Optional regulatory multiple-location parameters. -/
  regulatoryMultiLoc : Option RegulatoryMultiLocParams := none
  deriving DecidableEq, Repr

/-- Response body (`ProvidePosInfoExt`) for `ProvidePositioningInfo`. -/
@[req "REQ-29518-5.5.2.2.1-017" "REQ-29518-5.5.2.2.1-018"]
structure ProvidePosInfoRspData where
  /-- LCS correlation identifier. -/
  lcsCorrelationId : Option String := none
  /-- Location estimate with optional age, accuracy, and method. -/
  locationEstimate : Option PosLocationEstimate := none
  /-- Target AMF node identifier when invoked during handover. -/
  targetAmfId : Option String := none
  /-- Direct report indicator when LMF sends results directly to GMLC. -/
  directReportInd : Option Bool := none
  /-- Supported features bitmask when direct reporting is active. -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- Validate that a `ProvidePositioningInfo` HTTP request uses POST on `provide-pos-info`
with a body. -/
@[req "REQ-29518-5.5.2.2.1-002" "REQ-29518-5.5.2.2.1-003"]
def checkProvidePosInfoHttpReq (req : ServiceHttpReq) : Bool :=
  req.method == .post && req.path.endsWith "provide-pos-info" && req.hasBody

/-- Select an LMF for positioning given an optional requested LMF ID and backup configuration. -/
@[req "REQ-29518-5.5.2.2.1-024"]
def selectLmfForPositioning (st : AmfState) (requested : Option String) : Option String :=
  match requested with
  | some id =>
    if st.availableLmfIds.contains id then some id
    else st.backupLmfId
  | none =>
    match st.availableLmfIds with
    | id :: _ => some id
    | [] => st.backupLmfId

/-- Build a 200 OK `ProvidePositioningInfo` response including handover target AMF ID
and direct-report attributes when applicable. -/
@[req "REQ-29518-5.5.2.2.1-019" "REQ-29518-5.5.2.2.1-020"]
def buildProvidePosInfoSuccess (st : AmfState) (ue : UeContextEntry)
    (req : ProvidePosInfoReqData) (est : PosLocationEstimate) :
    AmfHttpResponse ProvidePosInfoRspData :=
  let direct := req.directReportRequested && st.directReportSupported
  { status := 200
  , body := some
      { lcsCorrelationId := req.deferredSessionId
      , locationEstimate := some est
      , targetAmfId := ue.handoverTargetAmfId
      , directReportInd := if direct then some true else none
      , supportedFeatures := if direct then some "direct-report" else none } }

/-- AMF decision function for `ProvidePositioningInfo` (clause 5.5.2.2.1). -/
@[req "REQ-29518-5.5.2.2.1-021" "REQ-29518-5.5.2.2.1-024"]
def decideProvidePositioningInfo (st : AmfState) (req : ProvidePosInfoReqData)
    (posResultAvailable : Bool := true) : OpOutcome ProvidePosInfoRspData :=
  match st.findUe req.ueId with
  | none => rejectOutcome st 403 "USER_UNKNOWN"
  | some ue =>
    if ue.rmState == .deregistered then
      rejectOutcome st 403 "DETACHED_USER"
    else if !ue.positioningAllowed then
      rejectOutcome st 403 "POSITIONING_DENIED"
    else
      match ue.hoToEpsTargetMme with
      | some mme => rejectOutcome st 409 "HO_TO_EPS" (targetMme := some mme)
      | none =>
        match ue.reachability with
        | .unreachable _ => rejectOutcome st 504 "UNREACHABLE_USER"
        | .reachable =>
          match selectLmfForPositioning st req.timingAndLmf.requestedLmfId with
          | none =>
            if req.timingAndLmf.requestedLmfId.isSome then
              rejectOutcome st 403 "REQUESTED_LMF_NOT_AVAILABLE"
            else
              rejectOutcome st 500 "POSITIONING_FAILED"
          | some lmfId =>
            if req.isDeferred && st.supportDeferredLoc then
              let sid := req.deferredSessionId.getD ("loc-" ++ ue.ueId)
              let cb := req.callbackUri.getD ""
              let sess : DeferredLocSession :=
                { sessionId := sid, callbackUri := cb,
                  nrppaPeriodicInd := req.nrppaPeriodicInd, servingLmfId := some lmfId }
              let ue' := { ue with activeLocSessions := ue.activeLocSessions ++ [sess] }
              { state := st.updateUe ue'
              , response := { status := 204 }
              , actions := [] }
            else if !posResultAvailable then
              rejectOutcome st 500 "POSITIONING_FAILED"
            else
              let est : PosLocationEstimate :=
                { geodetic := ue.currentLoc3gpp.orElse (fun _ => ue.lastKnownLoc3gpp)
                , age := some 0
                , positioningMethod := some "NR-ECID" }
              let needsPage := ue.cmState3gpp == .idle
              let ue' := if needsPage then { ue with isPagingInProgress := true } else ue
              { state := if needsPage then st.updateUe ue' else st
              , response := buildProvidePosInfoSuccess st ue req est
              , actions := if needsPage then [.cnPage ue.ueId] else [] }

/-! ## 5.5.2.3 EventNotify -/

/-- Location-related event type reported by `EventNotify`. -/
inductive LocationEventType where
  | emergencyInitiation
  | emergencyHandover
  | emergencyTermination
  | deferredUeAvailable
  | periodicLocation
  | areaEventTriggered
  | motionEventTriggered
  deriving DecidableEq, Repr

/-- UE identifier carried in `EventNotify` (SUPI or PEI). -/
inductive UeIdentifier where
  | supi (val : String)
  | pei (val : String)
  deriving DecidableEq, Repr

/-- Payload of a `Namf_Location_EventNotify` notification. -/
@[req "REQ-29518-5.5.2.3.1-002"]
structure LocationEventNotifyData where
  /-- Type of location-related event. -/
  eventType : LocationEventType
  /-- UE identification (SUPI or PEI). -/
  ueId : UeIdentifier
  /-- Optional GPSI. -/
  gpsi : Option String := none
  /-- Optional geodetic location. -/
  geodeticLocation : Option String := none
  /-- Optional local location. -/
  localLocation : Option String := none
  /-- Optional civic location. -/
  civicLocation : Option String := none
  /-- Optional MSC server identity. -/
  mscServerId : Option String := none
  /-- Position methods used. -/
  positionMethods : List String := []
  /-- Serving LMF ID for activation of periodic or triggered location. -/
  servingLmfId : Option String := none
  /-- Set to `true` for deferred periodic location based on NRPPa periodic measurement. -/
  nrppaPeriodicInd : Option Bool := none
  deriving DecidableEq, Repr

/-- Build `LocationEventNotifyData`, setting `nrppaPeriodicInd = some true` during
deferred periodic location when the LMF indicates NRPPa periodic measurement. -/
@[req "REQ-29518-5.5.2.3.1-003"]
def buildLocationEventNotifyData (eventType : LocationEventType) (ueId : UeIdentifier)
    (gpsi : Option String := none) (geodetic : Option String := none)
    (servingLmfId : Option String := none) (lmfUsesNrppaPeriodic : Bool := false) :
    LocationEventNotifyData :=
  { eventType := eventType
  , ueId := ueId
  , gpsi := gpsi
  , geodeticLocation := geodetic
  , servingLmfId := servingLmfId
  , nrppaPeriodicInd :=
      if eventType == .periodicLocation && lmfUsesNrppaPeriodic then some true else none }

/-- Build the HTTP POST request for `EventNotify` toward the consumer callback URI. -/
@[req "REQ-29518-5.5.2.3.1-001"]
def buildLocationEventNotifyReq (callbackUri : String) (payload : LocationEventNotifyData) :
    NotifyHttpReq LocationEventNotifyData :=
  { method := .post, targetUri := callbackUri, body := payload }

/-- Consumer-side HTTP response to `EventNotify`. -/
@[req "REQ-29518-5.5.2.3.1-004" "REQ-29518-5.5.2.3.1-005"]
def handleEventNotifyConsumer (accepted : Bool) (errorStatus : Nat := 403)
    (errorCause : Option String := none) : AmfHttpResponse Unit :=
  if accepted then
    { status := 204 }
  else
    let code := if isErrorStatusCode errorStatus || errorStatus == 307 || errorStatus == 308
      then errorStatus else 403
    { status := code
    , problem := errorCause.map (fun c => { base := { status := some code, cause := some c } }) }

/-! ## 5.5.2.4 ProvideLocationInfo -/

/-- Request body (`RequestLocInfo`) for `ProvideLocationInfo`. -/
@[req "REQ-29518-5.5.2.4.1-003" "REQ-29518-5.5.2.4.1-004"]
structure RequestLocInfo where
  /-- Target UE identifier. -/
  ueId : String
  /-- Whether the consumer requests current location information (`reqCurrentLoc`). -/
  reqCurrentLoc : Bool := false
  /-- Whether the consumer requests local time zone. -/
  reqTimeZone : Bool := false
  /-- Whether the consumer requests RAT type. -/
  reqRatType : Bool := false
  deriving DecidableEq, Repr

/-- Response body (`ProvideLocInfo`) containing NPLI of the target UE. -/
@[req "REQ-29518-5.5.2.4.1-005" "REQ-29518-5.5.2.4.1-006"]
structure ProvideLocInfoRsp where
  /-- Network Provided Location Information for 3GPP access. -/
  npli3gpp : Option String := none
  /-- Latest non-3GPP access location information when RM-REGISTERED over non-3GPP. -/
  npliNon3gpp : Option String := none
  /-- True if returned 3GPP location is current; false if last known. -/
  currentLoc : Bool := false
  /-- Optional timestamp when last known location is returned. -/
  locationAgeTs : Option Nat := none
  deriving DecidableEq, Repr

/-- Validate that a `ProvideLocationInfo` HTTP request uses POST on `provide-loc-info`
with a body. -/
@[req "REQ-29518-5.5.2.4.1-001" "REQ-29518-5.5.2.4.1-002"]
def checkProvideLocInfoHttpReq (req : ServiceHttpReq) : Bool :=
  req.method == .post && req.path.endsWith "provide-loc-info" && req.hasBody

/-- Include latest non-3GPP access location if the UE is RM-REGISTERED over non-3GPP access. -/
@[req "REQ-29518-5.5.2.4.1-011"]
def non3gppLocIfRegistered (ue : UeContextEntry) : Option String :=
  if ue.rmStateNon3gpp == .registered then ue.latestLocNon3gpp else none

/-- Handle `ProvideLocationInfo` when `reqCurrentLoc = true` and the UE is RM-REGISTERED
and CM-IDLE over 3GPP access: initiates paging and sets `currentLoc` from paging outcome. -/
@[req "REQ-29518-5.5.2.4.1-007" "REQ-29518-5.5.2.4.1-008"]
def handleProvideLocInfo3gppIdle (st : AmfState) (ue : UeContextEntry)
    (pagingSucceeded : Bool) : OpOutcome ProvideLocInfoRsp :=
  let ue' := { ue with isPagingInProgress := true }
  let (npli, isCurr, ts) :=
    if pagingSucceeded then (ue.currentLoc3gpp, true, none)
    else (ue.lastKnownLoc3gpp, false, some ue.lastKnownLocTs)
  { state := st.updateUe ue'
  , response :=
      { status := 200
      , body := some
          { npli3gpp := npli
          , npliNon3gpp := non3gppLocIfRegistered ue
          , currentLoc := isCurr
          , locationAgeTs := ts } }
  , actions := [.cnPage ue.ueId] }

/-- Handle `ProvideLocationInfo` when `reqCurrentLoc = true` and the UE is RM-REGISTERED
and CM-CONNECTED over 3GPP access: triggers NG-RAN direct Location Reporting Control. -/
@[req "REQ-29518-5.5.2.4.1-009" "REQ-29518-5.5.2.4.1-010"]
def handleProvideLocInfo3gppConnected (st : AmfState) (ue : UeContextEntry)
    (ngRanReportedCurrent : Bool) : OpOutcome ProvideLocInfoRsp :=
  let (npli, isCurr, ts) :=
    if ngRanReportedCurrent then (ue.currentLoc3gpp, true, none)
    else (ue.lastKnownLoc3gpp, false, some ue.lastKnownLocTs)
  { state := st
  , response :=
      { status := 200
      , body := some
          { npli3gpp := npli
          , npliNon3gpp := non3gppLocIfRegistered ue
          , currentLoc := isCurr
          , locationAgeTs := ts } }
  , actions := [.ngRanDirectLocationReport ue.ueId] }

/-- AMF decision function for `ProvideLocationInfo` (clause 5.5.2.4.1). -/
@[req "REQ-29518-5.5.2.4.1-005" "REQ-29518-5.5.2.4.1-006"]
def decideProvideLocationInfo (st : AmfState) (req : RequestLocInfo)
    (pagingSucceeded : Bool := true) (ngRanReportedCurrent : Bool := true) :
    OpOutcome ProvideLocInfoRsp :=
  match st.findUe req.ueId with
  | none => rejectOutcome st 404 "CONTEXT_NOT_FOUND"
  | some ue =>
    if ue.rmState == .registered && req.reqCurrentLoc then
      match ue.cmState3gpp with
      | .idle => handleProvideLocInfo3gppIdle st ue pagingSucceeded
      | .connected => handleProvideLocInfo3gppConnected st ue ngRanReportedCurrent
    else if ue.rmState == .registered || ue.rmStateNon3gpp == .registered then
      { state := st
      , response :=
          { status := 200
          , body := some
              { npli3gpp := if ue.rmState == .registered then ue.lastKnownLoc3gpp else none
              , npliNon3gpp := non3gppLocIfRegistered ue
              , currentLoc := false
              , locationAgeTs := if ue.rmState == .registered then some ue.lastKnownLocTs else none } }
      , actions := [] }
    else
      rejectOutcome st 403 "UNSPECIFIED"

/-! ## 5.5.2.5 CancelLocation -/

/-- Request body (`CancelLocInfo` / `CancelPosInfo`) for `CancelLocation`. -/
@[req "REQ-29518-5.5.2.5.1-001" "REQ-29518-5.5.2.5.1-004"]
structure CancelLocInfo where
  /-- Invoking NF service consumer (e.g. GMLC). -/
  consumer : NfConsumerKind := .gmlc
  /-- Target UE identifier. -/
  ueId : String
  /-- Location session identifier to cancel. -/
  sessionId : String
  /-- When `true`, the AMF skips cancel location procedures toward the UE. -/
  nrppaPeriodicInd : Bool := false
  deriving DecidableEq, Repr

/-- Validate that a `CancelLocation` HTTP request uses POST on `cancel-pos-info` with a body. -/
@[req "REQ-29518-5.5.2.5.1-002" "REQ-29518-5.5.2.5.1-003"]
def checkCancelLocHttpReq (req : ServiceHttpReq) : Bool :=
  req.method == .post && req.path.endsWith "cancel-pos-info" && req.hasBody

/-- AMF decision function for `CancelLocation` (clause 5.5.2.5.1). -/
@[req "REQ-29518-5.5.2.5.1-005"]
def decideCancelLocation (st : AmfState) (req : CancelLocInfo) : OpOutcome Unit :=
  match st.findUe req.ueId with
  | none => rejectOutcome st 403 "USER_UNKNOWN"
  | some ue =>
    match ue.activeLocSessions.find? (fun s => s.sessionId == req.sessionId) with
    | none => rejectOutcome st 403 "LOCATION_SESSION_UNKNOWN"
    | some sess =>
      let skipUe := req.nrppaPeriodicInd || sess.nrppaPeriodicInd
      if !skipUe && ue.reachability != .reachable then
        rejectOutcome st 504 "UNREACHABLE_USER"
      else
        let remaining := ue.activeLocSessions.filter (fun s => s.sessionId != req.sessionId)
        let ue' := { ue with activeLocSessions := remaining }
        let act := if skipUe then AmfSideEffect.skipCancelLocTowardUe ue.ueId req.sessionId
                   else AmfSideEffect.cancelLocTowardUe ue.ueId req.sessionId
        { state := st.updateUe ue'
        , response := { status := 204 }
        , actions := [act] }

/-! ## Proofs: error table consistency -/

/-- No duplicate error causes in Table 6.3.3.2.3.1-3. -/
theorem enableUeReachErrorTable_causes_nodup :
    (enableUeReachErrorTable.map (·.cause)).Nodup := by decide

/-- All status codes in Table 6.3.3.2.3.1-3 are 4xx/5xx and listed in TS 29.500 Table 5.2.7.1-1. -/
theorem enableUeReachErrorTable_codes_valid :
    enableUeReachErrorTable.all (fun e =>
      isErrorStatusCode e.statusCode && (lookupStatusEntry e.statusCode).isSome) = true := by
  decide

/-- No duplicate error causes in Table 6.3.3.3.3.1-3. -/
theorem provideDomainSelErrorTable_causes_nodup :
    (provideDomainSelErrorTable.map (·.cause)).Nodup := by decide

/-- All status codes in Table 6.3.3.3.3.1-3 are 4xx/5xx and listed in TS 29.500 Table 5.2.7.1-1. -/
theorem provideDomainSelErrorTable_codes_valid :
    provideDomainSelErrorTable.all (fun e =>
      isErrorStatusCode e.statusCode && (lookupStatusEntry e.statusCode).isSome) = true := by
  decide

/-- No duplicate error causes in Table 6.3.3.4.4.2.2-2. -/
theorem enableGroupReachErrorTable_causes_nodup :
    (enableGroupReachErrorTable.map (·.cause)).Nodup := by decide

/-- All status codes in Table 6.3.3.4.4.2.2-2 are 4xx/5xx and listed in TS 29.500 Table 5.2.7.1-1. -/
theorem enableGroupReachErrorTable_codes_valid :
    enableGroupReachErrorTable.all (fun e =>
      isErrorStatusCode e.statusCode && (lookupStatusEntry e.statusCode).isSome) = true := by
  decide

/-- No duplicate error causes in Table 6.4.3.2.4.2.2-2. -/
theorem providePosInfoErrorTable_causes_nodup :
    (providePosInfoErrorTable.map (·.cause)).Nodup := by decide

/-- All status codes in Table 6.4.3.2.4.2.2-2 are 4xx/5xx and listed in TS 29.500 Table 5.2.7.1-1. -/
theorem providePosInfoErrorTable_codes_valid :
    providePosInfoErrorTable.all (fun e =>
      isErrorStatusCode e.statusCode && (lookupStatusEntry e.statusCode).isSome) = true := by
  decide

/-- No duplicate error causes in Table 6.4.3.2.4.3.2-2. -/
theorem provideLocInfoErrorTable_causes_nodup :
    (provideLocInfoErrorTable.map (·.cause)).Nodup := by decide

/-- All status codes in Table 6.4.3.2.4.3.2-2 are 4xx/5xx and listed in TS 29.500 Table 5.2.7.1-1. -/
theorem provideLocInfoErrorTable_codes_valid :
    provideLocInfoErrorTable.all (fun e =>
      isErrorStatusCode e.statusCode && (lookupStatusEntry e.statusCode).isSome) = true := by
  decide

/-- No duplicate error causes in Table 6.4.3.2.4.4.2-2. -/
theorem cancelLocationErrorTable_causes_nodup :
    (cancelLocationErrorTable.map (·.cause)).Nodup := by decide

/-- All status codes in Table 6.4.3.2.4.4.2-2 are 4xx/5xx and listed in TS 29.500 Table 5.2.7.1-1. -/
theorem cancelLocationErrorTable_codes_valid :
    cancelLocationErrorTable.all (fun e =>
      isErrorStatusCode e.statusCode && (lookupStatusEntry e.statusCode).isSome) = true := by
  decide

/-! ## Proofs: paging triggered for CM-IDLE UEs -/

/-- A valid `EnableUEReachability` request for a CM-IDLE UE over 3GPP access triggers CN paging. -/
theorem enableUeReach_idle_triggers_paging
    (st : AmfState) (req : EnableUeReachReqData) (ue : UeContextEntry)
    (hov : st.overloaded = false)
    (hfind : st.findUe req.ueId = some ue)
    (harea : ue.areaStatus = .allowed)
    (hrest : ue.pagingRestriction = .unrestricted)
    (hreach : ue.reachability = .reachable)
    (hcm : ue.cmState3gpp = .idle)
    (hrrc : ue.rrcInactiveMode = .none)
    (hacc : req.accessType = .threeGpp) :
    (decideEnableUeReachability st req).actions = [.cnPage ue.ueId] := by
  unfold decideEnableUeReachability
  simp [hov, hfind, harea, hrest, hreach, hcm, hrrc, hacc,
    handleEnableUeReachEdrxIdle, handleEnableUeReachIdle]

/-- A reachable UE in Extended DRX for RRC-INACTIVE with CN-based MT handling triggers N2 RAN
paging carrying the merged QoS flow paging info. -/
theorem enableUeReach_rrc_inactive_triggers_ran_paging
    (st : AmfState) (req : EnableUeReachReqData) (ue : UeContextEntry)
    (hov : st.overloaded = false)
    (hfind : st.findUe req.ueId = some ue)
    (harea : ue.areaStatus = .allowed)
    (hrest : ue.pagingRestriction = .unrestricted)
    (hreach : ue.reachability = .reachable)
    (hrrc : ue.rrcInactiveMode = .edrxCnMtHandling) :
    (decideEnableUeReachability st req).actions =
      [.ranPage ue.ueId (upsertQosFlowPaging ue.pendingQosPaging req.qosFlowPagingInfo)] := by
  unfold decideEnableUeReachability
  simp [hov, hfind, harea, hrest, hreach, hrrc, handleEnableUeReachRrcInactive]

/-- A `ProvideLocationInfo` request with `reqCurrentLoc = true` for a RM-REGISTERED, CM-IDLE UE
over 3GPP access triggers CN paging. -/
theorem provideLocInfo_idle_current_triggers_paging
    (st : AmfState) (req : RequestLocInfo) (ue : UeContextEntry) (pagingOk : Bool)
    (hfind : st.findUe req.ueId = some ue)
    (hrm : ue.rmState = .registered)
    (hcurr : req.reqCurrentLoc = true)
    (hcm : ue.cmState3gpp = .idle) :
    (decideProvideLocationInfo st req pagingOk).actions = [.cnPage ue.ueId] := by
  unfold decideProvideLocationInfo
  simp [hfind, hrm, hcurr, hcm, handleProvideLocInfo3gppIdle]

/-- When all found UEs in `EnableGroupReachability` are CM-IDLE, the response is 200 OK with an
empty connected list and every found CM-IDLE UE is paged. -/
theorem enableGroupReach_all_idle_pages_all
    (st : AmfState) (req : EnableGroupReachReqData) (idle : List String)
    (hov : st.overloaded = false)
    (hpart : partitionGroupUes st req.ueIds = ([], idle))
    (hne : idle.isEmpty = false) :
    let out := decideEnableGroupReachability st req
    out.response.status = 200 ∧
    out.response.body = some { connectedUeIds := [] } ∧
    out.actions = idle.map AmfSideEffect.cnPage := by
  unfold decideEnableGroupReachability
  simp [hov, hpart, hne]

/-! ## Proofs: rejected requests leave AMF state unchanged and emit no side effects -/

/-- Any rejected `EnableUEReachability` request leaves `AmfState` unchanged with no actions. -/
theorem enableUeReach_rejected_state_unchanged
    (st : AmfState) (req : EnableUeReachReqData)
    (hrej : (decideEnableUeReachability st req).response.status ≥ 400) :
    (decideEnableUeReachability st req).state = st ∧
    (decideEnableUeReachability st req).actions = [] := by
  unfold decideEnableUeReachability at hrej ⊢
  by_cases hov : st.overloaded = true
  · simp [hov, rejectOutcome]
  · simp only [hov] at hrej ⊢
    cases hfind : st.findUe req.ueId with
    | none => simp [rejectOutcome]
    | some ue =>
      simp only [hfind] at hrej ⊢
      by_cases harea : ue.areaStatus == .nonAllowed && !req.regulatoryPrioritized
      · simp [harea, rejectOutcome]
      · simp only [harea] at hrej ⊢
        by_cases hrest : ue.pagingRestriction != .unrestricted
        · simp [hrest, rejectOutcome]
        · simp only [hrest] at hrej ⊢
          cases hreach : ue.reachability with
          | unreachable w => simp [rejectOutcome]
          | reachable =>
            simp only [hreach] at hrej ⊢
            by_cases h1 : ue.cmState3gpp == .connected && ue.rrcInactiveMode == .none
            · simp [h1, handleEnableUeReachConnected] at hrej
            · simp only [h1] at hrej ⊢
              by_cases h2 : ue.rrcInactiveMode == .edrxCnMtHandling
              · simp [h2, handleEnableUeReachRrcInactive] at hrej
              · simp only [h2] at hrej ⊢
                by_cases h3 : req.accessType == .threeGpp && ue.edrxIdleMode == .edrxCmIdle
                · simp [h3, handleEnableUeReachEdrxIdle] at hrej
                · simp only [h3] at hrej ⊢
                  by_cases h4 : req.accessType == .threeGpp
                  · simp [h4, handleEnableUeReachIdle] at hrej
                  · simp [h4, rejectOutcome]

/-- `ProvideDomainSelectionInfo` is strictly read-only: state is always unchanged and no side
effects are emitted. -/
theorem provideDomainSel_state_unchanged (st : AmfState) (ueId : String) :
    (decideProvideDomainSelectionInfo st ueId).state = st ∧
    (decideProvideDomainSelectionInfo st ueId).actions = [] := by
  unfold decideProvideDomainSelectionInfo
  cases st.findUe ueId with
  | none => simp [rejectOutcome]
  | some ue =>
    by_cases h1 : ue.registrationOngoing = true
    · simp [h1, rejectOutcome]
    · by_cases h2 : ue.rmState == .deregistered
      · simp [h1, h2, rejectOutcome]
      · simp [h1, h2]

/-- Any rejected `EnableGroupReachability` request leaves `AmfState` unchanged with no actions. -/
theorem enableGroupReach_rejected_state_unchanged
    (st : AmfState) (req : EnableGroupReachReqData)
    (hrej : (decideEnableGroupReachability st req).response.status ≥ 400) :
    (decideEnableGroupReachability st req).state = st ∧
    (decideEnableGroupReachability st req).actions = [] := by
  unfold decideEnableGroupReachability at hrej ⊢
  by_cases hov : st.overloaded = true
  · simp [hov, rejectOutcome]
  · simp only [hov] at hrej ⊢
    by_cases hempty : (partitionGroupUes st req.ueIds).1.isEmpty && (partitionGroupUes st req.ueIds).2.isEmpty
    · simp [hempty, rejectOutcome]
    · simp [hempty] at hrej

/-- Any rejected `ProvidePositioningInfo` request leaves `AmfState` unchanged with no actions. -/
theorem providePosInfo_rejected_state_unchanged
    (st : AmfState) (req : ProvidePosInfoReqData) (posAvail : Bool)
    (hrej : (decideProvidePositioningInfo st req posAvail).response.status ≥ 400) :
    (decideProvidePositioningInfo st req posAvail).state = st ∧
    (decideProvidePositioningInfo st req posAvail).actions = [] := by
  unfold decideProvidePositioningInfo at hrej ⊢
  cases hfind : st.findUe req.ueId with
  | none => simp [rejectOutcome]
  | some ue =>
    simp only [hfind] at hrej ⊢
    by_cases hdereg : ue.rmState == .deregistered
    · simp [hdereg, rejectOutcome]
    · simp only [hdereg] at hrej ⊢
      by_cases hpos : !ue.positioningAllowed
      · simp [hpos, rejectOutcome]
      · simp only [hpos] at hrej ⊢
        cases hho : ue.hoToEpsTargetMme with
        | some mme => simp [rejectOutcome]
        | none =>
          simp only [hho] at hrej ⊢
          cases hreach : ue.reachability with
          | unreachable w => simp [rejectOutcome]
          | reachable =>
            simp only [hreach] at hrej ⊢
            cases hlmf : selectLmfForPositioning st req.timingAndLmf.requestedLmfId with
            | none =>
              simp only [hlmf] at hrej ⊢
              by_cases hreq : req.timingAndLmf.requestedLmfId.isSome = true
              · simp [hreq, rejectOutcome]
              · simp [hreq, rejectOutcome]
            | some lmfId =>
              simp only [hlmf] at hrej ⊢
              by_cases hdef : req.isDeferred && st.supportDeferredLoc
              · simp [hdef] at hrej
              · simp only [hdef] at hrej ⊢
                by_cases hres : !posAvail
                · simp [hres, rejectOutcome]
                · simp [hres, buildProvidePosInfoSuccess] at hrej

/-- Any rejected `ProvideLocationInfo` request leaves `AmfState` unchanged with no actions. -/
theorem provideLocInfo_rejected_state_unchanged
    (st : AmfState) (req : RequestLocInfo) (pOk nOk : Bool)
    (hrej : (decideProvideLocationInfo st req pOk nOk).response.status ≥ 400) :
    (decideProvideLocationInfo st req pOk nOk).state = st ∧
    (decideProvideLocationInfo st req pOk nOk).actions = [] := by
  unfold decideProvideLocationInfo at hrej ⊢
  cases hfind : st.findUe req.ueId with
  | none => simp [rejectOutcome]
  | some ue =>
    simp only [hfind] at hrej ⊢
    by_cases h1 : ue.rmState == .registered && req.reqCurrentLoc
    · simp only [h1] at hrej ⊢
      cases hcm : ue.cmState3gpp <;>
        simp [hcm, handleProvideLocInfo3gppIdle, handleProvideLocInfo3gppConnected] at hrej
    · simp only [h1] at hrej ⊢
      by_cases h2 : ue.rmState == .registered || ue.rmStateNon3gpp == .registered
      · simp [h2] at hrej
      · simp [h2, rejectOutcome]

/-- Any rejected `CancelLocation` request leaves `AmfState` unchanged with no actions. -/
theorem cancelLocation_rejected_state_unchanged
    (st : AmfState) (req : CancelLocInfo)
    (hrej : (decideCancelLocation st req).response.status ≥ 400) :
    (decideCancelLocation st req).state = st ∧
    (decideCancelLocation st req).actions = [] := by
  unfold decideCancelLocation at hrej ⊢
  cases hfind : st.findUe req.ueId with
  | none => simp [rejectOutcome]
  | some ue =>
    simp only [hfind] at hrej ⊢
    cases hsess : ue.activeLocSessions.find? (fun s => s.sessionId == req.sessionId) with
    | none => simp [rejectOutcome]
    | some sess =>
      simp only [hsess] at hrej ⊢
      by_cases hnr : (req.nrppaPeriodicInd = false ∧ sess.nrppaPeriodicInd = false) ∧
          ¬ue.reachability = .reachable
      · simp [hnr, rejectOutcome]
      · simp [hnr] at hrej

/-! ## Proofs: response status matches the error cause -/

private theorem checkOpErrorResponse_reject {α : Type}
    (tbl : List ErrorCauseEntry) (st : AmfState) (s : Nat) (c : String)
    (d : Option String := none) (w : Option Nat := none) (m : Option String := none)
    (hm : causeMatchesStatus tbl s c = true)
    (he : isErrorStatusCode s = true)
    (h307 : s ≠ 307) (h308 : s ≠ 308) :
    checkOpErrorResponse tbl (rejectOutcome st s c d w m : OpOutcome α).response = true := by
  simp [checkOpErrorResponse, rejectOutcome, h307, h308, he, hm]

/-- Every `EnableUEReachability` error response carries a cause matching its HTTP status code
in Table 6.3.3.2.3.1-3. -/
theorem enableUeReach_status_matches_cause (st : AmfState) (req : EnableUeReachReqData) :
    checkOpErrorResponse enableUeReachErrorTable (decideEnableUeReachability st req).response = true := by
  unfold decideEnableUeReachability
  by_cases hov : st.overloaded = true
  · simp only [hov, ite_true]
    exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
  · simp only [hov]
    cases st.findUe req.ueId with
    | none =>
      exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
    | some ue =>
      by_cases harea : ue.areaStatus == .nonAllowed && !req.regulatoryPrioritized
      · simp only [harea, ite_true]
        exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
      · simp only [harea]
        by_cases hrest : ue.pagingRestriction != .unrestricted
        · simp only [hrest, ite_true]
          exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
        · simp only [hrest]
          cases ue.reachability with
          | unreachable w =>
            exact checkOpErrorResponse_reject _ _ _ _ (w := some w) (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
          | reachable =>
            by_cases h1 : ue.cmState3gpp == .connected && ue.rrcInactiveMode == .none
            · simp [h1, handleEnableUeReachConnected, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
            · simp only [h1]
              by_cases h2 : ue.rrcInactiveMode == .edrxCnMtHandling
              · simp [h2, handleEnableUeReachRrcInactive, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
              · simp only [h2]
                by_cases h3 : req.accessType == .threeGpp && ue.edrxIdleMode == .edrxCmIdle
                · simp [h3, handleEnableUeReachEdrxIdle, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
                · simp only [h3]
                  by_cases h4 : req.accessType == .threeGpp
                  · simp [h4, handleEnableUeReachIdle, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
                  · simp only [h4]
                    exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)

/-- Every `ProvideDomainSelectionInfo` error response carries a cause matching its HTTP status
code in Table 6.3.3.3.3.1-3. -/
theorem provideDomainSel_status_matches_cause (st : AmfState) (ueId : String) :
    checkOpErrorResponse provideDomainSelErrorTable
      (decideProvideDomainSelectionInfo st ueId).response = true := by
  unfold decideProvideDomainSelectionInfo
  cases st.findUe ueId with
  | none =>
    exact checkOpErrorResponse_reject _ _ _ _ (d := some "CONTEXT_NOT_FOUND")
      (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
  | some ue =>
    by_cases h1 : ue.registrationOngoing = true
    · simp only [h1, ite_true]
      exact checkOpErrorResponse_reject _ _ _ _ (d := some "TEMPORARY_REJECT_REGISTRATION_ONGOING")
        (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
    · simp only [h1]
      by_cases h2 : ue.rmState == .deregistered
      · simp only [h2, ite_true]
        exact checkOpErrorResponse_reject _ _ _ _ (d := some "UE_DEREGISTERED")
          (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
      · simp [h2, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]

/-- Every `EnableGroupReachability` error response carries a cause matching its HTTP status code
in Table 6.3.3.4.4.2.2-2. -/
theorem enableGroupReach_status_matches_cause (st : AmfState) (req : EnableGroupReachReqData) :
    checkOpErrorResponse enableGroupReachErrorTable
      (decideEnableGroupReachability st req).response = true := by
  unfold decideEnableGroupReachability
  by_cases hov : st.overloaded = true
  · simp only [hov, ite_true]
    exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
  · simp only [hov]
    by_cases hempty : (partitionGroupUes st req.ueIds).1.isEmpty && (partitionGroupUes st req.ueIds).2.isEmpty
    · simp only [hempty, ite_true]
      exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
    · simp [hempty, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]

/-- Every `ProvidePositioningInfo` error response carries a cause matching its HTTP status code
in Table 6.4.3.2.4.2.2-2. -/
theorem providePosInfo_status_matches_cause (st : AmfState) (req : ProvidePosInfoReqData)
    (posAvail : Bool) :
    checkOpErrorResponse providePosInfoErrorTable
      (decideProvidePositioningInfo st req posAvail).response = true := by
  unfold decideProvidePositioningInfo
  cases st.findUe req.ueId with
  | none =>
    exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
  | some ue =>
    by_cases hdereg : ue.rmState == .deregistered
    · simp only [hdereg, ite_true]
      exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
    · simp only [hdereg]
      by_cases hpos : !ue.positioningAllowed
      · simp only [hpos, ite_true]
        exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
      · simp only [hpos]
        cases ue.hoToEpsTargetMme with
        | some mme =>
          exact checkOpErrorResponse_reject _ _ _ _ (m := some mme) (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
        | none =>
          cases ue.reachability with
          | unreachable w =>
            exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
          | reachable =>
            cases selectLmfForPositioning st req.timingAndLmf.requestedLmfId with
            | none =>
              by_cases hreq : req.timingAndLmf.requestedLmfId.isSome = true
              · simp only [hreq, ite_true]
                exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
              · simp only [hreq]
                exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
            | some lmfId =>
              by_cases hdef : req.isDeferred && st.supportDeferredLoc
              · simp [hdef, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
              · simp only [hdef]
                by_cases hres : !posAvail
                · simp only [hres, ite_true]
                  exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
                · simp [hres, buildProvidePosInfoSuccess, checkOpErrorResponse, isErrorStatusCode,
                    isValidStatusCode, statusClassOf]

/-- Every `ProvideLocationInfo` error response carries a cause matching its HTTP status code
in Table 6.4.3.2.4.3.2-2. -/
theorem provideLocInfo_status_matches_cause (st : AmfState) (req : RequestLocInfo)
    (pOk nOk : Bool) :
    checkOpErrorResponse provideLocInfoErrorTable
      (decideProvideLocationInfo st req pOk nOk).response = true := by
  unfold decideProvideLocationInfo
  cases st.findUe req.ueId with
  | none =>
    exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
  | some ue =>
    by_cases h1 : ue.rmState == .registered && req.reqCurrentLoc
    · simp only [h1, ite_true]
      cases ue.cmState3gpp <;>
        simp [handleProvideLocInfo3gppIdle, handleProvideLocInfo3gppConnected,
          checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
    · simp only [h1]
      by_cases h2 : ue.rmState == .registered || ue.rmStateNon3gpp == .registered
      · simp [h2, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]
      · simp only [h2]
        exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)

/-- Every `CancelLocation` error response carries a cause matching its HTTP status code
in Table 6.4.3.2.4.4.2-2. -/
theorem cancelLocation_status_matches_cause (st : AmfState) (req : CancelLocInfo) :
    checkOpErrorResponse cancelLocationErrorTable
      (decideCancelLocation st req).response = true := by
  unfold decideCancelLocation
  cases hfind : st.findUe req.ueId with
  | none =>
    simp only
    exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
  | some ue =>
    simp only
    cases hsess : ue.activeLocSessions.find? (fun s => s.sessionId == req.sessionId) with
    | none =>
      simp only
      exact checkOpErrorResponse_reject _ _ _ _ (hm := by decide) (he := by decide) (h307 := by decide) (h308 := by decide)
    | some sess =>
      simp only
      by_cases hnr : (req.nrppaPeriodicInd = false ∧ sess.nrppaPeriodicInd = false) ∧
          ¬ue.reachability = .reachable
      · simp [hnr, checkOpErrorResponse, rejectOutcome, causeMatchesStatus, lookupCauseIn,
          cancelLocationErrorTable, isErrorStatusCode]
      · simp [hnr, checkOpErrorResponse, isErrorStatusCode, isValidStatusCode, statusClassOf]

/-! ## Proofs: operation-specific invariants -/

/-- A UE in a Non-Allowed Area without regulatory prioritization yields 403 `UE_IN_NON_ALLOWED_AREA`. -/
theorem enableUeReach_non_allowed_area_403
    (st : AmfState) (req : EnableUeReachReqData) (ue : UeContextEntry)
    (hov : st.overloaded = false)
    (hfind : st.findUe req.ueId = some ue)
    (harea : ue.areaStatus = .nonAllowed)
    (hreg : req.regulatoryPrioritized = false) :
    (decideEnableUeReachability st req).response.status = 403 ∧
    ((decideEnableUeReachability st req).response.problem.bind (·.base.cause)) =
      some "UE_IN_NON_ALLOWED_AREA" := by
  simp [decideEnableUeReachability, hov, hfind, harea, hreg, rejectOutcome]

/-- An unreachable UE in `EnableUEReachability` yields 504 `UE_NOT_REACHABLE` with an
Estimated Maximum Wait time. -/
theorem enableUeReach_unreachable_504_wait_time
    (st : AmfState) (req : EnableUeReachReqData) (ue : UeContextEntry) (w : Nat)
    (hov : st.overloaded = false)
    (hfind : st.findUe req.ueId = some ue)
    (harea : ue.areaStatus = .allowed)
    (hrest : ue.pagingRestriction = .unrestricted)
    (hreach : ue.reachability = .unreachable w) :
    isValidUnreachableRejection (decideEnableUeReachability st req).response = true := by
  simp [decideEnableUeReachability, hov, hfind, harea, hrest, hreach,
    rejectOutcome, isValidUnreachableRejection]

/-- A `ProvideLocationInfo` request for an idle UE returns `currentLoc = true` iff paging
succeeded. -/
theorem provideLocInfo_idle_currentLoc_iff_paging
    (st : AmfState) (ue : UeContextEntry) (pagingOk : Bool) :
    ((handleProvideLocInfo3gppIdle st ue pagingOk).response.body.map (·.currentLoc)) =
      some pagingOk := by
  cases pagingOk <;> simp [handleProvideLocInfo3gppIdle]

/-- A `ProvideLocationInfo` request for a connected UE triggers NG-RAN direct location reporting
and sets `currentLoc = true` iff NG-RAN returned current location. -/
theorem provideLocInfo_connected_direct_and_currentLoc
    (st : AmfState) (ue : UeContextEntry) (curr : Bool) :
    (handleProvideLocInfo3gppConnected st ue curr).actions = [.ngRanDirectLocationReport ue.ueId] ∧
    ((handleProvideLocInfo3gppConnected st ue curr).response.body.map (·.currentLoc)) =
      some curr := by
  cases curr <;> simp [handleProvideLocInfo3gppConnected]

/-- When `nrppaPeriodicInd = true` is received in `CancelLocation`, the AMF skips the cancel
location procedure toward the UE and responds with 204 No Content. -/
theorem cancelLocation_nrppa_skips_ue_cancel
    (st : AmfState) (req : CancelLocInfo) (ue : UeContextEntry) (sess : DeferredLocSession)
    (hfind : st.findUe req.ueId = some ue)
    (hsess : ue.activeLocSessions.find? (fun s => s.sessionId == req.sessionId) = some sess)
    (hnrppa : req.nrppaPeriodicInd = true) :
    (decideCancelLocation st req).response.status = 204 ∧
    (decideCancelLocation st req).actions = [.skipCancelLocTowardUe ue.ueId req.sessionId] := by
  simp [decideCancelLocation, hfind, hsess, hnrppa]

/-- A ranging and sidelink positioning group request is valid iff it contains at least 2 UEs. -/
theorem rangingSl_valid_iff_ge_two (r : RangingSlGroupRequest) :
    r.valid = true ↔ r.ueIds.length ≥ 2 := by
  simp [RangingSlGroupRequest.valid]

/-- `EventNotify` sets `nrppaPeriodicInd = some true` for deferred periodic location reports
when the LMF indicates NRPPa periodic measurement. -/
theorem eventNotify_nrppa_periodic_ind (ueId : UeIdentifier) :
    (buildLocationEventNotifyData .periodicLocation ueId (lmfUsesNrppaPeriodic := true)).nrppaPeriodicInd =
      some true := by
  rfl

end FiveGLean.TS29518.MtLocation
