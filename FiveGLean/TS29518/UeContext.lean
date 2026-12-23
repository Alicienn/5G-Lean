/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29571.Subscription

/-!
# TS 29.518: Namf_Communication UE Context service operations (clause 5.2.2.2)

Computable model of the `Namf_Communication` UE Context service operations in
TS 29.518 (Release 19) clause 5.2.2.2:

* **5.2.2.2.1** `UEContextTransfer` (5.2.2.2.1.1 General, 5.2.2.2.1.2 after
  successful UE authentication);
* **5.2.2.2.2** `RegistrationStatusUpdate`;
* **5.2.2.2.3** `CreateUEContext` (5.2.2.2.3.1 General, 5.2.2.2.3.2 with AMF
  Relocation);
* **5.2.2.2.4** `ReleaseUEContext`;
* **5.2.2.2.5** `RelocateUEContext`;
* **5.2.2.2.6** `CancelRelocateUEContext`.

HTTP status codes and `ProblemDetails` reuse `FiveGLean.TS29500.StatusCodes`;
common identifiers and data types (`Uri`, `NfInstanceId`, `PduSessionId`,
`AccessType`, `Snssai`, `PlmnIdNid`, `NgApCause`, `StnSr`, `CMsisdn`) reuse
`FiveGLean.TS29571`. Response codes and application error causes follow Tables
6.1.3.2.4.4.2-2, 6.1.3.2.4.5.2-2, 6.1.3.2.3.1-3, 6.1.3.2.4.2.2-2,
6.1.3.2.4.6.2-2, 6.1.3.2.4.7.2-2, and 6.1.7.3-1.
-/

namespace FiveGLean.TS29518

open FiveGLean.Spec FiveGLean.TS29500

/-! ## Operations, HTTP methods, and error tables -/

/-- The six `Namf_Communication` UE context service operations (clause 5.2.2.2). -/
inductive UeCtxOperation where
  | transfer
  | regStatusUpdate
  | create
  | release
  | relocate
  | cancelRelocate
  deriving DecidableEq, Repr

/-- HTTP method mandated for each UE context service operation. -/
def UeCtxOperation.httpMethod : UeCtxOperation → HttpMethod
  | .transfer => .post
  | .regStatusUpdate => .post
  | .create => .put
  | .release => .post
  | .relocate => .post
  | .cancelRelocate => .post

/-- Custom operation path segment for each POST custom method, or `none` for PUT create. -/
def UeCtxOperation.customOp? : UeCtxOperation → Option String
  | .transfer => some "transfer"
  | .regStatusUpdate => some "transfer-update"
  | .create => none
  | .release => some "release"
  | .relocate => some "relocate"
  | .cancelRelocate => some "cancel-relocate"

/-- Success HTTP status code returned by each UE context service operation. -/
def UeCtxOperation.successStatus : UeCtxOperation → Nat
  | .transfer => 200
  | .regStatusUpdate => 200
  | .create => 201
  | .release => 204
  | .relocate => 201
  | .cancelRelocate => 204

/-- Application error causes from TS 29.518 Table 6.1.7.3-1 used by clause 5.2.2.2. -/
inductive UeCtxAppError where
  | handoverFailure
  | integrityCheckFail
  | supiOrPeiUnknown
  | unspecified
  | contextNotFound
  deriving DecidableEq, Repr

/-- Wire string of a `UeCtxAppError`. -/
def UeCtxAppError.toString : UeCtxAppError → String
  | .handoverFailure => "HANDOVER_FAILURE"
  | .integrityCheckFail => "INTEGRITY_CHECK_FAIL"
  | .supiOrPeiUnknown => "SUPI_OR_PEI_UNKNOWN"
  | .unspecified => "UNSPECIFIED"
  | .contextNotFound => "CONTEXT_NOT_FOUND"

/-- Parses a wire string into a `UeCtxAppError`. -/
def UeCtxAppError.ofString? : String → Option UeCtxAppError
  | "HANDOVER_FAILURE" => some .handoverFailure
  | "INTEGRITY_CHECK_FAIL" => some .integrityCheckFail
  | "SUPI_OR_PEI_UNKNOWN" => some .supiOrPeiUnknown
  | "UNSPECIFIED" => some .unspecified
  | "CONTEXT_NOT_FOUND" => some .contextNotFound
  | _ => none

/-- HTTP status code associated with each application error in Table 6.1.7.3-1. -/
def UeCtxAppError.httpStatus : UeCtxAppError → Nat
  | .handoverFailure => 403
  | .integrityCheckFail => 403
  | .supiOrPeiUnknown => 403
  | .unspecified => 403
  | .contextNotFound => 404

/-- HTTP status codes listed in the response table of each operation (clause 6.1.3.2). -/
def ueCtxAllowedStatuses : UeCtxOperation → List Nat
  | .transfer => [200, 307, 308, 403, 404]
  | .regStatusUpdate => [200, 307, 308, 403, 404]
  | .create => [201, 307, 308, 403]
  | .release => [204, 307, 308, 403, 404]
  | .relocate => [201, 307, 308, 403]
  | .cancelRelocate => [204, 307, 308, 403, 404]

/-- Application error causes permitted for each operation (clause 6.1.3.2). -/
def ueCtxAllowedCauses : UeCtxOperation → List UeCtxAppError
  | .transfer => [.integrityCheckFail, .contextNotFound]
  | .regStatusUpdate => [.contextNotFound]
  | .create => [.handoverFailure]
  | .release => [.unspecified, .supiOrPeiUnknown, .contextNotFound]
  | .relocate => [.handoverFailure]
  | .cancelRelocate => [.unspecified, .supiOrPeiUnknown, .contextNotFound]

/-- Checks whether `(status, cause)` is permitted for `op` and agrees with Table 6.1.7.3-1. -/
def ueCtxCauseStatusOk (op : UeCtxOperation) (status : Nat) (cause : UeCtxAppError) : Bool :=
  (ueCtxAllowedCauses op).contains cause &&
  (ueCtxAllowedStatuses op).contains status &&
  cause.httpStatus == status

/-- Constructs a TS 29.500 `ProblemDetails` carrying the cause and matching HTTP status. -/
def mkUeCtxProblem (cause : UeCtxAppError) : ProblemDetails :=
  { status := some cause.httpStatus, cause := some cause.toString }

/-- Checks whether a `ProblemDetails` carries a cause allowed for `op` matching `status`. -/
def checkUeCtxProblem (op : UeCtxOperation) (status : Nat) (p : ProblemDetails) : Bool :=
  isErrorStatusCode status &&
  (ueCtxAllowedStatuses op).contains status &&
  match p.cause.bind UeCtxAppError.ofString? with
  | some c => ueCtxCauseStatusOk op status c
  | none => false

/-- Checks whether a redirection status code is 307 or 308. -/
def isUeCtxRedirectStatus (status : Nat) : Bool :=
  status == 307 || status == 308

/-- Validates a `UEContextTransfer` error/redirection response against Table 6.1.3.2.4.4.2-2. -/
@[req "REQ-29518-5.2.2.2.1.1-038" "REQ-29518-5.2.2.2.1.1-039"]
def checkTransferErrorOrRedirect (status : Nat) (problem : Option ProblemDetails) : Bool :=
  if isErrorStatusCode status then
    match problem with
    | some p => checkUeCtxProblem .transfer status p
    | none => false
  else
    isUeCtxRedirectStatus status

/-- Validates a `RegistrationStatusUpdate` error/redirection response against
Table 6.1.3.2.4.5.2-2. -/
@[req "REQ-29518-5.2.2.2.2.1-021" "REQ-29518-5.2.2.2.2.1-022"]
def checkRegStatusErrorOrRedirect (status : Nat) (problem : Option ProblemDetails) : Bool :=
  if isErrorStatusCode status then
    match problem with
    | some p => checkUeCtxProblem .regStatusUpdate status p
    | none => false
  else
    isUeCtxRedirectStatus status

/-- Validates a `ReleaseUEContext` error/redirection response against Table 6.1.3.2.4.2.2-2. -/
@[req "REQ-29518-5.2.2.2.4.1-005" "REQ-29518-5.2.2.2.4.1-006"]
def checkReleaseErrorOrRedirect (status : Nat) (problem : Option ProblemDetails) : Bool :=
  if isErrorStatusCode status then
    match problem with
    | some p => checkUeCtxProblem .release status p
    | none => false
  else
    isUeCtxRedirectStatus status

/-- Validates a `RelocateUEContext` error/redirection response against Table 6.1.3.2.4.6.2-2. -/
@[req "REQ-29518-5.2.2.2.5.1-009" "REQ-29518-5.2.2.2.5.1-010"]
def checkRelocateErrorOrRedirect (status : Nat) (problem : Option ProblemDetails) : Bool :=
  if isErrorStatusCode status then
    match problem with
    | some p => checkUeCtxProblem .relocate status p
    | none => false
  else
    isUeCtxRedirectStatus status

/-- Validates a `CancelRelocateUEContext` error/redirection response against
Table 6.1.3.2.4.7.2-2. -/
@[req "REQ-29518-5.2.2.2.6.1-005" "REQ-29518-5.2.2.2.6.1-006"]
def checkCancelRelocateErrorOrRedirect (status : Nat) (problem : Option ProblemDetails) : Bool :=
  if isErrorStatusCode status then
    match problem with
    | some p => checkUeCtxProblem .cancelRelocate status p
    | none => false
  else
    isUeCtxRedirectStatus status

/-- Builds a resource URI for an individual `ueContext` resource. -/
def mkUeCtxResourceUri (apiRoot : TS29571.Uri) (apiVersion : String) (ueContextId : String) :
    TS29571.Uri :=
  apiRoot ++ "/namf-comm/" ++ apiVersion ++ "/ue-contexts/" ++ ueContextId

/-- Builds a custom-operation URI for an individual `ueContext` resource. -/
def mkUeCtxCustomOpUri (apiRoot : TS29571.Uri) (apiVersion : String) (ueContextId : String)
    (customOp : String) : TS29571.Uri :=
  mkUeCtxResourceUri apiRoot apiVersion ueContextId ++ "/" ++ customOp

/-! ## UE Context data structures -/

/-- Identifier used as `{ueContextId}` in the URI of an individual `ueContext` resource. -/
inductive UeCtxId where
  | guti (id : String)
  | supi (id : String)
  | pei (id : String)
  deriving DecidableEq, Repr

/-- String form of a `UeCtxId`. -/
def UeCtxId.toString : UeCtxId → String
  | .guti s => s
  | .supi s => s
  | .pei s => s

/-- Whether the identifier is a 5G-GUTI. -/
def UeCtxId.isGuti : UeCtxId → Bool
  | .guti _ => true
  | _ => false

/-- Whether the identifier is a SUPI. -/
def UeCtxId.isSupi : UeCtxId → Bool
  | .supi _ => true
  | _ => false

/-- Signalling-based trace control and configuration parameters (TS 32.422). -/
structure UeCtxTraceParams where
  traceRef : String
  traceActivated : Bool := true
  deriving DecidableEq, Repr

/-- Analytics subscription created towards NWDAF related to the UE. -/
structure UeCtxAnalyticsSub where
  subscriptionId : String
  nwdafId : TS29571.NfInstanceId
  deriving DecidableEq, Repr

/-- Whether an event subscription is UE-specific or UE group-specific. -/
inductive UeCtxEventSubKind where
  | ueSpecific
  | ueGroup (groupId : String)
  deriving DecidableEq, Repr

/-- Event subscription transferred within a UE context. -/
structure UeCtxEventSub where
  subscriptionId : String
  kind : UeCtxEventSubKind
  subsChangeNotifyUri : TS29571.Uri
  subsChangeNotifyCorrelationId : String
  maxReports : Option Nat := none
  accessTokenValid : Bool := true
  terminationNotifRequested : Bool := false
  isAmfSetBulk : Bool := false
  active : Bool := true
  deriving DecidableEq, Repr

/-- Policy association indication (AM or UE policy association with a PCF). -/
structure UeCtxPolicyAssoc where
  pcfId : TS29571.NfInstanceId
  policyAssocId : String
  deriving DecidableEq, Repr

/-- Network Slice Deregistration Inactivity Timer state or configured value. -/
structure UeCtxSliceInactTimer where
  sNssai : TS29571.Snssai
  expiryTime : Nat
  configuredValue : Option Nat := none
  deriving DecidableEq, Repr

/-- Access and mobility management policy information stored in the UE context. -/
structure UeCtxAmPolicyInfo where
  amPolicyInfoContainer : Option String := none
  configuredDeregTimers : List UeCtxSliceInactTimer := []
  deriving DecidableEq, Repr

/-- SEAF security context data stored in a UE context (excluded for `MOBI_REG_UE_VALIDATED`). -/
structure UeCtxSeafData where
  ngKsi : Nat
  keyAmf : String
  deriving DecidableEq, Repr

/-- 5G-SRVCC parameters carried when the UE supports 5G-SRVCC (clause 5.2.2.2.3.1). -/
structure UeCtxSrvccInfo where
  msClassmark2 : String
  stnSr : TS29571.StnSr
  cMsisdn : TS29571.CMsisdn
  supportedCodecList : List String
  deriving DecidableEq, Repr

/-- Checks whether a 5G-SRVCC UE context carries Classmark 2, STN-SR, C-MSISDN, and codecs. -/
@[req "REQ-29518-5.2.2.2.3.1-009"]
def UeCtxSrvccInfo.hasRequiredFields (info : UeCtxSrvccInfo) : Bool :=
  !info.msClassmark2.isEmpty && !info.stnSr.isEmpty &&
  !info.cMsisdn.isEmpty && !info.supportedCodecList.isEmpty

/-- Slice mapping information inserted by an initial AMF during inter-PLMN N2 handover. -/
structure UeCtxSliceMapping where
  allowedNssaiServingPlmn : List TS29571.Snssai
  nssaiMappingList : List (TS29571.Snssai × TS29571.Snssai)
  deriving DecidableEq, Repr

/-- PDU session context stored inside a UE context. -/
structure UeCtxPduSession where
  pduSessionId : TS29571.PduSessionId
  accessType : TS29571.AccessType
  sNssai : TS29571.Snssai
  homeSNssai : Option TS29571.Snssai := none
  interworkingSNssai : Option TS29571.Snssai := none
  isMaPdu : Bool := false
  hasISmfOrVSmf : Bool := false
  mmeCpAddr : Option String := none
  teid : Option Nat := none
  deriving DecidableEq, Repr

/-- Stored representation of an individual UE context at an AMF. -/
structure UeCtxRecord where
  supi : String
  guti : Option String := none
  pei : Option String := none
  servingPlmn : TS29571.PlmnIdNid
  registered3gpp : Bool := true
  registeredNon3gpp : Bool := false
  seafData : Option UeCtxSeafData := none
  pduSessions : List UeCtxPduSession := []
  traceData : Option UeCtxTraceParams := none
  analyticsSubs : List UeCtxAnalyticsSub := []
  eventSubs : List UeCtxEventSub := []
  amPolicyAssoc : Option UeCtxPolicyAssoc := none
  uePolicyAssoc : Option UeCtxPolicyAssoc := none
  uePolicyContainer : Option String := none
  snpnOnboardingInd : Bool := false
  amPolicyInfo : Option UeCtxAmPolicyInfo := none
  ongoingSliceInactTimers : List UeCtxSliceInactTimer := []
  srvccInfo : Option UeCtxSrvccInfo := none
  sliceMapping : Option UeCtxSliceMapping := none
  supiOnly : Bool := false
  deriving DecidableEq, Repr

/-- Whether a UE context matches a URI `{ueContextId}`. -/
def UeCtxRecord.matchesId (rec : UeCtxRecord) : UeCtxId → Bool
  | .guti id => rec.guti == some id
  | .supi id => rec.supi == id
  | .pei id => rec.pei == some id

/-- Projects a UE context to contain only its `supi` attribute (case b of `INIT_REG`). -/
def UeCtxRecord.toSupiOnly (rec : UeCtxRecord) : UeCtxRecord :=
  { supi := rec.supi
  , servingPlmn := rec.servingPlmn
  , registered3gpp := false
  , registeredNon3gpp := false
  , supiOnly := true }

/-! ## AMF capabilities, side effects, and state -/

/-- Feature and policy capabilities of an AMF acting as producer or consumer. -/
structure UeCtxAmfCaps where
  plmn : TS29571.PlmnIdNid
  apiRoot : TS29571.Uri := "https://amf.example.net"
  interPlmnApiRoot : TS29571.Uri := "https://interplmn-amf.example.net"
  apiVersion : String := "v1"
  producerId : TS29571.NfInstanceId := "amf-1"
  supportsAsuc : Bool := true
  supportsAtsss : Bool := true
  supportsSten : Bool := false
  supportsEssync : Bool := false
  supportsSnpnOnboarding : Bool := true
  supportsNpn : Bool := false
  allowedSnssais : List TS29571.Snssai := []
  requireEventSubToken : Bool := false
  relocatableNon3gpp : Bool := true
  deriving DecidableEq, Repr

/-- Group-level event subscription record maintained at an AMF until expiry. -/
structure UeCtxGroupSubEntry where
  groupId : String
  subsChangeNotifyUri : TS29571.Uri
  subsChangeNotifyCorrelationId : String
  expiryTime : Nat
  memberSupis : List String
  deriving DecidableEq, Repr

/-- Side effects emitted by the AMF towards external NFs or local timers. -/
inductive UeCtxSideEffect where
  | releasePduSession (supi : String) (pduSessionId : TS29571.PduSessionId)
  | releaseISmfOrVSmfContext (supi : String) (pduSessionId : TS29571.PduSessionId)
  | terminateOldAmPolicy (supi : String) (pcfId : TS29571.NfInstanceId)
  | terminateOldUePolicy (supi : String) (pcfId : TS29571.NfInstanceId)
  | unsubscribeAnalytics (supi : String) (subscriptionId : String)
  | notifyEventSubTermination (subscriptionId : String) (cause : String)
  | startOnboardingDeregTimer (supi : String)
  | startReleaseSupervisionTimer (supi : String)
  | resumeSliceInactTimer (supi : String) (sNssai : TS29571.Snssai) (expiryTime : Nat)
  | initiateEssyncWithUdm (supi : String)
  | sendN26ForwardRelocationResponse (supi : String) (cause : UeCtxAppError)
  deriving DecidableEq, Repr

/-- Small computable AMF state holding individual UE contexts and group subscriptions. -/
structure UeCtxAmfState where
  contexts : List UeCtxRecord := []
  groupSubs : List UeCtxGroupSubEntry := []
  lastTransfers : List (String × Bool) := []
  sideEffects : List UeCtxSideEffect := []
  deriving DecidableEq, Repr

/-- Look up a UE context by `{ueContextId}`. -/
def UeCtxAmfState.findById (st : UeCtxAmfState) (id : UeCtxId) : Option UeCtxRecord :=
  st.contexts.find? (fun r => r.matchesId id)

/-- Look up a UE context by SUPI. -/
def UeCtxAmfState.findBySupi (st : UeCtxAmfState) (supi : String) : Option UeCtxRecord :=
  st.contexts.find? (fun r => r.supi == supi)

/-- Store (insert or replace by SUPI) a UE context in the AMF state. -/
def UeCtxAmfState.storeContext (st : UeCtxAmfState) (rec : UeCtxRecord) : UeCtxAmfState :=
  { st with contexts := rec :: st.contexts.filter (fun r => r.supi != rec.supi) }

/-- Remove a UE context matching `supi` from the AMF state. -/
def UeCtxAmfState.removeContextBySupi (st : UeCtxAmfState) (supi : String) : UeCtxAmfState :=
  { st with contexts := st.contexts.filter (fun r => r.supi != supi) }

/-- Record whether a previous transfer of `supi` transferred the complete UE context. -/
def UeCtxAmfState.recordTransfer (st : UeCtxAmfState) (supi : String) (complete : Bool) :
    UeCtxAmfState :=
  { st with lastTransfers := (supi, complete) :: st.lastTransfers.filter (fun p => p.1 != supi) }

/-- Look up whether the last transfer for `supi` was complete. -/
def UeCtxAmfState.wasCompleteTransfer (st : UeCtxAmfState) (supi : String) : Option Bool :=
  (st.lastTransfers.find? (fun p => p.1 == supi)).map (·.2)

/-- Store AM policy information received from PCF into the UE context for `supi`. -/
@[req "REQ-29518-5.2.2.2.1.1-033" "REQ-29518-5.2.2.2.3.1-013"]
def UeCtxAmfState.storeAmPolicyInfo (st : UeCtxAmfState) (supi : String)
    (info : UeCtxAmPolicyInfo) : UeCtxAmfState :=
  { st with
    contexts := st.contexts.map fun r =>
      if r.supi == supi then { r with amPolicyInfo := some info } else r }

/-! ## Shared context transfer, filtering, and event subscription helpers -/

/-- Whether non-3GPP N2 interface can be relocated between source and target AMFs. -/
def canRelocateNon3gpp (src target : UeCtxAmfCaps) : Bool :=
  src.plmn == target.plmn && target.relocatableNon3gpp

/-- Filter PDU sessions supported by the target AMF (drops MA-PDU without ATSSS support). -/
@[req "REQ-29518-5.2.2.2.1.1-028"]
def filterSupportedPduSessions (sessions : List UeCtxPduSession) (target : UeCtxAmfCaps) :
    List UeCtxPduSession :=
  sessions.filter fun ps => !ps.isMaPdu || target.supportsAtsss

/-- Find PDU sessions dropped because they are not supported by the target AMF. -/
def unsupportedPduSessions (sessions : List UeCtxPduSession) (target : UeCtxAmfCaps) :
    List UeCtxPduSession :=
  sessions.filter fun ps => ps.isMaPdu && !target.supportsAtsss

/-- Filter event subscriptions applicable to a UE context transfer (UE-specific and group). -/
@[req "REQ-29518-5.2.2.2.1.1-015" "REQ-29518-5.2.2.2.1.1-016"
  "REQ-29518-5.2.2.2.1.1-017" "REQ-29518-5.2.2.2.1.1-018"]
def filterTransferEventSubs (subs : List UeCtxEventSub) : List UeCtxEventSub :=
  subs.filter fun s =>
    match s.kind with
    | .ueSpecific => true
    | .ueGroup _ => true

/-- Retain event subscriptions for `CreateUEContext` (UE-specific and group with per-UE data). -/
@[req "REQ-29518-5.2.2.2.3.1-023" "REQ-29518-5.2.2.2.3.1-024"
  "REQ-29518-5.2.2.2.3.1-025" "REQ-29518-5.2.2.2.3.1-026"]
def filterCreateEventSubs (subs : List UeCtxEventSub) : List UeCtxEventSub :=
  filterTransferEventSubs subs

/-- Retain analytics subscriptions only when both source and target AMFs support `ASUC`. -/
@[req "REQ-29518-5.2.2.2.1.1-013" "REQ-29518-5.2.2.2.3.1-010"]
def filterAnalyticsSubs (subs : List UeCtxAnalyticsSub) (src target : UeCtxAmfCaps) :
    List UeCtxAnalyticsSub :=
  if src.supportsAsuc && target.supportsAsuc then subs else []

/-- Authorize a transferred event subscription at the target AMF using local token policy;
if unauthorized and STEN with termination notification applies, emit termination notification. -/
@[req "REQ-29518-5.2.2.2.1.1-025" "REQ-29518-5.2.2.2.1.1-026"
  "REQ-29518-5.2.2.2.1.1-027"]
def authorizeEventSub (target : UeCtxAmfCaps) (sub : UeCtxEventSub) :
    UeCtxEventSub × Option UeCtxSideEffect :=
  if target.requireEventSubToken && !sub.accessTokenValid then
    let notif :=
      if target.supportsSten && sub.terminationNotifRequested then
        some (.notifyEventSubTermination sub.subscriptionId "SUBSCRIPTION_NOT_AUTHORIZED")
      else none
    ({ sub with active := false }, notif)
  else
    (sub, none)

/-- Authorization helper alias used by `CreateUEContext` (clause 5.2.2.2.3.1). -/
@[req "REQ-29518-5.2.2.2.3.1-032" "REQ-29518-5.2.2.2.3.1-033"
  "REQ-29518-5.2.2.2.3.1-034"]
def authorizeCreateEventSub (target : UeCtxAmfCaps) (sub : UeCtxEventSub) :
    UeCtxEventSub × Option UeCtxSideEffect :=
  authorizeEventSub target sub

/-- Whether `e` and `sub` share the same group subscription deduplication key:
`(groupId, subsChangeNotifyUri, subsChangeNotifyCorrelationId)`. -/
def sameGroupSubKey (e sub : UeCtxEventSub) : Bool :=
  match e.kind, sub.kind with
  | .ueGroup egid, .ueGroup gid =>
    egid == gid &&
    e.subsChangeNotifyUri == sub.subsChangeNotifyUri &&
    e.subsChangeNotifyCorrelationId == sub.subsChangeNotifyCorrelationId
  | _, _ => false

/-- Whether `existing` already contains a matching group subscription key. -/
def hasGroupEventSubKey (existing : List UeCtxEventSub) (sub : UeCtxEventSub) : Bool :=
  existing.any fun e => sameGroupSubKey e sub

/-- Merge transferred event subscriptions into `existing` at the target AMF,
avoiding duplicate group subscriptions, applying individual UE details (`maxReports`),
and authorizing each newly created subscription. -/
@[req "REQ-29518-5.2.2.2.1.1-019" "REQ-29518-5.2.2.2.1.1-020"
  "REQ-29518-5.2.2.2.1.1-021"]
def mergeEventSubs (target : UeCtxAmfCaps) (existing transferred : List UeCtxEventSub) :
    List UeCtxEventSub × List UeCtxSideEffect :=
  transferred.foldl (fun (acc, effs) sub =>
    if hasGroupEventSubKey acc sub then
      let acc' := acc.map fun e =>
        if sameGroupSubKey e sub then
          match sub.maxReports with
          | some m => { e with maxReports := some m }
          | none => e
        else e
      (acc', effs)
    else
      let (authSub, eff?) := authorizeEventSub target sub
      let effs' := match eff? with
        | some e => effs ++ [e]
        | none => effs
      (acc ++ [authSub], effs'))
    (existing, [])

/-- Event subscription merge for `CreateUEContext` (clause 5.2.2.2.3.1). -/
@[req "REQ-29518-5.2.2.2.3.1-027" "REQ-29518-5.2.2.2.3.1-028"
  "REQ-29518-5.2.2.2.3.1-029"]
def mergeCreateEventSubs (target : UeCtxAmfCaps) (existing transferred : List UeCtxEventSub) :
    List UeCtxEventSub × List UeCtxSideEffect :=
  mergeEventSubs target existing transferred

/-- Retain a group subscription at the source AMF even when the transferred UE is its last member. -/
@[req "REQ-29518-5.2.2.2.1.1-024" "REQ-29518-5.2.2.2.3.1-031"]
def updateGroupSubsOnSourceTransfer (groupSubs : List UeCtxGroupSubEntry) (supi : String) :
    List UeCtxGroupSubEntry :=
  groupSubs.map fun g =>
    { g with memberSupis := g.memberSupis.filter (· != supi) }

/-- Keep only the non-3GPP portion of a UE context on the source AMF after 3GPP-only transfer. -/
def retainNon3gppOnly (rec : UeCtxRecord) : UeCtxRecord :=
  { rec with
    registered3gpp := false
    pduSessions := rec.pduSessions.filter (fun ps => ps.accessType == .accessNon3gpp) }

/-- Compute side effects at the target AMF for resuming ongoing slice inactivity timers
on allowed S-NSSAIs (clause 5.2.2.2.1.1). -/
@[req "REQ-29518-5.2.2.2.1.1-036" "REQ-29518-5.2.2.2.3.1-037"]
def resumeAllowedSliceTimers (target : UeCtxAmfCaps) (rec : UeCtxRecord) :
    List UeCtxSideEffect :=
  rec.ongoingSliceInactTimers.filterMap fun t =>
    if target.allowedSnssais.isEmpty || target.allowedSnssais.contains t.sNssai then
      some (.resumeSliceInactTimer rec.supi t.sNssai t.expiryTime)
    else none

/-- Compute optional onboarding deregistration timer side effect when SNPN onboarding is indicated. -/
@[req "REQ-29518-5.2.2.2.1.1-032" "REQ-29518-5.2.2.2.3.1-035"]
def onboardingTimerEffects (rec : UeCtxRecord) (startOnboardingTimer : Bool) :
    List UeCtxSideEffect :=
  if rec.snpnOnboardingInd && startOnboardingTimer then
    [.startOnboardingDeregTimer rec.supi]
  else []

/-- Compute side effects at the target AMF from ongoing slice inactivity timers
and SNPN onboarding indication. -/
def targetContextSideEffects (target : UeCtxAmfCaps) (rec : UeCtxRecord)
    (startOnboardingTimer : Bool) : List UeCtxSideEffect :=
  resumeAllowedSliceTimers target rec ++ onboardingTimerEffects rec startOnboardingTimer

/-- Projects trace control and configuration parameters when signalling-based trace is active. -/
@[req "REQ-29518-5.2.2.2.1.1-012" "REQ-29518-5.2.2.2.3.1-004" "REQ-29518-5.2.2.2.5.1-004"]
def filterActiveTrace (traceData : Option UeCtxTraceParams) : Option UeCtxTraceParams :=
  traceData.filter (·.traceActivated)

/-- Projects AM policy info including configured deregistration inactivity timers and ongoing
Network Slice Deregistration Inactivity Timers for transfer. -/
@[req "REQ-29518-5.2.2.2.1.1-034" "REQ-29518-5.2.2.2.1.1-035"
  "REQ-29518-5.2.2.2.1.1-037"]
def transferPolicyAndTimerInfo (rec : UeCtxRecord) :
    Option UeCtxAmPolicyInfo × List UeCtxSliceInactTimer :=
  (rec.amPolicyInfo, rec.ongoingSliceInactTimers)

/-- Projects AM policy info, configured deregistration inactivity timers, and ongoing timers
for `CreateUEContext`. -/
@[req "REQ-29518-5.2.2.2.3.1-014" "REQ-29518-5.2.2.2.3.1-015"
  "REQ-29518-5.2.2.2.3.1-016"]
def createPolicyAndTimerInfo (rec : UeCtxRecord) :
    Option UeCtxAmPolicyInfo × List UeCtxSliceInactTimer :=
  transferPolicyAndTimerInfo rec

/-- Extracts AM policy association, UE policy association, UE policy container, and
SNPN onboarding indication for `UEContextTransfer`. -/
@[req "REQ-29518-5.2.2.2.1.1-029" "REQ-29518-5.2.2.2.1.1-030"
  "REQ-29518-5.2.2.2.1.1-031"]
def transferPolicyAndOnboarding (rec : UeCtxRecord) :
    Option UeCtxPolicyAssoc × Option UeCtxPolicyAssoc × Option String × Bool :=
  (rec.amPolicyAssoc, rec.uePolicyAssoc, rec.uePolicyContainer, rec.snpnOnboardingInd)

/-- Extracts AM policy association, UE policy association, and UE policy container
for `CreateUEContext`. -/
@[req "REQ-29518-5.2.2.2.3.1-007" "REQ-29518-5.2.2.2.3.1-008"]
def createPolicyAndContainer (rec : UeCtxRecord) :
    Option UeCtxPolicyAssoc × Option UeCtxPolicyAssoc × Option String :=
  (rec.amPolicyAssoc, rec.uePolicyAssoc, rec.uePolicyContainer)

/-- Prepare a UE context for transfer to `target`, returning the projected context and
whether the transfer was complete (both accesses / all supported sessions). -/
@[req "REQ-29518-5.2.2.2.1.1-009" "REQ-29518-5.2.2.2.1.1-010"
  "REQ-29518-5.2.2.2.1.1-011"]
def prepareContextForTransfer (rec : UeCtxRecord) (src target : UeCtxAmfCaps)
    (includeSeaf : Bool) (excludeAccess : Option TS29571.AccessType) :
    UeCtxRecord × Bool :=
  let relocNon3gpp := canRelocateNon3gpp src target
  let regNon3gppOut := rec.registeredNon3gpp && relocNon3gpp
  let sessionsByAccess :=
    match excludeAccess with
    | some acc =>
      rec.pduSessions.filter fun ps =>
        ps.accessType != acc && (ps.accessType == .access3gpp || relocNon3gpp)
    | none =>
      rec.pduSessions.filter fun ps =>
        ps.accessType == .access3gpp || relocNon3gpp
  let sessionsOut := filterSupportedPduSessions sessionsByAccess target
  let traceOut := filterActiveTrace rec.traceData
  let analyticsOut := filterAnalyticsSubs rec.analyticsSubs src target
  let eventsOut := filterTransferEventSubs rec.eventSubs
  let (amPolOut, sliceTimersOut) := transferPolicyAndTimerInfo rec
  let (amAssocOut, ueAssocOut, uePolContOut, onbOut) := transferPolicyAndOnboarding rec
  let complete :=
    (!rec.registeredNon3gpp || relocNon3gpp) &&
    (unsupportedPduSessions sessionsByAccess target).isEmpty
  let ctxOut : UeCtxRecord :=
    { rec with
      registeredNon3gpp := regNon3gppOut
      seafData := if includeSeaf then rec.seafData else none
      pduSessions := sessionsOut
      traceData := traceOut
      analyticsSubs := analyticsOut
      eventSubs := eventsOut
      amPolicyAssoc := amAssocOut
      uePolicyAssoc := ueAssocOut
      uePolicyContainer := uePolContOut
      snpnOnboardingInd := onbOut
      amPolicyInfo := amPolOut
      ongoingSliceInactTimers := sliceTimersOut }
  (ctxOut, complete)

/-- Prepare a UE context for `CreateUEContext`, selecting both accesses if non-3GPP N2 can
be relocated and 3GPP-only otherwise. -/
@[req "REQ-29518-5.2.2.2.3.1-005" "REQ-29518-5.2.2.2.3.1-006"]
def prepareContextForCreate (rec : UeCtxRecord) (src target : UeCtxAmfCaps) :
    UeCtxRecord × Bool :=
  prepareContextForTransfer rec src target true none

/-! ## 5.2.2.2.1 UEContextTransfer -/

/-- `reason` attribute in `UeContextTransferReqData` (clauses 5.2.2.2.1.1 and 5.2.2.2.1.2). -/
inductive UeCtxTransferReason where
  | initReg
  | mobiReg
  | mobiRegUeValidated
  deriving DecidableEq, Repr

/-- Wire string of `UeCtxTransferReason`. -/
def UeCtxTransferReason.toString : UeCtxTransferReason → String
  | .initReg => "INIT_REG"
  | .mobiReg => "MOBI_REG"
  | .mobiRegUeValidated => "MOBI_REG_UE_VALIDATED"

/-- Registration trigger causing a `UEContextTransfer` invocation. -/
inductive UeCtxTransferTrigger where
  | initialReg
  | mobilityReg
  | disasterRoamingInitialReg
  | disasterRoamingMobilityReg
  | postAuthValidation
  deriving DecidableEq, Repr

/-- Request body `UeContextTransferReqData` (clause 5.2.2.2.1). -/
structure UeCtxTransferReqData where
  reason : UeCtxTransferReason
  trigger : UeCtxTransferTrigger := .mobilityReg
  accessType : TS29571.AccessType := .access3gpp
  regRequestIncluded : Bool := false
  integrityCheckOk : Bool := true
  isEpsTo5gsN26 : Bool := false
  takeOverAnalytics : Bool := true
  targetCaps : UeCtxAmfCaps := { plmn := { mcc := "001", mnc := "01" } }
  deriving DecidableEq, Repr

/-- HTTP envelope wrapping a `UEContextTransfer` request. -/
structure UeCtxTransferRequest where
  method : HttpMethod := .post
  customOp : Option String := some "transfer"
  ueContextId : UeCtxId
  data : UeCtxTransferReqData
  deriving DecidableEq, Repr

/-- Response body `UeContextTransferRspData` (clause 5.2.2.2.1). -/
structure UeCtxTransferRspData where
  ueContext : UeCtxRecord
  supiOnly : Bool := false
  deriving DecidableEq, Repr

/-- Response produced by `UEContextTransfer`. -/
inductive UeCtxTransferResponse where
  | ok (body : UeCtxTransferRspData)
  | redirect (status : Nat) (location : TS29571.Uri)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP status code of a `UeCtxTransferResponse`. -/
def UeCtxTransferResponse.status : UeCtxTransferResponse → Nat
  | .ok _ => 200
  | .redirect s _ => s
  | .error s _ => s

/-- Output of `ueContextTransfer`: updated source AMF state, HTTP response, and optional
target-AMF side effects (e.g. `ESSYNC`, onboarding timer, slice inactivity timer resume). -/
structure UeCtxTransferOutcome where
  state : UeCtxAmfState
  response : UeCtxTransferResponse
  targetSideEffects : List UeCtxSideEffect := []
  deriving DecidableEq, Repr

/-- Validates a `UEContextTransfer` HTTP request for `INIT_REG` and `MOBI_REG`
(clause 5.2.2.2.1.1). -/
@[req "REQ-29518-5.2.2.2.1.1-001" "REQ-29518-5.2.2.2.1.1-002"
  "REQ-29518-5.2.2.2.1.1-003" "REQ-29518-5.2.2.2.1.1-004"]
def checkUeCtxTransferRequest (req : UeCtxTransferRequest) : Bool :=
  req.method == .post &&
  req.customOp == some "transfer" &&
  match req.data.reason with
  | .initReg => req.ueContextId.isGuti && req.data.regRequestIncluded
  | .mobiReg => req.ueContextId.isGuti && req.data.regRequestIncluded
  | .mobiRegUeValidated => req.ueContextId.isSupi && !req.data.regRequestIncluded

/-- Validates a `UEContextTransfer` request after successful UE authentication
(clause 5.2.2.2.1.2). -/
@[req "REQ-29518-5.2.2.2.1.2-001" "REQ-29518-5.2.2.2.1.2-003"
  "REQ-29518-5.2.2.2.1.2-004" "REQ-29518-5.2.2.2.1.2-005"]
def checkUeCtxTransferValidated (req : UeCtxTransferRequest) : Bool :=
  req.method == .post &&
  req.customOp == some "transfer" &&
  req.ueContextId.isSupi &&
  req.data.reason == .mobiRegUeValidated &&
  !req.data.regRequestIncluded

/-- Selects analytics subscriptions that the target AMF chooses to take over (optional). -/
@[req "REQ-29518-5.2.2.2.1.1-014" "REQ-29518-5.2.2.2.3.1-011"]
def selectTakenOverAnalytics (subs : List UeCtxAnalyticsSub) (takeOver : Bool) :
    List UeCtxAnalyticsSub × List String :=
  if takeOver then (subs, []) else ([], subs.map (·.subscriptionId))

/-- Optional `ESSYNC` event subscription synchronization trigger towards UDM on EPS-to-5GS N26
mobility registration when both target AMF and UDM support `ESSYNC`. -/
@[req "REQ-29518-5.2.2.2.1.1-023"]
def essyncSideEffects (supi : String) (isEpsTo5gsN26 : Bool)
    (src target : UeCtxAmfCaps) : List UeCtxSideEffect :=
  if isEpsTo5gsN26 && src.supportsEssync && target.supportsEssync then
    [.initiateEssyncWithUdm supi]
  else []

/-- Source AMF decision function for `UEContextTransfer` (clauses 5.2.2.2.1.1 and 5.2.2.2.1.2). -/
@[req "REQ-29518-5.2.2.2.1.1-005" "REQ-29518-5.2.2.2.1.1-006"
  "REQ-29518-5.2.2.2.1.1-007" "REQ-29518-5.2.2.2.1.1-008"]
def ueContextTransfer (st : UeCtxAmfState) (src : UeCtxAmfCaps)
    (req : UeCtxTransferRequest) (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxTransferOutcome :=
  match redirectUri with
  | some uri =>
    let code := if permanentRedirect then 308 else 307
    { state := st, response := .redirect code uri }
  | none =>
    match st.findById req.ueContextId with
    | none =>
      { state := st
      , response := .error 404 (mkUeCtxProblem .contextNotFound) }
    | some rec =>
      match req.data.reason with
      | .mobiRegUeValidated =>
        let (ctxOut, complete) :=
          prepareContextForTransfer rec src req.data.targetCaps false none
        let st' :=
          { st.recordTransfer rec.supi complete with
            groupSubs := updateGroupSubsOnSourceTransfer st.groupSubs rec.supi }
        let tgtEffs :=
          targetContextSideEffects req.data.targetCaps ctxOut false ++
          essyncSideEffects rec.supi req.data.isEpsTo5gsN26 src req.data.targetCaps
        { state := st'
        , response := .ok { ueContext := ctxOut, supiOnly := false }
        , targetSideEffects := tgtEffs }
      | .initReg =>
        if !req.data.integrityCheckOk then
          { state := st
          , response := .error 403 (mkUeCtxProblem .integrityCheckFail) }
        else
          let registeredOtherOnly :=
            match req.data.accessType with
            | .access3gpp => !rec.registered3gpp && rec.registeredNon3gpp
            | .accessNon3gpp => rec.registered3gpp && !rec.registeredNon3gpp
          if registeredOtherOnly && !canRelocateNon3gpp src req.data.targetCaps then
            let supiCtx := rec.toSupiOnly
            let st' := st.recordTransfer rec.supi false
            { state := st'
            , response := .ok { ueContext := supiCtx, supiOnly := true } }
          else
            let (ctxOut, complete) :=
              prepareContextForTransfer rec src req.data.targetCaps true (some req.data.accessType)
            let st' :=
              { st.recordTransfer rec.supi complete with
                groupSubs := updateGroupSubsOnSourceTransfer st.groupSubs rec.supi }
            let tgtEffs := targetContextSideEffects req.data.targetCaps ctxOut false
            { state := st'
            , response := .ok { ueContext := ctxOut, supiOnly := false }
            , targetSideEffects := tgtEffs }
      | .mobiReg =>
        if !req.data.integrityCheckOk then
          { state := st
          , response := .error 403 (mkUeCtxProblem .integrityCheckFail) }
        else
          let (ctxOut, complete) :=
            prepareContextForTransfer rec src req.data.targetCaps true none
          let st' :=
            { st.recordTransfer rec.supi complete with
              groupSubs := updateGroupSubsOnSourceTransfer st.groupSubs rec.supi }
          let tgtEffs :=
            targetContextSideEffects req.data.targetCaps ctxOut false ++
            essyncSideEffects rec.supi req.data.isEpsTo5gsN26 src req.data.targetCaps
          { state := st'
          , response := .ok { ueContext := ctxOut, supiOnly := false }
          , targetSideEffects := tgtEffs }

/-! ## 5.2.2.2.2 RegistrationStatusUpdate -/

/-- `transferStatus` attribute in `UeRegStatusUpdateReqData`. -/
inductive UeCtxTransferStatus where
  | transferred
  | notTransferred
  deriving DecidableEq, Repr

/-- Wire string of `UeCtxTransferStatus`. -/
def UeCtxTransferStatus.toString : UeCtxTransferStatus → String
  | .transferred => "TRANSFERRED"
  | .notTransferred => "NOT_TRANSFERRED"

/-- `smfChangeIndication` attribute for I-SMF or V-SMF change/removal. -/
inductive UeCtxSmfChangeInd where
  | changed
  | removed
  deriving DecidableEq, Repr

/-- Wire string of `UeCtxSmfChangeInd`. -/
def UeCtxSmfChangeInd.toString : UeCtxSmfChangeInd → String
  | .changed => "CHANGED"
  | .removed => "REMOVED"

/-- One entry in `smfChangeInfoList`. -/
structure UeCtxSmfChangeInfo where
  pduSessionId : TS29571.PduSessionId
  indication : UeCtxSmfChangeInd
  deriving DecidableEq, Repr

/-- One entry in `toReleaseSessionInfo` for PDU sessions whose continuity cannot be supported. -/
structure UeCtxReleaseSessionInfo where
  pduSessionId : TS29571.PduSessionId
  releaseCause : String
  deriving DecidableEq, Repr

/-- Request body `UeRegStatusUpdateReqData` (clause 5.2.2.2.2.1). -/
structure UeCtxRegStatusUpdateReqData where
  transferStatus : UeCtxTransferStatus
  toReleaseSessionList : List TS29571.PduSessionId := []
  toReleaseSessionInfo : List UeCtxReleaseSessionInfo := []
  pcfReselectedInd : Bool := false
  smfChangeInfoList : List UeCtxSmfChangeInfo := []
  analyticsNotUsedList : List String := []
  unsupportedSessionIds : List TS29571.PduSessionId := []
  superviseWithTimer : Bool := false
  deriving DecidableEq, Repr

/-- HTTP envelope wrapping a `RegistrationStatusUpdate` request. -/
structure UeCtxRegStatusUpdateRequest where
  method : HttpMethod := .post
  customOp : Option String := some "transfer-update"
  ueContextId : UeCtxId
  data : UeCtxRegStatusUpdateReqData
  deriving DecidableEq, Repr

/-- Response body `UeRegStatusUpdateRspData` (clause 5.2.2.2.2.1). -/
structure UeCtxRegStatusUpdateRspData where
  ctxTransferStatus : UeCtxTransferStatus
  deriving DecidableEq, Repr

/-- Response produced by `RegistrationStatusUpdate`. -/
inductive UeCtxRegStatusUpdateResponse where
  | ok (body : UeCtxRegStatusUpdateRspData)
  | redirect (status : Nat) (location : TS29571.Uri)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP status code of a `UeCtxRegStatusUpdateResponse`. -/
def UeCtxRegStatusUpdateResponse.status : UeCtxRegStatusUpdateResponse → Nat
  | .ok _ => 200
  | .redirect s _ => s
  | .error s _ => s

/-- Output of `registrationStatusUpdate`. -/
structure UeCtxRegStatusUpdateOutcome where
  state : UeCtxAmfState
  response : UeCtxRegStatusUpdateResponse
  deriving DecidableEq, Repr

/-- Validates a `RegistrationStatusUpdate` HTTP request against clause 5.2.2.2.2.1. -/
@[req "REQ-29518-5.2.2.2.2.1-001" "REQ-29518-5.2.2.2.2.1-002" "REQ-29518-5.2.2.2.2.1-003"]
def checkUeCtxRegStatusUpdateRequest (req : UeCtxRegStatusUpdateRequest) : Bool :=
  req.method == .post &&
  req.customOp == some "transfer-update"

/-- Builds `UeCtxRegStatusUpdateReqData` from transfer outcomes at the target AMF. -/
@[req "REQ-29518-5.2.2.2.2.1-004" "REQ-29518-5.2.2.2.2.1-005"
  "REQ-29518-5.2.2.2.2.1-006" "REQ-29518-5.2.2.2.2.1-007"]
def buildRegStatusUpdateReqData (transferSucceeded : Bool)
    (unavailableSliceSessions : List TS29571.PduSessionId)
    (nonContinuousSessions : List UeCtxReleaseSessionInfo)
    (pcfChanged : Bool) (smfChanges : List UeCtxSmfChangeInfo)
    (unusedAnalytics : List String) : UeCtxRegStatusUpdateReqData :=
  { transferStatus := if transferSucceeded then .transferred else .notTransferred
  , toReleaseSessionList := unavailableSliceSessions
  , toReleaseSessionInfo := nonContinuousSessions
  , pcfReselectedInd := pcfChanged
  , smfChangeInfoList := smfChanges
  , analyticsNotUsedList := unusedAnalytics }

/-- Builds `smfChangeInfoList` and `analyticsNotUsedList` entries for `RegistrationStatusUpdate`. -/
@[req "REQ-29518-5.2.2.2.2.1-008" "REQ-29518-5.2.2.2.2.1-009"]
def buildSmfAndAnalyticsUpdateLists (smfChanges : List UeCtxSmfChangeInfo)
    (transferredAnalytics : List UeCtxAnalyticsSub) (takeOver : Bool) :
    List UeCtxSmfChangeInfo × List String :=
  (smfChanges, (selectTakenOverAnalytics transferredAnalytics takeOver).2)

/-- Side effects computed by the source AMF on `TRANSFERRED` status: session releases,
I-SMF/V-SMF context releases, old PCF termination, analytics unsubscribe, and optional timer. -/
@[req "REQ-29518-5.2.2.2.2.1-010" "REQ-29518-5.2.2.2.2.1-014"
  "REQ-29518-5.2.2.2.2.1-019" "REQ-29518-5.2.2.2.2.1-020"]
def regStatusUpdateEffects (rec : UeCtxRecord) (data : UeCtxRegStatusUpdateReqData) :
    List UeCtxSideEffect :=
  let relEffs :=
    data.toReleaseSessionList.map (UeCtxSideEffect.releasePduSession rec.supi) ++
    data.unsupportedSessionIds.map (UeCtxSideEffect.releasePduSession rec.supi)
  let smfEffs :=
    data.smfChangeInfoList.map fun sc =>
      UeCtxSideEffect.releaseISmfOrVSmfContext rec.supi sc.pduSessionId
  let pcfEffs :=
    if data.pcfReselectedInd then
      (rec.amPolicyAssoc.toList.map fun p =>
        UeCtxSideEffect.terminateOldAmPolicy rec.supi p.pcfId) ++
      (rec.uePolicyAssoc.toList.map fun p =>
        UeCtxSideEffect.terminateOldUePolicy rec.supi p.pcfId)
    else []
  let analyticsEffs :=
    data.analyticsNotUsedList.map (UeCtxSideEffect.unsubscribeAnalytics rec.supi)
  let timerEffs :=
    if data.superviseWithTimer then
      [.startReleaseSupervisionTimer rec.supi]
    else []
  relEffs ++ smfEffs ++ pcfEffs ++ analyticsEffs ++ timerEffs

/-- Updates stored UE contexts at the source AMF upon receiving `TRANSFERRED`. -/
@[req "REQ-29518-5.2.2.2.2.1-012" "REQ-29518-5.2.2.2.2.1-013"
  "REQ-29518-5.2.2.2.2.1-015" "REQ-29518-5.2.2.2.2.1-016"]
def applyTransferredUpdate (st : UeCtxAmfState) (rec : UeCtxRecord)
    (complete superviseWithTimer : Bool) : UeCtxAmfState :=
  if superviseWithTimer then st
  else if complete then st.removeContextBySupi rec.supi
  else st.storeContext (retainNon3gppOnly rec)

/-- Source AMF decision function for `RegistrationStatusUpdate` (clause 5.2.2.2.2.1). -/
@[req "REQ-29518-5.2.2.2.2.1-011" "REQ-29518-5.2.2.2.2.1-017" "REQ-29518-5.2.2.2.2.1-018"]
def registrationStatusUpdate (st : UeCtxAmfState) (req : UeCtxRegStatusUpdateRequest)
    (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxRegStatusUpdateOutcome :=
  match redirectUri with
  | some uri =>
    let code := if permanentRedirect then 308 else 307
    { state := st, response := .redirect code uri }
  | none =>
    match st.findById req.ueContextId with
    | none =>
      { state := st
      , response := .error 404 (mkUeCtxProblem .contextNotFound) }
    | some rec =>
      match req.data.transferStatus with
      | .notTransferred =>
        { state := st
        , response := .ok { ctxTransferStatus := .notTransferred } }
      | .transferred =>
        let complete := (st.wasCompleteTransfer rec.supi).getD true
        let baseEffs := regStatusUpdateEffects rec req.data
        let stNext :=
          { applyTransferredUpdate st rec complete req.data.superviseWithTimer with
            sideEffects := st.sideEffects ++ baseEffs }
        { state := stNext
        , response := .ok { ctxTransferStatus := .transferred } }

/-! ## 5.2.2.2.3 CreateUEContext -/

/-- Request body `UeContextCreateData` (clauses 5.2.2.2.3.1 and 5.2.2.2.3.2). -/
structure UeCtxCreateData where
  ueContext : UeCtxRecord
  n2NotifyCallbackUri : TS29571.Uri
  servingNetwork : Option TS29571.PlmnIdNid := none
  supportedFeatures : Option TS29571.SupportedFeatures := none
  srcCaps : UeCtxAmfCaps := { plmn := { mcc := "001", mnc := "01" } }
  allPduSessionsFailed : Bool := false
  ngApCause : Option TS29571.NgApCause := none
  targetToSourceFailureContainer : Option String := none
  isVisitedPlmn : Bool := false
  startOnboardingTimer : Bool := false
  takeOverAnalytics : Bool := true
  deriving DecidableEq, Repr

/-- HTTP envelope wrapping a `CreateUEContext` request. -/
structure UeCtxCreateRequest where
  method : HttpMethod := .put
  ueContextId : UeCtxId
  data : UeCtxCreateData
  deriving DecidableEq, Repr

/-- Response body `UeContextCreatedData` (clause 5.2.2.2.3.1). -/
structure UeCtxCreatedData where
  ueContext : UeCtxRecord
  pcfReselectedInd : Bool := false
  analyticsNotUsedList : List String := []
  deriving DecidableEq, Repr

/-- Error response body `UeContextCreateError` (clause 5.2.2.2.3.1). -/
structure UeCtxCreateError where
  error : ProblemDetails
  ngApCause : Option TS29571.NgApCause := none
  n2InfoFailureContainer : Option String := none
  deriving DecidableEq, Repr

/-- Response produced by `CreateUEContext` (and with AMF Relocation). -/
inductive UeCtxCreateResponse where
  | created (location : TS29571.Uri) (producerId : Option TS29571.NfInstanceId)
      (body : UeCtxCreatedData)
  | redirect (status : Nat) (location : TS29571.Uri)
  | error (status : Nat) (body : UeCtxCreateError)
  deriving DecidableEq, Repr

/-- HTTP status code of a `UeCtxCreateResponse`. -/
def UeCtxCreateResponse.status : UeCtxCreateResponse → Nat
  | .created _ _ _ => 201
  | .redirect s _ => s
  | .error s _ => s

/-- Output of `createUeContext` or `createUeContextWithRelocation`. -/
structure UeCtxCreateOutcome where
  state : UeCtxAmfState
  response : UeCtxCreateResponse
  sourceSideEffects : List UeCtxSideEffect := []
  deriving DecidableEq, Repr

/-- Validates a `CreateUEContext` HTTP request against clause 5.2.2.2.3.1. -/
@[req "REQ-29518-5.2.2.2.3.1-001" "REQ-29518-5.2.2.2.3.1-002" "REQ-29518-5.2.2.2.3.1-003"]
def checkUeCtxCreateRequest (req : UeCtxCreateRequest) : Bool :=
  req.method == .put &&
  !req.data.n2NotifyCallbackUri.isEmpty

/-- Validates a `CreateUEContext` error/redirection response against Table 6.1.3.2.3.1-3. -/
@[req "REQ-29518-5.2.2.2.3.1-038" "REQ-29518-5.2.2.2.3.1-039" "REQ-29518-5.2.2.2.3.1-040"]
def checkCreateErrorOrRedirect (status : Nat) (body : Option UeCtxCreateError) : Bool :=
  if isErrorStatusCode status then
    match body with
    | some e => checkUeCtxProblem .create status e.error
    | none => false
  else
    isUeCtxRedirectStatus status

/-- Builds `UeContextCreateError` for handover failure, attaching `NgApCause` if available and
the Target to Source Failure Transparent Container if the source AMF supports NPN. -/
@[req "REQ-29518-5.2.2.2.3.1-041" "REQ-29518-5.2.2.2.3.1-042" "REQ-29518-5.2.2.2.3.1-043"]
def buildCreateHandoverError (req : UeCtxCreateRequest) : UeCtxCreateError :=
  let n2Fail :=
    if req.data.srcCaps.supportsNpn then req.data.targetToSourceFailureContainer
    else none
  { error := mkUeCtxProblem .handoverFailure
  , ngApCause := req.data.ngApCause
  , n2InfoFailureContainer := n2Fail }

/-- Computes source-side cleanup effects after `CreateUEContext` succeeds: terminating old AM
policy on PCF reselection, releasing unsupported PDU sessions, and unsubscribing unused analytics. -/
@[req "REQ-29518-5.2.2.2.3.1-020" "REQ-29518-5.2.2.2.3.1-022" "REQ-29518-5.2.2.2.3.1-036"]
def createSourceSideEffects (req : UeCtxCreateRequest) (target : UeCtxAmfCaps)
    (supi : String) (pcfReselected : Bool) (unusedAnalytics : List String) :
    List UeCtxSideEffect :=
  let srcPcfEffs :=
    if pcfReselected then
      req.data.ueContext.amPolicyAssoc.toList.map fun p =>
        UeCtxSideEffect.terminateOldAmPolicy supi p.pcfId
    else []
  let srcUnsupEffs :=
    (unsupportedPduSessions req.data.ueContext.pduSessions target).map fun ps =>
      UeCtxSideEffect.releasePduSession supi ps.pduSessionId
  let srcAnalyticsEffs :=
    unusedAnalytics.map (UeCtxSideEffect.unsubscribeAnalytics supi)
  srcPcfEffs ++ srcUnsupEffs ++ srcAnalyticsEffs

/-- Computes the `Location` URI for a created UE context, using `interPlmnApiRoot` when the
received serving network differs from the target AMF's PLMN. -/
@[req "REQ-29518-5.2.2.2.3.2-004"]
def computeCreateLocationUri (target : UeCtxAmfCaps) (servingNetwork : Option TS29571.PlmnIdNid)
    (ueContextId : UeCtxId) : TS29571.Uri :=
  let apiRoot :=
    match servingNetwork with
    | some sn => if sn != target.plmn then target.interPlmnApiRoot else target.apiRoot
    | none => target.apiRoot
  mkUeCtxResourceUri apiRoot target.apiVersion ueContextId.toString

/-- Target AMF decision function for `CreateUEContext` (clause 5.2.2.2.3.1). -/
@[req "REQ-29518-5.2.2.2.3.1-012" "REQ-29518-5.2.2.2.3.1-017"
  "REQ-29518-5.2.2.2.3.1-018" "REQ-29518-5.2.2.2.3.1-019"]
def createUeContext (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxCreateRequest)
    (selectedPcfId : Option TS29571.NfInstanceId := none)
    (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxCreateOutcome :=
  match redirectUri with
  | some uri =>
    let code := if permanentRedirect then 308 else 307
    { state := st, response := .redirect code uri }
  | none =>
    if req.data.ueContext.snpnOnboardingInd && !target.supportsSnpnOnboarding then
      { state := st
      , response := .error 403 { error := mkUeCtxProblem .handoverFailure } }
    else if req.data.allPduSessionsFailed then
      { state := st
      , response := .error 403 (buildCreateHandoverError req) }
    else
      let (prepared, _) := prepareContextForCreate req.data.ueContext req.data.srcCaps target
      let (mergedEvents, eventEffs) := mergeCreateEventSubs target [] prepared.eventSubs
      let storedCtx : UeCtxRecord := { prepared with eventSubs := mergedEvents }
      let pcfReselected :=
        match selectedPcfId, req.data.ueContext.amPolicyAssoc with
        | some newPcf, some oldAssoc => newPcf != oldAssoc.pcfId
        | _, _ => false
      let (_, unusedAnalytics) :=
        selectTakenOverAnalytics prepared.analyticsSubs req.data.takeOverAnalytics
      let tgtEffs :=
        eventEffs ++ targetContextSideEffects target storedCtx req.data.startOnboardingTimer
      let srcEffs :=
        createSourceSideEffects req target storedCtx.supi pcfReselected unusedAnalytics
      let loc := computeCreateLocationUri target req.data.servingNetwork req.ueContextId
      let st' :=
        { st.storeContext storedCtx with
          sideEffects := st.sideEffects ++ tgtEffs }
      { state := st'
      , response := .created loc none
          { ueContext := storedCtx
          , pcfReselectedInd := pcfReselected
          , analyticsNotUsedList := unusedAnalytics }
      , sourceSideEffects := srcEffs }

/-- Records unused analytics subscriptions when the target AMF does not take them over. -/
@[req "REQ-29518-5.2.2.2.3.1-021"]
def createAnalyticsNotUsed (prepared : UeCtxRecord) (takeOverAnalytics : Bool) : List String :=
  (selectTakenOverAnalytics prepared.analyticsSubs takeOverAnalytics).2

/-- Applies NSSF slice mapping to the UE context during inter-PLMN N2 handover when the serving
network is a visited PLMN (clause 5.2.2.2.3.2). -/
@[req "REQ-29518-5.2.2.2.3.2-003" "REQ-29518-5.2.2.2.3.2-005"]
def applyRelocationSliceMapping (req : UeCtxCreateRequest)
    (nssfSliceMapping : Option UeCtxSliceMapping)
    (mappedPduSessions : List UeCtxPduSession) : UeCtxCreateRequest :=
  let ctxWithMapping :=
    if req.data.isVisitedPlmn then
      { req.data.ueContext with
        sliceMapping := nssfSliceMapping
        pduSessions :=
          if mappedPduSessions.isEmpty then req.data.ueContext.pduSessions
          else mappedPduSessions }
    else req.data.ueContext
  { req with data := { req.data with ueContext := ctxWithMapping } }

/-- Initial AMF decision for `Create UE Context with AMF Relocation` (clause 5.2.2.2.3.2).
Applies NSSF slice mapping when the serving network is a visited PLMN, invokes
`createUeContext` on the target AMF, and inserts `3gpp-Sbi-Producer-Id`. -/
@[req "REQ-29518-5.2.2.2.3.2-001" "REQ-29518-5.2.2.2.3.2-002"
  "REQ-29518-5.2.2.2.3.2-006" "REQ-29518-5.2.2.2.3.2-007"]
def createUeContextWithRelocation (targetState : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxCreateRequest)
    (nssfSliceMapping : Option UeCtxSliceMapping := none)
    (mappedPduSessions : List UeCtxPduSession := [])
    (selectedPcfId : Option TS29571.NfInstanceId := none)
    (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxCreateOutcome :=
  let fwdReq := applyRelocationSliceMapping req nssfSliceMapping mappedPduSessions
  let out := createUeContext targetState target fwdReq selectedPcfId redirectUri permanentRedirect
  match out.response with
  | .created loc _ body =>
    { out with response := .created loc (some target.producerId) body }
  | _ => out

/-! ## 5.2.2.2.4 ReleaseUEContext -/

/-- Request body `UEContextRelease` (clause 5.2.2.2.4.1). -/
structure UeCtxReleaseData where
  supi : Option String := none
  pei : Option String := none
  ngApCause : UeCtxAppError := .unspecified
  deriving DecidableEq, Repr

/-- HTTP envelope wrapping a `ReleaseUEContext` request. -/
structure UeCtxReleaseRequest where
  method : HttpMethod := .post
  customOp : Option String := some "release"
  ueContextId : UeCtxId
  data : UeCtxReleaseData
  deriving DecidableEq, Repr

/-- Response produced by `ReleaseUEContext`. -/
inductive UeCtxReleaseResponse where
  | noContent
  | redirect (status : Nat) (location : TS29571.Uri)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP status code of a `UeCtxReleaseResponse`. -/
def UeCtxReleaseResponse.status : UeCtxReleaseResponse → Nat
  | .noContent => 204
  | .redirect s _ => s
  | .error s _ => s

/-- Output of `releaseUeContext`. -/
structure UeCtxReleaseOutcome where
  state : UeCtxAmfState
  response : UeCtxReleaseResponse
  deriving DecidableEq, Repr

/-- Validates a `ReleaseUEContext` HTTP request against clause 5.2.2.2.4.1. -/
@[req "REQ-29518-5.2.2.2.4.1-001" "REQ-29518-5.2.2.2.4.1-002" "REQ-29518-5.2.2.2.4.1-003"]
def checkUeCtxReleaseRequest (req : UeCtxReleaseRequest) : Bool :=
  req.method == .post &&
  req.customOp == some "release"

/-- Target AMF decision function for `ReleaseUEContext` (clause 5.2.2.2.4.1). -/
@[req "REQ-29518-5.2.2.2.4.1-004"]
def releaseUeContext (st : UeCtxAmfState) (req : UeCtxReleaseRequest)
    (supiOrPeiKnown : Bool := true)
    (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxReleaseOutcome :=
  match redirectUri with
  | some uri =>
    let code := if permanentRedirect then 308 else 307
    { state := st, response := .redirect code uri }
  | none =>
    if !supiOrPeiKnown then
      { state := st
      , response := .error 403 (mkUeCtxProblem .supiOrPeiUnknown) }
    else
      match st.findById req.ueContextId with
      | none =>
        { state := st
        , response := .error 404 (mkUeCtxProblem .contextNotFound) }
      | some rec =>
        { state := st.removeContextBySupi rec.supi
        , response := .noContent }

/-! ## 5.2.2.2.5 RelocateUEContext -/

/-- Per-PDU-session EPS-to-5GS handover parameters in `UeContextRelocateData`. -/
structure UeCtxRelocatePduInfo where
  pduSessionId : TS29571.PduSessionId
  servingPlmnSNssai : TS29571.Snssai
  mmeCpAddr : String
  teid : Nat
  interworkingSNssai : Option TS29571.Snssai := none
  deriving DecidableEq, Repr

/-- Request body `UeContextRelocateData` (clause 5.2.2.2.5.1). -/
structure UeCtxRelocateData where
  ueContext : UeCtxRecord
  pduSessionInfos : List UeCtxRelocatePduInfo := []
  targetRanRejected : Bool := false
  handoverFailed : Bool := false
  deriving DecidableEq, Repr

/-- HTTP envelope wrapping a `RelocateUEContext` request. -/
structure UeCtxRelocateRequest where
  method : HttpMethod := .post
  customOp : Option String := some "relocate"
  ueContextId : UeCtxId
  data : UeCtxRelocateData
  deriving DecidableEq, Repr

/-- Response body `UeContextRelocatedData` (clause 5.2.2.2.5.1). -/
structure UeCtxRelocatedData where
  ueContext : UeCtxRecord
  deriving DecidableEq, Repr

/-- Response produced by `RelocateUEContext`. -/
inductive UeCtxRelocateResponse where
  | created (location : TS29571.Uri) (body : UeCtxRelocatedData)
  | redirect (status : Nat) (location : TS29571.Uri)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP status code of a `UeCtxRelocateResponse`. -/
def UeCtxRelocateResponse.status : UeCtxRelocateResponse → Nat
  | .created _ _ => 201
  | .redirect s _ => s
  | .error s _ => s

/-- Output of `relocateUeContext`. -/
structure UeCtxRelocateOutcome where
  state : UeCtxAmfState
  response : UeCtxRelocateResponse
  n26SideEffects : List UeCtxSideEffect := []
  deriving DecidableEq, Repr

/-- Validates a `RelocateUEContext` HTTP request against clause 5.2.2.2.5.1. -/
@[req "REQ-29518-5.2.2.2.5.1-001" "REQ-29518-5.2.2.2.5.1-002" "REQ-29518-5.2.2.2.5.1-003"]
def checkUeCtxRelocateRequest (req : UeCtxRelocateRequest) : Bool :=
  req.method == .post &&
  req.customOp == some "relocate" &&
  req.data.pduSessionInfos.all fun info => !info.mmeCpAddr.isEmpty

/-- Checks that EPS-to-5GS relocation carries serving-PLMN S-NSSAI, MME CP address, TEID,
and interworking S-NSSAI when configured. -/
@[req "REQ-29518-5.2.2.2.5.1-005" "REQ-29518-5.2.2.2.5.1-006"]
def checkRelocatePduInfo (info : UeCtxRelocatePduInfo) (interworkingConfigured : Bool) : Bool :=
  info.servingPlmnSNssai.valid &&
  !info.mmeCpAddr.isEmpty &&
  (!interworkingConfigured || info.interworkingSNssai.isSome)

/-- Target AMF decision function for `RelocateUEContext` (clause 5.2.2.2.5.1). -/
@[req "REQ-29518-5.2.2.2.5.1-007" "REQ-29518-5.2.2.2.5.1-008" "REQ-29518-5.2.2.2.5.1-011"]
def relocateUeContext (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxRelocateRequest)
    (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxRelocateOutcome :=
  match redirectUri with
  | some uri =>
    let code := if permanentRedirect then 308 else 307
    { state := st, response := .redirect code uri }
  | none =>
    if req.data.targetRanRejected then
      { state := st
      , response := .error 403 (mkUeCtxProblem .handoverFailure)
      , n26SideEffects := [.sendN26ForwardRelocationResponse req.data.ueContext.supi .handoverFailure] }
    else if req.data.handoverFailed then
      { state := st
      , response := .error 403 (mkUeCtxProblem .handoverFailure) }
    else
      let traceOut := filterActiveTrace req.data.ueContext.traceData
      let storedCtx : UeCtxRecord := { req.data.ueContext with traceData := traceOut }
      let loc := mkUeCtxResourceUri target.apiRoot target.apiVersion req.ueContextId.toString
      { state := st.storeContext storedCtx
      , response := .created loc { ueContext := storedCtx } }

/-! ## 5.2.2.2.6 CancelRelocateUEContext -/

/-- Request body `UeContextCancelRelocateData` (clause 5.2.2.2.6.1). -/
structure UeCtxCancelRelocateData where
  supi : Option String := none
  pei : Option String := none
  deriving DecidableEq, Repr

/-- HTTP envelope wrapping a `CancelRelocateUEContext` request. -/
structure UeCtxCancelRelocateRequest where
  method : HttpMethod := .post
  customOp : Option String := some "cancel-relocate"
  ueContextId : UeCtxId
  data : UeCtxCancelRelocateData
  deriving DecidableEq, Repr

/-- Response produced by `CancelRelocateUEContext`. -/
inductive UeCtxCancelRelocateResponse where
  | noContent
  | redirect (status : Nat) (location : TS29571.Uri)
  | error (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP status code of a `UeCtxCancelRelocateResponse`. -/
def UeCtxCancelRelocateResponse.status : UeCtxCancelRelocateResponse → Nat
  | .noContent => 204
  | .redirect s _ => s
  | .error s _ => s

/-- Output of `cancelRelocateUeContext`. -/
structure UeCtxCancelRelocateOutcome where
  state : UeCtxAmfState
  response : UeCtxCancelRelocateResponse
  deriving DecidableEq, Repr

/-- Validates a `CancelRelocateUEContext` HTTP request against clause 5.2.2.2.6.1. -/
@[req "REQ-29518-5.2.2.2.6.1-001" "REQ-29518-5.2.2.2.6.1-002" "REQ-29518-5.2.2.2.6.1-003"]
def checkUeCtxCancelRelocateRequest (req : UeCtxCancelRelocateRequest) : Bool :=
  req.method == .post &&
  req.customOp == some "cancel-relocate"

/-- Target AMF decision function for `CancelRelocateUEContext` (clause 5.2.2.2.6.1). -/
@[req "REQ-29518-5.2.2.2.6.1-004"]
def cancelRelocateUeContext (st : UeCtxAmfState) (req : UeCtxCancelRelocateRequest)
    (supiOrPeiKnown : Bool := true)
    (redirectUri : Option TS29571.Uri := none)
    (permanentRedirect : Bool := false) : UeCtxCancelRelocateOutcome :=
  match redirectUri with
  | some uri =>
    let code := if permanentRedirect then 308 else 307
    { state := st, response := .redirect code uri }
  | none =>
    if !supiOrPeiKnown then
      { state := st
      , response := .error 403 (mkUeCtxProblem .supiOrPeiUnknown) }
    else
      match st.findById req.ueContextId with
      | none =>
        { state := st
        , response := .error 404 (mkUeCtxProblem .contextNotFound) }
      | some rec =>
        { state := st.removeContextBySupi rec.supi
        , response := .noContent }

/-! ## Proofs of table consistency and operation properties -/

/-- All six UE context service operations. -/
def allUeCtxOperations : List UeCtxOperation :=
  [.transfer, .regStatusUpdate, .create, .release, .relocate, .cancelRelocate]

/-- Wire string parsing round-trips for every `UeCtxAppError`. -/
theorem ueCtxAppError_ofString?_toString (e : UeCtxAppError) :
    UeCtxAppError.ofString? e.toString = some e := by
  cases e <;> rfl

/-- Every HTTP status code listed in clause 6.1.3.2 for every operation is present in
`TS29500.sbiStatusTable` and allowed for that operation's HTTP method. -/
theorem ueCtxAllowedStatuses_in_sbiTable :
    allUeCtxOperations.all (fun op =>
      (ueCtxAllowedStatuses op).all fun code =>
        (lookupStatusEntry code).isSome && isStatusAllowedForMethod code op.httpMethod) = true := by
  decide

/-- Every application error cause permitted for an operation maps to an allowed 4xx error status
code for that operation. -/
theorem ueCtxAllowedCauses_match_status :
    allUeCtxOperations.all (fun op =>
      (ueCtxAllowedCauses op).all fun c =>
        isErrorStatusCode c.httpStatus && ueCtxCauseStatusOk op c.httpStatus c) = true := by
  decide

/-- Every operation's success HTTP status code is listed in its response table. -/
theorem ueCtxOperation_successStatus_allowed :
    allUeCtxOperations.all (fun op =>
      (ueCtxAllowedStatuses op).contains op.successStatus) = true := by
  decide

/-- `mkUeCtxProblem c` carries a status code that matches `c.httpStatus` and passes
`checkUeCtxProblem` whenever `c` is allowed for `op`. -/
theorem checkUeCtxProblem_mkUeCtxProblem (op : UeCtxOperation) (c : UeCtxAppError)
    (h : (ueCtxAllowedCauses op).contains c = true) :
    checkUeCtxProblem op c.httpStatus (mkUeCtxProblem c) = true := by
  cases op <;> cases c <;> simp [ueCtxAllowedCauses] at h <;> decide

/-! ### List and AMF state helper lemmas -/

/-- Removing a UE context by SUPI guarantees `findBySupi` returns `none` for that SUPI. -/
theorem findBySupi_removeContextBySupi_none (st : UeCtxAmfState) (supi : String) :
    (st.removeContextBySupi supi).findBySupi supi = none := by
  simp [UeCtxAmfState.removeContextBySupi, UeCtxAmfState.findBySupi]

/-- Storing a UE context makes `findBySupi` return that exact record. -/
theorem findBySupi_storeContext_self (st : UeCtxAmfState) (rec : UeCtxRecord) :
    (st.storeContext rec).findBySupi rec.supi = some rec := by
  simp [UeCtxAmfState.storeContext, UeCtxAmfState.findBySupi]

/-- Retaining only the non-3GPP portion clears `registered3gpp` and drops 3GPP PDU sessions. -/
theorem retainNon3gppOnly_properties (rec : UeCtxRecord) :
    (retainNon3gppOnly rec).registered3gpp = false ∧
    (retainNon3gppOnly rec).pduSessions.all (fun ps => ps.accessType == .accessNon3gpp) = true := by
  constructor
  · rfl
  · simp [retainNon3gppOnly]

/-- Transferring a UE context never deletes any group subscription entry at the source AMF. -/
theorem updateGroupSubsOnSourceTransfer_length_eq
    (groupSubs : List UeCtxGroupSubEntry) (supi : String) :
    (updateGroupSubsOnSourceTransfer groupSubs supi).length = groupSubs.length := by
  simp [updateGroupSubsOnSourceTransfer]

/-- Merging a single group subscription whose key already exists does not create a duplicate
subscription entry. -/
theorem mergeEventSubs_single_dup_preserves_length (target : UeCtxAmfCaps)
    (existing : List UeCtxEventSub) (sub : UeCtxEventSub)
    (hDup : hasGroupEventSubKey existing sub = true) :
    (mergeEventSubs target existing [sub]).1.length = existing.length := by
  simp [mergeEventSubs, hDup]

/-! ### Stored context fidelity and post-authentication retrieval -/

private theorem filter_unsupported_nil (sessions : List UeCtxPduSession) (target : UeCtxAmfCaps)
    (hSupp : sessions.all (fun ps => !ps.isMaPdu || target.supportsAtsss) = true) :
    unsupportedPduSessions sessions target = [] := by
  unfold unsupportedPduSessions
  rw [List.filter_eq_nil_iff]
  intro ps hMem
  have hp := (List.all_eq_true.mp hSupp) ps hMem
  cases hma : ps.isMaPdu <;> cases hat : target.supportsAtsss <;> simp [hma, hat] at hp ⊢

private theorem filter_transfer_events_eq (subs : List UeCtxEventSub) :
    filterTransferEventSubs subs = subs := by
  unfold filterTransferEventSubs
  rw [List.filter_eq_self]
  intro s _
  cases s.kind <;> rfl

/-- When non-3GPP N2 can be relocated, all PDU sessions are supported, trace is active (or absent),
both AMFs support `ASUC`, `includeSeaf = true`, and `excludeAccess = none`, the projected context
equals the stored record and `complete = true`. -/
theorem prepareContextForTransfer_complete_eq_stored (rec : UeCtxRecord) (src target : UeCtxAmfCaps)
    (hReloc : canRelocateNon3gpp src target = true)
    (hSupp : rec.pduSessions.all (fun ps => !ps.isMaPdu || target.supportsAtsss) = true)
    (hTrace : ∀ t, rec.traceData = some t → t.traceActivated = true)
    (hSrcAsuc : src.supportsAsuc = true)
    (hTgtAsuc : target.supportsAsuc = true) :
    prepareContextForTransfer rec src target true none = (rec, true) := by
  have hSessOut : filterSupportedPduSessions rec.pduSessions target = rec.pduSessions := by
    unfold filterSupportedPduSessions
    exact List.filter_eq_self.mpr (List.all_eq_true.mp hSupp)
  have hUnsup : unsupportedPduSessions rec.pduSessions target = [] :=
    filter_unsupported_nil rec.pduSessions target hSupp
  have hTraceOut : filterActiveTrace rec.traceData = rec.traceData := by
    cases ht : rec.traceData with
    | none => rfl
    | some t => simp [filterActiveTrace, hTrace t ht]
  have hAnalytics : filterAnalyticsSubs rec.analyticsSubs src target = rec.analyticsSubs := by
    simp [filterAnalyticsSubs, hSrcAsuc, hTgtAsuc]
  have hEvents : filterTransferEventSubs rec.eventSubs = rec.eventSubs :=
    filter_transfer_events_eq rec.eventSubs
  have hFilterTrue : rec.pduSessions.filter (fun _ => true) = rec.pduSessions := by
    simp
  unfold prepareContextForTransfer
  simp only [hReloc, Bool.or_true, hFilterTrue, hSessOut, hUnsup, List.isEmpty_nil,
    hTraceOut, hAnalytics, hEvents, transferPolicyAndTimerInfo, transferPolicyAndOnboarding,
    Bool.and_true, ite_true]

/-- On `MOBI_REG` with successful integrity check, `ueContextTransfer` returns `200 OK` with the
exact stored UE context whenever all transfer features match. -/
theorem ueContextTransfer_mobiReg_returns_stored (st : UeCtxAmfState) (src : UeCtxAmfCaps)
    (req : UeCtxTransferRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec)
    (hReason : req.data.reason = .mobiReg)
    (hInt : req.data.integrityCheckOk = true)
    (hReloc : canRelocateNon3gpp src req.data.targetCaps = true)
    (hSupp : rec.pduSessions.all (fun ps => !ps.isMaPdu || req.data.targetCaps.supportsAtsss) = true)
    (hTrace : ∀ t, rec.traceData = some t → t.traceActivated = true)
    (hSrcAsuc : src.supportsAsuc = true)
    (hTgtAsuc : req.data.targetCaps.supportsAsuc = true) :
    (ueContextTransfer st src req).response =
      .ok { ueContext := rec, supiOnly := false } := by
  have hPrep :=
    prepareContextForTransfer_complete_eq_stored rec src req.data.targetCaps
      hReloc hSupp hTrace hSrcAsuc hTgtAsuc
  simp [ueContextTransfer, hFind, hReason, hInt, hPrep]

/-- After successful UE authentication (`MOBI_REG_UE_VALIDATED`), `ueContextTransfer` skips the
integrity check, reuses clause 5.2.2.2.1.1 context preparation, responds with `200 OK`, and
excludes `seafData`. -/
@[req "REQ-29518-5.2.2.2.1.2-002" "REQ-29518-5.2.2.2.1.2-006"]
theorem ueContextTransfer_validated_skips_integrity_and_excludes_seaf
    (st : UeCtxAmfState) (src : UeCtxAmfCaps) (req : UeCtxTransferRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec)
    (hReason : req.data.reason = .mobiRegUeValidated) :
    ∃ ctxOut,
      (ueContextTransfer st src req).response = .ok { ueContext := ctxOut, supiOnly := false } ∧
      ctxOut.seafData = none ∧
      ctxOut.supi = rec.supi := by
  let ctxOut := (prepareContextForTransfer rec src req.data.targetCaps false none).1
  refine ⟨ctxOut, ?_, ?_, ?_⟩
  · simp [ueContextTransfer, hFind, hReason, ctxOut]
  · simp [ctxOut, prepareContextForTransfer]
  · simp [ctxOut, prepareContextForTransfer]

/-! ### Rejected requests leave AMF state unchanged (all 6 operations) -/

/-- A rejected or redirected `UEContextTransfer` leaves the source AMF state unchanged. -/
theorem ueContextTransfer_reject_state_unchanged (st : UeCtxAmfState) (src : UeCtxAmfCaps)
    (req : UeCtxTransferRequest) (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (hNotOk : ∀ body, (ueContextTransfer st src req redirectUri permanent).response ≠ .ok body) :
    (ueContextTransfer st src req redirectUri permanent).state = st := by
  unfold ueContextTransfer at hNotOk ⊢
  cases redirectUri with
  | some uri => rfl
  | none =>
    cases hFind : st.findById req.ueContextId with
    | none => rfl
    | some rec =>
      cases hReason : req.data.reason with
      | mobiRegUeValidated =>
        simp [hFind, hReason] at hNotOk
      | initReg =>
        cases hInt : req.data.integrityCheckOk with
        | false => simp
        | true =>
          simp only [hFind, hReason, hInt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNotOk
          by_cases hOther :
              ((match req.data.accessType with
                | .access3gpp => !rec.registered3gpp && rec.registeredNon3gpp
                | .accessNon3gpp => rec.registered3gpp && !rec.registeredNon3gpp) &&
              !canRelocateNon3gpp src req.data.targetCaps) = true
          · simp [hOther] at hNotOk
          · simp [hOther] at hNotOk
      | mobiReg =>
        cases hInt : req.data.integrityCheckOk with
        | false => simp
        | true => simp [hFind, hReason, hInt] at hNotOk

/-- A rejected or redirected `RegistrationStatusUpdate` leaves the source AMF state unchanged. -/
theorem registrationStatusUpdate_reject_state_unchanged (st : UeCtxAmfState)
    (req : UeCtxRegStatusUpdateRequest) (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (hNotOk : ∀ body, (registrationStatusUpdate st req redirectUri permanent).response ≠ .ok body) :
    (registrationStatusUpdate st req redirectUri permanent).state = st := by
  unfold registrationStatusUpdate at hNotOk ⊢
  cases redirectUri with
  | some uri => rfl
  | none =>
    cases hFind : st.findById req.ueContextId with
    | none => rfl
    | some rec =>
      cases hStatus : req.data.transferStatus with
      | notTransferred => simp [hFind, hStatus] at hNotOk
      | transferred => simp [hFind, hStatus] at hNotOk

/-- `RegistrationStatusUpdate` with `NOT_TRANSFERRED` leaves the entire source AMF state
unchanged. -/
theorem registrationStatusUpdate_notTransferred_state_unchanged (st : UeCtxAmfState)
    (req : UeCtxRegStatusUpdateRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec)
    (hStatus : req.data.transferStatus = .notTransferred) :
    (registrationStatusUpdate st req).state = st ∧
    (registrationStatusUpdate st req).response = .ok { ctxTransferStatus := .notTransferred } := by
  simp [registrationStatusUpdate, hFind, hStatus]

/-- A rejected or redirected `CreateUEContext` leaves the target AMF state unchanged. -/
theorem createUeContext_reject_state_unchanged (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxCreateRequest) (selectedPcf : Option TS29571.NfInstanceId)
    (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (hNotCreated : ∀ loc prod body,
      (createUeContext st target req selectedPcf redirectUri permanent).response ≠
        .created loc prod body) :
    (createUeContext st target req selectedPcf redirectUri permanent).state = st := by
  unfold createUeContext at hNotCreated ⊢
  cases redirectUri with
  | some uri => rfl
  | none =>
    by_cases h1 : (req.data.ueContext.snpnOnboardingInd && !target.supportsSnpnOnboarding) = true
    · simp [h1]
    · by_cases h2 : req.data.allPduSessionsFailed = true
      · simp [h1, h2]
      · simp [h1, h2] at hNotCreated

/-- A rejected or redirected `ReleaseUEContext` leaves the target AMF state unchanged. -/
theorem releaseUeContext_reject_state_unchanged (st : UeCtxAmfState)
    (req : UeCtxReleaseRequest) (known : Bool)
    (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (hNotOk : (releaseUeContext st req known redirectUri permanent).response ≠ .noContent) :
    (releaseUeContext st req known redirectUri permanent).state = st := by
  unfold releaseUeContext at hNotOk ⊢
  cases redirectUri with
  | some uri => rfl
  | none =>
    cases known with
    | false => rfl
    | true =>
      cases hFind : st.findById req.ueContextId with
      | none => rfl
      | some rec => simp [hFind] at hNotOk

/-- A rejected or redirected `RelocateUEContext` leaves the target AMF state unchanged. -/
theorem relocateUeContext_reject_state_unchanged (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxRelocateRequest) (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (hNotCreated : ∀ loc body,
      (relocateUeContext st target req redirectUri permanent).response ≠ .created loc body) :
    (relocateUeContext st target req redirectUri permanent).state = st := by
  unfold relocateUeContext at hNotCreated ⊢
  cases redirectUri with
  | some uri => rfl
  | none =>
    by_cases h1 : req.data.targetRanRejected = true
    · simp [h1]
    · by_cases h2 : req.data.handoverFailed = true
      · simp [h1, h2]
      · simp [h1, h2] at hNotCreated

/-- A rejected or redirected `CancelRelocateUEContext` leaves the target AMF state unchanged. -/
theorem cancelRelocateUeContext_reject_state_unchanged (st : UeCtxAmfState)
    (req : UeCtxCancelRelocateRequest) (known : Bool)
    (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (hNotOk : (cancelRelocateUeContext st req known redirectUri permanent).response ≠ .noContent) :
    (cancelRelocateUeContext st req known redirectUri permanent).state = st := by
  unfold cancelRelocateUeContext at hNotOk ⊢
  cases redirectUri with
  | some uri => rfl
  | none =>
    cases known with
    | false => rfl
    | true =>
      cases hFind : st.findById req.ueContextId with
      | none => rfl
      | some rec => simp [hFind] at hNotOk

/-! ### Release and status-update removal properties -/

/-- A successful `ReleaseUEContext` (`204 No Content`) removes the matched UE context. -/
theorem releaseUeContext_noContent_removes_context (st : UeCtxAmfState)
    (req : UeCtxReleaseRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec) :
    (releaseUeContext st req true).response = .noContent ∧
    (releaseUeContext st req true).state.findBySupi rec.supi = none := by
  simp [releaseUeContext, hFind, findBySupi_removeContextBySupi_none]

/-- A successful `CancelRelocateUEContext` (`204 No Content`) removes the matched UE context. -/
theorem cancelRelocateUeContext_noContent_removes_context (st : UeCtxAmfState)
    (req : UeCtxCancelRelocateRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec) :
    (cancelRelocateUeContext st req true).response = .noContent ∧
    (cancelRelocateUeContext st req true).state.findBySupi rec.supi = none := by
  simp [cancelRelocateUeContext, hFind, findBySupi_removeContextBySupi_none]

/-- On `TRANSFERRED` after a complete transfer (without supervision timer),
`RegistrationStatusUpdate` removes the UE context at the source AMF. -/
theorem registrationStatusUpdate_transferred_complete_removes_context
    (st : UeCtxAmfState) (req : UeCtxRegStatusUpdateRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec)
    (hStatus : req.data.transferStatus = .transferred)
    (hComplete : (st.wasCompleteTransfer rec.supi).getD true = true)
    (hNoTimer : req.data.superviseWithTimer = false) :
    (registrationStatusUpdate st req).state.findBySupi rec.supi = none := by
  simp [registrationStatusUpdate, hFind, hStatus, hComplete, hNoTimer,
    applyTransferredUpdate, UeCtxAmfState.findBySupi, UeCtxAmfState.removeContextBySupi]

/-- On `TRANSFERRED` after a 3GPP-only transfer (without supervision timer),
`RegistrationStatusUpdate` retains only the non-3GPP portion of the UE context. -/
theorem registrationStatusUpdate_transferred_partial_keeps_non3gpp
    (st : UeCtxAmfState) (req : UeCtxRegStatusUpdateRequest) (rec : UeCtxRecord)
    (hFind : st.findById req.ueContextId = some rec)
    (hStatus : req.data.transferStatus = .transferred)
    (hComplete : (st.wasCompleteTransfer rec.supi).getD true = false)
    (hNoTimer : req.data.superviseWithTimer = false) :
    (registrationStatusUpdate st req).state.findBySupi rec.supi =
      some (retainNon3gppOnly rec) := by
  simp [registrationStatusUpdate, hFind, hStatus, hComplete, hNoTimer,
    applyTransferredUpdate, UeCtxAmfState.findBySupi, UeCtxAmfState.storeContext,
    retainNon3gppOnly]

/-! ### Response status matches cause (all 6 operations) -/

/-- Every error or redirection response of `ueContextTransfer` satisfies Table 6.1.3.2.4.4.2-2. -/
theorem ueContextTransfer_error_status_matches_cause (st : UeCtxAmfState) (src : UeCtxAmfCaps)
    (req : UeCtxTransferRequest) (redirectUri : Option TS29571.Uri) (permanent : Bool) :
    match (ueContextTransfer st src req redirectUri permanent).response with
    | .ok _ => True
    | .redirect s _ => checkTransferErrorOrRedirect s none = true
    | .error s p => checkTransferErrorOrRedirect s (some p) = true := by
  unfold ueContextTransfer
  cases redirectUri with
  | some uri =>
    cases permanent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  | none =>
    cases st.findById req.ueContextId with
    | none => simp only [checkTransferErrorOrRedirect, isErrorStatusCode, mkUeCtxProblem,
        checkUeCtxProblem, ueCtxAllowedStatuses, ueCtxCauseStatusOk, ueCtxAllowedCauses,
        UeCtxAppError.httpStatus, UeCtxAppError.toString]; decide
    | some rec =>
      cases req.data.reason with
      | mobiRegUeValidated => trivial
      | initReg =>
        cases req.data.integrityCheckOk
        · simp only [Bool.not_false, ↓reduceIte]; decide
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hOther :
              ((match req.data.accessType with
                | .access3gpp => !rec.registered3gpp && rec.registeredNon3gpp
                | .accessNon3gpp => rec.registered3gpp && !rec.registeredNon3gpp) &&
              !canRelocateNon3gpp src req.data.targetCaps) = true
          · simp only [hOther, ↓reduceIte]
          · simp only [hOther, Bool.false_eq_true, ↓reduceIte]
      | mobiReg =>
        cases req.data.integrityCheckOk
        · simp only [Bool.not_false, ↓reduceIte]; decide
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Every error or redirection response of `registrationStatusUpdate` satisfies
Table 6.1.3.2.4.5.2-2. -/
theorem registrationStatusUpdate_error_status_matches_cause (st : UeCtxAmfState)
    (req : UeCtxRegStatusUpdateRequest) (redirectUri : Option TS29571.Uri) (permanent : Bool) :
    match (registrationStatusUpdate st req redirectUri permanent).response with
    | .ok _ => True
    | .redirect s _ => checkRegStatusErrorOrRedirect s none = true
    | .error s p => checkRegStatusErrorOrRedirect s (some p) = true := by
  unfold registrationStatusUpdate
  cases redirectUri with
  | some uri =>
    cases permanent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  | none =>
    cases st.findById req.ueContextId with
    | none => simp only []; decide
    | some rec =>
      cases req.data.transferStatus <;> simp only [] <;> trivial

/-- Every error or redirection response of `createUeContext` satisfies Table 6.1.3.2.3.1-3. -/
theorem createUeContext_error_status_matches_cause (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxCreateRequest) (selectedPcf : Option TS29571.NfInstanceId)
    (redirectUri : Option TS29571.Uri) (permanent : Bool) :
    match (createUeContext st target req selectedPcf redirectUri permanent).response with
    | .created _ _ _ => True
    | .redirect s _ => checkCreateErrorOrRedirect s none = true
    | .error s e => checkCreateErrorOrRedirect s (some e) = true := by
  unfold createUeContext
  cases redirectUri with
  | some uri =>
    cases permanent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  | none =>
    by_cases h1 : (req.data.ueContext.snpnOnboardingInd && !target.supportsSnpnOnboarding) = true
    · simp only [h1, ↓reduceIte]; decide
    · by_cases h2 : req.data.allPduSessionsFailed = true
      · simp only [h1, h2, ↓reduceIte, buildCreateHandoverError, Bool.false_eq_true,
          checkCreateErrorOrRedirect, isErrorStatusCode, mkUeCtxProblem, checkUeCtxProblem,
          ueCtxAllowedStatuses, ueCtxCauseStatusOk, ueCtxAllowedCauses,
          UeCtxAppError.httpStatus, UeCtxAppError.toString]
        decide
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- Every error or redirection response of `releaseUeContext` satisfies Table 6.1.3.2.4.2.2-2. -/
theorem releaseUeContext_error_status_matches_cause (st : UeCtxAmfState)
    (req : UeCtxReleaseRequest) (known : Bool)
    (redirectUri : Option TS29571.Uri) (permanent : Bool) :
    match (releaseUeContext st req known redirectUri permanent).response with
    | .noContent => True
    | .redirect s _ => checkReleaseErrorOrRedirect s none = true
    | .error s p => checkReleaseErrorOrRedirect s (some p) = true := by
  unfold releaseUeContext
  cases redirectUri with
  | some uri =>
    cases permanent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  | none =>
    cases known
    · simp only [Bool.not_false, ↓reduceIte]; decide
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases st.findById req.ueContextId
      · simp only []; decide
      · trivial

/-- Every error or redirection response of `relocateUeContext` satisfies Table 6.1.3.2.4.6.2-2. -/
theorem relocateUeContext_error_status_matches_cause (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxRelocateRequest) (redirectUri : Option TS29571.Uri) (permanent : Bool) :
    match (relocateUeContext st target req redirectUri permanent).response with
    | .created _ _ => True
    | .redirect s _ => checkRelocateErrorOrRedirect s none = true
    | .error s p => checkRelocateErrorOrRedirect s (some p) = true := by
  unfold relocateUeContext
  cases redirectUri with
  | some uri =>
    cases permanent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  | none =>
    by_cases h1 : req.data.targetRanRejected = true
    · simp only [h1, ↓reduceIte]; decide
    · by_cases h2 : req.data.handoverFailed = true
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; decide
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- Every error or redirection response of `cancelRelocateUeContext` satisfies
Table 6.1.3.2.4.7.2-2. -/
theorem cancelRelocateUeContext_error_status_matches_cause (st : UeCtxAmfState)
    (req : UeCtxCancelRelocateRequest) (known : Bool)
    (redirectUri : Option TS29571.Uri) (permanent : Bool) :
    match (cancelRelocateUeContext st req known redirectUri permanent).response with
    | .noContent => True
    | .redirect s _ => checkCancelRelocateErrorOrRedirect s none = true
    | .error s p => checkCancelRelocateErrorOrRedirect s (some p) = true := by
  unfold cancelRelocateUeContext
  cases redirectUri with
  | some uri =>
    cases permanent <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  | none =>
    cases known
    · simp only [Bool.not_false, ↓reduceIte]; decide
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases st.findById req.ueContextId
      · simp only []; decide
      · trivial

/-! ### Relocation header and N26 rejection properties -/

/-- On a successful `Create UE Context with AMF Relocation` response (`201 Created`), the initial
AMF inserts the `3gpp-Sbi-Producer-Id` header indicating the target AMF. -/
@[req "REQ-29518-5.2.2.2.3.2-008"]
theorem createUeContextWithRelocation_inserts_producerId
    (targetState : UeCtxAmfState) (target : UeCtxAmfCaps) (req : UeCtxCreateRequest)
    (nssfSliceMapping : Option UeCtxSliceMapping) (mappedPduSessions : List UeCtxPduSession)
    (selectedPcf : Option TS29571.NfInstanceId)
    (redirectUri : Option TS29571.Uri) (permanent : Bool)
    (loc : TS29571.Uri) (prod : Option TS29571.NfInstanceId) (body : UeCtxCreatedData)
    (h : (createUeContextWithRelocation targetState target req nssfSliceMapping
      mappedPduSessions selectedPcf redirectUri permanent).response = .created loc prod body) :
    prod = some target.producerId := by
  unfold createUeContextWithRelocation at h
  cases hOut : (createUeContext targetState target
      (applyRelocationSliceMapping req nssfSliceMapping mappedPduSessions)
      selectedPcf redirectUri permanent).response with
  | created l p b =>
    simp [hOut] at h
    exact h.2.1.symm
  | redirect s u =>
    simp [hOut] at h
  | error s e =>
    simp [hOut] at h

/-- When the target RAN rejects the Handover Request during `RelocateUEContext`, the target AMF
leaves its state unchanged, responds with `403 HANDOVER_FAILURE`, and emits an N26 Forward
Relocation Response side effect towards the source MME. -/
theorem relocateUeContext_ran_reject_sends_n26 (st : UeCtxAmfState) (target : UeCtxAmfCaps)
    (req : UeCtxRelocateRequest) (hRej : req.data.targetRanRejected = true) :
    let out := relocateUeContext st target req
    out.state = st ∧
    out.response = .error 403 (mkUeCtxProblem .handoverFailure) ∧
    out.n26SideEffects =
      [.sendN26ForwardRelocationResponse req.data.ueContext.supi .handoverFailure] := by
  simp [relocateUeContext, hRej]

end FiveGLean.TS29518
