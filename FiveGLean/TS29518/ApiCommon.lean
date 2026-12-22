/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29571.Generic

/-!
# TS 29.518: conventions common to the Namf APIs (clauses 6.x.1, .2, .7 to .10)

Each Namf service API repeats the same rules on its API URI, HTTP and content
types, multipart messages, application errors, feature negotiation, OAuth2 and
redirection. They are formalized once here, instantiated per API.
-/

namespace FiveGLean.TS29518.Api

open FiveGLean.Spec FiveGLean.TS29500
open FiveGLean.TS29571 (SupportedFeatures)

/-- Static description of one Namf API. -/
structure ApiDef where
  apiName : String
  apiVersion : String := "v1"
  /-- Error causes specific to the API (clause 6.x.7.3 tables). -/
  errors : List ErrorCauseEntry := []
  /-- Operations whose request carries `supportedFeatures` (clause 6.x.8). -/
  featureOps : List String := []
  /-- Features (number, name, mandatory) of the clause 6.x.8 table. -/
  features : List (Nat × String × Bool) := []
  /-- Service operations using multipart messages (clause 6.x.2.4). -/
  multipartOps : List String := []
  /-- Binary body part subtypes (clause 6.x.2.2.2). -/
  binarySubtypes : List String := []
  deriving Repr

/-- The API URI `{apiRoot}/<apiName>/<apiVersion>`; `apiRoot` is defined by
TS 29.501 clause 4.4.1. -/
def apiUri (apiRoot : String) (d : ApiDef) : String :=
  apiRoot ++ "/" ++ d.apiName ++ "/" ++ d.apiVersion

/-- Request URI of a resource: the API URI followed by the resource suffix. -/
def resourceUri (apiRoot : String) (d : ApiDef) (suffix : String) : String :=
  apiUri apiRoot d ++ suffix

/-- `Namf_Communication`: API name and URI structure. -/
@[req "REQ-29518-6.1.1-001" "REQ-29518-6.1.1-002" "REQ-29518-6.1.1-003" "REQ-29518-6.1.1-004"]
def communication : ApiDef :=
  { apiName := "namf-comm",
    errors := [⟨"NF_CONSUMER_REDIRECT_ONE_TXN", 307, false, false, false⟩, ⟨"HANDOVER_FAILURE", 403, false, false, false⟩, ⟨"INTEGRITY_CHECK_FAIL", 403, false, false, false⟩, ⟨"EBI_EXHAUSTED", 403, false, false, false⟩, ⟨"EBI_REJECTED_LOCAL_POLICY", 403, false, false, false⟩, ⟨"EBI_REJECTED_NO_N26", 403, false, false, false⟩, ⟨"SUPI_OR_PEI_UNKNOWN", 403, false, false, false⟩, ⟨"UE_IN_NON_ALLOWED_AREA", 403, false, false, false⟩, ⟨"UNSPECIFIED", 403, false, false, false⟩, ⟨"SM_CONTEXT_RELOCATION_REQUIRED", 403, false, false, false⟩, ⟨"UE_WITHOUT_N1_LPP_SUPPORT", 403, false, false, false⟩, ⟨"INVALID_SM_CONTEXT", 403, false, false, false⟩, ⟨"INVALID_PRU", 403, false, false, false⟩, ⟨"CONTEXT_NOT_FOUND", 404, false, false, false⟩, ⟨"HIGHER_PRIORITY_REQUEST_ONGOING", 409, false, false, false⟩, ⟨"TEMPORARY_REJECT_REGISTRATION_ONGOING", 409, false, false, false⟩, ⟨"TEMPORARY_REJECT_HANDOVER_ONGOING", 409, false, false, false⟩, ⟨"TEMPORARY_REJECT_SR_ONGOING", 409, false, false, false⟩, ⟨"UE_IN_CM_IDLE_STATE", 409, false, false, false⟩, ⟨"MAX_ACTIVE_SESSIONS_EXCEEDED", 409, false, false, false⟩, ⟨"REJECTION_DUE_TO_PAGING_RESTRICTION", 409, false, false, false⟩, ⟨"MAX_LCS_UPP_CONN_REACHED", 409, false, false, false⟩, ⟨"UE_NOT_REACHABLE", 504, false, false, false⟩, ⟨"UE_NOT_RESPONDING", 504, false, false, false⟩],
    featureOps := ["N1N2MessageTransfer", "N1N2MessageSubscribe", "NonUeN2InfoSubscribe", "UeContextTransfer", "CreateUEContext"],
    features := [(1, "DTSSA", false), (2, "ENS", false), (3, "CIOT", false), (4, "MAPDU", false), (5, "NPN", false), (6, "ELCS", false), (7, "ES3XX", true), (8, "EAEA", false), (9, "ProSe", false), (10, "UAV", false), (11, "SPAE", false), (12, "eNPN", false), (13, "3GA-N3GA-HO", false), (14, "PAR-NS", false), (15, "NTSSM", false), (16, "RACS", false), (17, "Ranging_SL", false), (18, "A2X", false), (19, "AoV-En", false), (20, "ASUC", false), (21, "SliceUsageCtrl", false), (22, "ProSe_Multihop", false)],
    multipartOps := ["N1N2MessageTransfer", "NonUeN2MessageTransfer", "N1MessageNotify", "N2InfoNotify", "NonUeN2InfoNotify", "UEContextTransfer", "CreateUEContext"],
    binarySubtypes := ["vnd.3gpp.ngap", "vnd.3gpp.5gnas"] }

/-- The API URI and version of `Namf_Communication`. -/
@[req "REQ-29518-6.1.1-005" "REQ-29518-6.1.1-006" "REQ-29518-6.1.1-007"]
theorem communication_uri (root : String) :
    apiUri root communication = root ++ "/" ++ "namf-comm" ++ "/" ++ "v1" := rfl

/-- `Namf_EventExposure`: API name and URI structure. -/
@[req "REQ-29518-6.2.1-001" "REQ-29518-6.2.1-002" "REQ-29518-6.2.1-003" "REQ-29518-6.2.1-004"]
def eventExposure : ApiDef :=
  { apiName := "namf-evts",
    errors := [⟨"UE_NOT_SERVED_BY_AMF", 403, false, false, false⟩, ⟨"UNSPECIFIED", 403, false, false, false⟩, ⟨"MUTING_EXC_INSTR_NOT_ACCEPTED", 403, false, false, false⟩, ⟨"SUBSCRIPTION_NOT_FOUND", 404, false, false, false⟩, ⟨"UNSUPPORTED_EVENT_TYPE", 501, false, false, false⟩],
    featureOps := ["CreateSubscription"],
    features := [(1, "ENA", false), (2, "APRA", false), (3, "ESSYNC", false), (4, "ES3XX", true), (5, "IERSR", false), (6, "EneNA", false), (7, "DGEM", false), (8, "UARF", false), (9, "MPRA", false), (10, "STEN", false), (11, "ENAPH3", false), (12, "AOIEF", false), (13, "SAR", false), (14, "ASETSUB", false), (15, "OBGAD", false), (16, "AIML_CN", false)],
    multipartOps := [],
    binarySubtypes := [] }

/-- The API URI and version of `Namf_EventExposure`. -/
@[req "REQ-29518-6.2.1-005" "REQ-29518-6.2.1-006" "REQ-29518-6.2.1-007"]
theorem eventExposure_uri (root : String) :
    apiUri root eventExposure = root ++ "/" ++ "namf-evts" ++ "/" ++ "v1" := rfl

/-- `Namf_MT`: API name and URI structure. -/
@[req "REQ-29518-6.3.1-001" "REQ-29518-6.3.1-002" "REQ-29518-6.3.1-003" "REQ-29518-6.3.1-004"]
def mt : ApiDef :=
  { apiName := "namf-mt",
    errors := [⟨"NF_CONSUMER_REDIRECT_ONE_TXN", 307, false, false, false⟩, ⟨"UNABLE_TO_PAGE_UE", 403, false, false, false⟩, ⟨"UE_IN_NON_ALLOWED_AREA", 403, false, false, false⟩, ⟨"UE_DEREGISTERED", 403, false, false, false⟩, ⟨"UNSPECIFIED", 403, false, false, false⟩, ⟨"CONTEXT_NOT_FOUND", 404, false, false, false⟩, ⟨"TEMPORARY_REJECT_REGISTRATION_ONGOING", 409, false, false, false⟩, ⟨"REJECTION_DUE_TO_PAGING_RESTRICTION", 409, false, false, false⟩, ⟨"UE_NOT_RESPONDING", 504, false, false, false⟩, ⟨"UE_NOT_REACHABLE", 504, false, false, false⟩],
    featureOps := ["EnableUEReachability", "ProvideDomainSelectionInfo", "EnableGroupReachability"],
    features := [(1, "ES3XX", true), (2, "GRCAP", false)],
    multipartOps := [],
    binarySubtypes := [] }

/-- The API URI and version of `Namf_MT`. -/
@[req "REQ-29518-6.3.1-005" "REQ-29518-6.3.1-006" "REQ-29518-6.3.1-007"]
theorem mt_uri (root : String) :
    apiUri root mt = root ++ "/" ++ "namf-mt" ++ "/" ++ "v1" := rfl

/-- `Namf_Location`: API name and URI structure. -/
@[req "REQ-29518-6.4.1-001" "REQ-29518-6.4.1-002" "REQ-29518-6.4.1-003" "REQ-29518-6.4.1-004"]
def location : ApiDef :=
  { apiName := "namf-loc",
    errors := [⟨"USER_UNKNOWN", 403, false, false, false⟩, ⟨"DETACHED_USER", 403, false, false, false⟩, ⟨"POSITIONING_DENIED", 403, false, false, false⟩, ⟨"UNSPECIFIED", 403, false, false, false⟩, ⟨"LOCATION_SESSION_UNKNOWN", 403, false, false, false⟩, ⟨"REQUESTED_LMF_NOT_AVAILABLE", 403, false, false, false⟩, ⟨"CONTEXT_NOT_FOUND", 404, false, false, false⟩, ⟨"HO_TO_EPS", 409, false, false, false⟩, ⟨"POSITIONING_FAILED", 500, false, false, false⟩, ⟨"UNREACHABLE_USER", 504, false, false, false⟩, ⟨"PEER_NOT_RESPONDING", 504, false, false, false⟩],
    featureOps := ["ProvidePositioningInfo", "ProvideLocationInfo", "CancelLocation"],
    features := [(1, "ES3XX", true), (2, "MUTIQOS", false), (3, "Ranging_SL", false), (4, "POSGPSI", true)],
    multipartOps := [],
    binarySubtypes := [] }

/-- The API URI and version of `Namf_Location`. -/
@[req "REQ-29518-6.4.1-005" "REQ-29518-6.4.1-006" "REQ-29518-6.4.1-007"]
theorem location_uri (root : String) :
    apiUri root location = root ++ "/" ++ "namf-loc" ++ "/" ++ "v1" := rfl

/-- `Namf_MBSBroadcast`: API name and URI structure. -/
@[req "REQ-29518-6.5.1-001" "REQ-29518-6.5.1-002" "REQ-29518-6.5.1-003" "REQ-29518-6.5.1-004"]
def mbsBroadcast : ApiDef :=
  { apiName := "namf-mbs-bc",
    errors := [],
    featureOps := [],
    features := [],
    multipartOps := ["ContextCreate", "ContextUpdate", "ContextStatusNotify"],
    binarySubtypes := ["vnd.3gpp.ngap"] }

/-- The API URI and version of `Namf_MBSBroadcast`. -/
@[req "REQ-29518-6.5.1-005" "REQ-29518-6.5.1-006" "REQ-29518-6.5.1-007"]
theorem mbsBroadcast_uri (root : String) :
    apiUri root mbsBroadcast = root ++ "/" ++ "namf-mbs-bc" ++ "/" ++ "v1" := rfl

/-- `Namf_MBSCommunication`: API name and URI structure. -/
@[req "REQ-29518-6.6.1-001" "REQ-29518-6.6.1-002" "REQ-29518-6.6.1-003" "REQ-29518-6.6.1-004"]
def mbsCommunication : ApiDef :=
  { apiName := "namf-mbs-comm",
    errors := [⟨"MBS_SESSION_NOT_FOUND", 404, false, false, false⟩],
    featureOps := ["N2MessageTransfer"],
    features := [(1, "RAN-ID-LIST", false)],
    multipartOps := ["N2MessageTransfer"],
    binarySubtypes := ["vnd.3gpp.ngap"] }

/-- The API URI and version of `Namf_MBSCommunication`. -/
@[req "REQ-29518-6.6.1-005" "REQ-29518-6.6.1-006" "REQ-29518-6.6.1-007"]
theorem mbsCommunication_uri (root : String) :
    apiUri root mbsCommunication = root ++ "/" ++ "namf-mbs-comm" ++ "/" ++ "v1" := rfl

/-- `Namf_AIoT`: API name and URI structure. -/
@[req "REQ-29518-6.6.10-003" "REQ-29518-6.6.10-004" "REQ-29518-6.6.10-005" "REQ-29518-6.6.10-006"]
def aiot : ApiDef :=
  { apiName := "namf-aiot",
    errors := [],
    featureOps := [],
    features := [],
    multipartOps := ["MessageDelivery", "Notify"],
    binarySubtypes := ["vnd.3gpp.ngap"] }

/-- The API URI and version of `Namf_AIoT`. -/
@[req "REQ-29518-6.6.10-007" "REQ-29518-6.6.10-008" "REQ-29518-6.6.10-009"]
theorem aiot_uri (root : String) :
    apiUri root aiot = root ++ "/" ++ "namf-aiot" ++ "/" ++ "v1" := rfl

/-! ## HTTP version and content types (clauses 6.x.2) -/

/-- HTTP protocol version and transport required of every Namf API: HTTP/2
(RFC 9113) as in TS 29.500 clauses 5 and 5.3. -/
structure HttpBinding where
  version : FiveGLean.TS29500.HttpVersion
  overTls : Bool
  deriving DecidableEq, Repr

def httpOk (b : HttpBinding) : Bool := b.version.isHttp2

/-- Content types of the Namf APIs. -/
inductive ContentType where
  | json
  | jsonPatch
  | problemJson
  | multipartRelated
  deriving DecidableEq, Repr

def ContentType.mime : ContentType → String
  | .json => "application/json"
  | .jsonPatch => "application/json-patch+json"
  | .problemJson => "application/problem+json"
  | .multipartRelated => "multipart/related"

/-- HTTP/2 binding of `Namf_Communication`. -/
@[req "REQ-29518-6.1.2.1-001" "REQ-29518-6.1.2.1-002"]
def httpOkCommunication : HttpBinding → Bool := httpOk

/-- OpenAPI compliance of `Namf_Communication` bodies and standard headers. -/
@[req "REQ-29518-6.1.2.1-003" "REQ-29518-6.1.2.2.1-001"]
def bodiesOkCommunication (matchesOpenApi standardHeaders : Bool) : Bool :=
  matchesOpenApi && standardHeaders

/-- HTTP/2 binding of `Namf_EventExposure`. -/
@[req "REQ-29518-6.2.2.1-001" "REQ-29518-6.2.2.1-002"]
def httpOkEventExposure : HttpBinding → Bool := httpOk

/-- OpenAPI compliance of `Namf_EventExposure` bodies and standard headers. -/
@[req "REQ-29518-6.2.2.1-003" "REQ-29518-6.2.2.2.1-001"]
def bodiesOkEventExposure (matchesOpenApi standardHeaders : Bool) : Bool :=
  matchesOpenApi && standardHeaders

/-- HTTP/2 binding of `Namf_Location`. -/
@[req "REQ-29518-6.4.2.1-001" "REQ-29518-6.4.2.1-002"]
def httpOkLocation : HttpBinding → Bool := httpOk

/-- OpenAPI compliance of `Namf_Location` bodies and standard headers. -/
@[req "REQ-29518-6.4.2.1-003" "REQ-29518-6.4.2.2.1-001"]
def bodiesOkLocation (matchesOpenApi standardHeaders : Bool) : Bool :=
  matchesOpenApi && standardHeaders

/-- HTTP/2 binding of `Namf_MbsBroadcast`. -/
@[req "REQ-29518-6.5.2.1-001" "REQ-29518-6.5.2.1-002"]
def httpOkMbsBroadcast : HttpBinding → Bool := httpOk

/-- OpenAPI compliance of `Namf_MbsBroadcast` bodies and standard headers. -/
@[req "REQ-29518-6.5.2.1-003" "REQ-29518-6.5.2.2.1-001"]
def bodiesOkMbsBroadcast (matchesOpenApi standardHeaders : Bool) : Bool :=
  matchesOpenApi && standardHeaders

/-- HTTP/2 binding of `Namf_MbsCommunication`. -/
@[req "REQ-29518-6.6.2.1-001" "REQ-29518-6.6.2.1-002" "REQ-29518-6.6.10-011"]
def httpOkMbsCommunication : HttpBinding → Bool := httpOk

/-- OpenAPI compliance of `Namf_MbsCommunication` bodies and standard headers. -/
@[req "REQ-29518-6.6.2.1-003" "REQ-29518-6.6.2.2.1-001"]
def bodiesOkMbsCommunication (matchesOpenApi standardHeaders : Bool) : Bool :=
  matchesOpenApi && standardHeaders

/-- The content type of a request or response body: JSON by default, a JSON
Patch for partial updates, Problem Details for errors. -/
def bodyContentType (isError isPatch : Bool) : ContentType :=
  if isError then .problemJson else if isPatch then .jsonPatch else .json

/-- Content types supported by `Namf_Communication`. -/
@[req "REQ-29518-6.1.2.2.2-001" "REQ-29518-6.1.2.2.2-002" "REQ-29518-6.1.2.2.2-003" "REQ-29518-6.1.2.2.2-004"]
theorem content_typesCommunication (e p : Bool) :
    bodyContentType e p = .problemJson ↔ e = true := by
  cases e <;> cases p <;> simp [bodyContentType]

/-- Content types supported by `Namf_EventExposure`. -/
@[req "REQ-29518-6.2.2.2.2-001" "REQ-29518-6.2.2.2.2-002" "REQ-29518-6.2.2.2.2-003" "REQ-29518-6.2.2.2.2-004"]
theorem content_typesEventExposure (e p : Bool) :
    bodyContentType e p = .problemJson ↔ e = true := by
  cases e <;> cases p <;> simp [bodyContentType]

/-- Content types supported by `Namf_Location`. -/
@[req "REQ-29518-6.4.2.2.2-001" "REQ-29518-6.4.2.2.2-002" "REQ-29518-6.4.2.2.2-003" "REQ-29518-6.4.2.2.2-004"]
theorem content_typesLocation (e p : Bool) :
    bodyContentType e p = .problemJson ↔ e = true := by
  cases e <;> cases p <;> simp [bodyContentType]

/-- Content types supported by `Namf_MbsBroadcast`. -/
@[req "REQ-29518-6.5.2.2.2-001" "REQ-29518-6.5.2.2.2-002" "REQ-29518-6.5.2.2.2-003" "REQ-29518-6.5.2.2.2-004"]
theorem content_typesMbsBroadcast (e p : Bool) :
    bodyContentType e p = .problemJson ↔ e = true := by
  cases e <;> cases p <;> simp [bodyContentType]

/-- Content types supported by `Namf_MbsCommunication`. -/
@[req "REQ-29518-6.6.2.2.2-001" "REQ-29518-6.6.2.2.2-002" "REQ-29518-6.6.2.2.2-003" "REQ-29518-6.6.2.2.2-004"]
theorem content_typesMbsCommunication (e p : Bool) :
    bodyContentType e p = .problemJson ↔ e = true := by
  cases e <;> cases p <;> simp [bodyContentType]

/-- JSON Patch (RFC 6902) request bodies of `Namf_EventExposure`. -/
@[req "REQ-29518-6.2.2.2.2-005" "REQ-29518-6.2.2.2.2-006"]
def patchContentType : ContentType := bodyContentType false true

/-! ## Multipart messages (clauses 6.x.2.4) -/

/-- One part of a `multipart/related` message. -/
structure Part where
  contentType : String
  contentId : Option String := none
  deriving DecidableEq, Repr

structure Multipart where
  /-- The `type` parameter of the content type. -/
  typeParam : String
  parts : List Part
  /-- `Content-ID` values referenced by the JSON body (`RefToBinaryData`). -/
  refs : List String
  deriving DecidableEq, Repr

/-- The JSON root part comes first and is announced by `type`. -/
def rootOk (m : Multipart) : Bool :=
  m.typeParam == "application/json" &&
    m.parts.head?.map (·.contentType) == some "application/json"

/-- A binary part has a supported subtype and a `Content-ID` that the JSON body
references. -/
def binaryOk (d : ApiDef) (refs : List String) (p : Part) : Bool :=
  d.binarySubtypes.contains p.contentType && (p.contentId.map refs.contains).getD false

/-- Well-formedness: root first, at least one binary part, all acceptable. -/
def multipartOk (d : ApiDef) (m : Multipart) : Bool :=
  rootOk m && !m.parts.tail.isEmpty && m.parts.tail.all (binaryOk d m.refs)

/-- A MBS N2 or AIoT message carries exactly one binary part. -/
def singleBinaryOk (d : ApiDef) (m : Multipart) : Bool :=
  multipartOk d m && m.parts.tail.length == 1

/-- An operation may use multipart only if the API lists it. -/
def usesMultipart (d : ApiDef) (op : String) : Bool := d.multipartOps.contains op

/-- `multipart/related` in `Namf_Communication`: a JSON part and 3GPP binary parts. -/
@[req "REQ-29518-6.1.2.2.2-005" "REQ-29518-6.1.2.2.2-006" "REQ-29518-6.1.2.2.2-007" "REQ-29518-6.1.2.2.2-008"]
def commBinarySubtypes : List String := communication.binarySubtypes

/-- `multipart/related` in `Namf_MBSBroadcast`. -/
@[req "REQ-29518-6.5.2.2.2-005" "REQ-29518-6.5.2.2.2-006" "REQ-29518-6.5.2.2.2-007" "REQ-29518-6.5.2.2.2-008"]
def mbsBcBinarySubtypes : List String := mbsBroadcast.binarySubtypes

/-- `multipart/related` in `Namf_MBSCommunication`, with one binary part. -/
@[req "REQ-29518-6.6.2.2.2-005" "REQ-29518-6.6.2.2.2-006" "REQ-29518-6.6.2.2.2-007" "REQ-29518-6.6.2.2.2-008"]
def mbsCommBinarySubtypes : List String := mbsCommunication.binarySubtypes

/-- `multipart/related` in `Namf_AIoT`, with one binary part. -/
@[req "REQ-29518-6.6.10-015" "REQ-29518-6.6.10-016" "REQ-29518-6.6.10-018" "REQ-29518-6.6.10-019"]
def aiotMultipartOk (m : Multipart) : Bool := singleBinaryOk aiot m

/-- N1/N2 transfer operations using multipart. -/
@[req "REQ-29518-6.1.2.4-001" "REQ-29518-6.1.2.4-002" "REQ-29518-6.1.2.4-003" "REQ-29518-6.1.2.4-004"]
theorem comm_multipart_ops_a :
    ["N1N2MessageTransfer", "NonUeN2MessageTransfer", "N1MessageNotify"].all
      (usesMultipart communication) = true := by decide

/-- Notification and UE context operations using multipart. -/
@[req "REQ-29518-6.1.2.4-005" "REQ-29518-6.1.2.4-006" "REQ-29518-6.1.2.4-007" "REQ-29518-6.1.2.4-008"]
theorem comm_multipart_ops_b :
    ["N2InfoNotify", "NonUeN2InfoNotify", "UEContextTransfer", "CreateUEContext"].all
      (usesMultipart communication) = true := by decide

/-- Broadcast MBS operations using multipart. -/
@[req "REQ-29518-6.5.2.4-001" "REQ-29518-6.5.2.4-002" "REQ-29518-6.5.2.4-003" "REQ-29518-6.5.2.4-004"]
theorem mbsBc_multipart_ops :
    mbsBroadcast.multipartOps = ["ContextCreate", "ContextUpdate", "ContextStatusNotify"] := rfl

/-- `N2MessageTransfer` carries one JSON part and an N2 payload. -/
@[req "REQ-29518-6.6.2.4-001" "REQ-29518-6.6.2.4-002" "REQ-29518-6.6.2.4-003" "REQ-29518-6.6.2.4-004"]
theorem mbsComm_multipart_ops :
    mbsCommunication.multipartOps = ["N2MessageTransfer"] := rfl

/-- Bodies: one JSON part and binary N1 and/or N2 payloads. -/
@[req "REQ-29518-6.1.2.4-009" "REQ-29518-6.1.2.4-010" "REQ-29518-6.5.2.4-005" "REQ-29518-6.5.2.4-006"]
def commMbsMultipartOk (d : ApiDef) (m : Multipart) : Bool := multipartOk d m

/-- Root part first, `type` parameter and referenced `Content-ID`s (communication). -/
@[req "REQ-29518-6.1.2.4-011" "REQ-29518-6.1.2.4-012" "REQ-29518-6.1.2.4-013" "REQ-29518-6.1.2.4-014"]
theorem communication_root_binaries (m : Multipart) (h : multipartOk communication m = true) :
    rootOk m = true ∧ m.parts.tail.all (binaryOk communication m.refs) = true := by
  simp only [multipartOk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2⟩

/-- Root part first, `type` parameter and referenced `Content-ID`s (mbsBroadcast). -/
@[req "REQ-29518-6.5.2.4-007" "REQ-29518-6.5.2.4-008" "REQ-29518-6.5.2.4-009" "REQ-29518-6.5.2.4-010"]
theorem mbsBroadcast_root_binaries (m : Multipart) (h : multipartOk mbsBroadcast m = true) :
    rootOk m = true ∧ m.parts.tail.all (binaryOk mbsBroadcast m.refs) = true := by
  simp only [multipartOk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2⟩

/-- Root part first, `type` parameter and referenced `Content-ID`s (mbsCommunication). -/
@[req "REQ-29518-6.6.2.4-005" "REQ-29518-6.6.2.4-006" "REQ-29518-6.6.2.4-007" "REQ-29518-6.6.2.4-008"]
theorem mbsCommunication_root_binaries (m : Multipart) (h : multipartOk mbsCommunication m = true) :
    rootOk m = true ∧ m.parts.tail.all (binaryOk mbsCommunication m.refs) = true := by
  simp only [multipartOk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2⟩

/-- Root part, `type` parameter and `Content-ID` in `Namf_AIoT`. -/
@[req "REQ-29518-6.6.10-020" "REQ-29518-6.6.10-021" "REQ-29518-6.6.10-022" "REQ-29518-6.6.10-023"]
theorem aiot_root_binaries (m : Multipart) (h : aiotMultipartOk m = true) :
    rootOk m = true ∧ m.parts.tail.length = 1 := by
  simp only [aiotMultipartOk, singleBinaryOk, multipartOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.2⟩

/-! ## Error handling (clauses 6.x.7) -/

/-- Causes usable by an API: the common server errors of TS 29.500 Table
5.2.7.2-1 and the API specific ones. -/
def errorTable (d : ApiDef) : List ErrorCauseEntry := serverErrorTable ++ d.errors

/-- A response is well formed if its cause is in the API table with that status. -/
def causeOk (d : ApiDef) (status : Nat) (cause : String) : Bool :=
  (errorTable d).any fun e => e.cause == cause && e.statusCode == status

/-- HTTP and protocol error handling of `Namf_Communication` as in TS 29.500. -/
@[req "REQ-29518-6.1.7.1-001" "REQ-29518-6.1.7.2-001"]
def errorHandlingCommunication (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-- HTTP and protocol error handling of `Namf_EventExposure` as in TS 29.500. -/
@[req "REQ-29518-6.2.7.1-001" "REQ-29518-6.2.7.2-001"]
def errorHandlingEventExposure (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-- HTTP and protocol error handling of `Namf_Location` as in TS 29.500. -/
@[req "REQ-29518-6.4.7.1-001" "REQ-29518-6.4.7.2-001"]
def errorHandlingLocation (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-- HTTP and protocol error handling of `Namf_MbsBroadcast` as in TS 29.500. -/
@[req "REQ-29518-6.5.7.1-001" "REQ-29518-6.5.7.2-001"]
def errorHandlingMbsBroadcast (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-- HTTP and protocol error handling of `Namf_MbsCommunication` as in TS 29.500. -/
@[req "REQ-29518-6.6.7.1-001" "REQ-29518-6.6.7.2-001"]
def errorHandlingMbsCommunication (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-- HTTP and protocol error handling of `Namf_MT` as in TS 29.500. -/
@[req "REQ-29518-6.3.7.1-001" "REQ-29518-6.3.7.2-001"]
def errorHandlingMt (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-- `Namf_AIoT` errors: the statuses mandatory for the method are supported. -/
@[req "REQ-29518-6.6.10-043" "REQ-29518-6.6.10-044"]
def errorHandlingAiot (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

/-! ## Feature negotiation (clauses 6.x.8) -/

/-- Features supported by both sides, as feature numbers of the API table. -/
def negotiate (d : ApiDef) (consumer producer : SupportedFeatures) : List Nat :=
  FiveGLean.TS29500.negotiate ((d.features.map (·.1)).filter consumer.supportsFeature)
    ((d.features.map (·.1)).filter producer.supportsFeature)

theorem negotiate_both {d c p n} (h : n ∈ negotiate d c p) :
    c.supportsFeature n = true ∧ p.supportsFeature n = true := by
  simp only [negotiate, FiveGLean.TS29500.mem_negotiate, List.mem_filter] at h
  exact ⟨h.1.2, h.2.2⟩

/-- A request of a feature operation announces the consumer's features. -/
def requestFeaturesOk (d : ApiDef) (op : String) (sf : Option SupportedFeatures)
    (consumerHasFeatures : Bool) : Bool :=
  !d.featureOps.contains op || !consumerHasFeatures || sf.isSome

/-- The mandatory features of an API must be supported. -/
def mandatoryOk (d : ApiDef) (sf : SupportedFeatures) : Bool :=
  d.features.all fun f => !f.2.2 || sf.supportsFeature f.1

/-- An implication "a party supporting feature `n` shall have capability `cap`". -/
def implies (sf : SupportedFeatures) (n : Nat) (cap : Bool) : Bool :=
  !sf.supportsFeature n || cap

/-- Feature negotiation of `Namf_Communication`: N1N2 operations. -/
@[req "REQ-29518-6.1.8-001" "REQ-29518-6.1.8-002" "REQ-29518-6.1.8-003" "REQ-29518-6.1.8-004"]
def commFeatureRequest := requestFeaturesOk communication

/-- Feature negotiation: subscriptions and UE context operations, AMF answer. -/
@[req "REQ-29518-6.1.8-005" "REQ-29518-6.1.8-006" "REQ-29518-6.1.8-007" "REQ-29518-6.1.8-008"]
def commNegotiate := negotiate communication

/-- Feature negotiation of `Namf_EventExposure`. -/
@[req "REQ-29518-6.2.8-001" "REQ-29518-6.2.8-002" "REQ-29518-6.2.8-003"]
def evtsNegotiate := negotiate eventExposure

/-- Feature negotiation of `Namf_MT`. -/
@[req "REQ-29518-6.3.8-001" "REQ-29518-6.3.8-002" "REQ-29518-6.3.8-003" "REQ-29518-6.3.8-004"]
def mtFeatureRequest := requestFeaturesOk mt

/-- Feature negotiation of `Namf_MT`, AMF answer. -/
@[req "REQ-29518-6.3.8-005" "REQ-29518-6.3.8-006"]
def mtNegotiate := negotiate mt

/-- Feature negotiation of `Namf_Location`. -/
@[req "REQ-29518-6.4.8-001" "REQ-29518-6.4.8-002" "REQ-29518-6.4.8-003" "REQ-29518-6.4.8-004"]
def locFeatureRequest := requestFeaturesOk location

/-- Feature negotiation of `Namf_Location`, AMF answer. -/
@[req "REQ-29518-6.4.8-005" "REQ-29518-6.4.8-006"]
def locNegotiate := negotiate location

/-- Features are negotiated as in TS 29.500 clause 6.6. -/
@[req "REQ-29518-6.5.8-001"]
def mbsBcNegotiate := negotiate mbsBroadcast

/-- Feature negotiation of `Namf_MBSCommunication`. -/
@[req "REQ-29518-6.6.8-001" "REQ-29518-6.6.8-002" "REQ-29518-6.6.8-003" "REQ-29518-6.6.8-004"]
def mbsCommNegotiate := negotiate mbsCommunication

/-- `Namf_AIoT` features use the TS 29.500 mechanism. -/
@[req "REQ-29518-6.6.10-045"]
def aiotNegotiate := negotiate aiot

/-- DTSSA: the AMF supports the specific SMF service area procedures. -/
@[req "REQ-29518-6.1.8-009"]
def dtssaOk (sf : SupportedFeatures) (smfServiceAreaProcedures : Bool) : Bool := implies sf 1 smfServiceAreaProcedures

/-- ES3XX: the consumer handles 307/308 for every `Namf_Communication` operation. -/
@[req "REQ-29518-6.1.8-010"]
def commRedirectOk (sf : SupportedFeatures) (handles307And308 : Bool) : Bool := implies sf 7 handles307And308

/-- UAV: the AMF performs the UUAA-MM procedure. -/
@[req "REQ-29518-6.1.8-011"]
def uavOk (sf : SupportedFeatures) (performsUuaaMm : Bool) : Bool := implies sf 10 performsUuaaMm

/-- 3GA-N3GA-HO: the N2 release request sets `targetAccess` to the old access. -/
@[req "REQ-29518-6.1.8-012"]
def handoverOk (sf : SupportedFeatures) (setsTargetAccessOnRelease : Bool) : Bool := implies sf 13 setsTargetAccessOnRelease

/-- RACS: the source AMF may omit UE radio capability during inter-AMF mobility. -/
@[req "REQ-29518-6.1.8-013"]
def racsOk (sf : SupportedFeatures) (mayOmitRadioCapability : Bool) : Bool := implies sf 16 mayOmitRadioCapability

/-- AoV-En: the SMF may use TAI range lists if the AMF supports it. -/
@[req "REQ-29518-6.1.8-014"]
def aovOk (sf : SupportedFeatures) (mayUseTaiRanges : Bool) : Bool := implies sf 19 mayUseTaiRanges

/-- ASUC: analytics subscriptions move with the UE context. -/
@[req "REQ-29518-6.1.8-015"]
def asucOk (sf : SupportedFeatures) (transfersAnalyticsSubs : Bool) : Bool := implies sf 20 transfersAnalyticsSubs

/-- SliceUsageCtrl: Network Slice Usage Control. -/
@[req "REQ-29518-6.1.8-016"]
def sliceUsageOk (sf : SupportedFeatures) (supportsSliceUsageControl : Bool) : Bool := implies sf 21 supportsSliceUsageControl

/-- ProSe_Multihop: indications of multi-hop relay authorization. -/
@[req "REQ-29518-6.1.8-017"]
def multihopOk (sf : SupportedFeatures) (indicatesMultihopStatus : Bool) : Bool := implies sf 22 indicatesMultihopStatus

/-- Multi-hop ProSe requires the ProSe feature (number 9). -/
@[req "REQ-29518-6.1.8-018"]
def multihopNeedsProSe (sf : SupportedFeatures) : Bool :=
  !sf.supportsFeature 22 || sf.supportsFeature 9

/-- ENA: the TS 23.288 procedures. -/
@[req "REQ-29518-6.2.8-004"]
def enaOk (sf : SupportedFeatures) (supportsTs23288 : Bool) : Bool := implies sf 1 supportsTs23288

/-- APRA: PRA Set reports with additional PRA IDs. -/
@[req "REQ-29518-6.2.8-005"]
def apraOk (sf : SupportedFeatures) (reportsPraSetAndPraIds : Bool) : Bool := implies sf 2 reportsPraSetAndPraIds

/-- APRA: the consumer accepts additional PRA IDs. -/
@[req "REQ-29518-6.2.8-006"]
def apraConsumerOk (sf : SupportedFeatures) (acceptsAdditionalPraId : Bool) : Bool := implies sf 2 acceptsAdditionalPraId

/-- ESSYNC: event subscription synchronization (clause 5.3.2.4.2). -/
@[req "REQ-29518-6.2.8-007"]
def essyncOk (sf : SupportedFeatures) (supportsSubscriptionSync : Bool) : Bool := implies sf 3 supportsSubscriptionSync

/-- ES3XX: the consumer handles 307/308. -/
@[req "REQ-29518-6.2.8-008"]
def evtsRedirectOk (sf : SupportedFeatures) (handles307And308 : Bool) : Bool := implies sf 4 handles307And308

/-- IERSR: immediate reports in the creation response. -/
@[req "REQ-29518-6.2.8-009"]
def iersrOk (sf : SupportedFeatures) (handlesImmediateReports : Bool) : Bool := implies sf 5 handlesImmediateReports

/-- EneNA: enhanced analytics. -/
@[req "REQ-29518-6.2.8-010"]
def eneNaOk (sf : SupportedFeatures) (supportsEnhancedTs23288 : Bool) : Bool := implies sf 6 supportsEnhancedTs23288

/-- DGEM: group members may be added and removed. -/
@[req "REQ-29518-6.2.8-011"]
def dgemOk (sf : SupportedFeatures) (allowsGroupMemberChanges : Bool) : Bool := implies sf 7 allowsGroupMemberChanges

/-- UARF: `ueInAreaFilter` is applied. -/
@[req "REQ-29518-6.2.8-012"]
def uarfOk (sf : SupportedFeatures) (appliesUeInAreaFilter : Bool) : Bool := implies sf 8 appliesUeInAreaFilter

/-- STEN: termination notifications. -/
@[req "REQ-29518-6.2.8-013"]
def stenOk (sf : SupportedFeatures) (notifiesTermination : Bool) : Bool := implies sf 10 notifiesTermination

/-- ENAPH3: muting exception instructions. -/
@[req "REQ-29518-6.2.8-014"]
def enaph3Ok (sf : SupportedFeatures) (handlesMutingExceptions : Bool) : Bool := implies sf 11 handlesMutingExceptions

/-- AOIEF: adjustable AoI and per SUPI/group/slice filtering. -/
@[req "REQ-29518-6.2.8-015" "REQ-29518-6.2.8-016" "REQ-29518-6.2.8-017"]
def aoiefOk (sf : SupportedFeatures) (supportsAoiFilters : Bool) : Bool := implies sf 12 supportsAoiFilters

/-- SAR: inside/outside slice service area indication. -/
@[req "REQ-29518-6.2.8-018"]
def sarOk (sf : SupportedFeatures) (reportsSliceServiceArea : Bool) : Bool := implies sf 13 reportsSliceServiceArea

/-- ASETSUB: AMF set level bulk subscriptions. -/
@[req "REQ-29518-6.2.8-019"]
def asetSubOk (sf : SupportedFeatures) (supportsAmfSetBulk : Bool) : Bool := implies sf 14 supportsAmfSetBulk

/-- OBGAD: LMF subscription to UE presence counts. -/
@[req "REQ-29518-6.2.8-020"]
def obgadOk (sf : SupportedFeatures) (supportsLmfUeCounting : Bool) : Bool := implies sf 15 supportsLmfUeCounting

/-- AIML_CN: UE positioning capabilities are provided. -/
@[req "REQ-29518-6.2.8-021"]
def aimlOk (sf : SupportedFeatures) (sendsPositioningCapabilities : Bool) : Bool := implies sf 16 sendsPositioningCapabilities

/-- ES3XX in `Namf_MT`. -/
@[req "REQ-29518-6.3.8-007"]
def mtRedirectOk (sf : SupportedFeatures) (handles : Bool) : Bool := implies sf 1 handles

/-- GRCAP: `EnableGroupReachability` and `UEReachabilityInfoNotify`. -/
@[req "REQ-29518-6.3.8-008"]
def grcapOk (sf : SupportedFeatures) (groupReachability : Bool) : Bool :=
  implies sf 2 groupReachability

/-- ES3XX in `Namf_Location`. -/
@[req "REQ-29518-6.4.8-007"]
def locRedirectOk (sf : SupportedFeatures) (handles : Bool) : Bool := implies sf 1 handles

/-- POSGPSI: positioning information retrievable by GPSI. -/
@[req "REQ-29518-6.4.8-008"]
def posGpsiOk (sf : SupportedFeatures) (byGpsi : Bool) : Bool := implies sf 4 byGpsi

/-- RAN-ID-LIST: NG-RAN node ID lists and failure notifications. -/
@[req "REQ-29518-6.6.8-005"]
def ranIdListOk (sf : SupportedFeatures) (listAndFailureNotify : Bool) : Bool :=
  implies sf 1 listAndFailureNotify

/-! ## OAuth2 and redirection (clauses 6.x.9, 6.x.10) -/

/-- A request is admitted if OAuth2 is not used or it carries a token obtained
from the NRF for this API (scope `api`). -/
def authorized (oauth2Used : Bool) (tokenScopes : Option (List String)) (d : ApiDef) : Bool :=
  !oauth2Used || (tokenScopes.map (·.contains d.apiName)).getD false

theorem needs_token (d : ApiDef) : authorized true none d = false := rfl

/-- OAuth2 client credentials for `communication`. -/
@[req "REQ-29518-6.1.9-001" "REQ-29518-6.1.9-002"]
def authorized_communication (used : Bool) (t : Option (List String)) : Bool :=
  authorized used t communication

/-- OAuth2 client credentials for `eventExposure`. -/
@[req "REQ-29518-6.2.9-001" "REQ-29518-6.2.9-002"]
def authorized_eventExposure (used : Bool) (t : Option (List String)) : Bool :=
  authorized used t eventExposure

/-- OAuth2 client credentials for `mt`. -/
@[req "REQ-29518-6.3.9-001" "REQ-29518-6.3.9-002"]
def authorized_mt (used : Bool) (t : Option (List String)) : Bool :=
  authorized used t mt

/-- OAuth2 client credentials for `location`. -/
@[req "REQ-29518-6.4.9-001" "REQ-29518-6.4.9-002"]
def authorized_location (used : Bool) (t : Option (List String)) : Bool :=
  authorized used t location

/-- OAuth2 client credentials for `mbsBroadcast`. -/
@[req "REQ-29518-6.5.9-001" "REQ-29518-6.5.9-002"]
def authorized_mbsBroadcast (used : Bool) (t : Option (List String)) : Bool :=
  authorized used t mbsBroadcast

/-- OAuth2 client credentials for `mbsCommunication`. -/
@[req "REQ-29518-6.6.9-001" "REQ-29518-6.6.9-002"]
def authorized_mbsCommunication (used : Bool) (t : Option (List String)) : Bool :=
  authorized used t mbsCommunication

/-- OAuth2 for `Namf_AIoT`. -/
@[req "REQ-29518-6.6.10-046" "REQ-29518-6.6.10-047"]
def authorized_aiot (used : Bool) (t : Option (List String)) : Bool := authorized used t aiot

/-- A redirect response: 307 or 308, with the target NF instance in
`3gpp-Sbi-Target-Nf-Id` when the new AMF belongs to the same AMF set. -/
structure Redirect where
  status : Nat
  sameSetOtherAmf : Bool
  targetNfId : Option String
  deriving DecidableEq, Repr

def redirectOk (r : Redirect) : Bool :=
  (r.status == 307 || r.status == 308) && (!r.sameSetOtherAmf || r.targetNfId.isSome)

/-- Redirection of `Namf_Communication` requests within an AMF set. -/
@[req "REQ-29518-6.1.10-001" "REQ-29518-6.1.10-002"]
def redirectOkCommunication : Redirect → Bool := redirectOk

/-- Redirection of `Namf_EventExposure` requests within an AMF set. -/
@[req "REQ-29518-6.2.10-001" "REQ-29518-6.2.10-002"]
def redirectOkEventExposure : Redirect → Bool := redirectOk

/-- Redirection of `Namf_Mt` requests within an AMF set. -/
@[req "REQ-29518-6.3.10-001" "REQ-29518-6.3.10-002"]
def redirectOkMt : Redirect → Bool := redirectOk

/-- Redirection of `Namf_Location` requests within an AMF set. -/
@[req "REQ-29518-6.4.10-001" "REQ-29518-6.4.10-002"]
def redirectOkLocation : Redirect → Bool := redirectOk

/-- Redirection of `Namf_MbsBroadcast` requests within an AMF set. -/
@[req "REQ-29518-6.5.10-001" "REQ-29518-6.5.10-002"]
def redirectOkMbsBroadcast : Redirect → Bool := redirectOk

/-- Redirection of `Namf_MbsCommunication` requests within an AMF set. -/
@[req "REQ-29518-6.6.10-001" "REQ-29518-6.6.10-002"]
def redirectOkMbsCommunication : Redirect → Bool := redirectOk

/-- Redirection of `Namf_AIoT` requests. -/
@[req "REQ-29518-6.6.10-048" "REQ-29518-6.6.10-049"]
def redirectOkAiot : Redirect → Bool := redirectOk

/-- `Namf_AIoT` uses HTTP/2, JSON and Problem Details. -/
@[req "REQ-29518-6.6.10-010" "REQ-29518-6.6.10-012" "REQ-29518-6.6.10-013" "REQ-29518-6.6.10-014"]
def aiotContentTypes : List ContentType := [.json, .problemJson]

/-- Mandatory 3GPP custom headers of TS 29.500 clause 5.2.3.2 are supported. -/
@[req "REQ-29518-6.6.10-017"]
def aiotCustomHeadersOk (mandatorySupported : Bool) : Bool := mandatorySupported

/-- HTTP/2 binding of `Namf_MT`. -/
@[req "REQ-29518-6.3.2.1-001" "REQ-29518-6.3.2.1-002"]
def httpOkMt : HttpBinding → Bool := httpOk

/-- OpenAPI compliance of `Namf_MT` bodies and standard headers. -/
@[req "REQ-29518-6.3.2.1-003" "REQ-29518-6.3.2.2.1-001"]
def bodiesOkMt (matchesOpenApi standardHeaders : Bool) : Bool :=
  matchesOpenApi && standardHeaders

/-- Content types supported by `Namf_MT`. -/
@[req "REQ-29518-6.3.2.2.2-001" "REQ-29518-6.3.2.2.2-002" "REQ-29518-6.3.2.2.2-003" "REQ-29518-6.3.2.2.2-004"]
theorem content_typesMt (e p : Bool) :
    bodyContentType e p = .problemJson ↔ e = true := by
  cases e <;> cases p <;> simp [bodyContentType]

/-- The common application errors also apply to `communication`. -/
@[req "REQ-29518-6.1.7.3-001"]
theorem communication_common_errors (e : ErrorCauseEntry) (h : e ∈ serverErrorTable) :
    e ∈ errorTable communication := List.mem_append_left _ h

/-- The common application errors also apply to `eventExposure`. -/
@[req "REQ-29518-6.2.7.3-001"]
theorem eventExposure_common_errors (e : ErrorCauseEntry) (h : e ∈ serverErrorTable) :
    e ∈ errorTable eventExposure := List.mem_append_left _ h

/-- The common application errors also apply to `mt`. -/
@[req "REQ-29518-6.3.7.3-001"]
theorem mt_common_errors (e : ErrorCauseEntry) (h : e ∈ serverErrorTable) :
    e ∈ errorTable mt := List.mem_append_left _ h

/-- The common application errors also apply to `location`. -/
@[req "REQ-29518-6.4.7.3-001"]
theorem location_common_errors (e : ErrorCauseEntry) (h : e ∈ serverErrorTable) :
    e ∈ errorTable location := List.mem_append_left _ h

/-- The common application errors also apply to `mbsBroadcast`. -/
@[req "REQ-29518-6.5.7.3-001"]
theorem mbsBroadcast_common_errors (e : ErrorCauseEntry) (h : e ∈ serverErrorTable) :
    e ∈ errorTable mbsBroadcast := List.mem_append_left _ h

/-- The common application errors also apply to `mbsCommunication`. -/
@[req "REQ-29518-6.6.7.3-001"]
theorem mbsCommunication_common_errors (e : ErrorCauseEntry) (h : e ∈ serverErrorTable) :
    e ∈ errorTable mbsCommunication := List.mem_append_left _ h

/-- An I-SMF or V-SMF change asks for SM context relocation (403). -/
@[req "REQ-29518-6.1.7.3-002"]
theorem smContextRelocation_cause :
    causeOk communication 403 "SM_CONTEXT_RELOCATION_REQUIRED" = true := by decide

end FiveGLean.TS29518.Api
