/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Http
import FiveGLean.TS29571.Generic

/-!
# TS 29.500: HTTP status codes on SBI (clause 5.2.7)

Computable model of HTTP status code usage on the 5GC Service-Based Interface:

* Status code classes (`StatusClass`, 1xx through 5xx) and support levels
  (`SupportLevel`: `mandatory` / `M`, `serviceSpecific` / `SS`, `notApplicable` / `N/A`);
* Table 5.2.7.1-1 (`sbiStatusTable`): all 30 HTTP status codes and their support
  level for each of the 6 HTTP methods (`DELETE`, `GET`, `PATCH`, `POST`, `PUT`, `OPTIONS`);
* Table 5.2.7.2-1 (`serverErrorTable`): all 35 common protocol and application
  error cause codes with their mapped HTTP status code;
* Table 5.2.7.4-1 (`scpSeppErrorTable`): all 33 SCP/SEPP-generated error cause codes;
* Table 5.2.7.4-2 (`scpSeppRedirectTable`): the 3 SCP/SEPP redirect cause codes;
* `ProblemDetails` and `PatchResult` records;
* Computable checkers for NF as HTTP Server (`checkServerResponse`,
  `decideServerRejection`, `checkServerPatch`, `handleServerUnknownIes`),
  NF as HTTP Client (`classifyClientAction`, `checkClientResponse`,
  `handleClientUnknownIes`), and SCP/SEPP (`checkScpSeppRequest`,
  `checkScpSeppForward`, `checkScpSeppResponse`, `fallbackStatus`);
* Decidable consistency proofs on every table (no duplicate codes or causes,
  all status codes in 100..599, valid class mappings, mandatory error handling).
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-! ## Status classes and support levels (clause 5.2.7.1) -/

/-- HTTP status code class (RFC 9110 clause 15). -/
inductive StatusClass where
  | informational
  | successful
  | redirection
  | clientError
  | serverError
  deriving DecidableEq, Repr

/-- Classify a numeric HTTP status code into 1xx..5xx, or `none` if out of range. -/
def statusClassOf (code : Nat) : Option StatusClass :=
  if 100 ≤ code ∧ code < 200 then some .informational
  else if 200 ≤ code ∧ code < 300 then some .successful
  else if 300 ≤ code ∧ code < 400 then some .redirection
  else if 400 ≤ code ∧ code < 500 then some .clientError
  else if 500 ≤ code ∧ code < 600 then some .serverError
  else none

/-- Whether a numeric HTTP status code is in the valid HTTP range 100..599. -/
def isValidStatusCode (code : Nat) : Bool :=
  (statusClassOf code).isSome

/-- Whether a numeric HTTP status code is a 4xx or 5xx error code. -/
def isErrorStatusCode (code : Nat) : Bool :=
  400 ≤ code && code < 600

/-- Canonical `x00` status code for a class (RFC 9110 clause 15). -/
def StatusClass.baseCode : StatusClass → Nat
  | .informational => 100
  | .successful => 200
  | .redirection => 300
  | .clientError => 400
  | .serverError => 500

/-- Support level assigned to an `(HTTP status code, HTTP method)` pair in Table 5.2.7.1-1. -/
inductive SupportLevel where
  /-- Mandatory (`M`): all 3GPP NFs shall support processing this code for the method. -/
  | mandatory
  /-- Service specific (`SS`): requirement depends on the specific API definition. -/
  | serviceSpecific
  /-- Not applicable (`N/A`): shall not be used for this method within 3GPP NFs. -/
  | notApplicable
  deriving DecidableEq, Repr

/-- Per-method support levels for one row of Table 5.2.7.1-1. -/
structure MethodSupport where
  delete : SupportLevel
  get : SupportLevel
  patch : SupportLevel
  post : SupportLevel
  put : SupportLevel
  options : SupportLevel
  deriving DecidableEq, Repr

/-- Look up the support level for an HTTP method in a `MethodSupport` row. -/
def MethodSupport.forMethod (ms : MethodSupport) : HttpMethod → SupportLevel
  | .delete => ms.delete
  | .get => ms.get
  | .patch => ms.patch
  | .post => ms.post
  | .put => ms.put
  | .options => ms.options

/-- One row of Table 5.2.7.1-1. -/
structure StatusCodeEntry where
  /-- Numeric HTTP status code (`:status` pseudo-header). -/
  code : Nat
  /-- Short standard reason phrase. -/
  reason : String
  /-- Per-method support levels. -/
  support : MethodSupport
  deriving DecidableEq, Repr

private def allM : MethodSupport :=
  { delete := .mandatory, get := .mandatory, patch := .mandatory,
    post := .mandatory, put := .mandatory, options := .mandatory }

private def allSS : MethodSupport :=
  { delete := .serviceSpecific, get := .serviceSpecific, patch := .serviceSpecific,
    post := .serviceSpecific, put := .serviceSpecific, options := .serviceSpecific }

private def allNA : MethodSupport :=
  { delete := .notApplicable, get := .notApplicable, patch := .notApplicable,
    post := .notApplicable, put := .notApplicable, options := .notApplicable }

private def bodyMethodM : MethodSupport :=
  { delete := .notApplicable, get := .notApplicable, patch := .mandatory,
    post := .mandatory, put := .mandatory, options := .serviceSpecific }

/-- Table 5.2.7.1-1: HTTP status codes supported on SBI per HTTP method (30 rows). -/
def sbiStatusTable : List StatusCodeEntry :=
  [ { code := 100, reason := "Continue", support := allNA }
  , { code := 200, reason := "OK",
      support := { delete := .serviceSpecific, get := .mandatory, patch := .serviceSpecific,
                   post := .serviceSpecific, put := .serviceSpecific, options := .mandatory } }
  , { code := 201, reason := "Created",
      support := { delete := .notApplicable, get := .notApplicable, patch := .notApplicable,
                   post := .serviceSpecific, put := .serviceSpecific, options := .notApplicable } }
  , { code := 202, reason := "Accepted",
      support := { delete := .serviceSpecific, get := .notApplicable, patch := .serviceSpecific,
                   post := .serviceSpecific, put := .serviceSpecific, options := .notApplicable } }
  , { code := 204, reason := "No Content",
      support := { delete := .mandatory, get := .notApplicable, patch := .serviceSpecific,
                   post := .serviceSpecific, put := .serviceSpecific, options := .serviceSpecific } }
  , { code := 300, reason := "Multiple Choices", support := allNA }
  , { code := 303, reason := "See Other",
      support := { delete := .serviceSpecific, get := .serviceSpecific, patch := .notApplicable,
                   post := .serviceSpecific, put := .serviceSpecific, options := .notApplicable } }
  , { code := 307, reason := "Temporary Redirect", support := allSS }
  , { code := 308, reason := "Permanent Redirect", support := allSS }
  , { code := 400, reason := "Bad Request", support := allM }
  , { code := 401, reason := "Unauthorized", support := allM }
  , { code := 403, reason := "Forbidden", support := allM }
  , { code := 404, reason := "Not Found", support := allM }
  , { code := 405, reason := "Method Not Allowed", support := allSS }
  , { code := 406, reason := "Not Acceptable",
      support := { delete := .notApplicable, get := .mandatory, patch := .notApplicable,
                   post := .notApplicable, put := .notApplicable, options := .serviceSpecific } }
  , { code := 408, reason := "Request Timeout", support := allSS }
  , { code := 409, reason := "Conflict",
      support := { delete := .notApplicable, get := .serviceSpecific, patch := .serviceSpecific,
                   post := .serviceSpecific, put := .serviceSpecific, options := .notApplicable } }
  , { code := 410, reason := "Gone", support := allSS }
  , { code := 411, reason := "Length Required", support := bodyMethodM }
  , { code := 412, reason := "Precondition Failed",
      support := { delete := .serviceSpecific, get := .serviceSpecific, patch := .serviceSpecific,
                   post := .serviceSpecific, put := .serviceSpecific, options := .notApplicable } }
  , { code := 413, reason := "Content Too Large", support := bodyMethodM }
  , { code := 414, reason := "URI Too Long",
      support := { delete := .notApplicable, get := .serviceSpecific, patch := .notApplicable,
                   post := .notApplicable, put := .serviceSpecific, options := .notApplicable } }
  , { code := 415, reason := "Unsupported Media Type", support := bodyMethodM }
  , { code := 422, reason := "Unprocessable Entity",
      support := { delete := .notApplicable, get := .notApplicable, patch := .serviceSpecific,
                   post := .notApplicable, put := .notApplicable, options := .notApplicable } }
  , { code := 429, reason := "Too Many Requests", support := allM }
  , { code := 500, reason := "Internal Server Error", support := allM }
  , { code := 501, reason := "Not Implemented", support := allSS }
  , { code := 502, reason := "Bad Gateway", support := allM }
  , { code := 503, reason := "Service Unavailable", support := allM }
  , { code := 504, reason := "Gateway Timeout", support := allSS }
  ]

/-- Look up a status code entry in Table 5.2.7.1-1. -/
def lookupStatusEntry (code : Nat) : Option StatusCodeEntry :=
  sbiStatusTable.find? (fun e => e.code == code)

/-- Look up the support level for `(code, method)` in Table 5.2.7.1-1. -/
def statusSupportFor (code : Nat) (method : HttpMethod) : Option SupportLevel :=
  (lookupStatusEntry code).map (fun e => e.support.forMethod method)

/-- Whether `(code, method)` is forbidden (`N/A`) by Table 5.2.7.1-1. -/
@[req "REQ-29500-5.2.7.1-007"]
def isStatusForbiddenForMethod (code : Nat) (method : HttpMethod) : Bool :=
  statusSupportFor code method == some .notApplicable

/-- Whether an NF shall support receiving `(code, method)` (marked `M` in Table 5.2.7.1-1). -/
@[req "REQ-29500-5.2.7.1-003" "REQ-29500-5.2.7.1-004" "REQ-29500-5.2.7.1-001"]
def isStatusMandatoryForMethod (code : Nat) (method : HttpMethod) : Bool :=
  statusSupportFor code method == some .mandatory

/-- Whether `code` is listed in Table 5.2.7.1-1 and allowed (not `N/A`) for `method`. -/
def isStatusAllowedForMethod (code : Nat) (method : HttpMethod) : Bool :=
  match statusSupportFor code method with
  | some .mandatory => true
  | some .serviceSpecific => true
  | _ => false

/-- All 3xx/4xx/5xx status codes listed in Table 5.2.7.1-1. -/
def sbiErrorOrRedirectCodes : List Nat :=
  (sbiStatusTable.filter (fun e => e.code ≥ 300)).map (·.code)

/-! ## ProblemDetails and PatchResult data structures -/

/-- The `ProblemDetails` JSON error object (RFC 9457), the common type of TS 29.571. -/
abbrev ProblemDetails := FiveGLean.TS29571.ProblemDetails

/-- The `PatchResult` JSON object reporting PATCH execution, the common type of TS 29.571. -/
abbrev PatchResult := FiveGLean.TS29571.PatchResult

/-- The report item of a discarded modification of a top level attribute, with its JSON
pointer (RFC 6901). -/
def discardedReportItem (name : String) : FiveGLean.TS29571.ReportItem :=
  { path := "/" ++ (name.replace "~" "~0").replace "/" "~1" }

/-! ## Common error tables (Tables 5.2.7.2-1, 5.2.7.4-1, 5.2.7.4-2) -/

/-- One row of an SBI protocol/application error table. -/
structure ErrorCauseEntry where
  /-- Cause string placed in `ProblemDetails.cause`. -/
  cause : String
  /-- HTTP status code paired with this cause. -/
  statusCode : Nat
  /-- Whether `ProblemDetails.invalidParams` is expected (Table NOTE 1). -/
  requiresInvalidParams : Bool := false
  /-- Whether the cause signals overload risk or congestion. -/
  isOverloadRelated : Bool := false
  /-- Whether the cause signals unavailability allowing re-selection. -/
  isFailoverRelated : Bool := false
  deriving DecidableEq, Repr

/-- One row of Table 5.2.7.4-2 (SCP/SEPP redirect causes). -/
structure RedirectCauseEntry where
  /-- Redirect cause token placed in `ProblemDetails.cause`. -/
  cause : String
  /-- HTTP redirect status codes associated with the cause. -/
  statusCodes : List Nat
  deriving DecidableEq, Repr

/-- Table 5.2.7.2-1: Common protocol and application errors generated by an HTTP server (35 rows). -/
def serverErrorTable : List ErrorCauseEntry :=
  [ { cause := "INVALID_API", statusCode := 400 }
  , { cause := "INVALID_MSG_FORMAT", statusCode := 400 }
  , { cause := "INVALID_QUERY_PARAM", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_QUERY_PARAM_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "OPTIONAL_QUERY_PARAM_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_QUERY_PARAM_MISSING", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_IE_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "OPTIONAL_IE_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_IE_MISSING", statusCode := 400, requiresInvalidParams := true }
  , { cause := "UNSPECIFIED_MSG_FAILURE", statusCode := 400 }
  , { cause := "ACCESS_TOKEN_CLAIM_MISSING", statusCode := 401 }
  , { cause := "RESOURCE_CONTEXT_NOT_FOUND", statusCode := 400 }
  , { cause := "ACCESS_TOKEN_CLAIM_MISMATCH", statusCode := 403 }
  , { cause := "CCA_VERIFICATION_FAILURE", statusCode := 403 }
  , { cause := "SOURCE_NF_CCA_VERIFICATION_FAILURE", statusCode := 403 }
  , { cause := "TOKEN_CCA_MISMATCH", statusCode := 403 }
  , { cause := "TOKEN_SOURCE_NF_CCA_MISMATCH", statusCode := 403 }
  , { cause := "MODIFICATION_NOT_ALLOWED", statusCode := 403 }
  , { cause := "MISSING_PARAMETER", statusCode := 403, requiresInvalidParams := true }
  , { cause := "SUBSCRIPTION_NOT_FOUND", statusCode := 404 }
  , { cause := "RESOURCE_URI_STRUCTURE_NOT_FOUND", statusCode := 404 }
  , { cause := "INCORRECT_LENGTH", statusCode := 411 }
  , { cause := "MAX_JSON_SIZE_EXCEEDED", statusCode := 413 }
  , { cause := "NF_CONGESTION_RISK", statusCode := 429, isOverloadRelated := true }
  , { cause := "NF_SERVICE_CONGESTION_RISK", statusCode := 429, isOverloadRelated := true }
  , { cause := "INSUFFICIENT_RESOURCES", statusCode := 500 }
  , { cause := "UNSPECIFIED_NF_FAILURE", statusCode := 500 }
  , { cause := "SYSTEM_FAILURE", statusCode := 500 }
  , { cause := "NF_FAILOVER", statusCode := 500, isFailoverRelated := true }
  , { cause := "NF_SERVICE_FAILOVER", statusCode := 500, isFailoverRelated := true }
  , { cause := "INBOUND_SERVER_ERROR", statusCode := 502 }
  , { cause := "NF_CONGESTION", statusCode := 503, isOverloadRelated := true }
  , { cause := "NF_SERVICE_CONGESTION", statusCode := 503, isOverloadRelated := true }
  , { cause := "TARGET_NF_NOT_REACHABLE", statusCode := 504 }
  , { cause := "TIMED_OUT_REQUEST", statusCode := 504 }
  ]

/-- Table 5.2.7.4-1: Protocol and application errors generated by an SCP or SEPP (33 rows). -/
def scpSeppErrorTable : List ErrorCauseEntry :=
  [ { cause := "INVALID_API", statusCode := 400 }
  , { cause := "INVALID_MSG_FORMAT", statusCode := 400 }
  , { cause := "INVALID_QUERY_PARAM", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_QUERY_PARAM_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "OPTIONAL_QUERY_PARAM_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_QUERY_PARAM_MISSING", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_IE_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "OPTIONAL_IE_INCORRECT", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MANDATORY_IE_MISSING", statusCode := 400, requiresInvalidParams := true }
  , { cause := "UNSPECIFIED_MSG_FAILURE", statusCode := 400 }
  , { cause := "NF_DISCOVERY_FAILURE", statusCode := 400 }
  , { cause := "INVALID_DISCOVERY_PARAM", statusCode := 400, requiresInvalidParams := true }
  , { cause := "MSG_LOOP_DETECTED", statusCode := 400 }
  , { cause := "MISSING_ACCESS_TOKEN_INFO", statusCode := 400 }
  , { cause := "ACCESS_TOKEN_DENIED", statusCode := 403 }
  , { cause := "PLMNID_MISMATCH", statusCode := 403 }
  , { cause := "REQUESTED_PURPOSE_NOT_ALLOWED", statusCode := 403 }
  , { cause := "ORIGINATING_NETWORK_ID_MISMATCH", statusCode := 403 }
  , { cause := "INCORRECT_LENGTH", statusCode := 411 }
  , { cause := "MAX_JSON_SIZE_EXCEEDED", statusCode := 413 }
  , { cause := "NF_CONGESTION_RISK", statusCode := 429, isOverloadRelated := true }
  , { cause := "INSUFFICIENT_RESOURCES", statusCode := 500 }
  , { cause := "UNSPECIFIED_NF_FAILURE", statusCode := 500 }
  , { cause := "SYSTEM_FAILURE", statusCode := 500 }
  , { cause := "NF_FAILOVER", statusCode := 500, isFailoverRelated := true }
  , { cause := "NF_SERVICE_FAILOVER", statusCode := 500, isFailoverRelated := true }
  , { cause := "MAX_SCP_HOPS_REACHED", statusCode := 502 }
  , { cause := "NF_DISCOVERY_ERROR", statusCode := 502 }
  , { cause := "NF_CONGESTION", statusCode := 503, isOverloadRelated := true }
  , { cause := "TIMED_OUT_REQUEST", statusCode := 504 }
  , { cause := "TARGET_NF_NOT_REACHABLE", statusCode := 504 }
  , { cause := "NRF_NOT_REACHABLE", statusCode := 504 }
  , { cause := "TARGET_PLMN_NOT_REACHABLE", statusCode := 504 }
  ]

/-- Table 5.2.7.4-2: Redirect responses generated by an SCP or SEPP (3 rows). -/
def scpSeppRedirectTable : List RedirectCauseEntry :=
  [ { cause := "SCP_REDIRECTION", statusCodes := [307, 308] }
  , { cause := "SEPP_REDIRECTION", statusCodes := [307, 308] }
  , { cause := "SEPP_REDIRECTION_WITH_DISCOVERY", statusCodes := [307, 308] }
  ]

/-- Look up an error cause in Table 5.2.7.2-1. -/
def lookupServerError (cause : String) : Option ErrorCauseEntry :=
  serverErrorTable.find? (fun e => e.cause == cause)

/-- Look up an error cause in Table 5.2.7.4-1. -/
def lookupScpSeppError (cause : String) : Option ErrorCauseEntry :=
  scpSeppErrorTable.find? (fun e => e.cause == cause)

/-- Look up a redirect cause in Table 5.2.7.4-2. -/
def lookupScpSeppRedirect (cause : String) : Option RedirectCauseEntry :=
  scpSeppRedirectTable.find? (fun e => e.cause == cause)

/-- Side responsible for an error when no more specific SBI code applies. -/
inductive ErrorSide where
  | client
  | server
  deriving DecidableEq, Repr

/-- Default fallback status code when no matching code exists in the applicable table
(clauses 5.2.7.2 and 5.2.7.4): 400 for client-side errors, 500 for server-side errors. -/
@[req "REQ-29500-5.2.7.2-011" "REQ-29500-5.2.7.4-008"]
def fallbackStatus (mappedCode : Option Nat) (side : ErrorSide) : Nat :=
  match mappedCode with
  | some c =>
    if (lookupStatusEntry c).isSome then c
    else match side with
      | .client => 400
      | .server => 500
  | none =>
    match side with
    | .client => 400
    | .server => 500

/-! ## NF as HTTP Server rules (clause 5.2.7.2) -/

/-- Outcome of the server's pre-processing checks on an incoming HTTP request. -/
inductive ServerDecision where
  | accept
  | reject (status : Nat) (cause : Option String) (needsAllow : Bool := false)
      (needsLocation : Bool := false) (needsAcceptPatch : Bool := false)
  deriving DecidableEq, Repr

/-- Conditions observed by an NF acting as HTTP server when evaluating a request. -/
structure ServerRequestEval where
  /-- Whether the HTTP method is supported by any resource in this API. -/
  methodSupportedByApi : Bool := true
  /-- Whether the target resource exists. -/
  resourceExists : Bool := true
  /-- Whether the HTTP method is supported by the target resource. -/
  methodAllowedOnResource : Bool := true
  /-- Whether the request content exceeds the server's maximum processable size. -/
  contentTooLarge : Bool := false
  /-- Whether the request content format is unsupported. -/
  unsupportedMediaType : Bool := false
  /-- Whether the request is a PATCH rejected due to an unsupported patch document. -/
  unsupportedPatchDocument : Bool := false
  /-- Whether a POST creation request would produce an equivalent existing resource. -/
  postEquivalentResourceExists : Bool := false
  /-- Whether an IE or query parameter violates the OpenAPI schema. -/
  schemaNonCompliant : Bool := false
  deriving DecidableEq, Repr

/-- Check method availability and target resource existence (501 / 404 / 405+Allow). -/
@[req "REQ-29500-5.2.7.2-002" "REQ-29500-5.2.7.2-003"]
def decideServerMethodOrResource (ev : ServerRequestEval) : Option ServerDecision :=
  if !ev.methodSupportedByApi then some (.reject 501 none)
  else if !ev.resourceExists then some (.reject 404 none)
  else if !ev.methodAllowedOnResource then some (.reject 405 none (needsAllow := true))
  else none

/-- Check payload size and media type constraints (413 / 415+Accept-Patch). -/
@[req "REQ-29500-5.2.7.2-012" "REQ-29500-5.2.7.2-015"]
def decideServerPayloadError (ev : ServerRequestEval) : Option ServerDecision :=
  if ev.contentTooLarge then some (.reject 413 none)
  else if ev.unsupportedMediaType then
    some (.reject 415 none (needsAcceptPatch := ev.unsupportedPatchDocument))
  else none

/-- Check OpenAPI schema compliance and duplicate POST creation (400 / 303+Location). -/
@[req "REQ-29500-5.2.7.2-006"]
def decideServerSchemaOrDuplicate (ev : ServerRequestEval) : Option ServerDecision :=
  if ev.schemaNonCompliant then some (.reject 400 (some "INVALID_MSG_FORMAT"))
  else if ev.postEquivalentResourceExists then some (.reject 303 none (needsLocation := true))
  else none

/-- Compute the mandatory/recommended rejection status code for an NF HTTP server
according to clause 5.2.7.2. -/
def decideServerRejection (ev : ServerRequestEval) : ServerDecision :=
  match decideServerMethodOrResource ev with
  | some d => d
  | none =>
    match decideServerPayloadError ev with
    | some d => d
    | none =>
      match decideServerSchemaOrDuplicate ev with
      | some d => d
      | none => .accept

/-- Server policy for handling unknown IEs in a JSON request body (clause 5.2.7.2). -/
inductive UnknownIeAction where
  /-- Discard unknown IEs and process the rest of the message. -/
  | discardAndProcess
  /-- Keep the unknown IEs and process the rest of the message. -/
  | keepAndProcess
  /-- Reject or stop processing because the schema forbids additional IEs. -/
  | rejectSchemaViolation
  /-- The schema constrains the type of additional IEs: it decides, they are not discarded. -/
  | validateAgainstSchema
  deriving DecidableEq, Repr

/-- Determine how an NF server handles unknown JSON IEs in a request (clause 5.2.7.2). -/
@[req "REQ-29500-5.2.7.2-005"]
def handleServerUnknownIes (schemaProhibitsUnknown schemaConstrainsTypes discards : Bool) :
    UnknownIeAction :=
  if schemaProhibitsUnknown then .rejectSchemaViolation
  else if schemaConstrainsTypes then .validateAgainstSchema
  else if discards then .discardAndProcess
  else .keepAndProcess

/-- Forward-compatibility check: a sender may safely add a new optional IE (including
one with a new type) when the receiver follows clause 5.2.7.2 and does not reject
unknown IEs in its schema. -/
@[req "REQ-29500-5.2.7.3-009" "REQ-29500-5.2.7.3-010"]
def canSendNewOptionalIe (isOptional schemaProhibitsUnknown schemaConstrainsTypes : Bool) :
    Bool :=
  isOptional &&
    handleServerUnknownIes schemaProhibitsUnknown schemaConstrainsTypes true == .discardAndProcess

/-- Result of evaluating a PATCH request containing known and unknown attributes,
and optionally multiple patch document media types (clause 5.2.7.2). -/
structure PatchEvaluation where
  /-- Attributes whose modification instructions are implemented. -/
  applied : List String
  /-- Unknown attributes whose modification instructions are discarded. -/
  discarded : List String
  /-- Patch document media types retained for processing. -/
  retainedDocuments : List MediaType
  /-- Ignored unsupported patch document media types. -/
  ignoredDocuments : List MediaType
  /-- Optional `PatchResult` object when the server chooses to report execution details. -/
  patchResult : Option PatchResult
  deriving DecidableEq, Repr

/-- Apply the PATCH rules of clause 5.2.7.2:
* implement unknown attribute modifications only if explicitly specified by the API;
* otherwise implement known attributes and discard unknown ones;
* ignore an unsupported patch document when both Merge Patch and JSON Patch are supplied. -/
@[req "REQ-29500-5.2.7.2-007" "REQ-29500-5.2.7.2-008" "REQ-29500-5.2.7.2-009"
  "REQ-29500-5.2.7.2-014"]
def evalServerPatch (knownAttrs unknownAttrs : List String)
    (apiSpecifiesUnknown : Bool) (suppliedDocs supportedDocs : List MediaType)
    (includePatchResult : Bool := false) : PatchEvaluation :=
  let applied := if apiSpecifiesUnknown then knownAttrs ++ unknownAttrs else knownAttrs
  let discarded := if apiSpecifiesUnknown then [] else unknownAttrs
  let retained := suppliedDocs.filter (fun d => d.isPatchDocument && supportedDocs.contains d)
  let ignored := suppliedDocs.filter (fun d => d.isPatchDocument && !supportedDocs.contains d)
  -- the report lists the discarded modifications; it has at least one item
  let pr := if includePatchResult && !discarded.isEmpty then
    some { report := discarded.map discardedReportItem }
    else none
  { applied, discarded, retainedDocuments := retained, ignoredDocuments := ignored, patchResult := pr }

/-- Status-code violations detected on an HTTP response sent by an NF, SCP, or SEPP. -/
inductive StatusViolation where
  | statusOutOfRange (code : Nat)
  | statusNotAllowedForMethod (code : Nat) (method : HttpMethod)
  | missingProblemDetailsContentType (code : Nat)
  | missingProblemCause (code : Nat)
  | unknownScpSeppErrorCause (cause : String)
  | causeStatusMismatch (cause : String) (expected actual : Nat)
  | missingAllowOn405
  | missingLocationOn303
  | missingAcceptPatchOn415
  | invalidAcceptPatchValue (value : String)
  | missingLocationOnRedirect (code : Nat)
  | invalidRedirectCause (cause : String)
  | clientMustStopOnSchemaError
  deriving DecidableEq, Repr

/-- Whether an `Accept-Patch` header value lists only valid patch document media types. -/
def isValidAcceptPatch (value : String) : Bool :=
  let parts := (value.splitOn ",").map (fun p => p.trimAscii.toString.toLower)
  !parts.isEmpty && parts.all (fun p =>
    p == MediaType.mergePatchJson.toString || p == MediaType.jsonPatchJson.toString)

/-- Check mandatory status-specific response headers (`Allow` on 405, `Location` on 303,
`Accept-Patch` on 415 PATCH). -/
def checkServerStatusHeaders (method : HttpMethod) (resp : HttpResponse)
    (isPatchUnsupportedDoc : Bool := false) : List StatusViolation :=
  let v405 :=
    if resp.status == 405 && !resp.hasHeader "allow" then [.missingAllowOn405] else []
  let v303 :=
    if resp.status == 303 && !resp.hasHeader "location" then [.missingLocationOn303] else []
  let v415 :=
    if resp.status == 415 && method == .patch && isPatchUnsupportedDoc then
      match resp.headerValue "accept-patch" with
      | none => [.missingAcceptPatchOn415]
      | some ap => if isValidAcceptPatch ap then [] else [.invalidAcceptPatchValue ap]
    else []
  v405 ++ v303 ++ v415

/-- Clause 5.2.7.1: the error body a receiving NF shall also be able to handle: for a status
code that is mandatory for the method, a 4xx or 5xx carries `ProblemDetails` as
`application/problem+json` unless the API specifies another response body. -/
@[req "REQ-29500-5.2.7.1-005"]
def errorBodyToHandle (code : Nat) (method : HttpMethod) (apiSpecifiesOtherBody : Bool) :
    Option MediaType :=
  if isStatusMandatoryForMethod code method && decide (400 ≤ code ∧ code < 600) &&
      !apiSpecifiesOtherBody then
    some .problemJson
  else none

/-- Check `ProblemDetails` content type and Table 5.2.7.2-1 cause alignment on 4xx/5xx responses. -/
def checkServerProblemDetails (resp : HttpResponse)
    (problem : Option ProblemDetails := none)
    (apiDefinesCustomErrorBody : Bool := false) : List StatusViolation :=
  if isErrorStatusCode resp.status && !apiDefinesCustomErrorBody then
    let vCt :=
      if resp.bodyMediaType == some .problemJson ||
         resp.headerValue "content-type" == some MediaType.problemJson.toString then []
      else [.missingProblemDetailsContentType resp.status]
    let vCause :=
      match problem with
      | some p =>
        match p.cause with
        | none => []
        | some c =>
          match lookupServerError c with
          -- causes defined by a specific API are not in the common table
          | none => []
          | some entry =>
            if entry.statusCode == resp.status then []
            else [.causeStatusMismatch c entry.statusCode resp.status]
      | none => []
    vCt ++ vCause
  else []

/-- Check an HTTP response sent by an NF acting as HTTP server against Tables 5.2.7.1-1
and 5.2.7.2-1 and the mandatory header rules of clause 5.2.7.2. -/
@[req "REQ-29500-5.2.7.1-007" "REQ-29500-5.2.7.1-008"]
def checkServerResponse (method : HttpMethod) (resp : HttpResponse)
    (problem : Option ProblemDetails := none)
    (apiDefinesCustomErrorBody : Bool := false)
    (isPatchUnsupportedDoc : Bool := false) : List StatusViolation :=
  let vRange := if isValidStatusCode resp.status then [] else [.statusOutOfRange resp.status]
  let vNA :=
    if isStatusForbiddenForMethod resp.status method then
      [.statusNotAllowedForMethod resp.status method]
    else []
  vRange ++ vNA ++ checkServerStatusHeaders method resp isPatchUnsupportedDoc ++
  checkServerProblemDetails resp problem apiDefinesCustomErrorBody

/-! ## NF as HTTP Client rules (clause 5.2.7.3) -/

/-- Action recommended or required for an NF acting as HTTP client upon receiving a response. -/
inductive ClientAction where
  /-- Discard informational response and wait for the final response (1xx). -/
  | discardAndWaitFinal
  /-- Treat response as successful operation (2xx without mandatory body or parsed OK). -/
  | treatAsSuccess
  /-- Parse body per RFC 9110; succeed if mandatory information is extracted, else fail. -/
  | parseBodyOrFail
  /-- Retry the request toward the URI in `Location` using the same HTTP method (3xx). -/
  | retryAtLocation
  /-- Validate and correct the request before resending, or enter error handling (4xx). -/
  | validateCorrectOrError
  /-- Stop processing and enter the error handling procedure (5xx or schema violation). -/
  | stopAndErrorHandle
  deriving DecidableEq, Repr

/-- Map an unrecognized status code to the `x00` base code of its class (RFC 9110 clause 15). -/
@[req "REQ-29500-5.2.7.3-002"]
def normalizeClientStatus (code : Nat) : Option Nat :=
  if (lookupStatusEntry code).isSome then some code
  else (statusClassOf code).map StatusClass.baseCode

/-- Classify the client behaviour upon receiving `resp` (clause 5.2.7.3).
When `mandatoryBodyExpected` is true for a 2xx response, the client parses the body
before succeeding. -/
@[req "REQ-29500-5.2.7.3-001" "REQ-29500-5.2.7.3-002"]
def classifyClientAction (resp : HttpResponse)
    (mandatoryBodyExpected : Bool := false) : ClientAction :=
  match statusClassOf resp.status with
  | some .informational => .discardAndWaitFinal
  | some .successful =>
    if mandatoryBodyExpected then .parseBodyOrFail else .treatAsSuccess
  | some .redirection => .retryAtLocation
  | some .clientError => .validateCorrectOrError
  | some .serverError => .stopAndErrorHandle
  | none => .stopAndErrorHandle

/-- Clause 5.2.7.3: when a 100, 200, 204, 300, 400 or 500 response code is not defined by the
API specification, the client may follow the guidelines of the clause; `none` when they do not
apply. -/
@[req "REQ-29500-5.2.7.3-003"]
def fallbackClientAction (definedByApi : Bool) (resp : HttpResponse)
    (mandatoryBodyExpected : Bool := false) : Option ClientAction :=
  if !definedByApi && [100, 200, 204, 300, 400, 500].contains resp.status then
    some (classifyClientAction resp mandatoryBodyExpected)
  else none

/-- Client policy for unknown JSON IEs in a received response body (clause 5.2.7.3). -/
@[req "REQ-29500-5.2.7.3-013" "REQ-29500-5.2.7.3-014"]
def handleClientUnknownIes (schemaCompliant : Bool) (resp : HttpResponse)
    (mandatoryBodyExpected : Bool := false) : ClientAction :=
  if schemaCompliant then classifyClientAction resp mandatoryBodyExpected
  else .stopAndErrorHandle

/-- Check client-side handling requirements on a received response (clause 5.2.7.3). -/
def checkClientResponse (method : HttpMethod) (resp : HttpResponse)
    (schemaCompliant : Bool := true) : List StatusViolation :=
  let vRange := if isValidStatusCode resp.status then [] else [.statusOutOfRange resp.status]
  let vNA :=
    if isStatusForbiddenForMethod resp.status method then
      [.statusNotAllowedForMethod resp.status method]
    else []
  let vSchema := if schemaCompliant then [] else [.clientMustStopOnSchemaError]
  vRange ++ vNA ++ vSchema

/-! ## SCP/SEPP rules (clause 5.2.7.4) -/

/-- Whether an SCP or SEPP may forward a status code from Table 5.2.7.1-1 to the client. -/
def canScpSeppForward (code : Nat) (method : HttpMethod) : Bool :=
  isStatusAllowedForMethod code method

/-- Conditions observed by an SCP or SEPP when handling an HTTP request. -/
structure ScpSeppRequestEval where
  /-- Whether a routing loop was detected in the request path. -/
  loopDetected : Bool := false
  /-- Whether the request content exceeds what the SCP/SEPP can process. -/
  contentTooLarge : Bool := false
  /-- Whether the consumer sends excessive traffic risking overload. -/
  congestionRisk : Bool := false
  /-- Whether the SCP/SEPP chooses to redirect to a less loaded SCP/SEPP. -/
  redirectToOther : Option String := none
  deriving DecidableEq, Repr

/-- Decision of an SCP or SEPP on an incoming request (clause 5.2.7.4). -/
@[req "REQ-29500-5.2.7.4-003" "REQ-29500-5.2.7.4-004" "REQ-29500-5.2.7.4-005"]
def decideScpSeppRequest (ev : ScpSeppRequestEval) (permanentRedirect : Bool := false) :
    ServerDecision :=
  if ev.loopDetected then .reject 400 (some "MSG_LOOP_DETECTED")
  else if ev.contentTooLarge then .reject 413 none
  else if ev.congestionRisk then .reject 429 (some "NF_CONGESTION_RISK")
  else match ev.redirectToOther with
    | some cause =>
      let code := if permanentRedirect then 308 else 307
      .reject code (some cause) (needsLocation := true)
    | none => .accept

/-- Check an HTTP response generated by an SCP or SEPP against Tables 5.2.7.4-1 and 5.2.7.4-2. -/
@[req "REQ-29500-5.2.7.4-006"]
def checkScpSeppResponse (resp : HttpResponse)
    (problem : Option ProblemDetails := none) : List StatusViolation :=
  let vRange := if isValidStatusCode resp.status then [] else [.statusOutOfRange resp.status]
  let vCause :=
    match problem with
    | none => []
    | some p =>
      match p.cause with
      | none => []
      | some c =>
        if resp.status == 307 || resp.status == 308 then
          match lookupScpSeppRedirect c with
          | none => [.invalidRedirectCause c]
          | some r =>
            let vLoc := if resp.hasHeader "location" then [] else [.missingLocationOnRedirect resp.status]
            let vMatch :=
              if r.statusCodes.contains resp.status then []
              else [.causeStatusMismatch c (r.statusCodes.headD 307) resp.status]
            vLoc ++ vMatch
        else
          match lookupScpSeppError c with
          | none => [.unknownScpSeppErrorCause c]
          | some e =>
            if e.statusCode == resp.status then []
            else [.causeStatusMismatch c e.statusCode resp.status]
  vRange ++ vCause

/-! ## Decidable consistency proofs -/

/-- No HTTP status code is listed twice in Table 5.2.7.1-1. -/
theorem sbiStatusTable_codes_nodup : (sbiStatusTable.map (·.code)).Nodup := by decide

/-- Table 5.2.7.1-1 contains exactly 30 HTTP status codes. -/
theorem sbiStatusTable_length : sbiStatusTable.length = 30 := by decide

/-- Every HTTP status code in Table 5.2.7.1-1 lies in the valid 1xx..5xx range (100..599). -/
theorem sbiStatusTable_codes_in_range :
    sbiStatusTable.all (fun e => isValidStatusCode e.code) = true := by decide

/-- No error cause code is listed twice in Table 5.2.7.2-1. -/
theorem serverErrorTable_causes_nodup : (serverErrorTable.map (·.cause)).Nodup := by decide

/-- Table 5.2.7.2-1 contains exactly 35 common server error causes. -/
theorem serverErrorTable_length : serverErrorTable.length = 35 := by decide

/-- Every status code in Table 5.2.7.2-1 is a 4xx or 5xx error code. -/
theorem serverErrorTable_codes_are_errors :
    serverErrorTable.all (fun e => isErrorStatusCode e.statusCode) = true := by decide

/-- Every status code referenced in Table 5.2.7.2-1 appears in Table 5.2.7.1-1. -/
theorem serverErrorTable_codes_in_sbiTable :
    serverErrorTable.all (fun e => (lookupStatusEntry e.statusCode).isSome) = true := by decide

/-- No error cause code is listed twice in Table 5.2.7.4-1. -/
theorem scpSeppErrorTable_causes_nodup : (scpSeppErrorTable.map (·.cause)).Nodup := by decide

/-- Table 5.2.7.4-1 contains exactly 33 SCP/SEPP error causes. -/
theorem scpSeppErrorTable_length : scpSeppErrorTable.length = 33 := by decide

/-- Every status code in Table 5.2.7.4-1 is a 4xx or 5xx error code. -/
theorem scpSeppErrorTable_codes_are_errors :
    scpSeppErrorTable.all (fun e => isErrorStatusCode e.statusCode) = true := by decide

/-- Every status code referenced in Table 5.2.7.4-1 appears in Table 5.2.7.1-1. -/
theorem scpSeppErrorTable_codes_in_sbiTable :
    scpSeppErrorTable.all (fun e => (lookupStatusEntry e.statusCode).isSome) = true := by decide

/-- No redirect cause code is listed twice in Table 5.2.7.4-2. -/
theorem scpSeppRedirectTable_causes_nodup : (scpSeppRedirectTable.map (·.cause)).Nodup := by decide

/-- Every redirect status code in Table 5.2.7.4-2 is in the 3xx range. -/
theorem scpSeppRedirectTable_codes_are_3xx :
    scpSeppRedirectTable.all (fun r =>
      r.statusCodes.all (fun c => statusClassOf c == some .redirection)) = true := by decide

/-- 400, 401, 403, 404, 429, 500, 502, and 503 are mandatory for every HTTP method. -/
theorem universal_mandatory_errors :
    ([400, 401, 403, 404, 429, 500, 502, 503].all fun c =>
      allHttpMethods.all fun m => isStatusMandatoryForMethod c m) = true := by decide

/-- 100 and 300 are `N/A` for every HTTP method in Table 5.2.7.1-1. -/
theorem status_100_300_always_na :
    ([100, 300].all fun c =>
      allHttpMethods.all fun m => isStatusForbiddenForMethod c m) = true := by decide

/-- `NF_CONGESTION_RISK` (429) signals excessive traffic for an NF instance. -/
theorem server_nf_congestion_risk :
    (lookupServerError "NF_CONGESTION_RISK").map (fun e => (e.statusCode, e.isOverloadRelated)) =
      some (429, true) := by decide

/-- `NF_SERVICE_CONGESTION_RISK` (429) signals excessive traffic for an NF service instance. -/
theorem server_nf_service_congestion_risk :
    (lookupServerError "NF_SERVICE_CONGESTION_RISK").map (fun e => (e.statusCode, e.isOverloadRelated)) =
      some (429, true) := by decide

/-- `NF_FAILOVER` (500) signals NF unavailability enabling immediate re-selection. -/
theorem server_nf_failover :
    (lookupServerError "NF_FAILOVER").map (fun e => (e.statusCode, e.isFailoverRelated)) =
      some (500, true) := by decide

/-- `NF_SERVICE_FAILOVER` (500) signals NF service unavailability enabling re-selection. -/
theorem server_nf_service_failover :
    (lookupServerError "NF_SERVICE_FAILOVER").map (fun e => (e.statusCode, e.isFailoverRelated)) =
      some (500, true) := by decide

/-- `NF_CONGESTION_RISK` (429) is recorded as overload-related in Table 5.2.7.4-1. -/
theorem scpSepp_congestion_risk :
    (lookupScpSeppError "NF_CONGESTION_RISK").map (fun e => (e.statusCode, e.isOverloadRelated)) =
      some (429, true) := by decide

/-- `NF_FAILOVER` (500) is recorded as failover-related in Table 5.2.7.4-1. -/
theorem scpSepp_nf_failover :
    (lookupScpSeppError "NF_FAILOVER").map (fun e => (e.statusCode, e.isFailoverRelated)) =
      some (500, true) := by decide

/-- `NF_SERVICE_FAILOVER` (500) is recorded as failover-related in Table 5.2.7.4-1. -/
theorem scpSepp_nf_service_failover :
    (lookupScpSeppError "NF_SERVICE_FAILOVER").map (fun e => (e.statusCode, e.isFailoverRelated)) =
      some (500, true) := by decide

/-- A 100 response that the API specification does not define is discarded while the client
waits for the final response. -/
@[req "REQ-29500-5.2.7.3-004"]
theorem fallbackClientAction_100_discard (resp : HttpResponse) (h : resp.status = 100) :
    fallbackClientAction false resp = some .discardAndWaitFinal := by
  simp [fallbackClientAction, classifyClientAction, statusClassOf, h]

/-- A 200 or 204 response that the API specification does not define is a success when no
mandatory information is expected from its content. -/
@[req "REQ-29500-5.2.7.3-005"]
theorem fallbackClientAction_200_204_success (resp : HttpResponse)
    (h : resp.status = 200 ∨ resp.status = 204) :
    fallbackClientAction false resp false = some .treatAsSuccess := by
  cases h with
  | inl h => simp [fallbackClientAction, classifyClientAction, statusClassOf, h]
  | inr h => simp [fallbackClientAction, classifyClientAction, statusClassOf, h]

/-- 3xx responses cause the client to retry at the `Location` URI. -/
theorem classifyClientAction_3xx_retry_location (resp : HttpResponse)
    (h : 300 ≤ resp.status ∧ resp.status < 400) :
    classifyClientAction resp = .retryAtLocation := by
  have hNot1 : ¬(100 ≤ resp.status ∧ resp.status < 200) := by omega
  have hNot2 : ¬(200 ≤ resp.status ∧ resp.status < 300) := by omega
  simp [classifyClientAction, statusClassOf, hNot1, hNot2, h.1, h.2]

/-- A 400 response that the API specification does not define: validate the request and
correct it before resending. -/
@[req "REQ-29500-5.2.7.3-007"]
theorem fallbackClientAction_400_validate (resp : HttpResponse) (h : resp.status = 400) :
    fallbackClientAction false resp = some .validateCorrectOrError := by
  simp [fallbackClientAction, classifyClientAction, statusClassOf, h]

/-- A 500 response that the API specification does not define stops processing and enters error
handling. -/
@[req "REQ-29500-5.2.7.3-008"]
theorem fallbackClientAction_500_stop (resp : HttpResponse) (h : resp.status = 500) :
    fallbackClientAction false resp = some .stopAndErrorHandle := by
  simp [fallbackClientAction, classifyClientAction, statusClassOf, h]

/-- A non-loop, non-oversized, non-congested request redirected by SCP/SEPP emits 307 or 308
with a `Location` header requirement. -/
@[req "REQ-29500-5.2.7.4-006"]
theorem decideScpSeppRequest_redirect_307_308 (cause : String) (perm : Bool) :
    decideScpSeppRequest { redirectToOther := some cause } perm =
      .reject (if perm then 308 else 307) (some cause) (needsLocation := true) := by
  simp [decideScpSeppRequest]

end FiveGLean.TS29500
