/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29573.Intermediaries
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.573 clauses 4 and 6: the N32 APIs

The three APIs of the specification (N32-c handshake, N32-f message forwarding and
telescopic FQDN mapping), their resources, HTTP profile, headers, errors and transport.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS29500 (HttpVersion MediaType ReqHeaderName RespHeaderName
  mandatoryReqHeaders mandatoryRespHeaders lookupServerError ErrorCauseEntry)
open FiveGLean.TS29500.ReqHeaders (ApiRoot)

/-! ## Discovery and network identities (clause 4.2.1) -/

/-- The SEPP used by a consumer, producer or SCP: the configured one, else one found in the
NRF. -/
@[req "REQ-29573-4.2.1-003" "REQ-29573-4.2.1-004"]
def findSepp (configured : Option Fqdn) (discovered : List Fqdn) : Option Fqdn :=
  configured.or discovered.head?

theorem findSepp_configured (s : Fqdn) (d : List Fqdn) : findSepp (some s) d = some s := rfl

theorem findSepp_discovered (d : List Fqdn) : findSepp none d = d.head? := by
  simp [findSepp]

/-- An SNPN is identified by the PLMN identity and the NID: wherever this specification says
PLMN, an SNPN deployment compares both. -/
@[req "REQ-29573-4.2.1-001" "REQ-29573-4.2.1-002"]
def sameNetwork (a b : NetworkId) : Bool := a == b

theorem snpn_is_not_plmn (p : PlmnId) (n : Nid) :
    sameNetwork { plmn := p, nid := some n } { plmn := p } = false := by
  simp [sameNetwork]

/-! ## N32-f forwarding (clause 4.2.3) -/

/-- What travels on N32-f: the HTTP/2 message itself under TLS, the protected blocks under
PRINS. -/
@[req "REQ-29573-4.2.3-001" "REQ-29573-4.2.3-002" "REQ-29573-4.2.3-003"]
def n32fWire (selected : SecurityCapability) (reformat : Message String → Blocks String)
    (m : Message String) : Message String ⊕ Blocks String :=
  if forwardingByReformatting selected then .inr (reformat m) else .inl m

/-- With TLS nothing is reformatted, by a SEPP or by an intermediary. -/
theorem n32fWire_tls (f : Message String → Blocks String) (m : Message String) :
    n32fWire .tls f m = .inl m := by
  simp [n32fWire, forwardingByReformatting]

/-- Modification instructions of the RIs are applied only after their integrity check: an
accepted message has the payload that the verification returned. -/
@[req "REQ-29573-4.2.3-004"]
theorem receive_applies_verified (ctxs : List N32fContext) (t : String → Option PlmnId)
    (m : Inbound) (msg : Message String) (h : receive ctxs t m = .ok msg) :
    ∃ c payload, verifyModifications c m = .ok payload ∧
      reconstruct { m.blocks with payload } = some msg := by
  obtain ⟨c, p, _, _, _, _, hv, hr, _⟩ := receive_ok ctxs t m msg h
  exact ⟨c, p, hv, hr⟩

/-! ## Resources (clauses 6.1.1, 6.2.1 and 6.3.1) -/

/-- The APIs of this specification. -/
inductive N32Api where
  | handshake
  | forwarding
  | telescopic
  deriving DecidableEq, Repr

@[req "REQ-29573-6.1.1-005" "REQ-29573-6.2.1-005" "REQ-29573-6.3.1-005" "REQ-29573-6.2.1-010"]
def N32Api.apiName : N32Api → String
  | .handshake => "n32c-handshake"
  | .forwarding => "n32f-forward"
  | .telescopic => "nsepp-telescopic"

@[req "REQ-29573-6.1.1-006" "REQ-29573-6.2.1-006" "REQ-29573-6.3.1-006"]
def N32Api.apiVersion (_ : N32Api) : String := "v1"

/-- The service operations, one per resource and method. -/
inductive N32Operation where
  | exchangeCapability
  | exchangeParams
  | n32fTerminate
  | n32fError
  | n32fProcess
  | n32fOptions
  | getMapping
  deriving DecidableEq, Repr

@[req "REQ-29573-6.1.1-001" "REQ-29573-6.2.1-001" "REQ-29573-6.3.1-001"]
def N32Operation.api : N32Operation → N32Api
  | .exchangeCapability | .exchangeParams | .n32fTerminate | .n32fError => .handshake
  | .n32fProcess | .n32fOptions => .forwarding
  | .getMapping => .telescopic

@[req "REQ-29573-6.1.4.2.1-001" "REQ-29573-6.1.4.3.1-001" "REQ-29573-6.1.4.4.1-001" "REQ-29573-6.1.4.5.1-001"]
def N32Operation.method : N32Operation → HttpMethod
  | .n32fOptions => .options
  | .getMapping => .get
  | .exchangeCapability | .exchangeParams | .n32fTerminate | .n32fError | .n32fProcess => .post

/-- `{apiSpecificResourceUriPart}`. -/
@[req "REQ-29573-6.1.1-007" "REQ-29573-6.2.1-007" "REQ-29573-6.3.1-007"]
def N32Operation.resource : N32Operation → String
  | .exchangeCapability => "exchange-capability"
  | .exchangeParams => "exchange-params"
  | .n32fTerminate => "n32f-terminate"
  | .n32fError => "n32f-error"
  | .n32fProcess | .n32fOptions => "n32f-process"
  | .getMapping => "mapping"

/-- The POST of the N32-f API and its OPTIONS. -/
@[req "REQ-29573-6.2.4.2.1-001" "REQ-29573-6.2.4.3.1-001"]
theorem n32f_methods : N32Operation.method .n32fProcess = .post ∧
    N32Operation.method .n32fOptions = .options ∧
    N32Operation.resource .n32fProcess = N32Operation.resource .n32fOptions := ⟨rfl, rfl, rfl⟩

/-- Path of an operation below the apiRoot. -/
@[req "REQ-29573-6.1.1-002" "REQ-29573-6.2.1-002" "REQ-29573-6.3.1-002"]
def N32Operation.path (o : N32Operation) : List String :=
  [o.api.apiName, o.api.apiVersion, o.resource]

/-- The request URI: the only variable part of these resources is the apiRoot. -/
@[req "REQ-29573-6.1.1-003" "REQ-29573-6.2.1-003" "REQ-29573-6.3.1-003" "REQ-29573-6.3.3.2.2-001"]
def N32Operation.uri (o : N32Operation) (root : ApiRoot) : String :=
  root.print ++ "/" ++ "/".intercalate o.path

/-- The apiRoot is the only resource URI variable of the handshake and forwarding
operations. -/
@[req "REQ-29573-6.1.4.2.1-002" "REQ-29573-6.1.4.3.1-002" "REQ-29573-6.1.4.4.1-002" "REQ-29573-6.1.4.5.1-002"]
def N32Operation.uriVariables (_ : N32Operation) : List String := ["apiRoot"]

@[req "REQ-29573-6.2.4.2.1-002" "REQ-29573-6.2.4.3.1-002" "REQ-29573-6.1.1-004" "REQ-29573-6.2.1-004"]
theorem uriVariables_apiRoot (o : N32Operation) : o.uriVariables = ["apiRoot"] := rfl

/-- No two operations share a method and a path. -/
theorem operation_unique (a b : N32Operation) (hm : a.method = b.method)
    (hp : a.path = b.path) : a = b := by
  cases a <;> cases b <;>
    simp_all [N32Operation.method, N32Operation.path, N32Operation.api, N32Operation.resource,
      N32Api.apiName]

/-- The apiRoot towards a SEPP of the target PLMN is configured at the SEPP. -/
@[req "REQ-29573-6.2.1-008"]
def configuredApiRoot (table : List (PlmnId × ApiRoot)) (target : PlmnId) : Option ApiRoot :=
  (table.find? (·.1 == target)).map (·.2)

/-! ## Request and response types (clause 6.1.4) -/

/-- The data types of the request and response bodies. -/
inductive BodyType where
  | secNegotiateReqData
  | secNegotiateRspData
  | secParamExchReqData
  | secParamExchRspData
  | n32fContextInfo
  | n32fErrorInfo
  | n32fReformattedReqMsg
  | n32fReformattedRspMsg
  | telescopicMapping
  | none
  deriving DecidableEq, Repr

/-- Request and response body of each operation. -/
@[req "REQ-29573-6.1.4.2.2-001" "REQ-29573-6.1.4.3.2-001" "REQ-29573-6.1.4.4.2-001" "REQ-29573-6.1.4.5.2-001"]
def N32Operation.bodies : N32Operation → BodyType × BodyType
  | .exchangeCapability => (.secNegotiateReqData, .secNegotiateRspData)
  | .exchangeParams => (.secParamExchReqData, .secParamExchRspData)
  | .n32fTerminate => (.n32fContextInfo, .n32fContextInfo)
  | .n32fError => (.n32fErrorInfo, .none)
  | .n32fProcess => (.n32fReformattedReqMsg, .n32fReformattedRspMsg)
  | .n32fOptions | .getMapping => (.none, .none)

/-- The POST of N32-f carries the reformatted request and returns the reformatted response;
OPTIONS and the mapping GET have no request body and no query parameter other than those of
the mapping. -/
@[req "REQ-29573-6.2.4.2.2-001" "REQ-29573-6.2.4.3.2.1-001" "REQ-29573-6.2.4.3.2.1-002" "REQ-29573-6.3.3.2.3.1-004"]
theorem n32f_bodies :
    N32Operation.bodies .n32fProcess = (.n32fReformattedReqMsg, .n32fReformattedRspMsg) ∧
      (N32Operation.bodies .n32fOptions).1 = .none ∧
      (N32Operation.bodies .getMapping).1 = .none := ⟨rfl, rfl, rfl⟩

/-- The bodies of each API, as typed by the OpenAPI schemas of Annex A. -/
@[req "REQ-29573-6.1.2.1-003" "REQ-29573-6.2.2.1-003"]
def openApiTypes (a : N32Api) : List BodyType :=
  ([N32Operation.exchangeCapability, .exchangeParams, .n32fTerminate, .n32fError, .n32fProcess,
    .n32fOptions, .getMapping].filter (·.api == a)).flatMap fun o => [o.bodies.1, o.bodies.2]

/-! ## Status codes of the response tables (clauses 6.x.4) -/

@[req "REQ-29573-6.1.4.2.2-001"]
def exchangeCapabilityStatuses : List Nat := [200, 307, 403, 409]

@[req "REQ-29573-6.1.4.3.2-001"]
def exchangeParamsStatuses : List Nat := [200, 409]

@[req "REQ-29573-6.1.4.4.2-001"]
def n32fTerminateStatuses : List Nat := [200]

@[req "REQ-29573-6.1.4.5.2-001"]
def n32fErrorStatuses : List Nat := [204]

@[req "REQ-29573-6.2.4.2.2-001"]
def n32fProcessStatuses : List Nat := [200, 403, 503]

@[req "REQ-29573-6.2.4.3.2.1-001"]
def n32fOptionsStatuses : List Nat := [204, 405, 501]

@[req "REQ-29573-6.3.3.2.3.1-004"]
def getMappingStatuses : List Nat := [200, 404]

/-- The statuses of each operation; the common errors also apply. -/
def N32Operation.statuses : N32Operation → List Nat
  | .exchangeCapability => exchangeCapabilityStatuses
  | .exchangeParams => exchangeParamsStatuses
  | .n32fTerminate => n32fTerminateStatuses
  | .n32fError => n32fErrorStatuses
  | .n32fProcess => n32fProcessStatuses
  | .n32fOptions => n32fOptionsStatuses
  | .getMapping => getMappingStatuses

/-! ## HTTP profile (clauses 4.3 and 6.x.2) -/

/-- Transport protocol under HTTP/2. -/
inductive Transport where
  | tcp
  | udp
  deriving DecidableEq, Repr

structure HttpProfile where
  version : HttpVersion := .http2
  transport : Transport := .tcp
  serialization : MediaType := .json
  errorType : MediaType := .problemJson
  deriving DecidableEq, Repr

/-- HTTP/2 over TCP with JSON bodies on every N32 API. -/
@[req "REQ-29573-4.3.2.1-001" "REQ-29573-4.3.3-001" "REQ-29573-4.3.4-001" "REQ-29573-6.1.2.1-001"]
def N32Api.profile (_ : N32Api) : HttpProfile := {}

@[req "REQ-29573-6.1.2.1-002" "REQ-29573-6.2.2.1-001" "REQ-29573-6.2.2.1-002" "REQ-29573-6.3.2.1-001"]
theorem profile_http2_tcp (a : N32Api) :
    a.profile.version.isHttp2 = true ∧ a.profile.transport = .tcp := ⟨rfl, rfl⟩

/-- The content of a request or response body. -/
inductive Content where
  | data
  | problem
  deriving DecidableEq, Repr

/-- The `Content-Type` value of a body. -/
@[req "REQ-29573-6.1.2.2.2-001" "REQ-29573-6.1.2.2.2-002" "REQ-29573-6.1.2.2.2-003" "REQ-29573-6.1.2.2.2-005"]
def contentType (a : N32Api) : Content → String
  | .data => a.profile.serialization.toString
  | .problem => a.profile.errorType.toString

@[req "REQ-29573-6.1.2.2.2-006" "REQ-29573-6.2.2.2.2-001" "REQ-29573-6.2.2.2.2-002" "REQ-29573-6.2.2.2.2-003"]
theorem contentType_values (a : N32Api) :
    contentType a .data = "application/json" ∧
      contentType a .problem = "application/problem+json" := ⟨rfl, rfl⟩

@[req "REQ-29573-6.2.2.2.2-005" "REQ-29573-6.2.2.2.2-006" "REQ-29573-6.3.2.2.2-001" "REQ-29573-6.3.2.2.2-002"]
theorem contentType_same_for_all (a b : N32Api) (c : Content) :
    contentType a c = contentType b c := rfl

@[req "REQ-29573-6.3.2.2.2-003" "REQ-29573-6.3.2.2.2-005" "REQ-29573-6.3.2.2.2-006" "REQ-29573-6.3.2.2.2-004"]
theorem telescopic_contentTypes :
    contentType .telescopic .data = "application/json" ∧
      contentType .telescopic .problem = "application/problem+json" := ⟨rfl, rfl⟩

@[req "REQ-29573-6.1.2.2.2-004"]
theorem handshake_content_json : contentType .handshake .data = "application/json" := rfl

@[req "REQ-29573-6.2.2.2.2-004"]
theorem forwarding_content_json : contentType .forwarding .data = "application/json" := rfl

/-- HTTP CONNECT towards a roaming intermediary also uses HTTP/2 over TCP. -/
@[req "REQ-29573-7.1-001" "REQ-29573-7.1-002"]
def connectProfile : HttpProfile := {}

/-- The two kinds of errors of RFC 9113 clause 5.4. -/
inductive Http2Error where
  | connectionError
  | streamError
  deriving DecidableEq, Repr

/-- What an endpoint closes on such an error. -/
inductive Http2Closing where
  | connection
  | stream
  deriving DecidableEq, Repr

@[req "REQ-29573-7.4.1-001"]
def http2ErrorHandling : Http2Error → Http2Closing
  | .connectionError => .connection
  | .streamError => .stream

/-! ## Standard headers (clause 4.3.2.2) -/

/-- Request headers of Table 4.3.2.2-1. -/
@[req "REQ-29573-4.3.2.2-001" "REQ-29573-4.3.2.2-002" "REQ-29573-6.1.2.2.1-001" "REQ-29573-6.2.2.2.1-001"]
def n32RequestHeaders : List ReqHeaderName :=
  [.accept, .acceptEncoding, .contentLength, .contentType, .via]

/-- Response headers of Table 4.3.2.2-2. -/
@[req "REQ-29573-4.3.2.2-003" "REQ-29573-4.3.2.2-005" "REQ-29573-6.3.2.2.1-001"]
def n32ResponseHeaders : List RespHeaderName :=
  [.contentLength, .contentType, .contentEncoding, .via, .server]

theorem n32RequestHeaders_sbi : ∀ h ∈ n32RequestHeaders, h ∈ mandatoryReqHeaders := by
  decide

theorem n32ResponseHeaders_sbi : ∀ h ∈ n32ResponseHeaders, h ∈ mandatoryRespHeaders := by
  decide

/-- Headers of a response with a body: the media type always, the length in decimal octets
and the content coding when given. -/
@[req "REQ-29573-4.3.2.2-004"]
def responseHeaders (a : N32Api) (c : Content) (length : Option Nat) (gzip : Bool) :
    List (RespHeaderName × String) :=
  [(.contentType, contentType a c)] ++ (length.map (fun n => (.contentLength, toString n))).toList
    ++ (if gzip then [(.contentEncoding, "gzip")] else [])

theorem responseHeaders_type (a : N32Api) (c : Content) (l : Option Nat) (g : Bool) :
    (RespHeaderName.contentType, contentType a c) ∈ responseHeaders a c l g := by
  simp [responseHeaders]

/-! ## Custom headers and connections (clauses 4.3.2.3 and 4.3.2.4) -/

/-- The `3gpp-Sbi-` headers of TS 29.500, all supported on N32. -/
@[req "REQ-29573-4.3.2.3-001"]
def isSbiCustomHeader (name : String) : Bool := "3gpp-sbi-".toList.isPrefixOf name.toList

theorem handshake_headers_custom :
    isSbiCustomHeader "3gpp-sbi-n32-handshake-id" = true ∧
      isSbiCustomHeader "3gpp-sbi-interplmn-purpose" = true := by decide

/-- Ends of the HTTP/2 connection of N32-c: the two SEPPs, whatever routes the IP packets. -/
@[req "REQ-29573-4.3.2.4-001"]
def n32cConnectionEnds (c p : Fqdn) (_ipRouters : List Fqdn) : Fqdn × Fqdn := (c, p)

theorem n32c_end_to_end (c p : Fqdn) (r s : List Fqdn) :
    n32cConnectionEnds c p r = n32cConnectionEnds c p s := rfl

/-- Security of the network or transport layer. -/
inductive LayerSecurity where
  | tls
  | ipsec
  deriving DecidableEq, Repr

/-- A hop of the N32-f path and its protection. -/
structure Hop where
  src : Fqdn
  dst : Fqdn
  security : Option LayerSecurity
  deriving DecidableEq, Repr

/-- The hops from one SEPP to the other through the intermediaries. -/
def hops (c p : Fqdn) (ris : List Fqdn) (sec : Option LayerSecurity) : List Hop :=
  match ris with
  | [] => [⟨c, p, sec⟩]
  | r :: rest => ⟨c, r, sec⟩ :: hops r p rest sec

/-- Every hop is protected, between the SEPPs directly (case A) or with each intermediary
(case B). -/
@[req "REQ-29573-4.3.2.4-004" "REQ-29573-4.3.2.4-005" "REQ-29573-4.3.2.4-006" "REQ-29573-4.3.2.4-002"]
def pathProtected (path : List Hop) : Bool := path.all (·.security.isSome)

theorem hops_protected (ris : List Fqdn) (c p : Fqdn) (s : LayerSecurity) :
    pathProtected (hops c p ris (some s)) = true := by
  induction ris generalizing c with
  | nil => rfl
  | cons r rest ih =>
    simp only [pathProtected] at ih
    simp [hops, pathProtected, ih]

theorem hops_length (ris : List Fqdn) (c p : Fqdn) (s : Option LayerSecurity) :
    (hops c p ris s).length = ris.length + 1 := by
  induction ris generalizing c with
  | nil => rfl
  | cons r rest ih => simp [hops, ih]

/-- Choice of protection: TLS when no intermediary needs to see or change the content, TLS or
NDS/IP (IPsec) otherwise. -/
@[req "REQ-29573-4.3.3-002" "REQ-29573-4.3.3-003" "REQ-29573-4.3.1-001"]
def allowedSecurity (riNeedsContent : Bool) : List LayerSecurity :=
  if riNeedsContent then [.tls, .ipsec] else [.tls]

theorem tls_always_allowed (b : Bool) : .tls ∈ allowedSecurity b := by
  cases b <;> simp [allowedSecurity]

/-! ## Errors (clauses 6.1.6, 6.2.6 and 6.3.5) -/

/-- Application errors of the N32-c handshake API (Table 6.1.6.3-1). -/
inductive HandshakeError where
  | requestedParamMismatch
  | requestedPurposeNotAllowed
  | negotiationNotAllowed
  | exchangeCapabilityOngoing
  | securityParamExchangeCollision
  deriving DecidableEq, Repr

def HandshakeError.name : HandshakeError → String
  | .requestedParamMismatch => "REQUESTED_PARAM_MISMATCH"
  | .requestedPurposeNotAllowed => "REQUESTED_PURPOSE_NOT_ALLOWED"
  | .negotiationNotAllowed => "NEGOTIATION_NOT_ALLOWED"
  | .exchangeCapabilityOngoing => "N32C_EXCHANGE_CAPABILITY_ONGOING"
  | .securityParamExchangeCollision => "SECURITY_PARAM_EXCHANGE_COLLISION"

@[req "REQ-29573-6.1.4.2.2-004" "REQ-29573-6.1.4.2.2-005" "REQ-29573-6.1.4.2.2-006" "REQ-29573-6.1.4.3.2-004"]
def HandshakeError.status : HandshakeError → Nat
  | .requestedParamMismatch => 409
  | .requestedPurposeNotAllowed => 403
  | .negotiationNotAllowed => 403
  | .exchangeCapabilityOngoing => 409
  | .securityParamExchangeCollision => 409

/-- Status of a cause on an N32 API: the specific table first, then the common errors of
TS 29.500. -/
@[req "REQ-29573-6.1.6.1-001" "REQ-29573-6.1.6.2-001" "REQ-29573-6.1.6.3-001"]
def handshakeStatus (cause : String) : Option Nat :=
  match [HandshakeError.requestedParamMismatch, .requestedPurposeNotAllowed,
      .negotiationNotAllowed, .exchangeCapabilityOngoing,
      .securityParamExchangeCollision].find? (·.name == cause) with
  | some e => some e.status
  | none => (lookupServerError cause).map ErrorCauseEntry.statusCode

theorem handshakeStatus_own (e : HandshakeError) : handshakeStatus e.name = some e.status := by
  cases e <;> decide

theorem handshakeStatus_common :
    handshakeStatus "MANDATORY_IE_MISSING" = some 400 := by decide

/-- Status of a cause on N32-f: the causes of clause 6.2.4.2.2, then the common errors. -/
@[req "REQ-29573-6.2.6.1-001" "REQ-29573-6.2.6.2-001" "REQ-29573-6.2.6.3-001"]
def forwardingStatus (cause : String) : Option Nat :=
  match [FwdCause.plmnIdMismatch, .snpnIdMismatch, .requestedPurposeNotAllowed, .contextNotFound,
      .unspecified, .policyMismatch, .noConnectionDueToContract, .noConnectionDueToConnectivity,
      .msgNotDeliveredDueToContract, .invalidRiJwsSignature, .switchingToAnotherRi,
      .insufficientResources, .networkMaintenance].find? (·.name == cause) with
  | some e => some e.status
  | none => (lookupServerError cause).map ErrorCauseEntry.statusCode

theorem forwardingStatus_own (e : FwdCause) : forwardingStatus e.name = some e.status := by
  cases e <;> decide

/-- The telescopic mapping API has no application error of its own: only the common ones. -/
@[req "REQ-29573-6.3.5.1-001" "REQ-29573-6.3.5.2-001" "REQ-29573-6.3.5.3-001"]
def telescopicStatus (cause : String) : Option Nat :=
  (lookupServerError cause).map ErrorCauseEntry.statusCode

/-! ## A purpose that cannot be negotiated

TS 29.500 lists `INDIRECT_NETWORK_SHARING` for `3gpp-Sbi-Interplmn-Purpose` and takes the
values from Table 6.1.5.3.9-1, which does not define it (see AMB-2957306 and finding
F29573-02). -/

theorem indirectSharing_not_defined :
    FiveGLean.TS29500.N32Purpose.indirectNetworkSharing ∉ definedPurposes := by
  decide

/-- When only the values of the table are negotiated, a request that states indirect network
sharing is refused. -/
theorem indirectSharing_refused (allowed : List FiveGLean.TS29500.N32Purpose)
    (h : ∀ p ∈ allowed, p ∈ definedPurposes) :
    purposeOk allowed (some .indirectNetworkSharing) = false := by
  unfold purposeOk
  simp only [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hc
  exact indirectSharing_not_defined (h _ hc)

end FiveGLean.TS29573
