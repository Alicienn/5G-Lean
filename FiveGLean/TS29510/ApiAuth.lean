/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.ApiDisc
import FiveGLean.TS29510.DataSubscription

/-!
# TS 29.510 clause 6.3: the OAuth 2.0 Authorization API (access token and key retrieval)

The API, its two custom operations, the data model of the request, response, claims and errors.
The token procedures of clause 5.4 are in `AccessToken.lean`.
-/

namespace FiveGLean.TS29510.ApiAuth

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data FiveGLean.TS29510.NfmApi

/-! ## API, protocol, headers and content -/

@[req "REQ-29510-6.3.2-001"]
def rootUri (nrfApiRoot : String) : String := nrfApiRoot

@[req "REQ-29510-6.3.3.1-001" "REQ-29510-6.3.3.1-002" "REQ-29510-6.3.3.1-003"]
def protocol : Protocol := {}

/-- The RFC 6749 headers are supported; the access token request has no `Authorization` header. -/
@[req "REQ-29510-6.3.3.2.1-001"]
def tokenRequestHeaders (headers : List String) : Bool := !headers.contains "Authorization"

/-- Bodies of the API. -/
inductive BodyKind where
  | form | json | multipart
  deriving DecidableEq, Repr

@[req "REQ-29510-6.3.3.2.2-001" "REQ-29510-6.3.3.2.2-002" "REQ-29510-6.3.3.2.2-003"]
def contentType : BodyKind → String
  | .form => "application/x-www-form-urlencoded"
  | .json => "application/json"
  | .multipart => "multipart/related"

@[req "REQ-29510-6.3.3.2.2-004" "REQ-29510-6.3.3.2.2-005"
  "REQ-29510-6.3.3.2.2-006" "REQ-29510-6.3.3.2.2-007"]
theorem json_contentType : contentType .json = "application/json" := rfl

/-! ## Multipart messages for binary keys -/

/-- A body part. -/
structure Part where
  /-- Content type. -/
  contentType : String
  /-- `Content-ID` of a binary part. -/
  contentId : Option String := none
  deriving DecidableEq, Repr

/-- A multipart message: its `type` parameter and parts. -/
structure Multipart where
  /-- The `type` parameter. -/
  typeParam : String
  /-- The parts, the root first. -/
  parts : List Part
  /-- Content identifiers referenced by the JSON part. -/
  refs : List String
  deriving Repr

/-- One JSON root part, encoded first, whose media type is the `type` parameter; every binary part
has a `Content-ID` referenced by the JSON part. -/
@[req "REQ-29510-6.3.3.4-001" "REQ-29510-6.3.3.4-003"
  "REQ-29510-6.3.3.4-005" "REQ-29510-6.3.3.4-006"]
def Multipart.ok (m : Multipart) : Bool :=
  match m.parts with
  | root :: binaries =>
    root.contentType == "application/json" && m.typeParam == "application/json" &&
    !binaries.isEmpty &&
    binaries.all fun p => p.contentType != "application/json" &&
      (p.contentId.map m.refs.contains).getD false
  | [] => false

/-- Used by the Retrieve Key exchange for X.509 certificates and chains. -/
@[req "REQ-29510-6.3.3.4-002" "REQ-29510-6.3.3.4-004"]
def multipartOperations : List String := ["Retrieve Key Request (POST)"]

@[req "REQ-29510-6.3.3.4-007" "REQ-29510-6.3.3.4-008"]
theorem Multipart.ok_type (m : Multipart) (h : m.ok = true) : m.typeParam = "application/json" := by
  unfold Multipart.ok at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2
  · contradiction

/-! ## Endpoints -/

@[req "REQ-29510-6.3.4.1-001" "REQ-29510-6.3.4.1-002"]
def tokenEndpoint (nrfApiRoot : String) : String := nrfApiRoot ++ "/oauth2/token"
@[req "REQ-29510-6.3.4.1-003" "REQ-29510-6.3.4.1-004"]
def retrieveKeyEndpoint (nrfApiRoot : String) : String := nrfApiRoot ++ "/oauth2/retrieve-key"

@[req "REQ-29510-6.3.4.2.2-001" "REQ-29510-6.3.4.2.2-002" "REQ-29510-6.3.4.2.2-003"]
def postToken : Endpoint :=
  { method := .post, path := "/oauth2/token", request := some "AccessTokenReq",
    success := [⟨200, some "AccessTokenRsp"⟩],
    errors := [(400, "AccessTokenErr"), (401, "AccessTokenErr"), (400, "ProblemDetails"),
      (403, "ProblemDetails")] }

/-- The request and response carry the token request and the token. -/
@[req "REQ-29510-6.3.4.2.2-004" "REQ-29510-6.3.4.2.2-005"]
def tokenBodies : String × String := ("AccessTokenReq", "AccessTokenRsp")

@[req "REQ-29510-6.3.4.2.2-006" "REQ-29510-6.3.4.2.2-007"
  "REQ-29510-6.3.4.2.2-008" "REQ-29510-6.3.4.2.2-009"]
def tokenRedirects := methodRedirects
@[req "REQ-29510-6.3.4.2.2-014" "REQ-29510-6.3.4.2.2-015"]
def tokenLocation := scpLocation

/-- The values of `error` (RFC 6749 clause 5.2). -/
inductive OAuthError where
  | invalidRequest | invalidClient | invalidGrant | unauthorizedClient | unsupportedGrantType
  | invalidScope
  deriving DecidableEq, Repr

@[req "REQ-29510-6.3.4.2.2-010"]
def OAuthError.value : OAuthError → String
  | .invalidRequest => "invalid_request"
  | .invalidClient => "invalid_client"
  | .invalidGrant => "invalid_grant"
  | .unauthorizedClient => "unauthorized_client"
  | .unsupportedGrantType => "unsupported_grant_type"
  | .invalidScope => "invalid_scope"

/-- `ProblemDetails` with status `400` only comes from an SCP or SEPP. -/
@[req "REQ-29510-6.3.4.2.2-011"]
def originatedByProxy (sender : String) : Bool := sender == "SCP" || sender == "SEPP"

/-- A requester not allowed to get a token for lack of information gets `403` with
`MISSING_PARAMETER` naming it. -/
@[req "REQ-29510-6.3.4.2.2-012" "REQ-29510-6.3.4.2.2-013"]
def forbidden (missing : Option String) : Option (Nat × String × String) :=
  missing.map fun p => (403, "MISSING_PARAMETER", p)

@[req "REQ-29510-6.3.4.3.2-001" "REQ-29510-6.3.4.3.2-002" "REQ-29510-6.3.4.3.2-003"]
def postRetrieveKey : Endpoint :=
  { method := .post, path := "/oauth2/retrieve-key", request := some "RetrieveKeyReq",
    success := [⟨200, some "RetrieveKeyRsp"⟩],
    errors := [(400, "ProblemDetails"), (404, "ProblemDetails")] }
@[req "REQ-29510-6.3.4.3.2-004"]
def retrieveKeyResponse : String := "RetrieveKeyRsp"
@[req "REQ-29510-6.3.4.3.2-005" "REQ-29510-6.3.4.3.2-006"
  "REQ-29510-6.3.4.3.2-007" "REQ-29510-6.3.4.3.2-008"]
def retrieveKeyRedirects := methodRedirects
@[req "REQ-29510-6.3.4.3.2-012" "REQ-29510-6.3.4.3.2-013"]
def retrieveKeyLocation := scpLocation

/-- The key retrieval causes: an unidentifiable key (`400`) or an unknown issuer (`404`), possibly
generated by an SCP or SEPP. -/
@[req "REQ-29510-6.3.4.3.2-009" "REQ-29510-6.3.4.3.2-010" "REQ-29510-6.3.4.3.2-011"]
def retrieveKeyError (issuerKnown keyIdentified : Bool) : Option (Nat × String) :=
  if !issuerKnown then some (404, "UNKNOWN_ISSUER")
  else if !keyIdentified then some (400, "KEY_IDENTIFICATION_FAIL") else none

/-- `AccessTokenReq` is sent form encoded: `name=value` pairs joined by `&`. -/
@[req "REQ-29510-6.3.5.1-001"]
def formEncode (params : List (String × String)) : String :=
  "&".intercalate (params.map fun p => p.1 ++ "=" ++ p.2)

#guard formEncode [("grant_type", "client_credentials"), ("nfType", "AMF")] ==
  "grant_type=client_credentials&nfType=AMF"

@[req "REQ-29510-6.3.5.1-002"]
def nfInstanceIdMatch (received stored : String) : Bool := Data.Enums.uuidMatch received stored

/-! ## `AccessTokenReq` -/

@[req "REQ-29510-6.3.5.2.2-001" "REQ-29510-6.3.5.2.2-002"]
def requestBasics : List R :=
  [shall "grant_type" .always ["client_credentials"],
   shall "nfInstanceId" .always ["NF instance id of the consumer"]]

#guard !valid requestBasics (ctx []) (msg [("grant_type", "password"), ("nfInstanceId",
  "NF instance id of the consumer")])

/-- For a request by NF type, both types are given. -/
@[req "REQ-29510-6.3.5.2.2-003" "REQ-29510-6.3.5.2.2-004"
  "REQ-29510-6.3.5.2.2-005" "REQ-29510-6.3.5.2.2-006"]
def byTypeRules : List R :=
  [shall "nfType" (.is "request for an NF type") ["NF type of the consumer"],
   shall "targetNfType" (.is "request for an NF type") ["NF type of the producer"]]

/-- `scope` is a space separated list of service names or resource level scopes. -/
@[req "REQ-29510-6.3.5.2.2-007" "REQ-29510-6.3.5.2.2-008"]
def parseScope (scope : String) : List String := scope.splitOn " " |>.filter (!·.isEmpty)

#guard parseScope "nnrf-nfm nnrf-disc" == ["nnrf-nfm", "nnrf-disc"]

/-- Each scope is a known service name or a scope of the `securitySchemes` of an API. -/
@[req "REQ-29510-6.3.5.2.2-009" "REQ-29510-6.3.5.2.2-010"]
def scopesKnown (serviceNames resourceScopes : List String) (scope : String) : Bool :=
  (parseScope scope).all fun s => serviceNames.contains s || resourceScopes.contains s

@[req "REQ-29510-6.3.5.2.2-011" "REQ-29510-6.3.5.2.2-012"]
def targetInstance : R :=
  shall "targetNfInstanceId" (.is "request for a specific producer and its id is available")
    ["NF instance id of the producer"]

@[req "REQ-29510-6.3.5.2.2-013" "REQ-29510-6.3.5.2.2-014" "REQ-29510-6.3.5.2.2-015"]
def requesterPlmn : R :=
  shall "requesterPlmn" (.is "consumer and producer in different PLMNs") ["PLMN ID of the consumer"]

/-- With several PLMN IDs, the one on behalf of which the token is used. -/
@[req "REQ-29510-6.3.5.2.2-016" "REQ-29510-6.3.5.2.2-017"]
def requesterPlmnToUse {P : Type} (plmn : Option P) (deprecatedList : List P) : Option P :=
  plmn.orElse fun _ => deprecatedList.head?

/-- Slices of the requester, those of the target PLMN when it differs. -/
@[req "REQ-29510-6.3.5.2.2-018" "REQ-29510-6.3.5.2.2-019" "REQ-29510-6.3.5.2.2-020"]
def requesterSlices := @Data.Subscription.requesterSnssais

/-- The requester's FQDN and SNPN let the NRF check the access to the producer. -/
@[req "REQ-29510-6.3.5.2.2-021" "REQ-29510-6.3.5.2.2-022"
  "REQ-29510-6.3.5.2.2-023" "REQ-29510-6.3.5.2.2-024"]
def requesterChecks : List R :=
  [permitted "requesterFqdn" .always ["FQDN of the consumer"],
   permitted "requesterSnpnList" .always ["SNPN of the consumer"]]

@[req "REQ-29510-6.3.5.2.2-025" "REQ-29510-6.3.5.2.2-026"]
def targetPlmn : R :=
  shall "targetPlmn" (.is "producer in a different PLMN or SNPN") ["PLMN ID of the producer"]

@[req "REQ-29510-6.3.5.2.2-027" "REQ-29510-6.3.5.2.2-028"]
def targetSnpn : R :=
  shall "targetSnpn" (.is "producer in a different SNPN") ["SNPN ID of the producer"]

@[req "REQ-29510-6.3.5.2.2-029" "REQ-29510-6.3.5.2.2-030"
  "REQ-29510-6.3.5.2.2-031" "REQ-29510-6.3.5.2.2-032"]
def byTypeSliceFilters : List R :=
  [permitted "targetSnssaiList" (.is "request for an NF type") ["S-NSSAIs of the producer"],
   permitted "targetNsiList" (.is "request for an NF type") ["NSIs of the producer"]]

@[req "REQ-29510-6.3.5.2.2-033" "REQ-29510-6.3.5.2.2-034"
  "REQ-29510-6.3.5.2.2-035" "REQ-29510-6.3.5.2.2-036"]
def setFilters : List R :=
  [permitted "targetNfSetId" (.is "request for an NF type") ["NF Set ID of the producer"],
   permitted "targetNfServiceSetId" (.is "request for a specific instance")
     ["NF Service Set ID of the producer"]]

@[req "REQ-29510-6.3.5.2.2-037"]
def serviceSetAllowed (allowedSets : List String) (set : String) : Bool := allowedSets.contains set

/-- An hSMF request in home routed roaming carries the home NRF token URI given by the NSSF. -/
@[req "REQ-29510-6.3.5.2.2-038" "REQ-29510-6.3.5.2.2-039"]
def hnrfAccessTokenUri : R :=
  shall "hnrfAccessTokenUri" (.is "hSMF request and URI returned by the NSSF")
    ["Access Token API URI of the home NRF"]

/-- A DCCF, or an NWDAF with MTLF asking models for another consumer, names the source NF. -/
@[req "REQ-29510-6.3.5.2.2-040" "REQ-29510-6.3.5.2.2-041"
  "REQ-29510-6.3.5.2.2-042" "REQ-29510-6.3.5.2.2-043"]
def sourceNfInstanceId : R :=
  shall "sourceNfInstanceId" (.is "request on behalf of a source NF or ML model consumer")
    ["NF instance id of the source"]

/-! ## Vendor, analytics and interoperability identifiers -/

/-- NWDAF with MTLF or AnLF, or a VFL server, requesting access for those services. -/
structure MlRequester where
  /-- NWDAF containing MTLF and/or AnLF asking for those services. -/
  mtlfOrAnlf : Bool := false
  /-- VFL server (NWDAF, internal AF, or NEF for an external AF). -/
  vflServer : Bool := false

@[req "REQ-29510-6.3.5.2.2-044" "REQ-29510-6.3.5.2.2-045"]
def vendorIdRequired (r : MlRequester) : Bool := r.mtlfOrAnlf
@[req "REQ-29510-6.3.5.2.2-046" "REQ-29510-6.3.5.2.2-047"]
def analyticsIdsRequired (r : MlRequester) : Bool := r.mtlfOrAnlf || r.vflServer

theorem vflServer_analytics (m : Bool) : analyticsIdsRequired ⟨m, true⟩ = true := by
  simp [analyticsIdsRequired]

@[req "REQ-29510-6.3.5.2.2-048" "REQ-29510-6.3.5.2.2-049"]
def interIndRequired (r : MlRequester) (supportsInterop : Bool) : Bool :=
  (r.mtlfOrAnlf && supportsInterop) || r.vflServer

@[req "REQ-29510-6.3.5.2.2-050" "REQ-29510-6.3.5.2.2-051"]
def sourceVendorId : R :=
  shall "sourceVendorId" (.is "MTLF requests models for another consumer") ["Vendor ID of it"]

@[req "REQ-29510-6.3.5.2.2-052" "REQ-29510-6.3.5.2.2-053"]
def afId : R :=
  shall "afId" (.is "VFL access to or for an external AF with that AF ID") ["AF ID"]

/-! ## `AccessTokenRsp` and `AccessTokenClaims` -/

/-- The token is the JWS compact serialization of the claims, of type `Bearer`. -/
@[req "REQ-29510-6.3.5.2.3-001" "REQ-29510-6.3.5.2.3-002"]
def tokenResponseRules : List R :=
  [shall "access_token" .always ["JWS Compact Serialization of the claims"],
   shall "token_type" .always ["Bearer"]]

/-- Lifetime in seconds; should be given unless known otherwise. -/
@[req "REQ-29510-6.3.5.2.3-003" "REQ-29510-6.3.5.2.3-004"]
def expiresIn : R := should "expires_in" (.not (.is "expiry available by other means"))

@[req "REQ-29510-6.3.5.2.3-005" "REQ-29510-6.3.5.2.3-006"
  "REQ-29510-6.3.5.2.3-007" "REQ-29510-6.3.5.2.3-008"]
def grantedScopesKnown := scopesKnown

/-- The scope may be omitted only when it is the requested one. -/
@[req "REQ-29510-6.3.5.2.3-009"]
def responseScope (requested granted : String) : Option String :=
  if granted == requested then none else some granted

theorem responseScope_effective (r g : String) : (responseScope r g).getD r = g := by
  unfold responseScope
  split
  · rename_i h
    simpa using (beq_iff_eq.mp h).symm
  · rfl

/-- The claims: issuer (the NRF), subject (the consumer), audience (producer instances or their
type) and granted scope, with the expiry. -/
@[req "REQ-29510-6.3.5.2.4-001" "REQ-29510-6.3.5.2.4-002"
  "REQ-29510-6.3.5.2.4-003" "REQ-29510-6.3.5.2.4-004"]
def standardClaims : List R :=
  [shall "iss" .always ["NF instance id of the NRF"],
   shall "sub" .always ["NF instance id of the consumer"],
   shall "aud" .always ["producer instance ids or producer NF type"],
   shall "scope" .always ["authorized services and scopes"]]

@[req "REQ-29510-6.3.5.2.4-005"]
def expiryClaim : R := shall "exp" .always ["expiration time"]

/-- Claims about the networks of consumer and producer, sent when the NRF supports them; a
producer ignores those it does not understand. -/
@[req "REQ-29510-6.3.5.2.4-006" "REQ-29510-6.3.5.2.4-008"]
def consumerNetworkClaims : List R :=
  [shall "consumerPlmnId" (.is "NRF supports the consumer PLMN claim"),
   shall "consumerSnpnId" (.is "NRF supports the consumer SNPN claim")]

@[req "REQ-29510-6.3.5.2.4-010" "REQ-29510-6.3.5.2.4-012" "REQ-29510-6.3.5.2.4-013"]
def producerNetworkClaims : List R :=
  [shall "producerPlmnId" (.is "producer in a PLMN and NRF supports the claim"),
   shall "producerSnpnId" (.is "producer in an SNPN and NRF supports the claim")
     ["SNPN ID of the producer"]]

/-- A producer drops the optional claims it does not understand and keeps the rest of the token. -/
@[req "REQ-29510-6.3.5.2.4-007" "REQ-29510-6.3.5.2.4-009"
  "REQ-29510-6.3.5.2.4-011" "REQ-29510-6.3.5.2.4-014"]
def understoodClaims (understood : List String) (claims : List (String × String)) :
    List (String × String) :=
  claims.filter fun c => understood.contains c.1

@[req "REQ-29510-6.3.5.2.4-016" "REQ-29510-6.3.5.2.4-018"
  "REQ-29510-6.3.5.2.4-021" "REQ-29510-6.3.5.2.4-024"]
theorem understoodClaims_keeps (u : List String) (claims : List (String × String))
    (c : String × String) (hc : c ∈ claims) (hu : u.contains c.1 = true) :
    c ∈ understoodClaims u claims := by
  exact List.mem_filter.mpr ⟨hc, hu⟩

@[req "REQ-29510-6.3.5.2.4-015" "REQ-29510-6.3.5.2.4-017"]
def producerSliceClaims : List R :=
  [permitted "producerSnssaiList" (.is "NRF supports the claim") ["authorized S-NSSAIs"],
   permitted "producerNsiList" (.is "NRF supports the claim") ["authorized NSIs"]]

@[req "REQ-29510-6.3.5.2.4-019" "REQ-29510-6.3.5.2.4-020"]
def producerNfSetId : R :=
  permitted "producerNfSetId" (.is "NRF supports it and audience is an NF type") ["NF Set ID"]

@[req "REQ-29510-6.3.5.2.4-022" "REQ-29510-6.3.5.2.4-023"]
def producerServiceSetId : R :=
  permitted "producerNfServiceSetId" (.has "targetNfServiceSetId") ["NF Service Set ID"]

@[req "REQ-29510-6.3.5.2.4-025" "REQ-29510-6.3.5.2.4-026" "REQ-29510-6.3.5.2.4-027"]
def sourceNfClaim : R :=
  shall "sourceNfInstanceId" (.is "NRF supports the source NF claim")
    ["NF instance id of the source NF or ML model consumer"]

@[req "REQ-29510-6.3.5.2.4-028" "REQ-29510-6.3.5.2.4-029"]
def analyticsIdListClaim : R :=
  shall "analyticsIdList" (.is "producer NWDAF with MTLF or AnLF, or VFL")

@[req "REQ-29510-6.3.5.2.4-030"]
def resourceContentFilters : R :=
  permitted "applicableResourceContentFilters" (.is "NRF supports the claim")

/-- `iat` is a NumericDate; the age of the token follows from it. -/
@[req "REQ-29510-6.3.5.2.4-031" "REQ-29510-6.3.5.2.4-032"]
def tokenAge (iat now : Nat) : Nat := now - iat

@[req "REQ-29510-6.3.5.2.4-033" "REQ-29510-6.3.5.2.4-034"]
def afIdClaim : R :=
  shall "afId" (.is "token for access to an external AF in VFL") ["AF ID"]

@[req "REQ-29510-6.3.5.2.4-035"]
def interOpIndList : R := permitted "interOpIndList" (.is "VFL access requested")

/-! ## Errors, key retrieval and binary data -/

@[req "REQ-29510-6.3.5.2.5-001"]
def errorRules : R := shall "error" .always ["error of RFC 6749 clause 5.2"]
@[req "REQ-29510-6.3.5.2.5-002" "REQ-29510-6.3.5.2.5-003"]
def errorDetails : List R :=
  [permitted "error_description" .always ["human readable information"],
   permitted "error_uri" .always ["URI of human readable information"]]

@[req "REQ-29510-6.3.5.2.6-001"]
def vendorList : R := shall "vendorList" .always ["vendors allowed to retrieve ML models"]

/-- The header parameters are a map keyed by the parameter name. -/
@[req "REQ-29510-6.3.5.2.7-001"]
def headerParameters (params : List (String × String)) : Bool :=
  (params.map (·.1)).eraseDups == params.map (·.1)

@[req "REQ-29510-6.3.5.2.8-001" "REQ-29510-6.3.5.2.8-002" "REQ-29510-6.3.5.2.8-003"]
def retrieveKeyRspAttributes : List R :=
  [permitted "rawPublicKey" .always ["base64 Raw Public Key"],
   permitted "x509Certificate" .always ["reference to a DER X.509 certificate"],
   permitted "x509CertificateChain" .always ["reference to a DER CMS certificate chain"]]

/-- The binary data types and their media types. -/
inductive Binary where
  | certificate | certificateChain
  deriving DecidableEq, Repr

@[req "REQ-29510-6.3.5.5.1-001"]
def binaryTypes : List Binary := [.certificate, .certificateChain]

@[req "REQ-29510-6.3.5.5.2-001"]
def certificateContentType : String := "application/pkix-cert"
@[req "REQ-29510-6.3.5.5.3-001"]
def chainContentType : String := "application/pkcs7-mime"

/-- OAuth errors from the NRF, TS 29.500 errors from SCP or SEPP. -/
@[req "REQ-29510-6.3.6.1-001"]
def errorFamily (fromProxy : Bool) : String :=
  if fromProxy then "TS 29.500 clause 5.2.7.4" else "RFC 6749"
@[req "REQ-29510-6.3.6.2-001"]
def protocolErrors : String := "TS 29.500 clause 5.2.7"

end FiveGLean.TS29510.ApiAuth
