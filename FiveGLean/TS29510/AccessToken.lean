/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29510.Discovery

/-!
# TS 29.510: Nnrf_AccessToken and Nnrf_Bootstrapping services (clauses 5.4, 5.5)

Executable model of the `Nnrf_AccessToken` service (clause 5.4) and the
`Nnrf_Bootstrapping` service (clause 5.5):

* Endpoints and HTTP request builders: Token Endpoint (`{nrfApiRoot}/oauth2/token`,
  POST), Retrieve Key endpoint (`{nrfApiRoot}/oauth2/retrieve-key`, POST), and
  Bootstrapping Endpoint (`{nrfApiRoot}/bootstrapping`, GET), reusing HTTP methods,
  status code helpers, and `ProblemDetails` from `FiveGLean.TS29500.StatusCodes`;
* Access token data model: `AccessTokenReq` (Table 6.3.5.2.2-1), `Audience`,
  `AccessTokenClaims` (Table 6.3.5.2.4-1), `JwsHeader`, `JwtAccessToken`,
  `jwsCompactSerialize`, `AccessTokenRsp` (Table 6.3.5.2.3-1), `OAuthErrorCode`, and
  `AccessTokenErr` (Table 6.3.5.2.5-1);
* NRF decision logic (`decideTokenRequest`): transport and client-certificate checks,
  operator-policy missing-parameter rejection (`403 Forbidden` with `ProblemDetails`),
  redirection (`3xx` with `Location`), NF profile lookup and authorization over the
  reused `NrfState` / `NfProfile` from `FiveGLean.TS29510.Management`, scope
  intersection, JWT/JWS signing, and Bearer response assembly;
* Intermediate forwarding NRF (`nrf1SubmitForward`, `nrf2ForwardStep`,
  `nrf3HandleForwarded`, `executeForwardFlow`) and intermediate redirecting NRF
  (`nrf1SubmitRedirect`, `nrf2RedirectStep`, `nrf3HandleRedirected`,
  `executeRedirectFlow`), reusing `NextHopSource` from `FiveGLean.TS29510.Discovery`;
* `Nnrf_AccessToken_RetrieveKey` (`RetrieveKeyReq`, `RetrieveKeyRsp`,
  `RetrieveKeyCause`, `decideRetrieveKey`);
* `Nnrf_Bootstrapping` (`shouldBootstrap`, `BootstrappingInfo`,
  `decideBootstrapping`);
* Proved properties (N3): granted token audience and scope match the request and the
  target NF profile; unauthorized requests and certificate mismatches yield no token;
  redirects produce a 3xx status with a `Location` header (307 with target host for
  intermediate redirecting NRFs); unsupported parameters do not alter the decision;
  `responseScope` is omitted iff granted equals requested; forwarding rewrites the
  originator and recipient to NRF-2 and NRF-3.

All declarations live in `FiveGLean.TS29510.AccessToken`.
-/

namespace FiveGLean.TS29510.AccessToken

open FiveGLean.Spec
open FiveGLean.TS29500
open FiveGLean.TS29510

/-! ## URI helpers and HTTP method metadata -/

/-- Token Endpoint URI for OAuth 2.0 Access Token Requests (clause 5.4.2.2.1). -/
@[req "REQ-29510-5.4.2.2.1-002"]
def tokenEndpoint (nrfApiRoot : String) : String :=
  nrfApiRoot ++ "/oauth2/token"

/-- Retrieve Key custom operation URI (clause 5.4.2.3.1). -/
@[req "REQ-29510-5.4.2.3.1-001"]
def retrieveKeyEndpoint (nrfApiRoot : String) : String :=
  nrfApiRoot ++ "/oauth2/retrieve-key"

/-- Bootstrapping Endpoint URI (clause 5.5.2.2.1). -/
@[req "REQ-29510-5.5.2.2.1-002"]
def bootstrappingEndpoint (nrfApiRoot : String) : String :=
  nrfApiRoot ++ "/bootstrapping"

/-- Extract the host (authority) portion of an HTTP/HTTPS URI. -/
def uriHost (uri : String) : String :=
  let afterScheme :=
    match uri.splitOn "://" with
    | [_, rest] => rest
    | _ => uri
  match afterScheme.splitOn "/" with
  | host :: _ => host
  | [] => afterScheme

/-- Minimal HTTP invocation descriptor binding method, target URI, and content type. -/
structure HttpCallDesc where
  /-- HTTP method (`POST` or `GET`). -/
  method : HttpMethod
  /-- Target resource URI. -/
  uri : String
  /-- Request `Content-Type` header, if a body is carried. -/
  contentType : Option String := none
  /-- Accepted response media type. -/
  accept : String := "application/json"
  deriving DecidableEq, Repr

/-- HTTP call descriptor for `Nnrf_AccessToken_Get` (POST to Token Endpoint). -/
@[req "REQ-29510-5.4.2.2.1-001"]
def buildTokenHttpRequest (nrfApiRoot : String) : HttpCallDesc :=
  { method := .post
    uri := tokenEndpoint nrfApiRoot
    contentType := some "application/x-www-form-urlencoded"
    accept := "application/json" }

/-- HTTP call descriptor for `Nnrf_AccessToken_RetrieveKey` (POST). -/
@[req "REQ-29510-5.4.2.3.1-001"]
def buildRetrieveKeyHttpRequest (nrfApiRoot : String) : HttpCallDesc :=
  { method := .post
    uri := retrieveKeyEndpoint nrfApiRoot
    contentType := some "application/json"
    accept := "application/json" }

/-- HTTP call descriptor for `Nnrf_Bootstrapping_Get` (GET). -/
@[req "REQ-29510-5.5.2.2.1-001"]
def buildBootstrappingHttpRequest (nrfApiRoot : String) : HttpCallDesc :=
  { method := .get
    uri := bootstrappingEndpoint nrfApiRoot
    contentType := none
    accept := "application/3gppHal+json" }

/-! ## Access token request, claims, JWT/JWS, response, and errors -/

/-- Access Token Request parameters (Table 6.3.5.2.2-1). -/
@[req "REQ-29510-5.4.2.2.1-003"]
structure AccessTokenReq where
  /-- OAuth 2.0 grant type; must be `"client_credentials"`. -/
  grantType : String := "client_credentials"
  /-- NF instance ID of the requester (NF Service Consumer). -/
  nfInstanceId : String
  /-- NF type of the requester, required for NF-type-scoped requests. -/
  nfType : Option String := none
  /-- NF type of the target NF Service Producer, for NF-type-scoped requests. -/
  targetNfType : Option String := none
  /-- Requested space-separated scope tokens (service names / resource scopes). -/
  scope : List String := []
  /-- Target NF instance ID, when requesting a token for a specific producer instance. -/
  targetNfInstanceId : Option String := none
  /-- PLMN ID of the requester NF Service Consumer. -/
  requesterPlmn : Option PlmnId := none
  /-- S-NSSAIs of the requester NF Service Consumer (opaque strings). -/
  requesterSnssaiList : List String := []
  /-- FQDN of the requester NF Service Consumer. -/
  requesterFqdn : Option String := none
  /-- SNPN identifiers of the requester NF Service Consumer. -/
  requesterSnpnList : List String := []
  /-- Target PLMN ID of the NF Service Producer. -/
  targetPlmn : Option PlmnId := none
  /-- Target SNPN ID of the NF Service Producer. -/
  targetSnpn : Option String := none
  /-- Target S-NSSAIs for NF-type-scoped requests. -/
  targetSnssaiList : List String := []
  /-- Target NSI identifiers for NF-type-scoped requests. -/
  targetNsiList : List String := []
  /-- Target NF Set ID. -/
  targetNfSetId : Option String := none
  /-- Target NF Service Set ID. -/
  targetNfServiceSetId : Option String := none
  /-- Home NRF Access Token API URI for home-routed roaming. -/
  hnrfAccessTokenUri : Option String := none
  /-- Source NF instance ID for delegated requests (e.g. DCCF/NWDAF). -/
  sourceNfInstanceId : Option String := none
  /-- Vendor ID of a requester of ML model services. -/
  vendorId : Option String := none
  /-- Interoperability indicator per analytics ID: the vendors able to use the models. -/
  requesterInterIndList : List (String × List String) := []
  /-- Request parameters not supported by this NRF (to be ignored). -/
  unsupportedParams : List (String × String) := []
  deriving DecidableEq, Repr

/-- The vendor and interoperability attributes that a requester of ML model services sends:
`vendorId` for an NWDAF with MTLF or AnLF, the indicators when an interoperable MTLF asks for MTLF
services or a VFL server asks for VFL services. -/
@[req "REQ-29510-6.3.5.2.2-044" "REQ-29510-6.3.5.2.2-048" "REQ-29510-6.3.5.2.2-049"]
def AccessTokenReq.mlAttributesPresent (mtlfOrAnlf mtlfInterop vflServer : Bool)
    (req : AccessTokenReq) : Bool :=
  (!mtlfOrAnlf || req.vendorId.isSome) &&
    (!(mtlfInterop || vflServer) || !req.requesterInterIndList.isEmpty)

/-- Ignore unsupported parameters in an Access Token Request so processing proceeds
with the remaining supported parameters (clause 5.4.2.2.1). -/
@[req "REQ-29510-5.4.2.2.1-006"]
def stripUnsupportedParams (req : AccessTokenReq) : AccessTokenReq :=
  { req with unsupportedParams := [] }

/-- Audience claim (`aud`) in `AccessTokenClaims` (Table 6.3.5.2.4-1). -/
inductive Audience where
  /-- Specific target NF Service Producer instance ID(s). -/
  | nfInstances (ids : List String)
  /-- Target NF Service Producer type (when no specific instance is targeted). -/
  | nfType (name : String)
  deriving DecidableEq, Repr

/-- JWS algorithm used to protect an access token (RFC 7515 / TS 33.501 clause 13.4.1). -/
inductive JwsAlg where
  /-- Digital signature (e.g. `RS256` or `ES256`). -/
  | digitalSignature (alg : String)
  /-- Message Authentication Code (e.g. `HS256`). -/
  | mac (alg : String)
  deriving DecidableEq, Repr

/-- Canonical JWS `alg` header string. -/
def JwsAlg.name : JwsAlg → String
  | .digitalSignature a => a
  | .mac a => a

/-- JWS protected header for an access token. -/
structure JwsHeader where
  /-- Signing or MAC algorithm identifier. -/
  alg : JwsAlg
  /-- Token type (`"JWT"`). -/
  typ : String := "JWT"
  /-- Optional key identifier (`kid`). -/
  kid : Option String := none
  deriving DecidableEq, Repr

/-- OAuth 2.0 access token claims (Table 6.3.5.2.4-1). -/
structure AccessTokenClaims where
  /-- Issuer (`iss`): NF instance ID of the issuing NRF. -/
  iss : String
  /-- Subject (`sub`): NF instance ID of the NF Service Consumer. -/
  sub : String
  /-- Audience (`aud`): target NF instance ID(s) or NF type. -/
  aud : Audience
  /-- Authorized scope tokens (service names / resource scopes). -/
  scope : List String
  /-- Expiration time (`exp`, logical epoch seconds). -/
  exp : Nat
  /-- Issued-at time (`iat`, logical epoch seconds). -/
  iat : Option Nat := none
  /-- Consumer PLMN ID, when included. -/
  consumerPlmnId : Option PlmnId := none
  /-- Producer PLMN ID, when included. -/
  producerPlmnId : Option PlmnId := none
  /-- Authorized producer S-NSSAIs. -/
  producerSnssaiList : List String := []
  /-- Authorized producer NSIs. -/
  producerNsiList : List String := []
  /-- Producer NF Set ID (when audience is an NF type). -/
  producerNfSetId : Option String := none
  /-- Producer NF Service Set ID. -/
  producerNfServiceSetId : Option String := none
  /-- Source NF instance ID for delegated requests. -/
  sourceNfInstanceId : Option String := none
  deriving DecidableEq, Repr

/-- Structured representation of a signed JWT access token (RFC 7519). -/
@[req "REQ-29510-5.4.2.2.1-012"]
structure JwtAccessToken where
  /-- JWS protected header. -/
  header : JwsHeader
  /-- Encoded claims object (`AccessTokenClaims`). -/
  claims : AccessTokenClaims
  /-- Cryptographic signature or MAC tag produced over header and payload. -/
  signature : String
  deriving DecidableEq, Repr

/-- Encode a list of space-separated scope tokens as a single OAuth 2.0 scope string. -/
def formatScope (scopes : List String) : String :=
  String.intercalate " " scopes

/-- Serialize `AccessTokenClaims` into a deterministic JSON-like string representation. -/
def encodeClaimsJson (c : AccessTokenClaims) : String :=
  let audStr :=
    match c.aud with
    | .nfInstances ids => "inst:" ++ String.intercalate "," ids
    | .nfType t => "type:" ++ t
  "{\"iss\":\"" ++ c.iss ++ "\",\"sub\":\"" ++ c.sub ++
    "\",\"aud\":\"" ++ audStr ++ "\",\"scope\":\"" ++ formatScope c.scope ++
    "\",\"exp\":" ++ toString c.exp ++ "}"

/-- Construct a JWS-protected JWT access token by attaching a signature or MAC tag
over the header and JSON claims payload (clause 5.4.2.2.1 / RFC 7515 / TS 33.501). -/
@[req "REQ-29510-5.4.2.2.1-013"]
def buildSignedToken (alg : JwsAlg) (kid : Option String) (claims : AccessTokenClaims)
    (sign : JwsAlg → String → String) : JwtAccessToken :=
  let header : JwsHeader := { alg, typ := "JWT", kid }
  let payload := encodeClaimsJson claims
  let sigInput := header.alg.name ++ "." ++ payload
  { header, claims, signature := sign alg sigInput }

/-- JWS Compact Serialization encoding as `<header>.<payload>.<signature>`
(clause 5.4.2.2.1 / RFC 7515 clause 7.1). -/
@[req "REQ-29510-5.4.2.2.1-014"]
def jwsCompactSerialize (tok : JwtAccessToken) : String :=
  let hdr := "typ=" ++ tok.header.typ ++ ",alg=" ++ tok.header.alg.name ++
    match tok.header.kid with
    | some k => ",kid=" ++ k
    | none => ""
  let payload := encodeClaimsJson tok.claims
  hdr ++ "." ++ payload ++ "." ++ tok.signature

/-- Compute the optional `expires_in` value for `AccessTokenRsp` (clause 5.4.2.2.1).
When expiration is provided out of band, `none` may be returned; otherwise `some ttl`. -/
@[req "REQ-29510-5.4.2.2.1-010"]
def computeExpiresIn (ttl : Nat) (externallyKnown : Bool := false) : Option Nat :=
  if externallyKnown then none else some ttl

/-- Compute the optional `scope` attribute in `AccessTokenRsp` (clause 5.4.2.2.1):
omitted (`none`) if equal to the requested scope, otherwise `some granted`. -/
@[req "REQ-29510-5.4.2.2.1-011"]
def responseScope (requested granted : List String) : Option String :=
  if granted == requested then none else some (formatScope granted)

/-- Access Token Response body (Table 6.3.5.2.3-1). -/
@[req "REQ-29510-5.4.2.2.1-009"]
structure AccessTokenRsp where
  /-- JWS Compact Serialized access token string. -/
  accessToken : String
  /-- Token type, always `"Bearer"` on success. -/
  tokenType : String := "Bearer"
  /-- Optional lifetime in seconds (`expires_in`). -/
  expiresIn : Option Nat := none
  /-- Granted scopes when different from the requested scope. -/
  scope : Option String := none
  /-- Structured token kept alongside the compact string for formal verification. -/
  jwt : JwtAccessToken
  deriving DecidableEq, Repr

/-- OAuth 2.0 error codes permitted in `AccessTokenErr` (Table 6.3.5.2.5-1). -/
inductive OAuthErrorCode where
  | invalidRequest
  | invalidClient
  | invalidGrant
  | unauthorizedClient
  | unsupportedGrantType
  | invalidScope
  deriving DecidableEq, Repr

/-- Wire string of an OAuth 2.0 error code. -/
def OAuthErrorCode.toString : OAuthErrorCode → String
  | .invalidRequest => "invalid_request"
  | .invalidClient => "invalid_client"
  | .invalidGrant => "invalid_grant"
  | .unauthorizedClient => "unauthorized_client"
  | .unsupportedGrantType => "unsupported_grant_type"
  | .invalidScope => "invalid_scope"

/-- Access Token Error JSON object (Table 6.3.5.2.5-1). -/
@[req "REQ-29510-5.4.2.2.1-015"]
structure AccessTokenErr where
  /-- OAuth 2.0 error code. -/
  error : OAuthErrorCode
  /-- Optional human-readable error description. -/
  errorDescription : Option String := none
  /-- Optional URI providing error details. -/
  errorUri : Option String := none
  deriving DecidableEq, Repr

/-- Body of an HTTP response on the Token Endpoint. -/
inductive TokenBody where
  | empty
  | token (rsp : AccessTokenRsp)
  | oauthErr (err : AccessTokenErr)
  | problem (details : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP response returned by `Nnrf_AccessToken_Get`. -/
structure TokenResponse where
  /-- HTTP status code (validated against `TS29500.statusClassOf`). -/
  code : Nat
  /-- Response payload. -/
  body : TokenBody := .empty
  /-- `Location` header URI for 3xx redirections. -/
  location : Option String := none
  deriving DecidableEq, Repr

/-- Helper to construct a `400 Bad Request` or `401 Unauthorized` OAuth 2.0 error response. -/
def tokenErrorResponse (code : Nat) (err : OAuthErrorCode)
    (desc : Option String := none) : TokenResponse :=
  let status := if code == 401 then 401 else 400
  { code := status, body := .oauthErr { error := err, errorDescription := desc } }

/-- Helper to construct a 3xx redirect response with a `Location` header pointing to
another NRF service instance (clause 5.4.2.2.1). -/
@[req "REQ-29510-5.4.2.2.1-016"]
def tokenRedirectResponse (targetUri : String) (status : Nat := 307) : TokenResponse :=
  let code := if statusClassOf status == some .redirection then status else 307
  { code, body := .empty, location := some targetUri }

/-- Helper to check whether a response carries a granted access token. -/
def TokenResponse.hasToken (r : TokenResponse) : Bool :=
  match r.body with
  | .token _ => true
  | _ => false

/-! ## Client certificate, policy, and NRF state configuration -/

/-- Consumer authentication and certificate attributes presented with a request. -/
structure AuthContext where
  /-- Outcome of transport/NDS/physical authentication (TS 33.501 clause 13.3.1). -/
  transportAuthenticated : Bool := true
  /-- NF type from the consumer's public key certificate, when verified. -/
  certNfType : Option String := none
  /-- NF instance ID from the consumer's public key certificate, when verified. -/
  certNfInstanceId : Option String := none
  /-- Whether to verify request attributes against the client certificate. -/
  checkCertAttributes : Bool := true
  deriving DecidableEq, Repr

/-- Verify that request input attributes (`nfType`, `nfInstanceId`) match the consumer's
public key certificate when attribute verification is enabled (clause 5.4.2.2.1). -/
@[req "REQ-29510-5.4.2.2.1-007" "REQ-29510-5.4.2.2.1-008"]
def verifyClientCert (auth : AuthContext) (req : AccessTokenReq) : Bool :=
  if !auth.checkCertAttributes then true
  else
    let typeOk :=
      match auth.certNfType, req.nfType with
      | some certT, some reqT => certT == reqT
      | _, _ => true
    let idOk :=
      match auth.certNfInstanceId with
      | some certId => certId == req.nfInstanceId
      | none => true
    typeOk && idOk

/-- Operator policy specifying requester attributes that must be present to authorize
an access token request (clause 5.4.2.2.1). -/
structure TokenPolicy where
  /-- Whether `requesterSnssaiList` is required for authorization. -/
  requireRequesterSnssai : Bool := false
  /-- Whether `requesterPlmn` is required for authorization. -/
  requireRequesterPlmn : Bool := false
  /-- Whether `requesterFqdn` is required for authorization. -/
  requireRequesterFqdn : Bool := false
  deriving DecidableEq, Repr

/-- Return the missing policy-required parameter names (empty if all satisfied).
When non-empty, the NRF may respond with `403 Forbidden` and `ProblemDetails`
(`cause = "MISSING_PARAMETER"`, `invalidParams = missing`). -/
@[req "REQ-29510-5.4.2.2.1-017"]
def checkOperatorPolicyMissingInfo (policy : TokenPolicy) (req : AccessTokenReq) :
    List String :=
  (if policy.requireRequesterSnssai && req.requesterSnssaiList.isEmpty then
    ["requesterSnssaiList"] else []) ++
  (if policy.requireRequesterPlmn && req.requesterPlmn.isNone then
    ["requesterPlmn"] else []) ++
  (if policy.requireRequesterFqdn && req.requesterFqdn.isNone then
    ["requesterFqdn"] else [])

/-- Split a comma-separated string stored in `NfProfile.other` into tokens. -/
private def splitCsv (s : String) : List String :=
  (s.splitOn ",").filter (fun x => !x.isEmpty)

/-- Check whether an optional comma-separated allowlist in `NfProfile.other` permits `val`. -/
private def csvAllows (entry : Option String) (val : Option String) : Bool :=
  match entry with
  | none => true
  | some raw =>
    let allowed := splitCsv raw
    if allowed.isEmpty then true
    else match val with
      | none => false
      | some v => allowed.contains v

/-- Check whether the consumer `req` is authorized by target profile `p`'s
`allowedNfTypes`, `allowedNfDomains`, and `allowedPlmns` attributes (in `p.other`). -/
def isAuthorizedForProfile (req : AccessTokenReq) (p : NfProfile) : Bool :=
  let plmnStr := req.requesterPlmn.map (fun plmn => plmn.mcc ++ "-" ++ plmn.mnc)
  csvAllows (kvFind p.other "allowedNfTypes") req.nfType &&
    csvAllows (kvFind p.other "allowedNfDomains") req.requesterFqdn &&
    csvAllows (kvFind p.other "allowedPlmns") plmnStr

/-- Compute the authorized scopes for target profile `p`: requested scopes offered by `p`. -/
def grantedScopesForProfile (req : AccessTokenReq) (p : NfProfile) : List String :=
  req.scope.filter (fun sc => p.nfServices.contains sc)

/-- Stored public-key material for `Nnrf_AccessToken_RetrieveKey`. -/
inductive KeyMaterial where
  /-- Base64-encoded raw public key (`rawPubKey`). -/
  | rawPubKey (data : String)
  /-- Reference to an ASN.1 DER X.509 certificate (`x509Cert`). -/
  | x509Cert (ref : String)
  /-- Reference to a CMS ASN.1 DER certificate chain (`certChain`). -/
  | certChain (ref : String)
  deriving DecidableEq, Repr

/-- Entry in the NRF's signing/verification key store. -/
structure KeyEntry where
  /-- NF instance ID of the token issuer. -/
  issuer : String
  /-- Key identifier (`kid`) header parameter value. -/
  kid : String
  /-- Public key material returned by Retrieve Key. -/
  material : KeyMaterial
  deriving DecidableEq, Repr

/-- Configuration and local tables of an NRF supporting `Nnrf_AccessToken` and
`Nnrf_Bootstrapping`, reusing `NrfState` from `FiveGLean.TS29510.Management`. -/
structure NrfTokenState where
  /-- Reused NRF database of registered NF profiles and global configuration. -/
  nrf : NrfState := {}
  /-- NF instance ID of this NRF (used as JWT `iss` claim). -/
  nrfInstanceId : String
  /-- NRF Set ID, if this NRF belongs to an NRF set. -/
  nrfSetId : Option String := none
  /-- Base API root URI (`{scheme}://{authority}`) of this NRF. -/
  nrfApiRoot : String
  /-- Whether this NRF exposes the `Nnrf_AccessToken_RetrieveKey` URI (clause 5.4.1). -/
  exposeRetrieveKey : Bool := true
  /-- Default token lifetime in seconds (`expires_in`). -/
  tokenTtl : Nat := 3600
  /-- Whether token lifetime is provided out of band (omitting `expires_in`). -/
  ttlExternallyKnown : Bool := false
  /-- Current logical timestamp in seconds. -/
  now : Nat := 0
  /-- JWS algorithm used to protect issued tokens. -/
  jwsAlg : JwsAlg := .digitalSignature "RS256"
  /-- Optional key identifier (`kid`) placed in the JWS header. -/
  jwsKid : Option String := some "nrf-key-1"
  /-- Operator policy requiring optional requester attributes. -/
  policy : TokenPolicy := {}
  /-- Redirect status code when `nrf.cfg.redirectTo` is set. -/
  redirectStatus : Nat := 307
  /-- Stored verification keys served by `Nnrf_AccessToken_RetrieveKey`. -/
  keys : List KeyEntry := []
  /-- Feature bitmasks advertised via `Nnrf_Bootstrapping` (`nrfFeatures`). -/
  nrfFeatures : List (String × String) := []
  /-- Per-service `oauth2Required` flags advertised via `Nnrf_Bootstrapping`. -/
  oauth2Required : List (String × Bool) := []
  /-- Whether bootstrapping is available on this NRF (false simulates 400 failure). -/
  bootstrappingHealthy : Bool := true
  deriving DecidableEq, Repr

/-- URI of the Retrieve Key endpoint when exposed by this NRF (clause 5.4.1). -/
@[req "REQ-29510-5.4.1-001"]
def NrfTokenState.retrieveKeyUri (st : NrfTokenState) : Option String :=
  if st.exposeRetrieveKey then some (retrieveKeyEndpoint st.nrfApiRoot) else none

/-- Default deterministic placeholder signature function used for executable testing. -/
def placeholderSign (alg : JwsAlg) (input : String) : String :=
  "sig_" ++ alg.name ++ "_" ++ toString input.length

/-! ## Access token grant decision (clause 5.4.2.2.1) -/

/-- Resolve the target NF profile(s) from the reused `NrfState` matching `req`. -/
def resolveTargetProfiles (nrf : NrfState) (req : AccessTokenReq) : List NfProfile :=
  match req.targetNfInstanceId with
  | some tid =>
    match nrf.findNf tid with
    | some e => if e.profile.nfStatus == .registered then [e.profile] else []
    | none => []
  | none =>
    match req.targetNfType with
    | some ttype =>
      (nrf.nfs.filter fun row =>
        row.2.profile.nfStatus == .registered && row.2.profile.nfType == ttype).map (·.2.profile)
    | none => []

/-- Determine the JWT `aud` claim for a validated request. -/
def computeAudience (req : AccessTokenReq) : Option Audience :=
  match req.targetNfInstanceId with
  | some tid => some (.nfInstances [tid])
  | none => req.targetNfType.map Audience.nfType

/-- Validate mandatory parameters of an `AccessTokenReq` (grant type, non-empty consumer
instance ID, non-empty scope, and either `targetNfInstanceId` or `targetNfType`). -/
def validateAccessTokenReq (req : AccessTokenReq) : Option OAuthErrorCode :=
  if req.grantType != "client_credentials" then some .unsupportedGrantType
  else if req.nfInstanceId.isEmpty || req.scope.isEmpty then some .invalidRequest
  else if req.targetNfInstanceId.isNone && req.targetNfType.isNone then some .invalidRequest
  else if req.targetNfInstanceId.isNone && req.nfType.isNone then some .invalidRequest
  else none

/-- Compute the intersection of authorized scopes across matched target profiles. -/
def authorizedScopesForTargets (req : AccessTokenReq) (targets : List NfProfile) :
    List String :=
  match targets with
  | [] => []
  | [p] => grantedScopesForProfile req p
  | p :: ps =>
    req.scope.filter fun sc =>
      (p :: ps).all fun prof => prof.nfServices.contains sc

/-- Decide an `Nnrf_AccessToken_Get` request over `st : NrfTokenState`.
Unsupported parameters in `req.unsupportedParams` are stripped and ignored first.
Returns `200 OK` with a Bearer JWS token on success, `3xx` with `Location` on
redirection, `403 Forbidden` with `ProblemDetails` on policy-missing attributes,
or `400`/`401` with `AccessTokenErr` on validation or authorization failure. -/
@[req "REQ-29510-5.4.2.2.1-006" "REQ-29510-5.4.2.2.1-008"
  "REQ-29510-5.4.2.2.1-009" "REQ-29510-5.4.2.2.1-015"]
def decideTokenRequest (st : NrfTokenState) (rawReq : AccessTokenReq)
    (auth : AuthContext := {})
    (sign : JwsAlg → String → String := placeholderSign) : TokenResponse :=
  let req := stripUnsupportedParams rawReq
  match st.nrf.cfg.redirectTo with
  | some targetUri => tokenRedirectResponse targetUri st.redirectStatus
  | none =>
    if !auth.transportAuthenticated then
      tokenErrorResponse 401 .unauthorizedClient (some "transport authentication failed")
    else if !verifyClientCert auth req then
      tokenErrorResponse 400 .invalidClient (some "client certificate attribute mismatch")
    else
      match validateAccessTokenReq req with
      | some err => tokenErrorResponse 400 err (some "invalid access token request")
      | none =>
        let missing := checkOperatorPolicyMissingInfo st.policy req
        if !missing.isEmpty then
          { code := 403
            body := .problem
              { status := some 403
                cause := some "MISSING_PARAMETER"
                invalidParams := FiveGLean.TS29571.InvalidParam.ofNames missing } }
        else
          let targets := resolveTargetProfiles st.nrf req
          if targets.isEmpty then
            tokenErrorResponse 400 .invalidGrant (some "target NF not found")
          else if !(targets.all (isAuthorizedForProfile req)) then
            tokenErrorResponse 401 .unauthorizedClient (some "consumer not authorized for target NF")
          else
            let granted := authorizedScopesForTargets req targets
            if granted.isEmpty then
              tokenErrorResponse 400 .invalidScope (some "no requested scope offered by target NF")
            else
              match computeAudience req with
              | none => tokenErrorResponse 400 .invalidRequest (some "missing audience")
              | some aud =>
                let claims : AccessTokenClaims :=
                  { iss := st.nrfInstanceId
                    sub := req.nfInstanceId
                    aud := aud
                    scope := granted
                    exp := st.now + st.tokenTtl
                    iat := some st.now
                    consumerPlmnId := req.requesterPlmn
                    producerPlmnId := req.targetPlmn
                    producerSnssaiList := req.targetSnssaiList
                    producerNsiList := req.targetNsiList
                    producerNfSetId := req.targetNfSetId
                    producerNfServiceSetId := req.targetNfServiceSetId
                    sourceNfInstanceId := req.sourceNfInstanceId }
                let jwt := buildSignedToken st.jwsAlg st.jwsKid claims sign
                let rsp : AccessTokenRsp :=
                  { accessToken := jwsCompactSerialize jwt
                    tokenType := "Bearer"
                    expiresIn := computeExpiresIn st.tokenTtl st.ttlExternallyKnown
                    scope := responseScope req.scope granted
                    jwt := jwt }
                { code := 200, body := .token rsp }

/-! ## Multi-NRF forwarding and redirection (clauses 5.4.2.2.2, 5.4.2.2.3) -/

/-- Routing entry mapping a target NF type or PLMN/SUPI hint to a next-hop NRF URI,
reusing `NextHopSource` (`preconfigured` / `registered`) from `Discovery.lean`. -/
@[req "REQ-29510-5.4.2.2.2-005" "REQ-29510-5.4.2.2.2-006" "REQ-29510-5.4.2.2.2-007"]
structure TokenNextHopEntry where
  /-- Optional target PLMN matched against `req.targetPlmn`. -/
  targetPlmn : Option PlmnId := none
  /-- Optional target NF type matched against `req.targetNfType`. -/
  targetNfType : Option String := none
  /-- Next-hop NRF API root URI (e.g. `"https://nrf3.example"`). -/
  nextHopUri : String
  /-- Whether this entry was preconfigured or registered by another NRF. -/
  source : NextHopSource := .preconfigured
  deriving DecidableEq, Repr

/-- Match a routing entry against an `AccessTokenReq`. -/
def TokenNextHopEntry.matches (e : TokenNextHopEntry) (req : AccessTokenReq) : Bool :=
  e.targetPlmn.all (fun p => req.targetPlmn == some p) &&
    e.targetNfType.all (fun t => req.targetNfType == some t)

/-- Look up the next-hop NRF URI for a forwarding NRF from locally stored entries. -/
def findTokenNextHop (table : List TokenNextHopEntry) (req : AccessTokenReq) : Option String :=
  (table.find? (fun e => e.matches req)).map (·.nextHopUri)

/-- Look up the next-hop NRF URI for a redirecting NRF, supporting both preconfigured
and dynamically registered entries (clause 5.4.2.2.3). -/
@[req "REQ-29510-5.4.2.2.3-005" "REQ-29510-5.4.2.2.3-006" "REQ-29510-5.4.2.2.3-007"]
def findRedirectNextHop (table : List TokenNextHopEntry) (req : AccessTokenReq) :
    Option String :=
  findTokenNextHop table req

/-- Context for multi-NRF Access Token Request forwarding within a PLMN (clause 5.4.2.2.2). -/
@[req "REQ-29510-5.4.2.2.2-001"]
structure MultiNrfForwardCtx where
  /-- API root URI of NRF-1 (first hop contacted by consumer). -/
  nrf1ApiRoot : String
  /-- API root URI of NRF-2 (intermediate forwarding NRF). -/
  nrf2ApiRoot : String
  /-- Local routing table stored at NRF-2 (preconfigured or registered). -/
  nrf2Table : List TokenNextHopEntry
  /-- Final target NRF-3 state answering the forwarded token request. -/
  nrf3State : NrfTokenState
  deriving DecidableEq, Repr

/-- Envelope carrying an Access Token Request across NRF hops with explicit
originator and recipient URIs. -/
structure ForwardedTokenReq where
  /-- Originator of the current service invocation. -/
  originator : String
  /-- Recipient of the current service invocation. -/
  recipient : String
  /-- HTTP descriptor for the POST to the recipient's Token Endpoint. -/
  http : HttpCallDesc
  /-- OAuth 2.0 Access Token Request body. -/
  body : AccessTokenReq
  deriving DecidableEq, Repr

/-- Step 1 of clause 5.4.2.2.2: consumer sends a POST containing the Access Token Request
to NRF-1's Token Endpoint. -/
@[req "REQ-29510-5.4.2.2.2-002"]
def nrf1SubmitForward (consumerId nrf1ApiRoot : String) (req : AccessTokenReq) :
    ForwardedTokenReq :=
  { originator := consumerId
    recipient := nrf1ApiRoot
    http := buildTokenHttpRequest nrf1ApiRoot
    body := req }

/-- Step 2 of clause 5.4.2.2.2: NRF-2 identifies the next hop (NRF-3) from the request
and its locally stored routing table, rewriting originator to NRF-2 and recipient to
NRF-3. Returns `404 Not Found` if no next hop can be identified. -/
@[req "REQ-29510-5.4.2.2.2-004"]
def nrf2ForwardStep (nrf2ApiRoot : String) (table : List TokenNextHopEntry)
    (incoming : ForwardedTokenReq) : Except TokenResponse ForwardedTokenReq :=
  match findTokenNextHop table incoming.body with
  | some nrf3Uri =>
    .ok { originator := nrf2ApiRoot
          recipient := nrf3Uri
          http := buildTokenHttpRequest nrf3Uri
          body := incoming.body }
  | none =>
    .error { code := 404
             body := .problem { status := some 404 } }

/-- Step 3 of clause 5.4.2.2.2: NRF-3 processes the forwarded request, returning
`200 OK` on success, `400 Bad Request` with JSON error details on failure, or `3xx`
with `Location` on redirection. -/
@[req "REQ-29510-5.4.2.2.2-008" "REQ-29510-5.4.2.2.2-009"]
def nrf3HandleForwarded (nrf3 : NrfTokenState) (fwd : ForwardedTokenReq)
    (auth : AuthContext := {})
    (sign : JwsAlg → String → String := placeholderSign) : TokenResponse :=
  let resp := decideTokenRequest nrf3 fwd.body auth sign
  if resp.code == 200 || statusClassOf resp.code == some .redirection then resp
  else if resp.code == 400 then resp
  else
    match resp.body with
    | .oauthErr e => { code := 400, body := .oauthErr e }
    | .problem p => { code := 400, body := .problem { p with status := some 400 } }
    | other => { code := 400, body := other }

/-- Validate or construct a redirection response from an NRF during forwarding
(clause 5.4.2.2.2). -/
@[req "REQ-29510-5.4.2.2.2-010"]
def forwardRedirectResponse (targetUri : String) (status : Nat := 307) : TokenResponse :=
  tokenRedirectResponse targetUri status

/-- End-to-end intermediate forwarding flow (clause 5.4.2.2.2): step 1 to NRF-1,
step 2 forwarding by NRF-2, step 3 processing by NRF-3, and step 4 returning the
final response to the NF Service Consumer. -/
@[req "REQ-29510-5.4.2.2.2-003"]
def executeForwardFlow (ctx : MultiNrfForwardCtx) (req : AccessTokenReq)
    (auth : AuthContext := {})
    (sign : JwsAlg → String → String := placeholderSign) :
    Option ForwardedTokenReq × TokenResponse :=
  let hop1 := nrf1SubmitForward req.nfInstanceId ctx.nrf1ApiRoot req
  let hop2 := { hop1 with originator := ctx.nrf1ApiRoot, recipient := ctx.nrf2ApiRoot }
  match nrf2ForwardStep ctx.nrf2ApiRoot ctx.nrf2Table hop2 with
  | .error errResp => (none, errResp)
  | .ok hop3 => (some hop3, nrf3HandleForwarded ctx.nrf3State hop3 auth sign)

/-- Context for multi-NRF Access Token Request redirection within a PLMN (clause 5.4.2.2.3). -/
@[req "REQ-29510-5.4.2.2.3-001"]
structure MultiNrfRedirectCtx where
  /-- API root URI of NRF-1. -/
  nrf1ApiRoot : String
  /-- API root URI of NRF-2 (intermediate redirecting NRF). -/
  nrf2ApiRoot : String
  /-- Local routing table stored at NRF-2 (preconfigured or registered). -/
  nrf2Table : List TokenNextHopEntry
  /-- Final target NRF-3 state answering the redirected token request. -/
  nrf3State : NrfTokenState
  deriving DecidableEq, Repr

/-- Step 1 of clause 5.4.2.2.3: consumer sends a POST containing the Access Token Request
to NRF-1's Token Endpoint. -/
@[req "REQ-29510-5.4.2.2.3-002"]
def nrf1SubmitRedirect (consumerId nrf1ApiRoot : String) (req : AccessTokenReq) :
    ForwardedTokenReq :=
  nrf1SubmitForward consumerId nrf1ApiRoot req

/-- Step 2 of clause 5.4.2.2.3: NRF-2 identifies NRF-3 and responds with HTTP
`307 Temporary Redirect` whose `Location` header host represents NRF-3.
Returns `404 Not Found` if no next hop can be identified. -/
@[req "REQ-29510-5.4.2.2.3-004" "REQ-29510-5.4.2.2.3-008"]
def nrf2RedirectStep (table : List TokenNextHopEntry) (req : AccessTokenReq) : TokenResponse :=
  match findRedirectNextHop table req with
  | some nrf3Uri =>
    { code := 307, body := .empty, location := some (tokenEndpoint nrf3Uri) }
  | none =>
    { code := 404
      body := .problem { status := some 404 } }

/-- Step 4 of clause 5.4.2.2.3: NRF-3 processes the redirected request, returning
`200 OK` on success, `400 Bad Request` with JSON error details on failure, or `3xx`
with `Location` on further redirection. -/
@[req "REQ-29510-5.4.2.2.3-009"]
def nrf3HandleRedirected (nrf3 : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext := {})
    (sign : JwsAlg → String → String := placeholderSign) : TokenResponse :=
  nrf3HandleForwarded nrf3
    { originator := "nrf1"
      recipient := nrf3.nrfApiRoot
      http := buildTokenHttpRequest nrf3.nrfApiRoot
      body := req }
    auth sign

/-- Check whether a redirect response conforms to the 3xx + `Location` requirement
(clause 5.4.2.2.3). -/
@[req "REQ-29510-5.4.2.2.3-010"]
def isValidTokenRedirect (resp : TokenResponse) : Bool :=
  statusClassOf resp.code == some .redirection && resp.location.isSome

/-- End-to-end intermediate redirecting flow (clause 5.4.2.2.3): step 1 posts to
NRF-1, step 2 receives `307 Temporary Redirect` from NRF-2, step 3 follows the
`Location` URI to NRF-3, and step 4 returns the response to the consumer. -/
@[req "REQ-29510-5.4.2.2.3-003"]
def executeRedirectFlow (ctx : MultiNrfRedirectCtx) (req : AccessTokenReq)
    (auth : AuthContext := {})
    (sign : JwsAlg → String → String := placeholderSign) :
    TokenResponse × TokenResponse :=
  let _hop1 := nrf1SubmitRedirect req.nfInstanceId ctx.nrf1ApiRoot req
  let redir := nrf2RedirectStep ctx.nrf2Table req
  if isValidTokenRedirect redir then
    (redir, nrf3HandleRedirected ctx.nrf3State req auth sign)
  else
    (redir, redir)

/-! ## Nnrf_AccessToken_RetrieveKey (clause 5.4.2.3) -/

/-- Request body for `Nnrf_AccessToken_RetrieveKey` (Table 6.3.5.2.7-1). -/
@[req "REQ-29510-5.4.2.3.1-002"]
structure RetrieveKeyReq where
  /-- NF instance ID of the token issuer. -/
  issuer : String
  /-- JWS header parameters identifying the verification key (e.g. `kid`). -/
  headerParameters : List (String × String)
  deriving DecidableEq, Repr

/-- Response body for `Nnrf_AccessToken_RetrieveKey` on `200 OK` (Table 6.3.5.2.8-1). -/
@[req "REQ-29510-5.4.2.3.1-003"]
structure RetrieveKeyRsp where
  /-- Verification key material (raw public key, X.509 cert, or cert chain). -/
  material : KeyMaterial
  deriving DecidableEq, Repr

/-- `ProblemDetails.cause` values defined for `RetrieveKey` (Table 6.3.4.3.2-2). -/
@[req "REQ-29510-5.4.2.3.1-005"]
inductive RetrieveKeyCause where
  /-- Key identification failed (`400 Bad Request`). -/
  | keyIdentificationFail
  /-- Token issuer unknown (`404 Not Found`). -/
  | unknownIssuer
  deriving DecidableEq, Repr

/-- Wire string of a `RetrieveKeyCause`. -/
def RetrieveKeyCause.toString : RetrieveKeyCause → String
  | .keyIdentificationFail => "KEY_IDENTIFICATION_FAIL"
  | .unknownIssuer => "UNKNOWN_ISSUER"

/-- HTTP response returned by `Nnrf_AccessToken_RetrieveKey`. -/
inductive RetrieveKeyBody where
  | empty
  | key (rsp : RetrieveKeyRsp)
  | problem (details : ProblemDetails)
  deriving DecidableEq, Repr

/-- Response envelope for `Nnrf_AccessToken_RetrieveKey`. -/
structure RetrieveKeyResponse where
  /-- HTTP status code. -/
  code : Nat
  /-- Response payload. -/
  body : RetrieveKeyBody := .empty
  /-- `Location` header URI for 3xx redirections. -/
  location : Option String := none
  deriving DecidableEq, Repr

/-- Decide an `Nnrf_AccessToken_RetrieveKey` request over `st`.
Returns `200 OK` with matching key material, `3xx` with `Location` on redirection,
`400 KEY_IDENTIFICATION_FAIL` on invalid header parameters or missing key,
`404 UNKNOWN_ISSUER` on unknown issuer, or `500` on internal error. -/
@[req "REQ-29510-5.4.2.3.1-004"]
def decideRetrieveKey (st : NrfTokenState) (req : RetrieveKeyReq) : RetrieveKeyResponse :=
  match st.nrf.cfg.redirectTo with
  | some targetUri =>
    let code := if statusClassOf st.redirectStatus == some .redirection then st.redirectStatus else 307
    { code, body := .empty, location := some (retrieveKeyEndpoint targetUri) }
  | none =>
    if st.nrf.cfg.internalError then
      { code := 500, body := .problem { status := some 500, cause := some "SYSTEM_FAILURE" } }
    else if !st.exposeRetrieveKey then
      { code := 404, body := .problem { status := some 404, cause := some "RESOURCE_URI_STRUCTURE_NOT_FOUND" } }
    else if req.issuer.isEmpty || req.headerParameters.isEmpty then
      { code := 400
        body := .problem { status := some 400, cause := some RetrieveKeyCause.keyIdentificationFail.toString } }
    else
      let issuerKeys := st.keys.filter (fun k => k.issuer == req.issuer)
      if issuerKeys.isEmpty then
        { code := 404
          body := .problem { status := some 404, cause := some RetrieveKeyCause.unknownIssuer.toString } }
      else
        match kvFind req.headerParameters "kid" with
        | none =>
          { code := 400
            body := .problem { status := some 400, cause := some RetrieveKeyCause.keyIdentificationFail.toString } }
        | some kid =>
          match issuerKeys.find? (fun k => k.kid == kid) with
          | some entry => { code := 200, body := .key { material := entry.material } }
          | none =>
            { code := 400
              body := .problem { status := some 400, cause := some RetrieveKeyCause.keyIdentificationFail.toString } }

/-! ## Nnrf_Bootstrapping service (clause 5.5) -/

/-- Determine whether an NF Service Consumer should invoke `Nnrf_Bootstrapping`
(clause 5.5.1): required in inter-PLMN scenarios without preconfigured service
versions, and optional in intra-PLMN scenarios to avoid static version config. -/
@[req "REQ-29510-5.5.1-001" "REQ-29510-5.5.1-002"]
def shouldBootstrap (sourcePlmn targetPlmn : PlmnId) (hasPreconfiguredVersions : Bool)
    (allowIntraPlmn : Bool := true) : Bool :=
  if isInterPlmn sourcePlmn targetPlmn then !hasPreconfiguredVersions
  else allowIntraPlmn && !hasPreconfiguredVersions

/-- Hypermedia link map (`_links`) in `BootstrappingInfo` (Table 6.4.6.3.3.1-1). -/
structure BootstrappingLinks where
  /-- URI of the bootstrapping resource (`self`). -/
  self : String
  /-- URI of the NF instances management store (`manage`). -/
  manage : String
  /-- URI of the subscriptions collection (`subscribe`). -/
  subscribe : String
  /-- URI of the discovery collection (`discover`). -/
  discover : String
  /-- URI of the OAuth 2.0 Token Endpoint (`authorize`). -/
  authorize : String
  /-- Optional URI of the Retrieve Key endpoint (`retrieve-key`). -/
  retrieveKey : Option String := none
  deriving DecidableEq, Repr

/-- Response body of `Nnrf_Bootstrapping_Get` (Table 6.4.6.2.2-1). -/
@[req "REQ-29510-5.5.2.2.1-003"]
structure BootstrappingInfo where
  /-- NRF status (e.g. `"OPERATIVE"`). -/
  status : Option String := some "OPERATIVE"
  /-- Map of supported link relations (`_links`). -/
  links : BootstrappingLinks
  /-- Supported features per NRF service (`nrfFeatures`). -/
  nrfFeatures : List (String × String) := []
  /-- Per-service `oauth2Required` indicator. -/
  oauth2Required : List (String × Bool) := []
  /-- NRF Set ID, when part of an NRF set. -/
  nrfSetId : Option String := none
  /-- NRF Instance ID. -/
  nrfInstanceId : Option String := none
  deriving DecidableEq, Repr

/-- Response body union for `Nnrf_Bootstrapping_Get`. -/
inductive BootstrappingBody where
  | empty
  | info (b : BootstrappingInfo)
  | problem (details : ProblemDetails)
  deriving DecidableEq, Repr

/-- HTTP response returned by `Nnrf_Bootstrapping_Get`. -/
structure BootstrappingResponse where
  /-- HTTP status code. -/
  code : Nat
  /-- Response payload. -/
  body : BootstrappingBody := .empty
  /-- `Location` header URI for 3xx redirections. -/
  location : Option String := none
  deriving DecidableEq, Repr

/-- Construct `BootstrappingInfo` for an NRF state. -/
def buildBootstrappingInfo (st : NrfTokenState) : BootstrappingInfo :=
  { status := some "OPERATIVE"
    links :=
      { self := bootstrappingEndpoint st.nrfApiRoot
        manage := st.nrfApiRoot ++ "/nnrf-nfm/v1/nf-instances"
        subscribe := st.nrfApiRoot ++ "/nnrf-nfm/v1/subscriptions"
        discover := st.nrfApiRoot ++ "/nnrf-disc/v1/nf-instances"
        authorize := tokenEndpoint st.nrfApiRoot
        retrieveKey := st.retrieveKeyUri }
    nrfFeatures := st.nrfFeatures
    oauth2Required := st.oauth2Required
    nrfSetId := st.nrfSetId
    nrfInstanceId := some st.nrfInstanceId }

/-- Decide an `Nnrf_Bootstrapping_Get` request over `st` (clause 5.5.2.2.1):
`200 OK` with `BootstrappingInfo` on success, `3xx` with `Location` on redirection,
or `400 Bad Request` with `ProblemDetails` on failure. -/
@[req "REQ-29510-5.5.2.2.1-004" "REQ-29510-5.5.2.2.1-005"]
def decideBootstrapping (st : NrfTokenState) : BootstrappingResponse :=
  match st.nrf.cfg.redirectTo with
  | some targetUri =>
    let code := if statusClassOf st.redirectStatus == some .redirection then st.redirectStatus else 307
    { code, body := .empty, location := some (bootstrappingEndpoint targetUri) }
  | none =>
    if st.bootstrappingHealthy then
      { code := 200, body := .info (buildBootstrappingInfo st) }
    else
      { code := 400
        body := .problem { status := some 400, cause := some "UNSPECIFIED_MSG_FAILURE" } }

/-! ## Proved properties (N3) -/

/-- A granted token response always returns `200 OK` with `token_type = "Bearer"`. -/
@[req "REQ-29510-5.4.2.2.1-009"]
theorem granted_token_is_200_bearer (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String) (rsp : AccessTokenRsp)
    (h : decideTokenRequest st req auth sign = { code := 200, body := .token rsp }) :
    rsp.tokenType = "Bearer" ∧ rsp.accessToken = jwsCompactSerialize rsp.jwt := by
  unfold decideTokenRequest at h
  cases hred : st.nrf.cfg.redirectTo with
  | some uri =>
    simp [hred, tokenRedirectResponse] at h
  | none =>
    simp only [hred] at h
    split at h
    · simp [tokenErrorResponse] at h
    · split at h
      · simp [tokenErrorResponse] at h
      · cases hv : validateAccessTokenReq (stripUnsupportedParams req) with
        | some e => simp [hv, tokenErrorResponse] at h
        | none =>
          simp only [hv] at h
          split at h
          · simp at h
          · split at h
            · simp [tokenErrorResponse] at h
            · split at h
              · simp [tokenErrorResponse] at h
              · split at h
                · simp [tokenErrorResponse] at h
                · cases ha : computeAudience (stripUnsupportedParams req) with
                  | none => simp [ha, tokenErrorResponse] at h
                  | some aud =>
                    simp only [ha] at h
                    injection h with _ hbody
                    injection hbody with hrsp
                    subst hrsp
                    exact ⟨rfl, rfl⟩

/-- A granted token's `iss`, `sub`, `aud`, and `scope` match the NRF issuer, requester
instance ID, computed request audience, and authorized target-profile scopes. -/
theorem granted_token_claims_match (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String) (rsp : AccessTokenRsp)
    (h : (decideTokenRequest st req auth sign).body = .token rsp) :
    rsp.jwt.claims.iss = st.nrfInstanceId ∧
    rsp.jwt.claims.sub = req.nfInstanceId ∧
    computeAudience req = some rsp.jwt.claims.aud ∧
    rsp.jwt.claims.scope = authorizedScopesForTargets req (resolveTargetProfiles st.nrf req) ∧
    rsp.jwt.claims.scope.all (fun sc => req.scope.contains sc) = true := by
  unfold decideTokenRequest at h
  cases hred : st.nrf.cfg.redirectTo with
  | some uri => simp [hred, tokenRedirectResponse] at h
  | none =>
    simp only [hred] at h
    split at h
    · simp [tokenErrorResponse] at h
    · split at h
      · simp [tokenErrorResponse] at h
      · cases hv : validateAccessTokenReq (stripUnsupportedParams req) with
        | some e => simp [hv, tokenErrorResponse] at h
        | none =>
          simp only [hv] at h
          split at h
          · simp at h
          · split at h
            · simp [tokenErrorResponse] at h
            · split at h
              · simp [tokenErrorResponse] at h
              · split at h
                · simp [tokenErrorResponse] at h
                · cases ha : computeAudience (stripUnsupportedParams req) with
                  | none => simp [ha, tokenErrorResponse] at h
                  | some aud =>
                    simp only [ha] at h
                    injection h with hrsp
                    subst hrsp
                    have hsub : (stripUnsupportedParams req).nfInstanceId = req.nfInstanceId := rfl
                    have haud : computeAudience (stripUnsupportedParams req) = computeAudience req := rfl
                    have hauth : authorizedScopesForTargets (stripUnsupportedParams req)
                        (resolveTargetProfiles st.nrf (stripUnsupportedParams req)) =
                        authorizedScopesForTargets req (resolveTargetProfiles st.nrf req) := rfl
                    refine ⟨rfl, hsub, ?_, hauth, ?_⟩
                    · rw [← haud, ha]
                      rfl
                    · simp only [buildSignedToken, hauth]
                      cases hts : resolveTargetProfiles st.nrf req with
                      | nil => simp [authorizedScopesForTargets]
                      | cons p ps =>
                        cases ps with
                        | nil =>
                          simp only [authorizedScopesForTargets, grantedScopesForProfile,
                            List.all_eq_true, List.mem_filter]
                          intro sc hmem
                          exact List.contains_iff_mem.mpr hmem.1
                        | cons q qs =>
                          simp only [authorizedScopesForTargets, List.all_eq_true, List.mem_filter]
                          intro sc hmem
                          exact List.contains_iff_mem.mpr hmem.1

/-- Every scope in a granted token is offered by every matched target NF profile. -/
theorem granted_token_scopes_in_target_profiles (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String) (rsp : AccessTokenRsp)
    (h : (decideTokenRequest st req auth sign).body = .token rsp)
    (sc : String) (hsc : sc ∈ rsp.jwt.claims.scope)
    (p : NfProfile) (hp : p ∈ resolveTargetProfiles st.nrf req) :
    sc ∈ p.nfServices := by
  have hclaims := (granted_token_claims_match st req auth sign rsp h).2.2.2.1
  rw [hclaims] at hsc
  cases hts : resolveTargetProfiles st.nrf req with
  | nil => simp [hts] at hp
  | cons p0 ps =>
    rw [hts] at hsc hp
    cases ps with
    | nil =>
      simp only [authorizedScopesForTargets, grantedScopesForProfile, List.mem_filter] at hsc
      simp only [List.mem_singleton] at hp
      subst hp
      exact List.contains_iff_mem.mp hsc.2
    | cons q qs =>
      simp only [authorizedScopesForTargets, List.mem_filter, List.all_eq_true] at hsc
      exact List.contains_iff_mem.mp (hsc.2 p hp)

/-- An unauthorized request (failed transport authentication) receives `401` and no token. -/
theorem unauthenticated_transport_no_token (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String)
    (hnoRedir : st.nrf.cfg.redirectTo = none)
    (hunauth : auth.transportAuthenticated = false) :
    let resp := decideTokenRequest st req auth sign
    resp.code = 401 ∧ resp.hasToken = false := by
  simp [decideTokenRequest, hnoRedir, hunauth, tokenErrorResponse, TokenResponse.hasToken]

/-- A client-certificate attribute mismatch is rejected with `400 Bad Request`,
`error = invalid_client`, and no token (clause 5.4.2.2.1). -/
@[req "REQ-29510-5.4.2.2.1-008"]
theorem certMismatch_rejected_invalid_client (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String)
    (hnoRedir : st.nrf.cfg.redirectTo = none)
    (htrans : auth.transportAuthenticated = true)
    (hmis : verifyClientCert auth req = false) :
    decideTokenRequest st req auth sign =
      tokenErrorResponse 400 .invalidClient (some "client certificate attribute mismatch") := by
  have hmis' : verifyClientCert auth (stripUnsupportedParams req) = false := hmis
  simp [decideTokenRequest, hnoRedir, htrans, hmis']

/-- Unsupported request parameters are ignored and do not change the NRF decision. -/
theorem decideToken_ignores_unsupportedParams (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String) :
    decideTokenRequest st req auth sign =
      decideTokenRequest st (stripUnsupportedParams req) auth sign := rfl

/-- When the target NF profile does not authorize the requester, no token is issued
and the NRF returns `401 unauthorized_client`. -/
theorem unauthorized_profile_no_token (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String)
    (hnoRedir : st.nrf.cfg.redirectTo = none)
    (htrans : auth.transportAuthenticated = true)
    (hcert : verifyClientCert auth req = true)
    (hval : validateAccessTokenReq req = none)
    (hpol : checkOperatorPolicyMissingInfo st.policy req = [])
    (hnonempty : (resolveTargetProfiles st.nrf req).isEmpty = false)
    (hdenied : (resolveTargetProfiles st.nrf req).all (isAuthorizedForProfile req) = false) :
    let resp := decideTokenRequest st req auth sign
    resp.code = 401 ∧
    resp.body = .oauthErr {
      error := .unauthorizedClient
      errorDescription := some "consumer not authorized for target NF" } ∧
    resp.hasToken = false := by
  simp only [decideTokenRequest, hnoRedir, htrans,
    show verifyClientCert auth (stripUnsupportedParams req) = true from hcert,
    show validateAccessTokenReq (stripUnsupportedParams req) = none from hval,
    show checkOperatorPolicyMissingInfo st.policy (stripUnsupportedParams req) = [] from hpol,
    show (resolveTargetProfiles st.nrf (stripUnsupportedParams req)).isEmpty = false from hnonempty,
    show (resolveTargetProfiles st.nrf (stripUnsupportedParams req)).all
      (isAuthorizedForProfile (stripUnsupportedParams req)) = false from hdenied,
    Bool.not_true, Bool.not_false, ↓reduceIte, List.isEmpty_nil, tokenErrorResponse,
    TokenResponse.hasToken]
  simp

/-- The response `scope` field is omitted iff granted scope equals requested scope. -/
theorem responseScope_none_iff_eq (requested granted : List String) :
    responseScope requested granted = none ↔ granted = requested := by
  unfold responseScope
  by_cases h : granted = requested
  · simp [h]
  · simp [h]

/-- A token redirect response always carries a 3xx status code and a `Location` header. -/
theorem tokenRedirect_has_3xx_and_location (st : NrfTokenState) (req : AccessTokenReq)
    (auth : AuthContext) (sign : JwsAlg → String → String) (uri : String)
    (hred : st.nrf.cfg.redirectTo = some uri) :
    let resp := decideTokenRequest st req auth sign
    statusClassOf resp.code = some .redirection ∧ resp.location = some uri := by
  simp only [decideTokenRequest, hred, tokenRedirectResponse]
  split
  · next h3 => exact ⟨beq_iff_eq.mp h3, trivial⟩
  · exact ⟨by decide, trivial⟩

/-- Intermediate forwarding NRF rewrites originator to NRF-2 and recipient to NRF-3. -/
theorem nrf2Forward_rewrites_originator_and_recipient (nrf2ApiRoot nrf3Uri : String)
    (table : List TokenNextHopEntry) (incoming : ForwardedTokenReq)
    (h : findTokenNextHop table incoming.body = some nrf3Uri) :
    ∃ out, nrf2ForwardStep nrf2ApiRoot table incoming = .ok out ∧
      out.originator = nrf2ApiRoot ∧
      out.recipient = nrf3Uri ∧
      out.http.uri = tokenEndpoint nrf3Uri := by
  refine ⟨{ originator := nrf2ApiRoot
            recipient := nrf3Uri
            http := buildTokenHttpRequest nrf3Uri
            body := incoming.body }, ?_, rfl, rfl, rfl⟩
  simp [nrf2ForwardStep, h]

/-- Intermediate redirecting NRF returns `307 Temporary Redirect` whose `Location`
header points to the target NRF-3 Token Endpoint. -/
@[req "REQ-29510-5.4.2.2.3-008"]
theorem nrf2Redirect_is_307_with_target_host (table : List TokenNextHopEntry)
    (req : AccessTokenReq) (nrf3Uri : String)
    (h : findRedirectNextHop table req = some nrf3Uri) :
    nrf2RedirectStep table req =
      { code := 307, body := .empty, location := some (tokenEndpoint nrf3Uri) } ∧
    statusClassOf (nrf2RedirectStep table req).code = some .redirection := by
  refine ⟨?_, ?_⟩
  · simp [nrf2RedirectStep, h]
  · simp [nrf2RedirectStep, h]; decide

/-- Retrieve Key always returns `200 OK` with key material, or a 3xx/4xx/5xx status code. -/
theorem retrieveKey_non200_is_3xx_4xx_5xx (st : NrfTokenState) (req : RetrieveKeyReq)
    (h : (decideRetrieveKey st req).code ≠ 200) :
    let c := (decideRetrieveKey st req).code
    statusClassOf c = some .redirection ∨
    statusClassOf c = some .clientError ∨
    statusClassOf c = some .serverError := by
  unfold decideRetrieveKey at h ⊢
  cases hred : st.nrf.cfg.redirectTo with
  | some uri =>
    simp only []
    split
    · next h3 => exact Or.inl (beq_iff_eq.mp h3)
    · exact Or.inl (by decide)
  | none =>
    simp only [hred] at h ⊢
    split
    · exact Or.inr (Or.inr (by decide))
    · split
      · exact Or.inr (Or.inl (by decide))
      · split
        · exact Or.inr (Or.inl (by decide))
        · split
          · exact Or.inr (Or.inl (by decide))
          · split
            · exact Or.inr (Or.inl (by decide))
            · split
              · exact False.elim (h (by simp_all))
              · exact Or.inr (Or.inl (by decide))

/-- A Bootstrapping redirect always returns a 3xx status code with `Location` pointing
to the target NRF's `/bootstrapping` endpoint. -/
theorem bootstrapping_redirect_has_3xx_and_location (st : NrfTokenState) (uri : String)
    (hred : st.nrf.cfg.redirectTo = some uri) :
    let resp := decideBootstrapping st
    statusClassOf resp.code = some .redirection ∧
    resp.location = some (bootstrappingEndpoint uri) := by
  simp only [decideBootstrapping, hred]
  split
  · next h3 => exact ⟨beq_iff_eq.mp h3, trivial⟩
  · exact ⟨by decide, trivial⟩

end FiveGLean.TS29510.AccessToken
