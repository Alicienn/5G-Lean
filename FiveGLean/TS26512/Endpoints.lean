/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Ingest

/-!
# TS 26.512 clauses 6 and 10.1A: endpoints, protocol versions, headers, identifiers and security

Default host names and resource URIs, the HTTP versions each element exposes and uses, the
`User-Agent` and `Server` headers (checked against the examples of the specification), the media
delivery session identifier, and the authorisation of the 5GMS AF towards the 5GMS AS.
-/

namespace FiveGLean.TS26512

/-! ## HTTP versions (clauses 6.0 and 6.2.1) -/

inductive HttpVersion where
  | http11 | http2 | http3
  deriving DecidableEq, Repr

/-- Default listening ports of a version: cleartext and TLS, or TLS only over QUIC. -/
def HttpVersion.defaultPorts : HttpVersion → List Nat
  | .http11 | .http2 => [80, 443]
  | .http3 => [443]

/-- The AF exposes the M1, M3 and M5 APIs on the default ports of the versions it supports there. -/
@[req "REQ-26512-6.0.1.1-001" "REQ-26512-6.0.1.2-001" "REQ-26512-6.0.1.3-003"]
def exposedPorts (versions : List HttpVersion) : List Nat := versions.flatMap (·.defaultPorts)

/-- The AS does the same at M3 and at every M4 service location. -/
@[req "REQ-26512-6.0.2.1-001" "REQ-26512-6.0.2.2-003"]
def asListening (versions : List HttpVersion) : List Nat := exposedPorts versions

theorem https_exposed (versions : List HttpVersion) (h : versions ≠ []) :
    443 ∈ exposedPorts versions := by
  cases versions with
  | nil => exact absurd rfl h
  | cons v vs => cases v <;> simp [exposedPorts, HttpVersion.defaultPorts]

/-! ## Host names and resource URIs -/

/-- The host name of the 5GMS AF for the first M5 request of each session, unless the 3GPP
Service URL signals one. -/
@[req "REQ-26512-6.0.1.3-001"]
def afHost (signalled : Option String) : String := signalled.getD "ms.af.3gppservices.org"

theorem afHost_default : afHost none = "ms.af.3gppservices.org" := rfl

/-- The DNS of the 5G System resolves the default AF name and each canonical AS name to the
deployed instances; `deployed` is the deployment. -/
@[req "REQ-26512-6.0.1.3-002" "REQ-26512-6.0.2.2-002"]
def resolve (deployed : List (String × List String)) (host : String) : List String :=
  (deployed.lookup host).getD []

/-- Whether a DNS table covers every deployed name. -/
def resolvesAll (deployed : List (String × List String)) (names : List String) : Bool :=
  names.all (fun n => !(resolve deployed n).isEmpty)

/-- `{apiRoot}/{apiName}/{apiVersion}/{apiSpecificResourceUriPart}` (TS 29.501 clause 4.4.1). -/
@[req "REQ-26512-6.1.2-001" "REQ-26512-6.1.2-002" "REQ-26512-6.1.2-003"
  "REQ-26512-6.1.2-005"]
def resourceUri (apiRoot apiName apiVersion part : String) : String :=
  apiRoot ++ "/" ++ apiName ++ "/" ++ apiVersion ++ "/" ++ part

/-- In this release `{apiVersion}` is `v1`. -/
@[req "REQ-26512-6.1.2-004"]
def apiVersion : String := "v1"

theorem m3_url_is_resourceUri (root : String) (kd : M3.Kind) :
    M3.basePath root kd
      = resourceUri root "3gpp-mas-configuration" apiVersion (kd.segment ++ "/") := by
  simp [M3.basePath, resourceUri, apiVersion, String.append_assoc]

/-- The sentences that defer to TS 26.510, TS 29.500 or TS 29.510. -/
inductive Delegated where
  | mafUri | httpVersions | standardHeaders | conditionalGet | conditionalModify
  | providerAuthorisation | sessionHandlerAuthorisation | asAuthorisation
  deriving DecidableEq, Repr

/-- The specification and clause that apply to each delegated matter. -/
@[req "REQ-26512-6.1.1-001" "REQ-26512-6.1.1-002" "REQ-26512-6.2.1.1-001"
  "REQ-26512-6.2.3.1-001"]
def delegatedClause : Delegated → String × String
  | .mafUri => ("29.510", "7.1.3")
  | .httpVersions => ("26.510", "7.1.1")
  | .standardHeaders => ("29.500", "5.2.2")
  | .conditionalGet => ("26.510", "7.1.4.2")
  | .conditionalModify => ("26.510", "7.1.4.3")
  | .providerAuthorisation => ("26.510", "7.4.2")
  | .sessionHandlerAuthorisation => ("26.510", "7.4.3")
  | .asAuthorisation => ("26.510", "7.4.3")

/-- Conditional requests on the AF follow TS 26.510. -/
@[req "REQ-26512-6.2.3.4-001" "REQ-26512-6.2.3.5-001"]
theorem conditional_requests : delegatedClause .conditionalGet = ("26.510", "7.1.4.2") ∧
    delegatedClause .conditionalModify = ("26.510", "7.1.4.3") := ⟨rfl, rfl⟩

/-- Authorisation of the Application Provider, the Media Session Handler and the AS follow
TS 26.510. -/
@[req "REQ-26512-6.6.2-001" "REQ-26512-6.6.4-001" "REQ-26512-6.6.5-001"]
theorem authorisation_clauses : delegatedClause .providerAuthorisation = ("26.510", "7.4.2") ∧
    delegatedClause .sessionHandlerAuthorisation = ("26.510", "7.4.3") ∧
    delegatedClause .asAuthorisation = ("26.510", "7.4.3") := ⟨rfl, rfl, rfl⟩

/-! ## Versions per element (clause 6.2.1.2) -/

inductive Element where
  | applicationProvider | as5gmsd | as5gmsu | af | streamHandler
  deriving DecidableEq, Repr

inductive Point where
  | m2 | m3 | m4 | m10
  deriving DecidableEq, Repr

/-- What an element exposes or may use at a reference point. -/
structure HttpCapability where
  versions : List HttpVersion
  tls : Bool
  deriving Repr

/-- An AS endpoint at M2, M4 or M10 offers HTTP/1.1 (HTTP/2 and HTTP/3 are optional) with TLS. -/
@[req "REQ-26512-6.2.1.2-001" "REQ-26512-6.2.1.2-002"]
def asEndpointCompliant (c : HttpCapability) : Bool := c.versions.contains .http11 && c.tls

/-- HTTPS is preferred to cleartext when TLS is supported. -/
def preferredScheme (c : HttpCapability) : String := if c.tls then "https" else "http"

theorem compliant_prefers_https (c : HttpCapability) (h : asEndpointCompliant c = true) :
    preferredScheme c = "https" := by
  simp [asEndpointCompliant] at h
  simp [preferredScheme, h.2]

/-- Endpoints that act as origin for pull transfer offer HTTP/1.1, possibly HTTP/2 or HTTP/3: the
Application Provider at M2d, the AS at M10d, the uplink AS at M2u and M10u. -/
@[req "REQ-26512-6.2.1.2-004" "REQ-26512-6.2.1.2-005" "REQ-26512-6.2.1.2-008"
  "REQ-26512-6.2.1.2-009"]
def pullOriginCompliant (c : HttpCapability) : Bool := c.versions.contains .http11

/-- The pushing side may use any supported version: provider and AS for ingest and egest. -/
@[req "REQ-26512-6.2.1.2-006" "REQ-26512-6.2.1.2-007" "REQ-26512-6.2.1.2-010"
  "REQ-26512-6.2.1.2-011"]
def pushVersionAllowed (supported : List HttpVersion) (v : HttpVersion) : Bool :=
  supported.contains v

/-- The AF may use any supported version at M3, the Media Stream Handler at M4. -/
@[req "REQ-26512-6.2.1.2-014" "REQ-26512-6.2.1.2-015"]
def clientVersionAllowed (supported : List HttpVersion) (v : HttpVersion) : Bool :=
  supported.contains v

/-- HTTP/3 should be offered at M4. -/
@[req "REQ-26512-6.2.1.2-012"]
def offersHttp3 (c : HttpCapability) : Bool := c.versions.contains .http3

inductive Transport where
  | tcp | mptcp | quic | mpquic
  deriving DecidableEq, Repr

/-- The transports of each version: TCP or multipath TCP under HTTP/1.1 and HTTP/2; QUIC or
multipath QUIC, with a TLS handshake, under HTTP/3. -/
@[req "REQ-26512-6.2.1.2-003" "REQ-26512-6.2.1.2-013" "REQ-26512-6.2.1.2-016"
  "REQ-26512-6.2.1.2-017"]
def transports : HttpVersion → List Transport
  | .http11 | .http2 => [.tcp, .mptcp]
  | .http3 => [.quic, .mpquic]

theorem multipath_every_version (v : HttpVersion) :
    ∃ t ∈ transports v, t = .mptcp ∨ t = .mpquic := by
  cases v <;> simp [transports]

/-! ## Headers (clause 6.2.3) -/

/-- The compliance information: a release number, optionally with the rest of the version. -/
structure Compliance where
  release : Nat
  rest : Option (Nat × Nat) := none
  deriving Repr

/-- The version without the leading `V`: at least the release number. -/
@[req "REQ-26512-6.2.3.2.1-003" "REQ-26512-6.2.3.2.2-003"]
def Compliance.text (c : Compliance) : String :=
  match c.rest with
  | none => toString c.release
  | some (a, b) => toString c.release ++ "." ++ toString a ++ "." ++ toString b

theorem compliance_has_release (c : Compliance) : ∃ t, c.text = toString c.release ++ t := by
  cases h : c.rest with
  | none => exact ⟨"", by simp [Compliance.text, h]⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    exact ⟨"." ++ toString a ++ "." ++ toString b, by
      simp [Compliance.text, h, String.append_assoc]⟩

/-- A product token and its optional version, comment and further products. -/
structure UserAgent where
  product : String
  version : String
  comment : Option String := none
  extra : List String := []
  deriving Repr

def UserAgent.render (u : UserAgent) : String :=
  u.product ++ "/" ++ u.version ++
    (match u.comment with | some c => " (" ++ c ++ ")" | none => "") ++
    u.extra.foldl (fun acc p => acc ++ " " ++ p) ""

/-- The `User-Agent` of a Media Stream Handler: its product token carries a version; a comment may
follow. -/
@[req "REQ-26512-6.2.3.2.1-001" "REQ-26512-6.2.3.2.1-002" "REQ-26512-6.2.3.2.1-004"]
def streamHandlerAgent (c : Compliance) (comment : Option String) (extra : List String) :
    UserAgent :=
  ⟨"5GMSMediaStreamHandler", c.text, comment, extra⟩

/-- The `User-Agent` of a Media Session Handler: its own product is the first element, with a
version; more products and a comment may follow. -/
@[req "REQ-26512-6.2.3.2.2-001" "REQ-26512-6.2.3.2.2-002" "REQ-26512-6.2.3.2.2-004"]
def sessionHandlerAgent (c : Compliance) (comment : Option String) (extra : List String) :
    UserAgent :=
  ⟨"5GMSMediaSessionHandler", c.text, comment, extra⟩

theorem sessionHandler_first (c : Compliance) (m : Option String) (x : List String) :
    (sessionHandlerAgent c m x).product = "5GMSMediaSessionHandler" := rfl

#guard (streamHandlerAgent ⟨17, some (5, 0)⟩ (some "build2634") ["ExoPlayerLib/2.17.1"]).render ==
  "5GMSMediaStreamHandler/17.5.0 (build2634) ExoPlayerLib/2.17.1"
#guard (streamHandlerAgent ⟨17, none⟩ none []).render == "5GMSMediaStreamHandler/17"

/-- The `Server` header of the AF: `5GMSAF-{FQDN}/{complianceInformation}`, then comments and
vendor subproducts. -/
@[req "REQ-26512-6.2.3.3.1-001" "REQ-26512-6.2.3.3.1-002" "REQ-26512-6.2.3.3.1-003"]
def afServer (fqdn : String) (c : Compliance) (comment : Option String) (extra : List String) :
    String :=
  (UserAgent.mk ("5GMSAF-" ++ fqdn) c.text comment extra).render

#guard afServer "vm10664.mno.net" ⟨17, some (4, 0)⟩ (some "api=2.1.0")
    ["libsbi/2.1", "libnf/1.2", "libaf/1.1"] ==
  "5GMSAF-vm10664.mno.net/17.4.0 (api=2.1.0) libsbi/2.1 libnf/1.2 libaf/1.1"

/-! ## Media delivery session identifier (clauses 6.2.3.6 and 10.1A) -/

def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A UUID: five groups of 8, 4, 4, 4 and 12 hexadecimal digits. -/
@[req "REQ-26512-6.2.3.6-002"]
def isUuid (s : String) : Bool :=
  match s.splitOn "-" with
  | [a, b, c, d, e] =>
    [(a, 8), (b, 4), (c, 4), (d, 4), (e, 12)].all
      (fun p => p.1.length == p.2 && p.1.toList.all isHexDigit)
  | _ => false

#guard isUuid "123e4567-e89b-12d3-a456-426614174000"
#guard !isUuid "123e4567-e89b-12d3-a456"

/-- The header that carries the identifier on every media request at M4. -/
@[req "REQ-26512-6.2.3.6-001" "REQ-26512-10.1A-001"]
def sessionHeader (sid : String) : String × String := ("CMCD-Session", "sid=\"" ++ sid ++ "\"")

/-- A request for a transport resource from a service location. -/
structure MediaRequest where
  location : String
  url : String
  headers : List (String × String)
  deriving Repr

/-- Every request of a session, to whatever service location, carries the same identifier. -/
@[req "REQ-26512-10.1A-003"]
def mediaRequest (sid location url : String) : MediaRequest := ⟨location, url, [sessionHeader sid]⟩

theorem same_sid_across_locations (sid a b u v : String) :
    (mediaRequest sid a u).headers = (mediaRequest sid b v).headers := rfl

/-- Identifiers issued so far; an identifier already issued is refused. -/
def issue (issued : List String) (candidate : String) : Option (List String) :=
  if issued.contains candidate then none else some (candidate :: issued)

/-- Identifiers of different sessions differ. -/
@[req "REQ-26512-10.1A-002"]
theorem issued_distinct (l l' : List String) (c : String) (h : issue l c = some l')
    (hl : l.Nodup) : l'.Nodup := by
  unfold issue at h
  split at h
  · simp at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    rw [List.nodup_cons]
    exact ⟨by simpa using hc, hl⟩

/-! ## Data types that exclude user data (clause 6.4) -/

/-- An opaque identifier must not carry user-identifiable data; `personal` recognises it. -/
@[req "REQ-26512-6.4.2-001" "REQ-26512-6.4.3.10-001"]
def anonymous (personal : String → Bool) (value : String) : Bool := !personal value

/-- The cache status of an access is only present for a caching AS. -/
@[req "REQ-26512-6.4.3.11-001" "REQ-26512-18.7.2-002"]
def cacheStatus (caching : Bool) (status : Option String) : Option String :=
  if caching then status else none

theorem noncaching_omits (s : Option String) : cacheStatus false s = none := rfl

/-! ## Security (clause 6.6) -/

/-- The AF accepts provisioning information only from authenticated and authorised parties. -/
@[req "REQ-26512-6.6.1-001"]
def acceptInformation (authenticated authorised : Bool) : Bool := authenticated && authorised

theorem unauthenticated_refused (a : Bool) : acceptInformation false a = false := rfl

/-- An AF outside the Trusted DN that reaches an AS inside it is authenticated and authorised. -/
@[req "REQ-26512-6.6.3-001"]
def mustAuthenticate (afInTrustedDn asInTrustedDn : Bool) : Bool :=
  !afInTrustedDn && asInTrustedDn

/-- Security methods negotiated with CAPIF, or OAuth 2.0 with the AS as authorization server. -/
inductive SecurityMethod where
  | pki | tlsPsk | oauth2
  deriving DecidableEq, Repr

/-- Who plays which role. -/
structure Roles where
  authorizationServer : String
  resourceServer : String
  client : String
  deriving DecidableEq, Repr

/-- With CAPIF the core function is the authorization server; otherwise the AS is both. -/
@[req "REQ-26512-6.6.3-003" "REQ-26512-6.6.3-007"]
def roles (capif : Bool) : Roles :=
  if capif then ⟨"CAPIF core function", "5GMS AS", "5GMS AF"⟩
  else ⟨"5GMS AS", "5GMS AS", "5GMS AF"⟩

/-- The client credentials grant of RFC 6749 authorises access to the Mas_Configuration API. -/
@[req "REQ-26512-6.6.3-002"]
def grantType : String := "client_credentials"

/-- The state of the AF as a client of one AS. -/
structure M3Client where
  capif : Bool
  negotiated : Option SecurityMethod := none
  /-- Authorisation information retrieved by the AS from CAPIF (PKI or TLS-PSK). -/
  asAuthInfo : Bool := false
  token : Option String := none
  deriving Repr

/-- Whether the AF may invoke a `Mas_Configuration` operation: with CAPIF the method must have been
negotiated, PKI and TLS-PSK need the AS to hold the authorisation information, and OAuth 2.0 a
token; without CAPIF the AF needs a token from the AS. -/
@[req "REQ-26512-6.6.3-004" "REQ-26512-6.6.3-005" "REQ-26512-6.6.3-006"
  "REQ-26512-6.6.3-008"]
def M3Client.mayInvoke (c : M3Client) : Bool :=
  if c.capif then
    match c.negotiated with
    | none => false
    | some .oauth2 => c.token.isSome
    | some _ => c.asAuthInfo
  else c.token.isSome

theorem capif_needs_negotiation (c : M3Client) (h : c.capif = true) (hn : c.negotiated = none) :
    c.mayInvoke = false := by
  simp [M3Client.mayInvoke, h, hn]

theorem oauth_needs_token (c : M3Client) (h : c.negotiated = some .oauth2 ∨ c.capif = false)
    (ht : c.token = none) : c.mayInvoke = false := by
  unfold M3Client.mayInvoke
  rcases h with h | h
  · cases c.capif <;> simp [h, ht]
  · simp [h, ht]

end FiveGLean.TS26512
