/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Framework

/-!
# TS 29.549 clauses 6, 8, 9 and annex B: common protocol and security rules

HTTP usage, API URIs, notifications, CAPIF and security apply to every SEAL
API. TLS, OAuth 2.0 and CAPIF internals are defined elsewhere; here they are
the values of configuration and token parameters.
-/

namespace FiveGLean.TS29549

open FiveGLean.Spec

/-! ## Usage of HTTP (clauses 6.3 and 6.4) -/

/-- Negotiated HTTP version. -/
inductive HttpVersion
  | http11 | http2
  deriving DecidableEq, Repr

/-- HTTP/2 is used only when both ends agree through the upgrade mechanism. -/
@[req "REQ-29549-6.3-001"]
def negotiateHttp (clientWantsHttp2 serverSupports : Bool) : HttpVersion :=
  if clientWantsHttp2 && serverSupports then .http2 else .http11

/-- HTTP is carried over TLS with the profile of TS 33.434. -/
@[req "REQ-29549-6.3-002"]
def transportOk (scheme tlsProfileRef : String) : Bool :=
  scheme == "https" && tlsProfileRef == "33.434 5.1.1.4"

/-- Media type of request and successful response bodies. -/
def jsonMediaType : String := "application/json"

/-- A body is accepted when it is sent as JSON. -/
@[req "REQ-29549-6.4-001" "REQ-29549-6.4-002"]
def contentTypeOk (contentType : String) : Bool := contentType == jsonMediaType

/-- PATCH bodies are the JSON objects of TS 29.122 clause 5.2.3. -/
@[req "REQ-29549-6.4-003"]
def patchMediaTypes : List String := ["application/merge-patch+json"]

/-! ## API URIs (clause 6.5) -/

/-- The root URI of a SEAL API, followed by the API specific suffixes. -/
@[req "REQ-29549-6.5.1-001" "REQ-29549-6.5.1-002" "REQ-29549-6.5.1-003"]
def sealUri (apiRoot apiName apiVersion : String) (suffixes : List String) : String :=
  suffixes.foldl (fun u s => u ++ "/" ++ s) (apiUri apiRoot apiName apiVersion)

/-- Without suffixes the root structure remains. -/
theorem sealUri_root (r n v : String) : sealUri r n v [] = apiUri r n v := rfl

/-- URI of a custom operation, with the resource part when it is associated
with a resource and without it otherwise. -/
@[req "REQ-29549-6.5.2-001" "REQ-29549-6.5.2-002"]
def customOperationUri (apiRoot apiName apiVersion : String) (resourcePart : Option String)
    (custOpName : String) : String :=
  sealUri apiRoot apiName apiVersion (resourcePart.toList ++ [custOpName])

/-! ## Notifications (clause 6.6) and conventions (clause 6.10) -/

/-- Notification delivery options of TS 29.122 clause 5.2.5, the SEAL server
taking the role of the SCEF. -/
structure NotificationSupport where
  separateConnection : Bool := true
  testNotification : Bool := false
  webSocket : Bool := false
  deriving DecidableEq, Repr

/-- A conforming server delivers over a separate HTTP connection; test
notifications and WebSocket delivery are optional. -/
@[req "REQ-29549-6.6-001" "REQ-29549-6.6-002" "REQ-29549-6.6-003"]
def NotificationSupport.conforms (s : NotificationSupport) : Bool := s.separateConnection

/-- OpenAPI conventions of TS 29.122 clause 5.2.9 apply to every API. -/
@[req "REQ-29549-6.10-001"]
def openApiConventionsRef : String := "29.122 5.2.9"

/-! ## CAPIF (clause 8) -/

/-- Security methods of CAPIF. -/
inductive SecurityMethod
  | pki | tlsPsk | oauth2
  deriving DecidableEq, Repr

/-- What a SEAL server offers when CAPIF is used. -/
structure CapifSupport where
  exposingFunction : Bool
  publishingFunction : Bool
  managementFunction : Bool
  methods : List SecurityMethod
  /-- Northbound API features registered in the CAPIF core function. -/
  registeredFeatures : Features
  deriving Repr

/-- The exposing, publishing and management functions and at least one security
method are supported. -/
@[req "REQ-29549-8.1-001" "REQ-29549-8.1-002" "REQ-29549-8.1-003" "REQ-29549-8.1-004"]
def CapifSupport.functionsOk (c : CapifSupport) : Bool :=
  c.exposingFunction && c.publishingFunction && c.managementFunction

/-- At least one security method is supported. -/
@[req "REQ-29549-8.1-005"]
def CapifSupport.securityOk (c : CapifSupport) : Bool := !c.methods.isEmpty

/-- All features of the northbound APIs are registered. -/
@[req "REQ-29549-8.1-007"]
def CapifSupport.featuresRegistered (c : CapifSupport) (all : Features) : Bool :=
  all.all c.registeredFeatures.contains

/-- Reference points between CAPIF core and API provider domain. -/
@[req "REQ-29549-8.1-006"]
def capifReferencePoints (colocated independent : Bool) : List String :=
  if colocated && independent then [] else ["CAPIF-3", "CAPIF-4", "CAPIF-5"]

/-- The method negotiated before invoking an API: the first one that both ends
have, with credentials to authenticate the invoker. -/
@[req "REQ-29549-8.2-001"]
def negotiateSecurity (hasCredentials : Bool) (invoker server : List SecurityMethod) :
    Option SecurityMethod :=
  if hasCredentials then invoker.find? server.contains else none

/-- A negotiated method is supported by both ends. -/
theorem negotiateSecurity_supported (h : Bool) (i s : List SecurityMethod) (m : SecurityMethod)
    (e : negotiateSecurity h i s = some m) : m ∈ i ∧ m ∈ s := by
  unfold negotiateSecurity at e
  split at e
  · exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  · cases e

/-- With PKI or TLS-PSK the server fetches the authorization information from
the CAPIF core function; with OAuth 2.0 the core function is the authorization
server. -/
@[req "REQ-29549-8.2-002" "REQ-29549-8.2-003" "REQ-29549-8.2-004"]
def authorizationStep : SecurityMethod → String
  | .pki => "retrieve authorization information from the CAPIF core function"
  | .tlsPsk => "retrieve authorization information from the CAPIF core function"
  | .oauth2 => "obtain a token from the CAPIF core function"

/-- Claims of an access token. -/
structure Token where
  serverId : String
  apiName : String
  scope : String
  deriving Repr

/-- A verified token is honoured only for this server, this API and an
authorized scope. -/
@[req "REQ-29549-8.2-005"]
def tokenOk (verified : Bool) (ownId publishedApi : String) (scopes : List String)
    (t : Token) : Bool :=
  verified && t.serverId == ownId && t.apiName == publishedApi && scopes.contains t.scope

/-- An honoured token was verified and names this server and API. -/
theorem tokenOk_claims (v : Bool) (i a : String) (s : List String) (t : Token)
    (h : tokenOk v i a s t = true) : v = true ∧ t.serverId = i ∧ t.apiName = a := by
  simp [tokenOk] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-! ## SEAL-S security (clause 9) -/

/-- Security in force on the SEAL-S reference point. -/
structure SealSSecurity where
  ndsIp : Bool
  tls : Bool
  oauth : Bool
  mutualAuthentication : Bool
  deriving Repr

/-- NDS/IP protects SEAL-S. Without CAPIF, TLS with mutual certificate
authentication and OAuth 2.0 are required; with CAPIF, clause 8.2 applies. -/
@[req "REQ-29549-9.2-001" "REQ-29549-9.2-002" "REQ-29549-9.2-003" "REQ-29549-9.2-005"]
def SealSSecurity.ok (s : SealSSecurity) (capif : Bool) : Bool :=
  s.ndsIp && (capif || (s.tls && s.oauth && (!s.tls || s.mutualAuthentication)))

/-- A request of a VAL server is served only with OAuth authorization. -/
@[req "REQ-29549-9.2-004"]
def authorizeValServer (tokenValid : Bool) : Nat := if tokenValid then 200 else 401

/-! ## TSN integration (annex B) -/

/-- The NRM server acting as TSN application function, in the fully centralized
model of IEEE 802.1Qcc. -/
structure TsnSupport where
  bridgeInformationReport : Bool
  bridgeInformationConfirmation : Bool
  bridgeConfigurationRequest : Bool
  bridgeConfigurationResponse : Bool
  /-- The interaction with the PCF over N5. -/
  n5Pcf : Bool
  deriving Repr

/-- Bridge information reporting and configuration are supported. -/
@[req "REQ-29549-B-001" "REQ-29549-B-002"]
def TsnSupport.ok (s : TsnSupport) : Bool :=
  s.bridgeInformationReport && s.bridgeInformationConfirmation &&
    s.bridgeConfigurationRequest && s.bridgeConfigurationResponse

/-- QoS and TSC assistance parameters are configured through the PCF on N5. -/
@[req "REQ-29549-B-003"]
def TsnSupport.configures (s : TsnSupport) : Option String :=
  if s.n5Pcf then some "N5" else none

end FiveGLean.TS29549
