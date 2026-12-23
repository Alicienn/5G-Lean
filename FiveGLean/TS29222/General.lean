/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.General
import FiveGLean.TS29122.Notifications
import FiveGLean.TS29222.Access
import FiveGLean.TS29222.Aef
import FiveGLean.TS29222.Discover
import FiveGLean.TS29222.Events
import FiveGLean.TS29222.Logging
import FiveGLean.TS29222.Provider

/-!
# TS 29.222 clauses 7, 10.2 and the API level provisions of clauses 8 and 9

The CAPIF APIs take their transport, URI, notification and error provisions from TS 29.122, so
the declarations below reuse `FiveGLean.TS29122`. For each API the name, version and URI
structure are recorded, and the URIs of the procedures of clause 5 are checked against them.
-/

namespace FiveGLean.TS29222

open FiveGLean.TS29549 (Method AppError Features)
open FiveGLean.TS29122 (Connection connectionOk)

/-! ## Roles and inherited provisions (clause 7.1) -/

/-- The two roles of TS 29.122 that the CAPIF APIs borrow. -/
inductive T8Role
  | scef | scsAs
  deriving DecidableEq, Repr

/-- The CCF or AEF that serves an API plays the role of the SCEF, the consumer of the API that of
the SCS/AS. -/
@[req "REQ-29222-7.1-002" "REQ-29222-7.1-003" "REQ-29222-7.8-002" "REQ-29222-7.8-003"]
def t8Role (consumesTheApi : Bool) : T8Role := if consumesTheApi then .scsAs else .scef

/-- The provisions of TS 29.122 clause 5.2 not redefined here apply, such as redirection. -/
def capifNextTarget := FiveGLean.TS29122.nextTarget

/-- The T8 provisions apply, such as those on the overload control mechanisms. -/
def capifOverloadMechanism := FiveGLean.TS29122.mechanismOnT8

/-! ## Transport, content types and URIs (clauses 7.3 to 7.5) -/

/-- CAPIF connections use TLS, and HTTP/2 is negotiated with the HTTP upgrade mechanism. -/
@[req "REQ-29222-7.3-001" "REQ-29222-7.3-002"]
def capifConnectionOk (c : Connection) : Bool := connectionOk c

/-- An accepted CAPIF connection is protected by TLS. -/
theorem capifConnectionOk_tls (c : Connection) (h : capifConnectionOk c = true) : c.tls = true :=
  FiveGLean.TS29122.connectionOk_tls c h

/-- Content types of bodies. -/
@[req "REQ-29222-7.4-001"]
def capifContentType := FiveGLean.TS29122.contentType

/-- Resource URI structure. -/
@[req "REQ-29222-7.5.1-001"]
def capifResourceUri := FiveGLean.TS29122.resourceUri

/-- Custom operation URI structure. -/
@[req "REQ-29222-7.5.2-001"]
def capifCustomOperationUri := FiveGLean.TS29122.customOperationUri

/-! ## Notifications (clause 7.6) -/

/-- Notifications go over their own HTTP connections, one towards each destination address. -/
@[req "REQ-29222-7.6-001"]
def capifNotificationConnections := FiveGLean.TS29122.Notify.connections

/-- Delivery may be tested with a test notification. -/
@[req "REQ-29222-7.6-002"]
def capifTestNotification := FiveGLean.TS29122.Notify.testNotificationTo

/-- Delivery may use a WebSocket when both ends support it. -/
@[req "REQ-29222-7.6-003"]
def capifWebsocket := FiveGLean.TS29122.Notify.websocketOption

/-- The notifications of the events, invoker management and security APIs use these rules. -/
@[req "REQ-29222-8.3.3.1-001" "REQ-29222-8.4.3.1-001" "REQ-29222-8.5.3.1-001"]
def capifDeliveryChannel := FiveGLean.TS29122.Notify.deliveryChannel

/-! ## Features, headers and vendor extensions (clauses 7.8, 7.9 and 7.11) -/

/-- Feature negotiation between the consumer of an API and the CCF. -/
@[req "REQ-29222-7.8-001"]
def capifNegotiate (offered supported : Features) : Features :=
  FiveGLean.TS29549.negotiate offered supported

/-- The Events and Open Discover APIs negotiate their features this way. -/
@[req "REQ-29222-8.3.6-001" "REQ-29222-8.11.7-001"]
def eventAndOpenDiscoveryFeatures := capifNegotiate

/-- The HTTP custom headers of TS 29.122 apply. -/
@[req "REQ-29222-7.9-001"]
def capifHeaderAllowed := FiveGLean.TS29122.headerAllowed

/-- Data models are extensible with vendor specific members. -/
@[req "REQ-29222-7.11-001"]
def capifVendorMember := FiveGLean.TS29122.vendorMemberName

/-- Query parameters of GET requests are extensible with vendor specific ones. -/
@[req "REQ-29222-7.11-002"]
def capifVendorQueryAccepted := FiveGLean.TS29122.vendorQueryAccepted

/-! ## API URIs (clauses 8.x.1 and 9.1.1) -/

/-- Name, version and resource clause of a CAPIF API. -/
structure ApiInfo where
  service : String
  apiName : String
  version : String := "v1"
  deriving DecidableEq, Repr

/-- The URI of a resource of the API: `{apiRoot}/<apiName>/<apiVersion>/<suffix>`. -/
def ApiInfo.uri (a : ApiInfo) (apiRoot : String) (suffix : List String) : String :=
  capifResourceUri apiRoot a.apiName a.version suffix

@[req "REQ-29222-8.1.1-001" "REQ-29222-8.1.1-003" "REQ-29222-8.1.1-004"]
def discoverApi : ApiInfo :=
  { service := "CAPIF_Discover_Service_API", apiName := "service-apis" }

@[req "REQ-29222-8.1.1-002"]
def discoverUri := discoverApi.uri

@[req "REQ-29222-8.2.1-001" "REQ-29222-8.2.1-003" "REQ-29222-8.2.1-004"]
def publishApi : ApiInfo :=
  { service := "CAPIF_Publish_Service_API", apiName := "published-apis" }

@[req "REQ-29222-8.2.1-002"]
def publishUri := publishApi.uri

@[req "REQ-29222-8.3.1-001" "REQ-29222-8.3.1-003" "REQ-29222-8.3.1-004"]
def eventsApi : ApiInfo :=
  { service := "CAPIF_Events_API", apiName := "capif-events" }

@[req "REQ-29222-8.3.1-002"]
def eventsUri := eventsApi.uri

@[req "REQ-29222-8.4.1-001" "REQ-29222-8.4.1-003" "REQ-29222-8.4.1-004"]
def invokerManagementApi : ApiInfo :=
  { service := "CAPIF_API_Invoker_Management_API", apiName := "api-invoker-management" }

@[req "REQ-29222-8.4.1-002"]
def invokerManagementUri := invokerManagementApi.uri

@[req "REQ-29222-8.5.1-001" "REQ-29222-8.5.1-003" "REQ-29222-8.5.1-004"]
def securityApi : ApiInfo :=
  { service := "CAPIF_Security_API", apiName := "capif-security" }

@[req "REQ-29222-8.5.1-002"]
def securityUri := securityApi.uri

@[req "REQ-29222-8.6.1-001" "REQ-29222-8.6.1-003" "REQ-29222-8.6.1-004"]
def accessControlPolicyApi : ApiInfo :=
  { service := "CAPIF_Access_Control_Policy_API", apiName := "access-control-policy" }

@[req "REQ-29222-8.6.1-002"]
def accessControlPolicyUri := accessControlPolicyApi.uri

@[req "REQ-29222-8.7.1-001" "REQ-29222-8.7.1-003" "REQ-29222-8.7.1-004"]
def loggingApi : ApiInfo :=
  { service := "CAPIF_Logging_API_Invocation_API", apiName := "api-invocation-logs" }

@[req "REQ-29222-8.7.1-002"]
def loggingUri := loggingApi.uri

@[req "REQ-29222-8.8.1-001" "REQ-29222-8.8.1-003" "REQ-29222-8.8.1-004"]
def auditingApi : ApiInfo :=
  { service := "CAPIF_Auditing_API", apiName := "logs" }

@[req "REQ-29222-8.8.1-002"]
def auditingUri := auditingApi.uri

@[req "REQ-29222-8.9.1-001" "REQ-29222-8.9.1-003" "REQ-29222-8.9.1-004"]
def providerManagementApi : ApiInfo :=
  { service := "CAPIF_API_Provider_Management_API", apiName := "api-provider-management" }

@[req "REQ-29222-8.9.1-002"]
def providerManagementUri := providerManagementApi.uri

@[req "REQ-29222-8.10.1-001" "REQ-29222-8.10.1-003" "REQ-29222-8.10.1-004"]
def routingInfoApi : ApiInfo :=
  { service := "CAPIF_Routing_Info_API", apiName := "capif-routing-info" }

@[req "REQ-29222-8.10.1-002"]
def routingInfoUri := routingInfoApi.uri

@[req "REQ-29222-8.11.1-001" "REQ-29222-8.11.1-004" "REQ-29222-8.11.1-005"]
def openDiscoveryApi : ApiInfo :=
  { service := "CAPIF_Open_Discover_Service_API", apiName := "open-api-disc" }

@[req "REQ-29222-8.11.1-002" "REQ-29222-8.11.1-003"]
def openDiscoveryUri := openDiscoveryApi.uri

@[req "REQ-29222-9.1.1-001" "REQ-29222-9.1.1-003" "REQ-29222-9.1.1-004"]
def aefSecurityApi : ApiInfo :=
  { service := "AEF_Security_API", apiName := "aef-security" }

@[req "REQ-29222-9.1.1-002"]
def aefSecurityUri := aefSecurityApi.uri

/-! The request URIs of the procedures of clause 5 are URIs of these APIs. -/

section
set_option maxRecDepth 4000

theorem discoverRequest_uri :
    discoverRequest.uri = discoverUri "{apiRoot}" ["allServiceAPIs"] := rfl
theorem publishRequest_uri :
    publishRequest.uri = publishUri "{apiRoot}" ["{apfId}", "service-apis"] := rfl
theorem subscribeRequest_uri :
    subscribeRequest.uri = eventsUri "{apiRoot}" ["{subscriberId}", "subscriptions"] := rfl
theorem onboardRequest_uri :
    onboardRequest.uri = invokerManagementUri "{apiRoot}" ["onboardedInvokers"] := rfl
theorem negotiateRequest_uri :
    negotiateRequest.uri = securityUri "{apiRoot}" ["trustedInvokers", "{apiInvokerId}"] := rfl
theorem policyRequest_uri :
    policyRequest.uri =
      accessControlPolicyUri "{apiRoot}" ["accessControlPolicyList", "{serviceApiId}"] := rfl
theorem logRequest_uri : logRequest.uri = loggingUri "{apiRoot}" ["{aefId}", "logs"] := rfl
theorem auditRequest_uri :
    auditRequest.uri = auditingUri "{apiRoot}" ["apiInvocationLogs"] := rfl
theorem registerRequest_uri :
    registerRequest.uri = providerManagementUri "{apiRoot}" ["registrations"] := rfl
theorem routingRequest_uri :
    routingRequest.uri = routingInfoUri "{apiRoot}" ["service-apis", "{serviceApiId}"] := rfl
theorem openDiscoverRequest_uri :
    openDiscoverRequest.uri = openDiscoveryUri "{apiRoot}" ["service-apis"] := rfl
theorem initiateAuthenticationRequest_uri :
    initiateAuthenticationRequest.uri = aefSecurityUri "{apiRoot}" ["check-authentication"] := rfl

end

/-! ## Error handling (clauses 8.x.5 and 9.1.5) -/

/-- The errors of an API: those of clause 7.7 (TS 29.122 clause 5.2.6) and the application errors
of its own table. -/
structure ErrorHandling where
  api : ApiInfo
  appErrors : List AppError := []
  deriving Repr

/-- Whether a client of the API has to process the status code. -/
def ErrorHandling.mustProcess (h : ErrorHandling) (m : Method) (status : Nat) : Bool :=
  FiveGLean.TS29122.mustProcess m status || h.appErrors.any (·.status == status)

/-- The general errors are processed by every API. -/
theorem ErrorHandling.mustProcess_general (h : ErrorHandling) (m : Method) (status : Nat)
    (hs : FiveGLean.TS29122.mustProcess m status = true) : h.mustProcess m status = true := by
  simp [ErrorHandling.mustProcess, hs]

@[req "REQ-29222-8.1.5.1-001"]
def discoverErrors : ErrorHandling := { api := discoverApi }

@[req "REQ-29222-8.2.5.1-001"]
def publishErrors : ErrorHandling := { api := publishApi }

@[req "REQ-29222-8.3.5.1-001"]
def eventsErrors : ErrorHandling := { api := eventsApi }

@[req "REQ-29222-8.4.5.1-001" "REQ-29222-8.4.5.1-002"]
def invokerManagementErrors : ErrorHandling :=
  { api := invokerManagementApi,
    appErrors := [⟨"API_INVOKER_NOT_ALLOWED", 403⟩, ⟨"ONBOARDING_CRI_NOT_MET", 403⟩] }

/-- The application errors of the Security API are the token errors of RFC 6749. -/
@[req "REQ-29222-8.5.5.1-001"]
def securityErrors : ErrorHandling :=
  { api := securityApi,
    appErrors := [TokenError.invalidRequest, .invalidClient, .invalidGrant, .unauthorizedClient,
      .unsupportedGrantType, .invalidScope].map (fun e => ⟨e.text, e.status false⟩) ++
      [⟨TokenError.invalidClient.text, TokenError.invalidClient.status true⟩] }

@[req "REQ-29222-8.6.5.1-001"]
def accessControlPolicyErrors : ErrorHandling := { api := accessControlPolicyApi }

@[req "REQ-29222-8.7.5.1-001"]
def loggingErrors : ErrorHandling := { api := loggingApi }

@[req "REQ-29222-8.8.5.1-001"]
def auditingErrors : ErrorHandling := { api := auditingApi }

@[req "REQ-29222-8.9.5.1-001"]
def providerManagementErrors : ErrorHandling := { api := providerManagementApi }

@[req "REQ-29222-8.10.5.1-001"]
def routingInfoErrors : ErrorHandling := { api := routingInfoApi }

@[req "REQ-29222-8.11.6.1-001"]
def openDiscoveryErrors : ErrorHandling := { api := openDiscoveryApi }

@[req "REQ-29222-9.1.5.1-001"]
def aefSecurityErrors : ErrorHandling := { api := aefSecurityApi }

/-! ## Authentication of the TLS connection (clause 10.2) -/

/-- How the TLS connection of a CAPIF request is authenticated. -/
inductive TlsAuth
  | serverCertificate
  | mutual
  deriving DecidableEq, Repr

/-- Only onboarding uses a server certificate; the other CAPIF APIs use mutual authentication. -/
@[req "REQ-29222-10.2-001" "REQ-29222-10.2-002"]
def tlsAuthFor (r : Request) : TlsAuth :=
  if r.method = onboardRequest.method ∧ r.uri = onboardRequest.uri then .serverCertificate
  else .mutual

theorem tlsAuthFor_onboard : tlsAuthFor onboardRequest = .serverCertificate := by
  simp [tlsAuthFor]

theorem tlsAuthFor_offboard : tlsAuthFor offboardRequest = .mutual := by
  simp [tlsAuthFor, offboardRequest, onboardRequest]

/-- Open discovery takes place before onboarding, when the consumer has no client certificate,
yet the text requires mutual authentication for it (finding F29222-04). -/
theorem tlsAuthFor_openDiscover : tlsAuthFor openDiscoverRequest = .mutual := by
  simp [tlsAuthFor, openDiscoverRequest, onboardRequest]

end FiveGLean.TS29222
