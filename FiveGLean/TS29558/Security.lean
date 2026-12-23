/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core

/-!
# TS 29.558 clauses 7, 10 and 11: transport conventions, CAPIF and security

The conventions that hold for every API of this specification: HTTP over TLS, the URI structures,
the delivery of notifications, the use of CAPIF to expose services and the verification of an
OAuth 2.0 token. The security procedures themselves are in TS 33.558.
-/

namespace FiveGLean.TS29558.Security

open FiveGLean.Spec

/-! ## Common information (clause 7) -/

/-- An interface of the EDGEAPP architecture. -/
inductive Interface
  | edge3 | edge6 | edge9 | edge10
  deriving Repr, DecidableEq

/-- What a message travels over. -/
inductive Transport
  | http | https
  deriving Repr, DecidableEq

/-- HTTP is used as in TS 29.122 clause 5.2.2, the SCS/AS standing for the entity invoking an
EDGEAPP API. -/
@[req "REQ-29558-7.3-001"]
def httpUsage : String := "TS 29.122 clause 5.2.2"

/-- The interfaces EDGE-3, -6, -9 and -10 are protected with HTTP over TLS. -/
@[req "REQ-29558-7.3-002"]
def transportOk (_i : Interface) (t : Transport) : Bool := t == .https

theorem transportOk_iff (i : Interface) (t : Transport) : transportOk i t = true ↔ t = .https := by
  cases t <;> simp [transportOk]

/-- The content type of the messages is that of TS 29.122 clause 5.2.3. -/
@[req "REQ-29558-7.4-001"]
def contentTypeRule : String := "TS 29.122 clause 5.2.3"

/-- The resource URI `{apiRoot}/<apiName>/<apiVersion>/<apiSpecificResourceUriPart>`. -/
@[req "REQ-29558-7.5.1-001"]
def resourceUri (apiRoot apiName version : String) (parts : List String) : String :=
  "/".intercalate (apiRoot :: apiName :: version :: parts)

/-- The URI of a custom operation associated with a resource. -/
@[req "REQ-29558-7.5.2-001"]
def resourceOperationUri (apiRoot apiName version : String) (resource : List String)
    (custOp : String) : String :=
  resourceUri apiRoot apiName version (resource ++ [custOp])

/-- The URI of a custom operation associated with the service. -/
@[req "REQ-29558-7.5.2-002"]
def serviceOperationUri (apiRoot apiName version custOp : String) : String :=
  resourceUri apiRoot apiName version [custOp]

/-- A custom operation without resource is one with no resource part. -/
theorem resourceOperationUri_nil (r n v op : String) :
    resourceOperationUri r n v [] op = serviceOperationUri r n v op := rfl

/-- How a notification is delivered. -/
inductive Delivery
  | separateConnection
  | webSocket
  deriving Repr, DecidableEq

/-- A functional entity delivers notifications over a separate HTTP connection towards an
address; delivery over WebSocket is an option. -/
@[req "REQ-29558-7.6-001" "REQ-29558-7.6-003"]
def deliveryAllowed (webSocketSupported : Bool) : Delivery → Bool
  | .separateConnection => true
  | .webSocket => webSocketSupported

/-- Testing the delivery of notifications is optional: an entity may send a test notification
when it supports it. -/
@[req "REQ-29558-7.6-002"]
def testNotificationAllowed (supported requested : Bool) : Bool := supported && requested

/-- The OpenAPI conventions of TS 29.122 clause 5.2.9 apply to all the APIs. -/
@[req "REQ-29558-7.10-001"]
def openApiConventions : String := "TS 29.122 clause 5.2.9"

/-! ## CAPIF (clause 10) -/

/-- An entity exposing services with CAPIF. -/
inductive Exposer
  | ees | eas
  deriving Repr, DecidableEq

/-- The CAPIF functions and reference points that an EES using CAPIF supports. -/
inductive CapifSupport
  | exposingFunctionCapif2And3
  | publishingFunctionCapif4
  | managementFunctionCapif5
  | securityMethod
  deriving Repr, DecidableEq

/-- The EES supports the exposing, publishing and management functions with their reference
points, and at least one security method. -/
@[req "REQ-29558-10.1-003" "REQ-29558-10.1-004" "REQ-29558-10.1-005" "REQ-29558-10.1-006"]
def requiredCapifSupport : List CapifSupport :=
  [.exposingFunctionCapif2And3, .publishingFunctionCapif4, .managementFunctionCapif5,
    .securityMethod]

/-- The security methods that can be negotiated with the CAPIF core function. -/
inductive SecurityMethod
  | pki | tlsPsk | oauth2
  deriving Repr, DecidableEq

/-- At least one security method is supported. -/
@[req "REQ-29558-10.1-007"]
def securityMethodsOk (supported : List SecurityMethod) : Bool := !supported.isEmpty

/-- With CAPIF the EES may expose its services to the EASs, and may also re-expose the
capabilities of the 3GPP core network. -/
@[req "REQ-29558-10.1-001" "REQ-29558-10.1-002"]
def exposedWithCapif (capif reExpose : Bool) (eesServices coreCapabilities : List String) :
    List String :=
  if !capif then [] else if reExpose then eesServices ++ coreCapabilities else eesServices

/-- Without CAPIF nothing is exposed through it, and an EES service is always among what is
exposed with it. -/
theorem exposedWithCapif_services (re : Bool) (s c : List String) (x : String) (h : x ∈ s) :
    x ∈ exposedWithCapif true re s c := by
  cases re <;> simp [exposedWithCapif, h]

/-- The interactions over CAPIF-3, -4 and -5 are needed only when the CAPIF core function and
the API provider domain functions are not co-located. -/
@[req "REQ-29558-10.1-008"]
def capifInteractionsNeeded (colocated : Bool) : Bool := !colocated

/-- The EES registers in the CAPIF Core Function all the features of its northbound APIs. -/
@[req "REQ-29558-10.1-009"]
def registeredFeatures (apiFeatures : List (String × List Nat)) : List (String × Nat) :=
  apiFeatures.flatMap fun a => a.2.map (a.1, ·)

theorem registeredFeatures_complete (l : List (String × List Nat)) (api : String)
    (fs : List Nat) (f : Nat) (h : (api, fs) ∈ l) (hf : f ∈ fs) :
    (api, f) ∈ registeredFeatures l :=
  List.mem_flatMap.mpr ⟨(api, fs), h, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

/-- An EAS may expose its services to other EASs with CAPIF: the same procedure applies, with
the EAS in the place of the EES and the other EASs in the place of the EAS. -/
@[req "REQ-29558-10.1-010" "REQ-29558-10.1-011" "REQ-29558-10.1-012" "REQ-29558-10.1-013"]
def exposureRoles : Exposer → Exposer × String
  | .ees => (.ees, "EAS")
  | .eas => (.eas, "other EAS")

/-- Before invoking an API of an EEL entity, the consumer negotiates a security method with the
CAPIF core function, among those that the entity supports. -/
@[req "REQ-29558-10.2-001"]
def negotiateSecurity (consumer entity : List SecurityMethod) : Option SecurityMethod :=
  consumer.find? entity.contains

theorem negotiateSecurity_common (c e : List SecurityMethod) (m : SecurityMethod)
    (h : negotiateSecurity c e = some m) : m ∈ c ∧ m ∈ e := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

/-- With PKI or TLS-PSK the EEL entity retrieves the authorization information from the CAPIF
core function when the API is invoked. -/
@[req "REQ-29558-10.2-002"]
def retrievesAuthorization : SecurityMethod → Bool
  | .pki => true
  | .tlsPsk => true
  | .oauth2 => false

/-- An OAuth 2.0 access token, issued by the CAPIF core function as authorization server. -/
structure Token where
  entity : String
  apiName : String
  scope : List String
  deriving Repr, DecidableEq

/-- With OAuth 2.0 the consumer obtains a token from the authorization server with
`Obtain_Authorization` before it consumes a service. -/
@[req "REQ-29558-10.2-003" "REQ-29558-10.2-004"]
def needsToken : SecurityMethod → Bool
  | .oauth2 => true
  | _ => false

/-- The verification of a token: the EEL entity identifier and the API name of the token are
those that the entity published, and the granted scope covers the request. -/
@[req "REQ-29558-10.2-005"]
def tokenAccepted (ownEntity ownApi operation : String) (t : Token) : Bool :=
  t.entity == ownEntity && t.apiName == ownApi && t.scope.contains operation

theorem tokenAccepted_iff (e a o : String) (t : Token) :
    tokenAccepted e a o t = true ↔ t.entity = e ∧ t.apiName = a ∧ o ∈ t.scope := by
  simp [tokenAccepted, and_assoc]

/-! ## Security (clause 11) -/

/-- The security aspects: TS 33.558 for the EES to ECS interface and capability exposure, the
CAPIF aspects of clause 10 when CAPIF is used, and TS 33.558 credentials for API requests. -/
@[req "REQ-29558-11-001" "REQ-29558-11-002" "REQ-29558-11-003" "REQ-29558-11-004"]
def securityProvisions (capif : Bool) : List String :=
  "TS 33.558" :: (if capif then ["TS 29.558 clause 10"] else [])

theorem securityProvisions_capif (b : Bool) :
    "TS 29.558 clause 10" ∈ securityProvisions b ↔ b = true := by
  cases b <;> simp [securityProvisions]

end FiveGLean.TS29558.Security
