/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29504.DataRepository
import FiveGLean.TS29571.Generic

/-!
# TS 29.504 clauses 6.1.1 to 6.1.4, 6.1.6 to 6.1.8 and annexes: protocol of Nudr_DataRepository

URI structure, HTTP headers and content types, conditional requests, application errors,
authorization and optional features.
-/

namespace FiveGLean.TS29504

open FiveGLean.Spec
open FiveGLean.TS29501 (Method)

/-! ## API URI (6.1.1) -/

/-- The name and version of an API, the two segments that follow `{apiRoot}`. -/
structure ApiId where
  apiName : String
  apiVersion : String
  deriving DecidableEq, Repr

/-- The Nudr_DataRepository API: `nudr-dr`, version `v2`. -/
@[req "REQ-29504-6.1.1-001" "REQ-29504-6.1.1-004" "REQ-29504-6.1.1-005"]
def drApi : ApiId := ⟨"nudr-dr", "v2"⟩

/-- `{apiRoot}/<apiName>/<apiVersion>/<apiSpecificResourceUriPart>`. -/
@[req "REQ-29504-6.1.1-002" "REQ-29504-6.1.1-003" "REQ-29504-6.1.1-006"]
def uri (api : ApiId) (apiRoot : String) (segments : List String) : String :=
  segments.foldl (fun acc s => acc ++ "/" ++ s) (apiRoot ++ "/" ++ api.apiName ++ "/" ++ api.apiVersion)

/-- The URI of a data resource. -/
def resourceUri (apiRoot : String) (r : ResourceId) : String := uri drApi apiRoot r.segments

example : resourceUri "https://udr.example" ⟨.policy, ["ues", "imsi-001010000000001"]⟩ =
    "https://udr.example/nudr-dr/v2/policy-data/ues/imsi-001010000000001" := by decide

/-! ## HTTP and content types (6.1.2) -/

/-- The HTTP version used on the service based interface. -/
@[req "REQ-29504-6.1.2.1-001" "REQ-29504-6.1.2.2.1-001"]
def httpVersion : Nat := 2

/-- The content types of the bodies. -/
inductive ContentType where
  | json | problemJson | mergePatch | jsonPatch
  deriving DecidableEq, Repr

/-- The media type string signalled for each content type. -/
@[req "REQ-29504-6.1.2.2.2-002" "REQ-29504-6.1.2.2.2-004" "REQ-29504-6.1.2.2.2-006"
  "REQ-29504-6.1.2.2.2-008"]
def ContentType.mediaType : ContentType → String
  | .json => "application/json"
  | .problemJson => "application/problem+json"
  | .mergePatch => "application/merge-patch+json"
  | .jsonPatch => "application/json-patch+json"

/-- The content types the data repository supports. -/
@[req "REQ-29504-6.1.2.2.2-001" "REQ-29504-6.1.2.2.2-003" "REQ-29504-6.1.2.2.2-005"
  "REQ-29504-6.1.2.2.2-007"]
def drContentTypes : List ContentType := [.json, .problemJson, .mergePatch, .jsonPatch]

/-- The content type of a request or response body: problem details for errors, a patch document
for PATCH, JSON otherwise. -/
def bodyType (m : Method) (status : Option Nat) (merge : Bool) : ContentType :=
  match status with
  | some s => if 400 ≤ s then .problemJson else .json
  | none => if m == .patch then (if merge then .mergePatch else .jsonPatch) else .json

theorem bodyType_supported (m : Method) (s : Option Nat) (merge : Bool) :
    bodyType m s merge ∈ drContentTypes := by
  unfold bodyType drContentTypes
  cases s <;> split <;> (try split) <;> simp

/-! ### Caching and conditional requests (6.1.2.2.3 to 6.1.2.2.8) -/

/-- What the operator configures and what a response carries about caching. -/
structure CacheHeaders where
  cacheControlMaxAge : Option Nat := none
  etag : Option String := none
  lastModified : Option Nat := none
  deriving DecidableEq, Repr

/-- The headers of a response carrying a representation: `Cache-Control` with the configured
`max-age`, and both a strong `ETag` and `Last-Modified`. -/
@[req "REQ-29504-6.1.2.2.3-001" "REQ-29504-6.1.2.2.3-002" "REQ-29504-6.1.2.2.3-003"
  "REQ-29504-6.1.2.2.4-001"]
def cacheHeaders (configuredMaxAge version modified : Nat) : CacheHeaders :=
  { cacheControlMaxAge := some configuredMaxAge, etag := some s!"\"{version}\"",
    lastModified := some modified }

/-- The `ETag` is a server generated strong validator (no `W/` prefix). -/
@[req "REQ-29504-6.1.2.2.4-002"]
def strongValidator (etag : String) : Bool := !etag.startsWith "W/"

/-- `Last-Modified` and `ETag` are sent in the same response. -/
@[req "REQ-29504-6.1.2.2.6-001" "REQ-29504-6.1.2.2.8-001"]
theorem cacheHeaders_has_both (a v m : Nat) :
    (cacheHeaders a v m).etag.isSome = true ∧ (cacheHeaders a v m).lastModified.isSome = true :=
  ⟨rfl, rfl⟩

/-- A consumer may make its requests conditional with the values it received. -/
structure Conditions where
  ifNoneMatch : List String := []
  ifMatch : Option String := none
  ifModifiedSince : Option Nat := none
  deriving DecidableEq, Repr

/-- The conditions a consumer uses for a new request on a resource from the headers it cached:
with an `ETag`, `If-None-Match` for GET and `If-Match` for the other methods. -/
@[req "REQ-29504-6.1.2.2.5-001" "REQ-29504-6.1.2.2.7-001" "REQ-29504-6.1.2.3.4-001"]
def conditionsFor (m : Method) (h : CacheHeaders) : Conditions :=
  match h.etag with
  | some t => if m == .get then { ifNoneMatch := [t] } else { ifMatch := some t }
  | none => if m == .get then { ifModifiedSince := h.lastModified } else {}

/-- With an entity tag the conditional request uses the tag, never the date. -/
theorem etag_preferred (m : Method) (h : CacheHeaders) (t : String) (e : h.etag = some t) :
    (conditionsFor m h).ifModifiedSince = none := by
  simp only [conditionsFor, e]; split <;> rfl

/-- Custom headers of the interface. -/
@[req "REQ-29504-6.1.2.3.2-001"]
def customHeaders : List String := ["3gpp-Sbi-Message-Priority", "3gpp-Sbi-Etags"]

/-! ## Data restoration pseudo resource (6.1.3.6) -/

/-- The variables of the resource `{apiRoot}/nudr-dr/<apiVersion>/data-restoration-events`. -/
@[req "REQ-29504-6.1.3.6.2-001"]
def restorationResourceVariables : List String := ["apiRoot", "apiVersion"]

/-- The POST method of the pseudo resource has no query parameter, any request body and no
response data, and is never invoked. -/
@[req "REQ-29504-6.1.3.6.3.1-001" "REQ-29504-6.1.3.6.3.1-002" "REQ-29504-A.2-004"]
def restorationPostInvocable : Bool := false

/-! ## Errors (6.1.6) -/

/-- The application errors of the API with their status codes. -/
def applicationErrors : List (String × Nat) :=
  [("NF_TYPE_NOT_ALLOWED", 403), ("UNSUPPORTED_MONITORED_URI", 501), ("USER_NOT_FOUND", 404),
   ("DATA_NOT_FOUND", 404), ("INCORRECT_CONDITIONAL_REQUEST", 412),
   ("UNPROCESSABLE_REQUEST", 422), ("DATABASE INCONSISTENCY", 500), ("RESOURCE_TEMP_MOVED", 307),
   ("RESOURCE_MOVED", 308), ("GROUP_IDENTIFIER_NOT_FOUND", 404), ("MODIFICATION_NOT_ALLOWED", 403),
   ("PLMN_NOT_FOUND", 404), ("INTERNAL_GROUP_ID_NOT_UNIQUE", 403), ("CREATION_NOT_ALLOWED", 403),
   ("DNN_NOT_ALLOWED", 403), ("MTC_PROVIDER_NOT_ALLOWED", 403), ("AF_INSTANCE_NOT_ALLOWED", 403),
   ("SNSSAI_NOT_ALLOWED", 403)]

/-- A `ProblemDetails` body: detailed information and the application error, the common type
of TS 29.571. -/
@[req "REQ-29504-6.1.6-001" "REQ-29504-6.1.6-002"]
abbrev ProblemDetails := FiveGLean.TS29571.ProblemDetails

/-- A problem details body whose cause is one of the table has the status code of the table. -/
def ProblemDetails.consistent (p : ProblemDetails) : Bool :=
  match p.cause with
  | none => true
  | some c => (applicationErrors.lookup c).all (fun s => p.status == some (s : Int))

example : ProblemDetails.consistent { status := some 403, cause := some "NF_TYPE_NOT_ALLOWED" } = true := by decide
example : ProblemDetails.consistent { status := some 404, cause := some "NF_TYPE_NOT_ALLOWED" } = false := by decide

/-! ## Security (6.1.7) -/

/-- How a consumer is allowed to call the API. -/
structure Security where
  oauth2 : Bool
  deriving DecidableEq, Repr

/-- With OAuth2 (client credentials grant, the NRF being the authorization server) a consumer needs
a token obtained before consuming the service. -/
@[req "REQ-29504-6.1.7-001" "REQ-29504-6.1.7-002"]
def mayConsume (s : Security) (hasToken : Bool) : Bool := !s.oauth2 || hasToken

/-! ## Optional features (6.1.8) -/

/-- Features are negotiated with the mechanism of TS 29.500: the common subset is used. -/
@[req "REQ-29504-6.1.8-001"]
def negotiate (consumer udr : List String) : List String := consumer.filter (udr.contains ·)

/-- Shared session management subscription data is only included for a consumer that supports
`SharedSmSubsData`. -/
@[req "REQ-29504-6.1.8-003"]
def mayIncludeExtendedSmSubsData (negotiated : List String) : Bool :=
  negotiated.contains "SharedSmSubsData"

/-- The feature `ProSe_Ph3` requires `ProSe` and `ProSe_Ph2`. -/
@[req "REQ-29504-6.1.8-006"]
def proseFeaturesConsistent (supported : List String) : Bool :=
  !supported.contains "ProSe_Ph3" ||
    (supported.contains "ProSe" && supported.contains "ProSe_Ph2")

/-- `CHFsetSupport`: the secondary CHF address may be omitted when the feature is supported. -/
@[req "REQ-29504-6.1.8-002"]
def secondaryChfRequired (negotiated : List String) : Bool := !negotiated.contains "CHFsetSupport"

/-- `SUBDMIG`: both sides handle the subscriber data migration attributes of the restoration
notification. -/
@[req "REQ-29504-6.1.8-007"]
def migrationAttributesUsable (negotiated : List String) : Bool := negotiated.contains "SUBDMIG"

/-! ## OpenAPI definitions (Annex A.2) -/

/-- Which specification defines the OpenAPI schemas of each data set. -/
@[req "REQ-29504-A.2-001" "REQ-29504-A.2-002" "REQ-29504-A.2-003"]
def openApiSource (d : DataSet) : String := definingSpec d

/-- The ABNF of the custom headers can be given to parsing tools (Annex B). -/
@[req "REQ-29504-B.1-001"]
def abnfHeaders : List String := customHeaders

end FiveGLean.TS29504
