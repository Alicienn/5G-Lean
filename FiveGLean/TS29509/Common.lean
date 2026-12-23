/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.ApiCommon

/-!
# TS 29.509: conventions common to the three Nausf APIs

API URIs, HTTP/2 binding, content types, application errors, OAuth2, feature
negotiation and HTTP redirection (clauses 6.1.1, 6.1.2, 6.1.7 to 6.1.10 and
their 6.2 and 6.3 counterparts). The generic definitions are those already
used for the Namf APIs (`FiveGLean.TS29518.Api`).
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS29571 (SupportedFeatures)

/-! ## API URIs (clauses 6.x.1) -/

/-- `Nausf_UEAuthentication`, with the application errors of Table 6.1.7.3-1. -/
@[req "REQ-29509-6.1.1-001" "REQ-29509-6.1.1-002" "REQ-29509-6.1.1-003" "REQ-29509-6.1.1-004"]
def ueAuthApi : ApiDef :=
  { apiName := "nausf-auth",
    errors := [⟨"SERVING_NETWORK_NOT_AUTHORIZED", 403, false, false, false⟩,
      ⟨"AUTHENTICATION_REJECTED", 403, false, false, false⟩,
      ⟨"INVALID_HN_PUBLIC_KEY_IDENTIFIER", 403, false, false, false⟩,
      ⟨"INVALID_SCHEME_OUTPUT", 403, false, false, false⟩,
      ⟨"CONTEXT_NOT_FOUND", 404, false, false, false⟩,
      ⟨"USER_NOT_FOUND", 404, false, false, false⟩,
      ⟨"UPSTREAM_SERVER_ERROR", 504, false, false, false⟩,
      ⟨"NETWORK_FAILURE", 504, false, false, false⟩,
      ⟨"AV_GENERATION_PROBLEM", 500, false, false, false⟩,
      ⟨"UNSUPPORTED_PROTECTION_SCHEME", 501, false, false, false⟩],
    featureOps := ["UEAuthentication", "EapSession", "ProSeAuthentication", "ProSeEapSession"],
    features := [(1, "ES3XX", true)] }

/-- The API URI and version of `Nausf_UEAuthentication`. -/
@[req "REQ-29509-6.1.1-005" "REQ-29509-6.1.1-006"]
theorem ueAuth_uri (root : String) :
    apiUri root ueAuthApi = root ++ "/" ++ "nausf-auth" ++ "/" ++ "v1" := rfl

/-- `Nausf_SoRProtection` (Table 6.2.7.3-1). -/
@[req "REQ-29509-6.2.1-001" "REQ-29509-6.2.1-002" "REQ-29509-6.2.1-003" "REQ-29509-6.2.1-004"]
def sorApi : ApiDef :=
  { apiName := "nausf-sorprotection",
    errors := [⟨"COUNTER_WRAP", 503, false, false, false⟩],
    featureOps := ["SorProtection"],
    features := [(1, "ES3XX", true)] }

/-- The API URI and version of `Nausf_SoRProtection`. -/
@[req "REQ-29509-6.2.1-005" "REQ-29509-6.2.1-006"]
theorem sor_uri (root : String) :
    apiUri root sorApi = root ++ "/" ++ "nausf-sorprotection" ++ "/" ++ "v1" := rfl

/-- `Nausf_UPUProtection` (Table 6.3.7.3-1). -/
@[req "REQ-29509-6.3.1-001" "REQ-29509-6.3.1-002" "REQ-29509-6.3.1-003" "REQ-29509-6.3.1-004"]
def upuApi : ApiDef :=
  { apiName := "nausf-upuprotection",
    errors := [⟨"COUNTER_WRAP", 503, false, false, false⟩],
    featureOps := ["UpuProtection"],
    features := [(1, "ES3XX", true), (2, "upuTransparentSupport", false)] }

/-- The API URI and version of `Nausf_UPUProtection`. -/
@[req "REQ-29509-6.3.1-005" "REQ-29509-6.3.1-006"]
theorem upu_uri (root : String) :
    apiUri root upuApi = root ++ "/" ++ "nausf-upuprotection" ++ "/" ++ "v1" := rfl

/-- The feature controlled operations have to announce the features of the consumer. -/
theorem feature_operations_announce :
    requestFeaturesOk ueAuthApi "UEAuthentication" none true = false ∧
      requestFeaturesOk sorApi "SorProtection" none true = false ∧
      requestFeaturesOk upuApi "UpuProtection" none true = false := by decide

/-! ## HTTP and content types (clauses 6.x.2) -/

@[req "REQ-29509-6.1.2.1-001"]
def httpOkUeAuth : HttpBinding → Bool := httpOk

@[req "REQ-29509-6.2.2.1-001"]
def httpOkSor : HttpBinding → Bool := httpOk

@[req "REQ-29509-6.3.2.1-001"]
def httpOkUpu : HttpBinding → Bool := httpOk

/-- Custom HTTP headers are those of TS 29.500 clause 5.2.3: a header is usable
if it belongs to the set that TS 29.500 defines, given by the caller. -/
@[req "REQ-29509-6.1.2.3.1-001"]
def customHeaderOk (ts29500Headers : List String) (h : String) : Bool := ts29500Headers.contains h

/-- Content types of the Nausf APIs. -/
inductive Media where
  | json
  | problemJson
  | hal
  deriving DecidableEq, Repr

def Media.mime : Media → String
  | .json => "application/json"
  | .problemJson => "application/problem+json"
  | .hal => "application/3gppHal+json"

/-- The content type of a body: Problem Details for errors, 3GPP hypermedia for
a representation with links, JSON otherwise. -/
def bodyMedia (isError hasLinks : Bool) : Media :=
  if isError then .problemJson else if hasLinks then .hal else .json

/-- JSON and Problem Details are supported by `Nausf_UEAuthentication`, and an
error body is signalled as `application/problem+json`. -/
@[req "REQ-29509-6.1.2.2.2-001" "REQ-29509-6.1.2.2.2-002" "REQ-29509-6.1.2.2.2-003" "REQ-29509-6.1.2.2.2-004"]
theorem ueAuth_error_media (l : Bool) : (bodyMedia true l).mime = "application/problem+json" := rfl

/-- A 3GPP hypermedia body is signalled as `application/3gppHal+json`. -/
@[req "REQ-29509-6.1.2.2.2-005" "REQ-29509-6.1.2.2.2-006"]
theorem ueAuth_hal_media : (bodyMedia false true).mime = "application/3gppHal+json" := rfl

@[req "REQ-29509-6.2.2.2.2-001" "REQ-29509-6.2.2.2.2-002" "REQ-29509-6.2.2.2.2-003" "REQ-29509-6.2.2.2.2-004"]
theorem sor_media (l : Bool) :
    (bodyMedia true l).mime = "application/problem+json" ∧
      (bodyMedia false false).mime = "application/json" := ⟨rfl, rfl⟩

@[req "REQ-29509-6.3.2.2.2-001" "REQ-29509-6.3.2.2.2-002" "REQ-29509-6.3.2.2.2-003" "REQ-29509-6.3.2.2.2-004"]
theorem upu_media (l : Bool) :
    (bodyMedia true l).mime = "application/problem+json" ∧
      (bodyMedia false false).mime = "application/json" := ⟨rfl, rfl⟩

/-! ## Error handling (clauses 6.x.7) -/

/-- HTTP and protocol errors follow TS 29.500 clauses 5.2.4 and 5.2.7: the status
is an error status allowed for the method; application causes are the common
ones or those of the API. -/
@[req "REQ-29509-6.1.7.1-001" "REQ-29509-6.1.7.2-001" "REQ-29509-6.1.7.3-001"]
def errorOkUeAuth (method : HttpMethod) (status : Nat) (cause : String) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method &&
    causeOk ueAuthApi status cause

@[req "REQ-29509-6.2.7.1-001" "REQ-29509-6.2.7.2-001" "REQ-29509-6.2.7.3-001"]
def errorOkSor (method : HttpMethod) (status : Nat) (cause : String) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method &&
    causeOk sorApi status cause

@[req "REQ-29509-6.3.7.1-001" "REQ-29509-6.3.7.2-001" "REQ-29509-6.3.7.3-001"]
def errorOkUpu (method : HttpMethod) (status : Nat) (cause : String) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method &&
    causeOk upuApi status cause

/-! ## Security (clauses 6.x.8) -/

/-- What the producer knows about the authorisation of a request. -/
structure Access where
  oauth2Used : Bool
  /-- The request carries a token issued by the NRF with the client credentials
  grant for this service. -/
  tokenFromNrf : Bool
  deriving DecidableEq, Repr

/-- With OAuth2 in use a token is required, else the API is open. -/
def accessOk (a : Access) : Bool := !a.oauth2Used || a.tokenFromNrf

@[req "REQ-29509-6.1.8-001" "REQ-29509-6.1.8-002"]
def accessOkUeAuth : Access → Bool := accessOk

@[req "REQ-29509-6.2.8-001" "REQ-29509-6.2.8-002"]
def accessOkSor : Access → Bool := accessOk

@[req "REQ-29509-6.3.8-001" "REQ-29509-6.3.8-002"]
def accessOkUpu : Access → Bool := accessOk

theorem access_without_token_refused (a : Access) (h : a.oauth2Used = true)
    (h' : accessOk a = true) : a.tokenFromNrf = true := by
  simpa [accessOk, h] using h'

/-! ## Feature negotiation (clauses 6.x.9) -/

/-- Negotiation of TS 29.500 clause 6.6; ES3XX (feature 1) obliges the consumer
to handle 307 and 308 on every operation. -/
@[req "REQ-29509-6.1.9-001" "REQ-29509-6.1.9-002"]
def ueAuthFeaturesOk (sf : SupportedFeatures) (handles307And308 : Bool) : Bool :=
  implies sf 1 handles307And308

@[req "REQ-29509-6.2.9-001" "REQ-29509-6.2.9-002"]
def sorFeaturesOk (sf : SupportedFeatures) (handles307And308 : Bool) : Bool :=
  implies sf 1 handles307And308

@[req "REQ-29509-6.3.9-001" "REQ-29509-6.3.9-002"]
def upuFeaturesOk (sf : SupportedFeatures) (handles307And308 : Bool) : Bool :=
  implies sf 1 handles307And308

/-! ## HTTP redirection (clauses 6.x.10) -/

/-- A redirection answer of the AUSF. -/
structure Redirect where
  status : Nat
  location : String
  /-- `3gpp-Sbi-Target-Nf-Id`. -/
  targetNfId : Option String
  deriving DecidableEq, Repr

/-- Redirect to another instance of the same AUSF set: 307 or 308, naming the
target AUSF in `3gpp-Sbi-Target-Nf-Id`. A redirect outside a set keeps the
header optional. -/
def redirectOk (sameSetTarget : Bool) (r : Redirect) : Bool :=
  (r.status == 307 || r.status == 308) && (!sameSetTarget || r.targetNfId.isSome)

@[req "REQ-29509-6.1.10-001" "REQ-29509-6.1.10-002"]
def redirectOkUeAuth := redirectOk

@[req "REQ-29509-6.2.10-001" "REQ-29509-6.2.10-002"]
def redirectOkSor := redirectOk

@[req "REQ-29509-6.3.10-001" "REQ-29509-6.3.10-002"]
def redirectOkUpu := redirectOk

theorem set_redirect_names_target (r : Redirect) (h : redirectOk true r = true) :
    r.targetNfId.isSome = true := by
  simp only [redirectOk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

end FiveGLean.TS29509
