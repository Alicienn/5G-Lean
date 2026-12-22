/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.ApiCommon

/-!
# TS 29.531: conventions of the two Nnssf APIs

API URIs, HTTP/2 binding, content types, application errors, feature
negotiation, OAuth2 and HTTP redirection of `Nnssf_NSSelection` (clause 6.1)
and `Nnssf_NSSAIAvailability` (clause 6.2), and the discovery of the NSSF
(clause 5.2.1). The generic definitions are those of the Namf APIs
(`FiveGLean.TS29518.Api`).
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS29571 (SupportedFeatures)

/-! ## API URIs (clauses 6.1.1 and 6.2.1) -/

/-- `Nnssf_NSSelection`, version `v2`, with the errors of Table 6.1.7.3-1 and the
features of Table 6.1.8-1. -/
@[req "REQ-29531-6.1.1-001" "REQ-29531-6.1.1-002" "REQ-29531-6.1.1-003" "REQ-29531-6.1.1-004"]
def selectionApi : ApiDef :=
  { apiName := "nnssf-nsselection", apiVersion := "v2",
    errors := [⟨"SNSSAI_NOT_SUPPORTED", 403, false, false, false⟩,
      ⟨"NOT_AUTHORIZED", 403, false, false, false⟩],
    features := [(1, "ES3XX", true), (2, "TargetNssai", false), (3, "RSIPCE", false),
      (4, "SIOP", false)] }

/-- The `apiName`, `apiVersion` and API URI of `Nnssf_NSSelection`. -/
@[req "REQ-29531-6.1.1-005" "REQ-29531-6.1.1-006" "REQ-29531-6.1.1-007"]
theorem selection_uri (root : String) :
    apiUri root selectionApi = root ++ "/" ++ "nnssf-nsselection" ++ "/" ++ "v2" := rfl

/-- `Nnssf_NSSAIAvailability`, version `v1`, with the errors of Table 6.2.7.3-1
and the features of Table 6.2.8-1. -/
@[req "REQ-29531-6.2.1-001" "REQ-29531-6.2.1-002" "REQ-29531-6.2.1-003" "REQ-29531-6.2.1-004"]
def availabilityApi : ApiDef :=
  { apiName := "nnssf-nssaiavailability", apiVersion := "v1",
    errors := [⟨"RESOURCE_CONTEXT_NOT_FOUND", 400, false, false, false⟩,
      ⟨"SNSSAI_NOT_SUPPORTED", 403, false, false, false⟩,
      ⟨"NOT_AUTHORIZED", 403, false, false, false⟩,
      ⟨"RESOURCE_NOT_FOUND", 404, false, false, false⟩,
      ⟨"SUBSCRIPTION_NOT_FOUND", 404, false, false, false⟩,
      ⟨"RESOURCE_URI_STRUCTURE_NOT_FOUND", 404, false, false, false⟩,
      ⟨"UNSUPPORTED_EVENT_TYPE", 501, false, false, false⟩],
    features := [(1, "ONSSAI", false), (2, "SUMOD", false), (3, "EANAN", false),
      (4, "ES3XX", true), (5, "SATAS", false), (6, "NSIUN", false), (7, "NSRP", false)] }

/-- The `apiName`, `apiVersion` and API URI of `Nnssf_NSSAIAvailability`. -/
@[req "REQ-29531-6.2.1-005" "REQ-29531-6.2.1-006"]
theorem availability_uri (root : String) :
    apiUri root availabilityApi =
      root ++ "/" ++ "nnssf-nssaiavailability" ++ "/" ++ "v1" := rfl

/-! ## HTTP version and content types (clauses 6.x.2) -/

/-- HTTP/2 (RFC 9113) as used on every SBI interface. -/
@[req "REQ-29531-6.1.2.1-001"]
def httpOkSelection : HttpBinding → Bool := httpOk

@[req "REQ-29531-6.2.2.1-001"]
def httpOkAvailability : HttpBinding → Bool := httpOk

/-- `Nnssf_NSSelection` bodies are JSON, errors are Problem Details. -/
def selectionContentType (isError : Bool) : ContentType := bodyContentType isError false

@[req "REQ-29531-6.1.2.2.2-001" "REQ-29531-6.1.2.2.2-002" "REQ-29531-6.1.2.2.2-003" "REQ-29531-6.1.2.2.2-004"]
theorem selection_contentTypes (isError : Bool) :
    selectionContentType isError = if isError then .problemJson else .json := by
  cases isError <;> rfl

/-- `Nnssf_NSSAIAvailability` bodies: JSON, JSON Patch for PATCH, Problem Details
for errors. -/
def availabilityContentType (isError isPatch : Bool) : ContentType :=
  bodyContentType isError isPatch

@[req "REQ-29531-6.2.2.2.2-001" "REQ-29531-6.2.2.2.2-002" "REQ-29531-6.2.2.2.2-003" "REQ-29531-6.2.2.2.2-004"]
theorem availability_json : availabilityContentType false false = .json := rfl

@[req "REQ-29531-6.2.2.2.2-005" "REQ-29531-6.2.2.2.2-006"]
theorem availability_problem (p : Bool) : availabilityContentType true p = .problemJson := by
  cases p <;> rfl

@[req "REQ-29531-6.2.2.2.2-007" "REQ-29531-6.2.2.2.2-008"]
theorem availability_patch : availabilityContentType false true = .jsonPatch := rfl

/-- The `Accept-Encoding` value an NSSF advertises: gzip coding is supported in
requests and responses. -/
@[req "REQ-29531-6.2.2.2.3-001"]
def acceptEncoding : String := "gzip"

/-! ## Application and protocol errors (clauses 6.x.7) -/

/-- HTTP and protocol error handling as in TS 29.500 clauses 5.2.4 and 5.2.7.2. -/
def errorOk (method : HttpMethod) (status : Nat) : Bool :=
  isErrorStatusCode status && isStatusAllowedForMethod status method

@[req "REQ-29531-6.1.7.1-001"]
def selectionHttpErrorOk : HttpMethod → Nat → Bool := errorOk

@[req "REQ-29531-6.1.7.2-001"]
def selectionProtocolErrorOk : HttpMethod → Nat → Bool := errorOk

@[req "REQ-29531-6.2.7.1-001"]
def availabilityHttpErrorOk : HttpMethod → Nat → Bool := errorOk

@[req "REQ-29531-6.2.7.2-001"]
def availabilityProtocolErrorOk : HttpMethod → Nat → Bool := errorOk

/-- The common application errors of TS 29.500 Table 5.2.7.2-1 remain usable next
to the specific ones. -/
@[req "REQ-29531-6.1.7.3-001"]
def selectionCauseOk (status : Nat) (cause : String) : Bool := causeOk selectionApi status cause

@[req "REQ-29531-6.2.7.3-001"]
def availabilityCauseOk (status : Nat) (cause : String) : Bool :=
  causeOk availabilityApi status cause

/-- `SNSSAI_NOT_SUPPORTED` is a 403 of both APIs. -/
@[req "REQ-29531-6.1.7.3-002"]
theorem snssaiNotSupported_403 : selectionCauseOk 403 "SNSSAI_NOT_SUPPORTED" = true := by decide

/-! ## Feature negotiation (clauses 6.1.8 and 6.2.8) -/

/-- Features of `Nnssf_NSSelection`, in the order of Table 6.1.8-1. -/
inductive SelFeature where
  | es3xx | targetNssai | rsipce | siop
  deriving DecidableEq, Repr

def SelFeature.number : SelFeature → Nat
  | .es3xx => 1 | .targetNssai => 2 | .rsipce => 3 | .siop => 4

/-- Features of `Nnssf_NSSAIAvailability`, in the order of Table 6.2.8-1. -/
inductive AvFeature where
  | onssai | sumod | eanan | es3xx | satas | nsiun | nsrp
  deriving DecidableEq, Repr

/-- TS 29.500 clause 6.6: the features in use are those both sides support. -/
def negotiated {α} [BEq α] (consumer nssf : List α) : List α := consumer.filter nssf.contains

theorem mem_negotiated {α} [BEq α] [LawfulBEq α] (c n : List α) (f : α) :
    f ∈ negotiated c n ↔ f ∈ c ∧ f ∈ n := by simp [negotiated]

/-- The `supportedFeatures` of a response: absent when the consumer sent none,
else the common features. -/
@[req "REQ-29531-6.1.8-001" "REQ-29531-6.1.8-002" "REQ-29531-6.1.8-003"]
def selectionSupported (consumer : Option (List SelFeature)) (nssf : List SelFeature) :
    Option (List SelFeature) :=
  consumer.map (negotiated · nssf)

@[req "REQ-29531-6.2.8-001" "REQ-29531-6.2.8-002" "REQ-29531-6.2.8-003"]
def availabilitySupported (consumer : Option (List AvFeature)) (nssf : List AvFeature) :
    Option (List AvFeature) :=
  consumer.map (negotiated · nssf)

/-- A consumer that supports ES3XX handles 307 and 308 on every operation; else
only the Release 15 redirection behaviour applies. -/
@[req "REQ-29531-6.1.8-004"]
def selectionRedirectHandled (sf : List SelFeature) (handles : Bool) : Bool :=
  !sf.contains .es3xx || handles

@[req "REQ-29531-6.2.8-009"]
def availabilityRedirectHandled (sf : List AvFeature) (handles : Bool) : Bool :=
  !sf.contains .es3xx || handles

/-! ## OAuth2 (clauses 6.1.9 and 6.2.9) -/

/-- Access is granted when OAuth2 is not configured, or when the consumer holds a
token (client credentials, NRF as authorization server) with the API scope. -/
def accessGranted (scope : String) (oauth2 : Bool) (token : Option (List String)) : Bool :=
  !oauth2 || (token.map (·.contains scope)).getD false

@[req "REQ-29531-6.1.9-001" "REQ-29531-6.1.9-002"]
def selectionAccess (oauth2 : Bool) (token : Option (List String)) : Bool :=
  accessGranted "nnssf-nsselection" oauth2 token

@[req "REQ-29531-6.2.9-001" "REQ-29531-6.2.9-002"]
def availabilityAccess (oauth2 : Bool) (token : Option (List String)) : Bool :=
  accessGranted "nnssf-nssaiavailability" oauth2 token

/-- With OAuth2 in use, a consumer without a token is refused. -/
theorem selectionAccess_needs_token : selectionAccess true none = false := rfl

/-! ## HTTP redirection (clauses 6.1.10 and 6.2.10) -/

/-- A redirection to another NSSF service instance. -/
structure NssfRedirect where
  status : Nat
  location : String
  /-- Value of `3gpp-Sbi-Target-Nf-Id`. -/
  targetNfId : Option String := none
  /-- The new instance belongs to the same NSSF set. -/
  withinSet : Bool := false
  deriving DecidableEq, Repr

/-- A redirection is a 307 or a 308, and inside an NSSF set it names the new NSSF
in `3gpp-Sbi-Target-Nf-Id`. -/
def NssfRedirect.ok (r : NssfRedirect) : Bool :=
  (r.status == 307 || r.status == 308) && (!r.withinSet || r.targetNfId.isSome)

@[req "REQ-29531-6.1.10-001" "REQ-29531-6.1.10-002"]
def selectionRedirectOk : NssfRedirect → Bool := NssfRedirect.ok

@[req "REQ-29531-6.2.10-001" "REQ-29531-6.2.10-002"]
def availabilityRedirectOk : NssfRedirect → Bool := NssfRedirect.ok

/-! ## Discovery of the NSSF (clause 5.2.1) -/

inductive Discovery where
  | localConfiguration (address : String)
  | nrf (address : String)
  deriving DecidableEq, Repr

/-- The consumer finds the NSSF of its PLMN by configuration, else through the NRF. -/
@[req "REQ-29531-5.2.1-001"]
def discoverNssf (configured nrfResult : Option String) : Option Discovery :=
  match configured with
  | some a => some (.localConfiguration a)
  | none => nrfResult.map .nrf

/-- The home NSSF, seen from a visited NSSF: configured, else the self-constructed
FQDN of TS 23.003. -/
@[req "REQ-29531-5.2.1-002"]
def homeNssfAddress (configured : Option String) (mcc mnc : String) : String :=
  configured.getD ("nssf.5gc.mnc" ++ (if mnc.length == 2 then "0" ++ mnc else mnc) ++
    ".mcc" ++ mcc ++ ".3gppnetwork.org")

#guard homeNssfAddress none "208" "93" = "nssf.5gc.mnc093.mcc208.3gppnetwork.org"

end FiveGLean.TS29531
