/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Framework

/-!
# TS 29.122 clauses 4.3, 6 and 7: exposure instances, security and CAPIF

Which SCEF instance exposes what, the protection of the core network against requests beyond the
service level agreement, the authorization of the SCS/AS, with OAuth2 or through CAPIF, and the
check of an access token.
-/

namespace FiveGLean.TS29122.Security

open FiveGLean.Spec

/-! ## SCEF instances (clause 4.3.1) -/

/-- A SCEF instance: the service capabilities it exposes and the API features it supports. -/
structure ScefInstance where
  capabilities : List String
  features : List Nat := []
  /-- Permissions of the service level agreement with the third-party provider. -/
  slaPermissions : List String := []
  deriving Repr, DecidableEq

/-- Instances may differ in what they expose and support. -/
@[req "REQ-29122-4.3.1-001"]
def ScefInstance.exposes (s : ScefInstance) (capability : String) : Bool :=
  s.capabilities.contains capability

/-- A request needing more than the agreement grants is not passed on to the other entities of
the PLMN (HSS, MME and so on). -/
@[req "REQ-29122-4.3.1-002"]
def ScefInstance.forwards (s : ScefInstance) (needed : List String) : Bool :=
  needed.all s.slaPermissions.contains

theorem ScefInstance.forwards_protects (s : ScefInstance) (needed : List String) (p : String)
    (hp : p ∈ needed) (hn : s.slaPermissions.contains p = false) :
    s.forwards needed = false := by
  unfold ScefInstance.forwards
  rw [List.all_eq_false]
  exact ⟨p, hp, by rw [hn]; exact Bool.false_ne_true⟩

/-! ## Security on T8 (clause 6) -/

/-- How the SCS/AS is authorized. -/
inductive Authorization where
  | oauth2ClientCredentials
  /-- CAPIF, with the negotiated security method. -/
  | capif (method : String)
  deriving Repr, DecidableEq

/-- Without CAPIF, OAuth2 with the client credentials grant; with CAPIF, clause 7.2. -/
@[req "REQ-29122-6-002", req "REQ-29122-6-004"]
def authorizationFor (capifUsed : Bool) (negotiated : String) : Authorization :=
  if capifUsed then .capif negotiated else .oauth2ClientCredentials

/-- Whether the request can be served: the connection uses TLS and, with OAuth2, the client
holds a token. -/
@[req "REQ-29122-6-001", req "REQ-29122-6-003"]
def mayConsume (tls : Bool) (auth : Authorization) (token : Option String) : Bool :=
  tls &&
    match auth with
    | .oauth2ClientCredentials => token.isSome
    | .capif method => method != "OAUTH2" || token.isSome

theorem mayConsume_tls (a : Authorization) (t : Option String) : mayConsume false a t = false :=
  rfl

theorem mayConsume_token (tls : Bool) :
    mayConsume tls .oauth2ClientCredentials none = false := by
  simp [mayConsume]

/-! ## CAPIF (clause 7) -/

/-- What a SCEF supports when CAPIF is used with it. -/
structure CapifSupport where
  /-- API exposing function over CAPIF-2/2e and CAPIF-3/3e. -/
  exposing : Bool
  /-- API publishing function over CAPIF-4/4e. -/
  publishing : Bool
  /-- API management function over CAPIF-5/5e. -/
  management : Bool
  /-- The supported security methods. -/
  securityMethods : List String
  deriving Repr, DecidableEq

/-- The security methods of CAPIF. -/
def capifMethods : List String := ["PKI", "TLS-PSK", "OAUTH2"]

@[req "REQ-29122-7.1-001", req "REQ-29122-7.1-002", req "REQ-29122-7.1-003",
  req "REQ-29122-7.1-004"]
def CapifSupport.ok (c : CapifSupport) : Bool :=
  c.exposing && c.publishing && c.management && c.securityMethods.any capifMethods.contains

/-- At least one of the security methods is supported. -/
@[req "REQ-29122-7.1-005"]
theorem CapifSupport.ok_method (c : CapifSupport) (h : c.ok = true) :
    ∃ m ∈ c.securityMethods, m ∈ capifMethods := by
  simp only [CapifSupport.ok, Bool.and_eq_true] at h
  obtain ⟨m, hm, hs⟩ := List.any_eq_true.mp h.2
  exact ⟨m, hm, List.contains_iff_mem.mp hs⟩

/-- In a centralized deployment, the core function and the API provider domain may interact
without the CAPIF-3, 4 and 5 reference points. -/
@[req "REQ-29122-7.1-006"]
def needsReferencePoints (colocated : Bool) : Bool := !colocated

/-- All the features of the northbound APIs are registered at the CAPIF core function. -/
@[req "REQ-29122-7.1-007"]
def registeredFeatures (features : List (String × List Nat)) : List (String × List Nat) :=
  features

theorem registeredFeatures_all (f : List (String × List Nat)) (a : String) (n : List Nat)
    (h : (a, n) ∈ f) : (a, n) ∈ registeredFeatures f := h

/-- Before invoking an API, the SCS/AS, as API invoker, agrees a security method with the CAPIF
core function, and the SCEF has the credentials to authenticate it. -/
@[req "REQ-29122-7.2-001"]
def negotiatedMethod (proposed supported : List String) (hasCredential : Bool) : Option String :=
  if hasCredential then proposed.find? supported.contains else none

theorem negotiatedMethod_supported (p s : List String) (m : String)
    (h : negotiatedMethod p s true = some m) : m ∈ p ∧ m ∈ s := by
  unfold negotiatedMethod at h
  simp only [↓reduceIte] at h
  exact ⟨List.mem_of_find?_eq_some h, List.contains_iff_mem.mp (List.find?_some h)⟩

/-- With PKI or TLS-PSK the SCEF gets the authorization information from the CAPIF core
function at invocation; with OAuth2 the core function is the authorization server, and the
SCS/AS obtains its token from it with `Obtain_Authorization`. -/
@[req "REQ-29122-7.2-002", req "REQ-29122-7.2-003", req "REQ-29122-7.2-004"]
def invocationSteps (method : String) : List String :=
  if method == "OAUTH2" then ["Obtain_Authorization", "invoke with token"]
  else ["invoke", "SCEF retrieves authorization information"]

theorem invocationSteps_oauth :
    invocationSteps "OAUTH2" = ["Obtain_Authorization", "invoke with token"] := rfl

/-- The claims of an access token. -/
structure Token where
  scefId : String
  apiName : String
  scope : String
  deriving Repr, DecidableEq

/-- The SCEF accepts a verified token only when its SCEF identifier and API name are its own
published ones and the granted scope is authorized. -/
@[req "REQ-29122-7.2-005"]
def tokenAccepted (ownId ownApi : String) (authorizedScopes : List String) (t : Token) : Bool :=
  t.scefId == ownId && t.apiName == ownApi && authorizedScopes.contains t.scope

theorem tokenAccepted_own (i a : String) (s : List String) (t : Token)
    (h : tokenAccepted i a s t = true) : t.scefId = i ∧ t.apiName = a ∧ t.scope ∈ s := by
  simp only [tokenAccepted, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, List.contains_iff_mem.mp h.2⟩

end FiveGLean.TS29122.Security
