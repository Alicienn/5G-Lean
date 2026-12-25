/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Routing

/-!
# TS 29.500: security mechanisms on the SBI (clause 6.7)

SEPP usage across PLMNs, OAuth 2.0 authorization of NF service access, and client
credentials assertions (CCA). The procedures themselves are those of TS 33.501.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-! ## Clauses 6.7.1, 6.7.2, 6.7.4 -/

/-- Clause 6.7.1: a message towards another PLMN goes through the SEPP as HTTP/2 proxy. -/
@[req "REQ-29500-6.7.1-001" "REQ-29500-6.7.1-002"]
def viaSepp (own target : PlmnId) : Bool := own != target

/-- Clause 6.7.2: TLS on a service based interface unless protected otherwise. -/
@[req "REQ-29500-6.7.2-001"]
def tlsRequired (protectedOtherwise : Bool) : Bool := !protectedOtherwise

/-- Clauses 6.7.4.1, 6.7.4.2: application layer security on N32, negotiated by the SEPPs
(JOSE protection, TS 33.501 clause 13.2). -/
inductive N32Protection where
  | tls
  | prinsJose
  deriving DecidableEq, Repr

def n32Protection (negotiatedPrins : Bool) : N32Protection :=
  if negotiatedPrins then .prinsJose else .tls

/-! ## Clause 6.7.3: OAuth 2.0 authorization -/

/-- Clause 6.7.3: client credentials grant, NRF as authorization server issuing bearer
tokens, supported by all NFs. -/
structure OAuthSupport where
  clientCredentials : Bool
  consumerSupport : Bool
  deriving DecidableEq, Repr

/-- An access token as seen by the NF service producer. -/
structure BearerToken where
  wellFormed : Bool
  expiry : Nat
  scopes : List String
  /-- Required claims that are absent. -/
  missingClaims : List String := []
  mismatchedClaims : List String := []
  subject : String := ""
  deriving DecidableEq, Repr

/-- Clause 6.7.3: the scope needed for a resource: the service name, plus an operation scope
when the producer's configuration asks for one. -/
@[req "REQ-29500-6.7.3-005" "REQ-29500-6.7.3-006" "REQ-29500-6.7.3-007"]
def requiredScopes (service : String) (operationScope : Option String) : List String :=
  service :: operationScope.toList

/-- Outcome of the authorization check. -/
inductive AuthResult where
  | allow
  | reject (status : Nat) (error : Option String) (cause : Option String)
      (scope : List String) (invalidParams : List String)
  deriving DecidableEq, Repr

/-- Clause 6.7.3: the producer validates the token, its expiry and its scope; a missing
token is rejected or accepted per local configuration. -/
@[req "REQ-29500-6.7.3-004" "REQ-29500-6.7.3-011" "REQ-29500-6.7.3-016" "REQ-29500-6.7.3-017"]
def authorize (now : Nat) (requireToken : Bool) (needed : List String) :
    Option BearerToken → AuthResult
  | none => if requireToken then .reject 401 none none [] [] else .allow
  | some t =>
    if !t.wellFormed || decide (t.expiry ≤ now) then
      .reject 401 (some "invalid_token") none [] []
    else if !t.missingClaims.isEmpty then
      .reject 401 (some "invalid_token") (some "ACCESS_TOKEN_CLAIM_MISSING") [] t.missingClaims
    else if !t.mismatchedClaims.isEmpty then
      .reject 403 (some "invalid_token") (some "ACCESS_TOKEN_CLAIM_MISMATCH") []
        t.mismatchedClaims
    else if needed.all t.scopes.contains then .allow
    else .reject 403 (some "insufficient_scope") none needed []

theorem authorize_allow_token (now : Nat) (r : Bool) (n : List String) (t : BearerToken)
    (h : authorize now r n (some t) = .allow) :
    now < t.expiry ∧ t.wellFormed = true ∧ n.all t.scopes.contains = true := by
  simp only [authorize] at h
  split at h
  · simp at h
  · rename_i h1
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · rename_i h4
      simp at h1
      exact ⟨h1.2, h1.1, h4⟩
    · simp at h

/-- A `WWW-Authenticate` challenge. -/
structure Challenge where
  scheme : String
  realm : Option String
  error : Option String
  scope : List String
  deriving DecidableEq, Repr

/-- Clause 6.7.3: the challenge of a rejection: scheme `Bearer`, realm the API URI for
request/response operations, `error` only when a token was judged, `scope` when
insufficient. -/
@[req "REQ-29500-6.7.3-013" "REQ-29500-6.7.3-014"]
def challenge (apiUri : String) (requestResponse : Bool) (error : Option String)
    (scope : List String) : Challenge :=
  ⟨"Bearer", if requestResponse then some apiUri else none, error, scope⟩

/-- Clause 6.7.3: the 403 challenge for insufficient scope. -/
@[req "REQ-29500-6.7.3-018" "REQ-29500-6.7.3-019" "REQ-29500-6.7.3-020" "REQ-29500-6.7.3-021"]
def insufficientScopeChallenge (apiUri : String) (needed : List String) : Nat × Challenge :=
  (403, challenge apiUri true (some "insufficient_scope") needed)

@[req "REQ-29500-6.7.3-022"]
theorem insufficientScopeChallenge_scope (u : String) (n : List String) :
    (insufficientScopeChallenge u n).2.scope = n := rfl

/-- Clause 6.7.3: request/response operations and (un)subscriptions may use OAuth 2.0 per
configuration; the token from the NRF is sent as `Authorization: Bearer`. -/
@[req "REQ-29500-6.7.3-009" "REQ-29500-6.7.3-010"]
def authorizationHeader (useOAuth : Bool) (token : Option String) : Option (String × String) :=
  if useOAuth then token.map (fun t => ("Authorization", "Bearer " ++ t)) else none

/-- Clause 6.7.3: after a Bearer challenge the request is not repeated without a token or
with a used one; a new token is allowed. -/
@[req "REQ-29500-6.7.3-023" "REQ-29500-6.7.3-024"]
def mayRetryWith (used : List String) (token : Option String) : Bool :=
  match token with
  | none => false
  | some t => !used.contains t

/-! ## Clause 6.7.5: client credentials assertions -/

/-- A CCA as checked by the receiver. -/
structure Cca where
  verified : Bool
  subject : String
  deriving DecidableEq, Repr

/-- Clause 6.7.5.1: with indirect communication a CCA may authenticate the consumer, in the
`3gpp-Sbi-Client-Credentials` header; it is verified and compared with the token subject. -/
@[req "REQ-29500-6.7.5.1-004"]
def checkCca (c : Cca) (tokenSubject : Option String) : Option (Nat × String) :=
  if !c.verified then some (403, "CCA_VERIFICATION_FAILURE")
  else if tokenSubject.any (· != c.subject) then some (403, "TOKEN_CCA_MISMATCH")
  else none

/-- The two CCA headers when a source NF is involved (also for ML model requests by an MTLF
on behalf of a source NF). -/
structure CcaHeaders where
  clientCredentials : Cca
  sourceNfClientCredentials : Option Cca := none
  deriving DecidableEq, Repr

/-- Clauses 6.7.5.2, 6.7.5.3: an NF acting on behalf of a source sends its own CCA as
client credentials and the source's as source credentials; a source sending directly uses
the client credentials. -/
@[req "REQ-29500-6.7.5.2-001" "REQ-29500-6.7.5.2-002" "REQ-29500-6.7.5.2-003" "REQ-29500-6.7.5.2-004"]
def onBehalfHeaders (intermediary : Option Cca) (source : Option Cca) : Option CcaHeaders :=
  match intermediary, source with
  | some d, s => some ⟨d, s⟩
  | none, some s => some ⟨s, none⟩
  | none, none => none

/-- Clause 6.7.5.3: the client credentials carry the assertion of the intermediate (MTLF), and
the source credentials carry the assertion received from the source instance, if any. -/
@[req "REQ-29500-6.7.5.3-001" "REQ-29500-6.7.5.3-002"]
theorem onBehalfHeaders_intermediary (d : Cca) (s : Option Cca) :
    onBehalfHeaders (some d) s = some ⟨d, s⟩ := by
  cases s <;> rfl

/-- Clauses 6.7.5.1, 6.7.5.2: all checks on both assertions. -/
@[req "REQ-29500-6.7.5.1-005" "REQ-29500-6.7.5.2-005" "REQ-29500-6.7.5.2-006" "REQ-29500-6.7.5.2-007"]
def checkCcaHeaders (h : CcaHeaders) (tokenSubject tokenSource : Option String) :
    Option (Nat × String) :=
  match checkCca h.clientCredentials tokenSubject with
  | some e => some e
  | none =>
    match h.sourceNfClientCredentials with
    | none => none
    | some s =>
      if !s.verified then some (403, "SOURCE_NF_CCA_VERIFICATION_FAILURE")
      else if tokenSource.any (· != s.subject) then some (403, "TOKEN_SOURCE_NF_CCA_MISMATCH")
      else none

@[req "REQ-29500-6.7.5.2-008"]
theorem checkCcaHeaders_source_mismatch (c s : Cca) (sub : Option String) (src : String)
    (hc : c.verified = true) (hsub : sub.any (· != c.subject) = false)
    (hs : s.verified = true) (h : src ≠ s.subject) :
    checkCcaHeaders ⟨c, some s⟩ sub (some src) =
      some (403, "TOKEN_SOURCE_NF_CCA_MISMATCH") := by
  simp [checkCcaHeaders, checkCca, hc, hsub, hs, h]

/-- How a DCCF authorizes a second source on an existing subscription. -/
inductive DccfUpdate where
  | extendExpiry
  | patchSameValue
  | putSameData
  | modify
  deriving DecidableEq, Repr

/-- Clause 6.7.5.2: the DCCF sends a PATCH or PUT on the existing subscription with both
CCAs; the source is authorized when it is accepted. -/
@[req "REQ-29500-6.7.5.2-011"]
def dccfAuthorized (_ : DccfUpdate) (h : CcaHeaders) (status : Nat) : Bool :=
  h.sourceNfClientCredentials.isSome && decide (200 ≤ status) && decide (status < 300)

end FiveGLean.TS29500
