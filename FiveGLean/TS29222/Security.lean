/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http
import FiveGLean.TS29222.Scope

/-!
# TS 29.222 clauses 5.6 and 8.5: security negotiation, authorization and revocation

`CAPIF_Security_API`: the negotiation of the security method, the token endpoint, the retrieval of
security information by an API exposing function and the revocation of authorizations.

The signature of the JSON Web Token (TS 33.122 Annex C.1) is abstract: a signed token records who
signed it, and verification compares the signer.

## Main results

* `negotiate_selects_preferred`: a selected method is one the invoker prefers and the exposing
  function supports.
* `token_needs_context`: a token is issued only to an invoker with a security context, for grants
  that the context covers and that are not revoked.
* `revokeAll_clears`: after the revocation of all APIs the invoker holds no token at the CCF.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- Negotiation is a PUT of the security method request and the notification destination. -/
@[req "REQ-29222-5.6.2.2.2-001" "REQ-29222-5.6.2.2.2-002" "REQ-29222-10.3-001"]
def negotiateRequest : Request :=
  { method := .put, uri := "{apiRoot}/capif-security/v1/trustedInvokers/{apiInvokerId}",
    body := some "ServiceSecurity" }

/-- The token endpoint of RFC 6749 clause 3.2: a POST under the individual invoker. -/
@[req "REQ-29222-5.6.2.3.2-002" "REQ-29222-5.6.2.3.2-003"]
def tokenRequest : Request :=
  { method := .post, uri := "{apiRoot}/capif-security/v1/securities/{securityId}/token",
    body := some "AccessTokenReq" }

/-- The exposing function reads the security information of an invoker with a GET that asks for
authentication and/or authorization information. -/
def invokerInfoRequest : Request :=
  { method := .get, uri := "{apiRoot}/capif-security/v1/trustedInvokers/{apiInvokerId}" }

/-- All authorizations are revoked with a DELETE, some with a POST on the `delete` resource. -/
@[req "REQ-29222-5.6.2.5.2-001" "REQ-29222-5.6.2.5.2-004"]
def revocationRequests : List Request :=
  [{ method := .delete, uri := "{apiRoot}/capif-security/v1/trustedInvokers/{apiInvokerId}" },
   { method := .post, uri := "{apiRoot}/capif-security/v1/trustedInvokers/{apiInvokerId}/delete",
     body := some "SecurityNotification" }]

/-! ## Negotiation of the security method -/

/-- The security methods of the published interface that the entry of the request names: those of
the AEF profiles of the AEF, and of its interfaces. -/
def Ccf.methodsOf (s : Ccf) (info : SecurityInformation) : List SecurityMethod :=
  let profiles := s.published.flatMap fun r => r.api.aefProfiles.filter fun p =>
    info.aefId == some p.aefId
  let fromInterface := (info.interfaceDetails.map (·.securityMethods)).getD []
  profiles.flatMap (fun p => p.securityMethods ++ p.interfaceDescriptions.flatMap (·.securityMethods))
    ++ fromInterface

/-- One negotiated entry: the method chosen by TS 33.122, kept only if the invoker prefers it and
the interface supports it. When the invoker names the API, the response names it back. -/
@[req "REQ-29222-5.6.2.2.2-005" "REQ-29222-8.5.4.2.3-001" "REQ-29222-8.5.4.1-002"]
def Ccf.selectFor (s : Ccf) (cfg : Cfg) (info : SecurityInformation) : SecurityInformation :=
  let methods := s.methodsOf info
  { info with
    selSecurityMethod := (cfg.choose info methods).filter fun m =>
      info.prefSecurityMethods.contains m && methods.contains m }

/-- A request entry: an interface or an AEF, and at least one preferred method. -/
def SecurityInformation.valid (i : SecurityInformation) : Bool :=
  (i.interfaceDetails.isSome != i.aefId.isSome) && !i.prefSecurityMethods.isEmpty

/-- `ObtainSecurityMethod`: `201` with the security method information, stored with the
notification destination; `403` for an invoker that is not onboarded; `400` for an ill formed
request or when some interface has no method in common. -/
@[req "REQ-29222-5.6.2.2.2-006" "REQ-29222-5.6.2.2.2-007" "REQ-29222-5.6.2.2.2-009"]
def Ccf.negotiate (s : Ccf) (cfg : Cfg) (invoker : Id) (req : ServiceSecurity) :
    Ccf × Except Err ServiceSecurity :=
  if !s.onboarded invoker then (s, .error ⟨403, none⟩)
  else if req.securityInfo.isEmpty || !req.securityInfo.all (·.valid) then
    (s, .error ⟨400, none⟩)
  else
    let chosen := { req with securityInfo := req.securityInfo.map (s.selectFor cfg) }
    if chosen.securityInfo.all (·.selSecurityMethod.isSome) then
      ({ s with security := { apiInvokerId := invoker, security := chosen } ::
          s.security.filter (·.apiInvokerId != invoker) }, .ok chosen)
    else (s, .error ⟨400, none⟩)

/-- Errors of the negotiation leave the state unchanged. -/
theorem negotiate_error (s : Ccf) (cfg : Cfg) (i : Id) (req : ServiceSecurity) (e : Err)
    (h : (s.negotiate cfg i req).2 = .error e) : (s.negotiate cfg i req).1 = s := by
  revert h
  unfold Ccf.negotiate
  split
  · intro _; rfl
  · split
    · intro _; rfl
    · dsimp only
      split
      · intro h; simp at h
      · intro _; rfl

/-- Every selected method is one the invoker prefers and the interface supports. -/
@[req "REQ-29222-8.5.4.1-001"]
theorem negotiate_selects_preferred (s : Ccf) (cfg : Cfg) (info : SecurityInformation)
    (m : SecurityMethod) (h : (s.selectFor cfg info).selSecurityMethod = some m) :
    m ∈ info.prefSecurityMethods ∧ m ∈ s.methodsOf info := by
  simp only [Ccf.selectFor, Option.filter_eq_some_iff, Bool.and_eq_true,
    List.contains_iff_mem] at h
  exact h.2

/-! ## Retrieval by the exposing function -/

/-- The security information of an invoker for the interfaces of one exposing function, with the
authentication and authorization information that was asked for. -/
@[req "REQ-29222-5.6.2.4.2-003" "REQ-29222-5.6.2.4.2-004" "REQ-29222-5.6.2.4.2-005"]
def Ccf.invokerInfo (s : Ccf) (aef invoker : Id) : Except Err (List SecurityInformation) :=
  if !s.hasRole aef .aef then .error ⟨403, none⟩
  else
    match s.context invoker with
    | none => .error ⟨404, none⟩
    | some c => .ok (c.security.securityInfo.filter fun i => i.aefId == some aef)

/-- An exposing function only receives the entries about itself. -/
theorem invokerInfo_own (s : Ccf) (aef i : Id) (l : List SecurityInformation)
    (h : s.invokerInfo aef i = .ok l) : ∀ x ∈ l, x.aefId = some aef := by
  unfold Ccf.invokerInfo at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · obtain rfl := Except.ok.inj h
      intro x hx
      simpa using (List.mem_filter.mp hx).2

/-! ## Access tokens -/

/-- The error values of the token endpoint. -/
inductive TokenError
  | invalidRequest | invalidClient | invalidGrant | unauthorizedClient
  | unsupportedGrantType | invalidScope
  deriving DecidableEq, Repr, Inhabited

/-- The values of the `error` attribute. -/
@[req "REQ-29222-8.5.2.3.4.4.2-009" "REQ-29222-8.5.2.3.4.4.2-010" "REQ-29222-8.5.2.3.4.4.2-011"
  "REQ-29222-8.5.2.3.4.4.2-012"]
def TokenError.text : TokenError → String
  | .invalidRequest => "invalid_request"
  | .invalidClient => "invalid_client"
  | .invalidGrant => "invalid_grant"
  | .unauthorizedClient => "unauthorized_client"
  | .unsupportedGrantType => "unsupported_grant_type"
  | .invalidScope => "invalid_scope"

/-- The two last values of the list. -/
@[req "REQ-29222-8.5.2.3.4.4.2-013" "REQ-29222-8.5.2.3.4.4.2-014"]
def lastTokenErrors : List String :=
  [TokenError.unsupportedGrantType.text, TokenError.invalidScope.text]

/-- The status of a token error: `400`, or `401` for a client that failed to authenticate with
the header. -/
def TokenError.status (basicHeader : Bool) : TokenError → Nat
  | .invalidClient => if basicHeader then 401 else 400
  | _ => 400

/-- `AccessTokenReq`. The scope is the list of requested (AEF, API identifier) grants; its text
form is that of `Scope`. -/
structure AccessTokenReq where
  grant_type : OAuthGrantType
  client_id : Id
  client_secret : Option String := none
  resOwnerId : Option String := none
  scope : Option (List (Id × Id)) := none
  authCode : Option String := none
  redirect_uri : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The claims of an access token; `scope` holds the grants. -/
structure AccessTokenClaims where
  iss : Id
  scope : List (Id × Id)
  exp : Time
  resOwnerId : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- A claims set signed by a CAPIF core function. -/
structure SignedToken where
  signer : Id
  claims : AccessTokenClaims
  deriving DecidableEq, Repr, Inhabited

/-- `AccessTokenRsp`. -/
structure AccessTokenRsp where
  access_token : SignedToken
  token_type : String := "Bearer"
  expires_in : Nat
  scope : Option (List (Id × Id)) := none
  deriving DecidableEq, Repr, Inhabited

/-- The grant types that the request may use. -/
@[req "REQ-29222-5.6.2.3.2-004" "REQ-29222-8.5.4.2.6-001"]
def grantSupported (rnaa : Bool) : OAuthGrantType → Bool
  | .clientCredentials => true
  | .authorizationCode | .authorizationCodeWithPkce => rnaa

/-- The attributes used only for resource owner aware access, per grant type: the resource owner
identifier only for RNAA, the authorization code and redirection URI only for the
authorization code grant of RNAA, which needs both owner and code. -/
@[req "REQ-29222-5.6.2.3.2-005" "REQ-29222-5.6.2.3.2-006" "REQ-29222-8.5.4.2.6-003"
  "REQ-29222-8.5.4.2.6-011"]
def AccessTokenReq.rnaaValid (rnaa : Bool) (r : AccessTokenReq) : Bool :=
  if !rnaa then r.resOwnerId.isNone && r.authCode.isNone && r.redirect_uri.isNone
  else
    match r.grant_type with
    | .clientCredentials => r.resOwnerId.isSome && r.authCode.isNone && r.redirect_uri.isNone
    | _ => r.resOwnerId.isSome && r.authCode.isSome

/-- The redirection URI is optional even for the authorization code grant. -/
@[req "REQ-29222-8.5.4.2.6-012"]
theorem redirect_uri_optional (r : AccessTokenReq) (u : String)
    (h : r.grant_type = .authorizationCode) (hc : r.authCode.isSome = true)
    (ho : r.resOwnerId.isSome = true) :
    { r with redirect_uri := some u }.rnaaValid true = true ∧
      { r with redirect_uri := none }.rnaaValid true = true := by
  simp [AccessTokenReq.rnaaValid, h, hc, ho]

/-- HTTP Basic authentication or `client_secret`: the secret is the onboarding secret, the user
name the API invoker identifier. -/
@[req "REQ-29222-5.6.2.3.2-007" "REQ-29222-8.5.4.2.6-002" "REQ-29222-8.5.4.2.6-004"]
def Ccf.clientAuthenticated (s : Ccf) (invoker : Id) (r : AccessTokenReq) : Bool :=
  r.client_id == invoker &&
    s.invokers.any fun v => v.apiInvokerId == invoker &&
      r.client_secret.all fun x => v.details.onboardingInformation.onboardingSecret == some x

/-- Whether a grant is covered by the security context and not revoked. -/
def Context.covers (c : Context) (g : Id × Id) : Bool :=
  !c.revoked.contains g.2 &&
    c.security.securityInfo.any fun i =>
      i.aefId == some g.1 && (i.apiId == none || i.apiId == some g.2)

/-- The claims of a token: issuer is the API invoker, expiry is the lifetime after now. -/
@[req "REQ-29222-8.5.4.2.8-001" "REQ-29222-8.5.4.2.8-008"]
def makeToken (cfg : Cfg) (invoker : Id) (grants : List (Id × Id)) (now : Time)
    (owner : Option String) : SignedToken :=
  { signer := cfg.ccfId,
    claims := { iss := invoker, scope := grants, exp := now + cfg.tokenLifetime,
                resOwnerId := owner } }

/-- The resource owner claim is present exactly for resource owner aware access. -/
@[req "REQ-29222-8.5.4.2.8-009"]
def claimsOwner (rnaa : Bool) (r : AccessTokenReq) : Option String :=
  if rnaa then r.resOwnerId else none

/-- `ObtainAuthorization`. The checks of RFC 6749 clause 5.2: the client, the grant type, the
request, then the scope against the security context. -/
def Ccf.obtainToken (s : Ccf) (cfg : Cfg) (rnaa : Bool) (invoker : Id) (r : AccessTokenReq)
    (now : Time) : Ccf × Except TokenError AccessTokenRsp :=
  if !s.clientAuthenticated invoker r then (s, .error .invalidClient)
  else if !grantSupported rnaa r.grant_type then (s, .error .unsupportedGrantType)
  else if !r.rnaaValid rnaa then (s, .error .invalidRequest)
  else
    match s.context invoker with
    | none => (s, .error .unauthorizedClient)
    | some c =>
      let grants := r.scope.getD (c.security.securityInfo.filterMap fun i =>
        match i.aefId, i.apiId with
        | some a, some b => if c.revoked.contains b then none else some (a, b)
        | _, _ => none)
      if grants.isEmpty || !grants.all c.covers then (s, .error .invalidScope)
      else
        ({ s with tokens := { apiInvokerId := invoker, grants,
                              expiresAt := now + cfg.tokenLifetime } :: s.tokens },
          .ok { access_token := makeToken cfg invoker grants now (claimsOwner rnaa r),
                expires_in := cfg.tokenLifetime, scope := some grants })

/-- **A token is issued only to an invoker that authenticated, has a security context, and only
for grants that the context covers and that are not revoked.** -/
theorem token_needs_context (s : Ccf) (cfg : Cfg) (rnaa : Bool) (i : Id) (r : AccessTokenReq)
    (now : Time) (rsp : AccessTokenRsp) (h : (s.obtainToken cfg rnaa i r now).2 = .ok rsp) :
    s.onboarded i = true ∧ ∃ c, s.context i = some c ∧
      (∀ g ∈ rsp.access_token.claims.scope, c.covers g = true) ∧
      rsp.access_token.signer = cfg.ccfId ∧ rsp.access_token.claims.iss = i ∧
      rsp.access_token.claims.exp = now + cfg.tokenLifetime := by
  unfold Ccf.obtainToken at h
  split at h
  · simp at h
  · rename_i hauth
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i c hc
          dsimp only at h
          split at h
          · simp at h
          · rename_i hg
            obtain rfl := Except.ok.inj h
            refine ⟨?_, c, hc, ?_, rfl, rfl, rfl⟩
            · simp only [Bool.not_eq_true, Bool.not_eq_false', Ccf.clientAuthenticated,
                Bool.and_eq_true] at hauth
              obtain ⟨v, hv, hp⟩ := List.any_eq_true.mp hauth.2
              simp only [Bool.and_eq_true] at hp
              exact List.any_eq_true.mpr ⟨v, hv, hp.1⟩
            · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false',
                List.all_eq_true] at hg
              exact hg.2

/-- A response carries the token, its type and, in seconds, its lifetime. -/
@[req "REQ-29222-5.6.2.3.2-010" "REQ-29222-8.5.4.2.7-002" "REQ-29222-8.5.4.2.7-003"]
theorem token_response (s : Ccf) (cfg : Cfg) (rnaa : Bool) (i : Id) (r : AccessTokenReq)
    (now : Time) (rsp : AccessTokenRsp) (h : (s.obtainToken cfg rnaa i r now).2 = .ok rsp) :
    rsp.token_type = "Bearer" ∧ rsp.expires_in = cfg.tokenLifetime := by
  unfold Ccf.obtainToken at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · dsimp only at h
          split at h
          · simp at h
          · obtain rfl := Except.ok.inj h
            exact ⟨rfl, rfl⟩

/-- The JWS Compact Serialization: header, payload and signature separated by `.`. -/
@[req "REQ-29222-5.6.2.3.2-013"]
def compact (header payload signature : List Char) : List Char :=
  ['.'].intercalate [header, payload, signature]

/-- The three parts, which are base64url and therefore hold no `.`, are read back. -/
theorem splitOn_compact (h p g : List Char) (hh : '.' ∉ h) (hp : '.' ∉ p) (hg : '.' ∉ g) :
    List.splitOn '.' (compact h p g) = [h, p, g] := by
  refine List.splitOn_intercalate '.' (fun l hl => ?_) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> assumption

/-! ## Revocation -/

/-- `SecurityNotification` to the invoker, and the revocation request to each exposing function
of the context (clause 6.2.2.3). -/
def Context.revocationNotices (c : Context) (apiIds : List Id) (cause : Cause) :
    List Notification :=
  .security c.security.notificationDestination
      { apiInvokerId := c.apiInvokerId, apiIds, cause } ::
    ((c.security.securityInfo.filterMap (·.aefId)).eraseDups.map fun a =>
      .aefRevoke a c.apiInvokerId apiIds)

/-- The API identifiers of a security context. -/
def Context.apiIds (c : Context) : List Id := c.security.securityInfo.filterMap (·.apiId)

/-- Invalidation of all the authorizations of an invoker: the resource is deleted, the tokens
are invalidated and the invoker is notified. -/
@[req "REQ-29222-5.6.2.5.2-002" "REQ-29222-5.6.2.5.2-003" "REQ-29222-5.6.2.5.2-006"]
def Ccf.revokeAll (s : Ccf) (invoker : Id) (cause : Cause) : Ccf × Except Err Unit :=
  match s.context invoker with
  | none => (s, .error ⟨404, none⟩)
  | some c =>
    (({ s with security := s.security.filter (·.apiInvokerId != invoker),
               tokens := s.tokens.filter (·.apiInvokerId != invoker),
               outbox := s.outbox ++ c.revocationNotices c.apiIds cause } : Ccf).emit
        .apiInvokerAuthorizationRevoked { apiInvokerIds := [invoker] }, .ok ())

/-- Invalidation for some APIs: they are marked unauthorized and the invoker is notified; when
no API of the context is left, the tokens are invalidated too. -/
@[req "REQ-29222-5.6.2.5.2-005" "REQ-29222-6.2.2.3.2-003"]
def Ccf.revokeSome (s : Ccf) (invoker : Id) (apiIds : List Id) (cause : Cause) :
    Ccf × Except Err Unit :=
  match s.context invoker with
  | none => (s, .error ⟨404, none⟩)
  | some c =>
    let c' := { c with revoked := apiIds ++ c.revoked }
    let allGone := c.apiIds.all c'.revoked.contains
    (({ s with security := s.security.map (fun (x : Context) =>
                  if x.apiInvokerId = invoker then c' else x),
               tokens := if allGone then s.tokens.filter (·.apiInvokerId != invoker)
                         else s.tokens,
               outbox := s.outbox ++ c.revocationNotices apiIds cause } : Ccf).emit
        .apiInvokerAuthorizationRevoked { apiInvokerIds := [invoker] }, .ok ())

/-- After the revocation of all APIs the invoker has no context and holds no token at the CCF. -/
theorem revokeAll_clears (s : Ccf) (i : Id) (cause : Cause)
    (h : (s.revokeAll i cause).2 = .ok ()) :
    (s.revokeAll i cause).1.context i = none ∧
      ∀ t ∈ (s.revokeAll i cause).1.tokens, t.apiInvokerId ≠ i := by
  revert h
  unfold Ccf.revokeAll
  split
  · intro h; simp at h
  · intro _
    refine ⟨by simp [Ccf.context, List.find?_eq_none], fun t ht => ?_⟩
    simpa using (List.mem_filter.mp ht).2

/-- A revoked API is not covered by the context any more. -/
theorem revoked_not_covered (c : Context) (apiIds : List Id) (g : Id × Id) (h : g.2 ∈ apiIds) :
    { c with revoked := apiIds ++ c.revoked }.covers g = false := by
  simp [Context.covers, h]

/-- The invoker is told at the destination it gave when it negotiated. -/
theorem revocation_notifies_invoker (c : Context) (apiIds : List Id) (cause : Cause) :
    Notification.security c.security.notificationDestination
      { apiInvokerId := c.apiInvokerId, apiIds, cause } ∈ c.revocationNotices apiIds cause :=
  List.mem_cons_self ..

/-! ## Update of a security context -/

/-- The `update` operation replaces the security information of an existing context. -/
def Ccf.updateContext (s : Ccf) (cfg : Cfg) (invoker : Id) (req : ServiceSecurity) :
    Ccf × Except Err ServiceSecurity :=
  match s.context invoker with
  | none => (s, .error ⟨404, none⟩)
  | some _ => s.negotiate cfg invoker req

end FiveGLean.TS29222
