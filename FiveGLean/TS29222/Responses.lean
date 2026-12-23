/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Access
import FiveGLean.TS29222.Discover
import FiveGLean.TS29222.Events
import FiveGLean.TS29222.Invoker
import FiveGLean.TS29222.Logging
import FiveGLean.TS29222.Provider
import FiveGLean.TS29222.Publish
import FiveGLean.TS29222.Security

/-!
# TS 29.222: request lines with their parameters, and the answers of the operations

The operations of the other modules return a result. This module gives the parameters that go
with a request and the status, resource URI and body of the answer.

## Main results

* `publishResponse_location`: the URI of a publication answer names the created resource.
* `tokenAnswer_status`: a token request is answered `200`, `400` or `401`.
-/

namespace FiveGLean.TS29222

/-! ## Requests with their parameters -/

/-- A request line with the identifiers and query parameters that go with it. -/
structure Call (Q : Type) where
  request : Request
  query : Q
  deriving Repr

/-- Service discovery carries the identifier of the consumer and the query parameters. -/
@[req "REQ-29222-5.2.2.2.2-001"]
def discoverCall (q : DiscoveryQuery) : Call DiscoveryQuery := ⟨discoverRequest, q⟩

/-- Open discovery carries the filtering criteria as query parameters. -/
@[req "REQ-29222-5.13.2.2.2-001"]
def openDiscoverCall (q : OpenDiscoveryQuery) : Call OpenDiscoveryQuery :=
  ⟨openDiscoverRequest, q⟩

/-- The indication of the information that an exposing function asks for. -/
structure InvokerInfoQuery where
  authenticationInfo : Option Bool := none
  authorizationInfo : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- The retrieval of the information of an invoker asks for authentication and/or
authorization information on the resource of that invoker. -/
@[req "REQ-29222-5.6.2.4.2-001"]
def invokerInfoCall (invoker : Id) (q : InvokerInfoQuery) : Call InvokerInfoQuery :=
  ⟨{ method := .get,
     uri := "{apiRoot}/capif-security/v1/trustedInvokers/" ++ toString invoker }, q⟩

/-- The identity of the management function and the optional log query. -/
structure AuditParams where
  amfId : Id
  logQuery : Option LogQuery := none
  deriving Repr

/-- The invocation logs are queried with the identity of the management function. -/
@[req "REQ-29222-5.9.2.2.2-001"]
def auditCall (amf : Id) (q : Option LogQuery) : Call AuditParams := ⟨auditRequest, ⟨amf, q⟩⟩

/-- The identification of the exposing function. -/
structure AefQuery where
  aef_id : Id
  api_invoker_id : Option Id := none
  deriving DecidableEq, Repr, Inhabited

/-- The access control policy is obtained for an API, with the identifier of the exposing
function. -/
@[req "REQ-29222-5.10.2.2.2-001"]
def policyCall (serviceApiId : Id) (q : AefQuery) : Call AefQuery :=
  ⟨{ method := .get,
     uri := "{apiRoot}/access-control-policy/v1/accessControlPolicyList/"
       ++ toString serviceApiId }, q⟩

/-- The routing information is obtained for an API, with the identifier of the exposing
function. -/
@[req "REQ-29222-5.12.2.2.2-001"]
def routingCall (serviceApiId : Id) (q : AefQuery) : Call AefQuery :=
  ⟨{ method := .get,
     uri := "{apiRoot}/capif-routing-info/v1/service-apis/" ++ toString serviceApiId }, q⟩

/-! ## Notification requests -/

/-- The onboarding completion is a POST to the destination that the API invoker gave. -/
@[req "REQ-29222-8.4.3.2.2-001" "REQ-29222-8.4.4.2.2-003"]
def onboardingNotifyRequest (d : APIInvokerEnrolmentDetails) : Request :=
  { method := .post, uri := d.notificationDestination, body := some "OnboardingNotification" }

/-- The revocation of an authorization is a POST to the destination that the API invoker gave
when it obtained the security method. -/
@[req "REQ-29222-8.5.3.2.2-001" "REQ-29222-8.5.4.2.2-001"]
def revocationNotifyRequest (s : ServiceSecurity) : Request :=
  { method := .post, uri := s.notificationDestination, body := some "SecurityNotification" }

/-! ## Answers -/

/-- A successful creation: `201`, the URI of the resource and its representation. -/
structure Created (α : Type) where
  status : Nat := 201
  location : String
  body : α
  deriving Repr

/-- The URI of an "Individual APF published API". -/
def publishedApiUri (apfId apiId : Id) : String :=
  "{apiRoot}/published-apis/v1/" ++ toString apfId ++ "/service-apis/" ++ toString apiId

/-- The answer to a publication holds the CAPIF Resource URI. -/
@[req "REQ-29222-5.3.2.2.2-017"]
def Ccf.publishResponse (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId : Id)
    (d : ServiceAPIDescription) : Ccf × Except Err (Created PublishedApi) :=
  let x := s.publish cfg rnaa apfId d
  (x.1, x.2.map fun r => { location := publishedApiUri r.apfId r.apiId, body := r })

/-- The answer to a publication received from a peer holds the CAPIF Resource URI. -/
@[req "REQ-29222-5.3.2.2.3-014"]
def Ccf.publishFromPeerResponse (s : Ccf) (cfg : Cfg) (rnaa : Bool) (peer : Id)
    (d : ServiceAPIDescription) : Ccf × Except Err (Created PublishedApi) :=
  let x := s.publishFromPeer cfg rnaa peer d
  (x.1, x.2.map fun r => { location := publishedApiUri r.apfId r.apiId, body := r })

/-- The URI of an accepted publication names the created resource. -/
theorem publishResponse_location (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId : Id)
    (d : ServiceAPIDescription) (c : Created PublishedApi)
    (h : (s.publishResponse cfg rnaa apfId d).2 = .ok c) :
    c.status = 201 ∧ c.location = publishedApiUri c.body.apfId c.body.apiId := by
  unfold Ccf.publishResponse at h
  dsimp only at h
  cases hx : (s.publish cfg rnaa apfId d).2 with
  | error e => simp [hx, Except.map] at h
  | ok r =>
    rw [hx] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- A created subscription is answered `201` with its representation and `Location`. -/
@[req "REQ-29222-5.4.2.2.2-014"]
def Ccf.subscribeResponse (s : Ccf) (ext1 : Bool) (subscriber : Id) (e : EventSubscription) :
    Ccf × Except Err (Created EventSubscription) :=
  let x := s.subscribe ext1 subscriber e
  (x.1, x.2.map fun sub =>
    { location := "{apiRoot}/capif-events/v1/" ++ toString sub.subscriberId
        ++ "/subscriptions/" ++ toString sub.subscriptionId,
      body := sub.body })

/-- An authorized unsubscription deletes the resource and is answered `204`. -/
@[req "REQ-29222-5.4.2.3.2-004"]
def Ccf.unsubscribeResponse (s : Ccf) (subscriber subscription : Id) : Ccf × Except Err Nat :=
  let x := s.unsubscribe subscriber subscription
  (x.1, x.2.map fun _ => 204)

/-- The negotiated security methods are returned with the CAPIF Resource URI. -/
@[req "REQ-29222-5.6.2.2.2-008"]
def Ccf.negotiateResponse (s : Ccf) (cfg : Cfg) (invoker : Id) (req : ServiceSecurity) :
    Ccf × Except Err (Created ServiceSecurity) :=
  let x := s.negotiate cfg invoker req
  (x.1, x.2.map fun r =>
    { location := "{apiRoot}/capif-security/v1/trustedInvokers/" ++ toString invoker,
      body := r })

/-- The answer to a domain registration holds the profile, the CAPIF Resource URI and, in
`failReason`, the information about the functions that could not be registered. -/
@[req "REQ-29222-5.11.2.2.2-008"]
def Ccf.registerProviderResponse (s : Ccf) (authorized : String → Bool)
    (d : APIProviderEnrolmentDetails) : Ccf × Except Err (Created APIProviderEnrolmentDetails) :=
  let x := s.registerProvider authorized d
  (x.1, x.2.map fun a =>
    { location := "{apiRoot}/api-provider-management/v1/registrations/"
        ++ toString (a.apiProvDomId.getD 0),
      body := a })

/-- An invoker that is on-boarded at once receives `201` with its profile and the allowed API
list. -/
@[req "REQ-29222-5.5.2.2.2-013"]
def Ccf.onboardResponse (s : Ccf) (cfg : Cfg) (d : APIInvokerEnrolmentDetails) :
    Ccf × Except Err (Option (Created APIInvokerEnrolmentDetails)) :=
  let x := s.onboard cfg d
  (x.1, x.2.map fun
    | .created v => some { location := invokerLocation v.apiInvokerId, body := v.profile }
    | .accepted _ => none)

/-! ## Token answers -/

/-- `AccessTokenErr`: the error of RFC 6749 clause 5.2. -/
structure AccessTokenErr where
  error : String
  error_description : Option String := none
  error_uri : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The specific error of RFC 6749 is named in the `error` attribute. -/
@[req "REQ-29222-8.5.2.3.4.4.2-007" "REQ-29222-8.5.2.3.4.4.2-008"
  "REQ-29222-8.5.2.3.4.4.2-015" "REQ-29222-8.5.4.2.9-001"]
def TokenError.body (e : TokenError) : AccessTokenErr := { error := e.text }

/-- The status and content of the answer to a token request: `200` with the token, or `400`
(`401` for a client that failed to authenticate with the header) with the error object. -/
@[req "REQ-29222-5.6.2.3.2-009" "REQ-29222-5.6.2.3.2-014"]
def Ccf.tokenAnswer (s : Ccf) (cfg : Cfg) (rnaa basicHeader : Bool) (invoker : Id)
    (r : AccessTokenReq) (now : Time) : Ccf × Nat × (AccessTokenErr ⊕ AccessTokenRsp) :=
  match s.obtainToken cfg rnaa invoker r now with
  | (s', .ok rsp) => (s', 200, .inr rsp)
  | (s', .error e) => (s', e.status basicHeader, .inl e.body)

/-- A token request is answered `200`, `400` or `401`. -/
theorem tokenAnswer_status (s : Ccf) (cfg : Cfg) (rnaa basic : Bool) (i : Id)
    (r : AccessTokenReq) (now : Time) :
    (s.tokenAnswer cfg rnaa basic i r now).2.1 = 200 ∨
      (s.tokenAnswer cfg rnaa basic i r now).2.1 = 400 ∨
      (s.tokenAnswer cfg rnaa basic i r now).2.1 = 401 := by
  unfold Ccf.tokenAnswer
  split
  · exact .inl rfl
  · rename_i e _
    cases e <;> cases basic <;> simp [TokenError.status]

end FiveGLean.TS29222
