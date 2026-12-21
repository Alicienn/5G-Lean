/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.MethodsMore

/-!
# TS 29.501: subscribe and notify, seamless AMF changes (clauses 4.6.1.4 and 4.6.2)

Computable model of the subscribe/notify interaction style:

* the HTTP methods of the subscription operations and implicit subscriptions (4.6.2.2.1);
* creation of a subscription with a callback URI and an expiry time (4.6.2.2.2);
* update by PUT and by PATCH with the expiry time rules (4.6.2.2.3);
* deletion (4.6.2.2.4) and notification (4.6.2.3);
* the exchange of the authority part of resource and notification URIs when a new AMF takes over
  (4.6.1.4, 4.6.2.4).

Timestamps are natural numbers (seconds).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## Methods and implicit subscriptions (4.6.2.2.1) -/

/-- The subscription operations. -/
inductive SubOp where
  | create | modify | delete
  deriving DecidableEq, Repr

/-- The HTTP methods allowed for each subscription operation: POST to subscribe, PUT or PATCH to
modify, DELETE to unsubscribe. -/
@[req "REQ-29501-4.6.2.2.1-001" "REQ-29501-4.6.2.2.1-002" "REQ-29501-4.6.2.2.1-003"]
def SubOp.methods : SubOp → List Method
  | .create => [.post]
  | .modify => [.put, .patch]
  | .delete => [.delete]

/-- Implicit subscriptions: the subscription implied by an explicit operation and its notification
belong to the same service, and notifications of the second kind are specified as part of an
explicit subscription in the OpenAPI file. -/
@[req "REQ-29501-4.6.2.2.1-004" "REQ-29501-4.6.2.2.1-005" "REQ-29501-4.6.2.2.1-006"]
def implicitSubscriptionOk (implicit : Bool) (sameService specifiedInExplicit : Bool) : Bool :=
  !implicit || (sameService && specifiedInExplicit)

/-! ## Creation (4.6.2.2.2) -/

/-- A subscription creation request. -/
structure SubscribeRequest where
  /-- Callback URI. -/
  callbackUri : String
  /-- Criteria filtering the events that trigger a notification. -/
  filter : List String := []
  /-- Suggested expiry time (hint). -/
  suggestedExpiry : Option Nat := none
  deriving DecidableEq, Repr

/-- The request contains a callback URI (an absolute URI without query, fragment or userinfo). -/
@[req "REQ-29501-4.6.2.2.2-001" "REQ-29501-4.6.2.2.2-002"]
def subscribeRequestOk (r : SubscribeRequest) : Bool := validCallbackUri r.callbackUri

/-- A subscription creation reply. -/
structure SubscribeReply where
  /-- Status code. -/
  status : Nat
  /-- Location header. -/
  location : Option String := none
  /-- The content holds the created subscription. -/
  hasSubscription : Bool := true
  /-- Confirmed expiry time. -/
  confirmedExpiry : Option Nat := none
  deriving DecidableEq, Repr

/-- Expiry rules of the producer: a confirmed expiry time is a future timestamp, should not exceed
the suggested one, and should be present when a suggestion was made. -/
@[req "REQ-29501-4.6.2.2.2-007" "REQ-29501-4.6.2.2.2-008" "REQ-29501-4.6.2.2.2-009"]
def confirmedExpiryOk (now : Nat) (suggested confirmed : Option Nat) : Bool :=
  (match confirmed with | none => true | some c => now < c) &&
  (match suggested, confirmed with | some s, some c => c ≤ s | _, _ => true) &&
  (suggested.isNone || confirmed.isSome)

/-- Success of a creation: `201 Created`, the created subscription in the content and the
`Location` header, and the expiry rules. -/
@[req "REQ-29501-4.6.2.2.2-003"]
def subscribeReplyOk (now : Nat) (r : SubscribeRequest) (p : SubscribeReply) : Bool :=
  p.status == 201 && p.hasSubscription && p.location.isSome &&
  confirmedExpiryOk now r.suggestedExpiry p.confirmedExpiry

/-- The subscription is served by the instance that received the request, unless a specific use case
allows another one, and an `https` `Location` has an FQDN authority. -/
@[req "REQ-29501-4.6.2.2.2-004" "REQ-29501-4.6.2.2.2-005" "REQ-29501-4.6.2.2.2-006"]
def subscribeServingOk (receiver server : Nat) (allowsOther : Bool) (idInResponse : Option Nat)
    (scheme : Scheme) (host : String) : Bool :=
  servingInstanceOk receiver server allowsOther idInResponse && locationAuthorityOk scheme host

/-- A creation reply with a suggested expiry carries a confirmed expiry that does not exceed it. -/
@[req "REQ-29501-4.6.2.2.2-008" "REQ-29501-4.6.2.2.2-009"]
theorem confirmed_le_suggested (now s : Nat) (c : Option Nat)
    (h : confirmedExpiryOk now (some s) c = true) : ∃ x, c = some x ∧ x ≤ s := by
  cases c <;> simp [confirmedExpiryOk] at h ⊢
  omega

/-- A subscription is active while its expiry time (if any) lies in the future. -/
def subscriptionActive (now : Nat) (expiry : Option Nat) : Bool :=
  match expiry with | none => true | some e => now < e

/-- Once the subscription has expired, a consumer that still wants notifications creates a new one. -/
@[req "REQ-29501-4.6.2.2.2-010" "REQ-29501-4.6.2.2.3.1-009" "REQ-29501-4.6.2.2.3.2-009"]
def consumerMustResubscribe (now : Nat) (expiry : Option Nat) (wantsNotifications : Bool) : Bool :=
  wantsNotifications && !subscriptionActive now expiry

/-- Without an expiry time the subscription is valid without expiry. -/
@[req "REQ-29501-4.6.2.2.3.1-011"]
theorem no_expiry_always_active (now : Nat) : subscriptionActive now none = true := rfl

/-- The producer does not give the same expiry time to many subscriptions. -/
@[req "REQ-29501-4.6.2.2.2-011" "REQ-29501-4.6.2.2.3.1-010" "REQ-29501-4.6.2.2.3.2-010"]
def expiriesSpread (expiries : List Nat) : Bool := expiries.eraseDups.length == expiries.length

/-- A creation failure carries an error status and, as recommended, error information. -/
@[req "REQ-29501-4.6.2.2.2-012" "REQ-29501-4.6.2.2.3.1-013" "REQ-29501-4.6.2.2.3.2-011"
  "REQ-29501-4.6.2.2.4-005"]
def subscriptionFailureOk (status : Nat) (hasProblemDetails : Bool) : Bool :=
  errorReplyConforms status hasProblemDetails

/-! ## Update by PUT (4.6.2.2.3.1) -/

/-- The request of an update: method, target and content. -/
structure UpdateRequest where
  /-- Method used. -/
  method : Method
  /-- The target is the individual subscription URI. -/
  toIndividualSubscription : Bool
  /-- The content carries the subscription information. -/
  hasContent : Bool
  /-- Updated expiry time (hint for PUT, request for PATCH). -/
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- A PUT is sent to the individual subscription with the complete information. -/
@[req "REQ-29501-4.6.2.2.3.1-001" "REQ-29501-4.6.2.2.3.1-002" "REQ-29501-4.6.2.2.3.1-003"
  "REQ-29501-4.6.2.2.3.1-004"]
def putRequestOk (r : UpdateRequest) : Bool :=
  r.method == .put && r.toIndividualSubscription && r.hasContent

/-- A PATCH is sent to the individual subscription with the modification instructions. -/
@[req "REQ-29501-4.6.2.2.3.2-001" "REQ-29501-4.6.2.2.3.2-002" "REQ-29501-4.6.2.2.3.2-003"
  "REQ-29501-4.6.2.2.3.2-004"]
def patchRequestOk (r : UpdateRequest) : Bool :=
  r.method == .patch && r.toIndividualSubscription && r.hasContent

/-- The outcome of an update as seen by the consumer. -/
structure UpdateReply where
  /-- Status code. -/
  status : Nat
  /-- The response body is present. -/
  hasBody : Bool
  /-- Expiry time in the response. -/
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- Success of a PUT: `204` without body, or `200` with the current representation; an expiry time in
the response does not exceed the requested one; an absent one means no expiry. -/
@[req "REQ-29501-4.6.2.2.3.1-006" "REQ-29501-4.6.2.2.3.1-007" "REQ-29501-4.6.2.2.3.1-008"
  "REQ-29501-4.6.2.2.3.1-005"]
def putReplyOk (req : UpdateRequest) (p : UpdateReply) : Bool :=
  ((p.status == 204 && !p.hasBody) || (p.status == 200 && p.hasBody)) &&
  (match req.expiry, p.expiry with | some r, some e => e ≤ r | _, _ => true)

/-- The expiry time in force after a PUT: with `204` the requested expiry time is accepted entirely
(REQ -012); with `200` the one of the response, authoritatively set by the producer. -/
@[req "REQ-29501-4.6.2.2.3.1-012"]
def expiryAfterPut (req : UpdateRequest) (p : UpdateReply) : Option Nat :=
  if p.status == 204 then req.expiry else p.expiry

/-- Success of a PATCH: `204` without body (the requested expiry is accepted), or `200` with the
modified subscription, which carries an expiry time when the request had one. -/
@[req "REQ-29501-4.6.2.2.3.2-005" "REQ-29501-4.6.2.2.3.2-006" "REQ-29501-4.6.2.2.3.2-007"
  "REQ-29501-4.6.2.2.3.2-008"]
def patchReplyOk (req : UpdateRequest) (p : UpdateReply) : Bool :=
  ((p.status == 204 && !p.hasBody) || (p.status == 200 && p.hasBody)) &&
  (match req.expiry, p.status, p.expiry with
    | some _, 200, none => false
    | some r, 200, some e => e ≤ r
    | _, _, _ => true)

/-- Status of an update that cannot proceed: `403` when the consumer may not update, `404` when the
subscription does not exist. -/
@[req "REQ-29501-4.6.2.2.3.1-014" "REQ-29501-4.6.2.2.3.1-015"]
def updateRefusalStatus (exists_ allowed : Bool) : Option Nat :=
  if !exists_ then some 404 else if !allowed then some 403 else none

/-! ## Deletion (4.6.2.2.4) -/

/-- Deletion: DELETE to the individual subscription with an empty body, answered `204` with an empty body. -/
@[req "REQ-29501-4.6.2.2.4-001" "REQ-29501-4.6.2.2.4-002" "REQ-29501-4.6.2.2.4-003"
  "REQ-29501-4.6.2.2.4-004"]
def unsubscribeOk (r : UpdateRequest) (status : Nat) (responseEmpty : Bool) : Bool :=
  r.method == .delete && r.toIndividualSubscription && !r.hasContent && status == 204 && responseEmpty

/-! ## Notification (4.6.2.3) -/

/-- Notifications are POSTs with the notification content, answered `200` when information is returned
and `204` with empty body otherwise. -/
@[req "REQ-29501-4.6.2.3-001" "REQ-29501-4.6.2.3-003" "REQ-29501-4.6.2.3-006"]
def notificationOk (m : Method) (hasContent : Bool) (hasReplyInfo : Bool) (status : Nat)
    (responseEmpty : Bool) : Bool :=
  m == .post && hasContent &&
  (if hasReplyInfo then status == 200 && !responseEmpty else status == 204 && responseEmpty)

/-- Default notification subscriptions given at NRF registration, and the free definition of the
notification content by the API. -/
@[req "REQ-29501-4.6.2.3-002" "REQ-29501-4.6.2.3-004"]
def defaultSubscriptionAllowed (registering : Bool) (callbackUri : String) : Bool :=
  registering && validCallbackUri callbackUri

/-- What a collection or store subscription notifies. -/
inductive NotifyScope where
  /-- Creation and deletion of the top-level resource and of its children only. -/
  | collectionOnly
  /-- In addition, changes of the children are notified. -/
  | withChildChanges
  deriving DecidableEq, Repr

/-- The API specifies the scope of notifications for collection and store subscriptions. -/
@[req "REQ-29501-4.6.2.3-005"]
def scopeSpecified (isCollectionOrStore : Bool) (scope : Option NotifyScope) : Bool :=
  !isCollectionOrStore || scope.isSome

/-- A failed notification carries an error status and error information. -/
@[req "REQ-29501-4.6.2.3-007"]
def notificationFailureOk (status : Nat) (hasProblemDetails : Bool) : Bool :=
  errorReplyConforms status hasProblemDetails

/-! ## Seamless AMF change (4.6.1.4, 4.6.2.4) -/

/-- Replace the authority of an absolute URI. -/
def exchangeAuthority (uri newAuthority : String) : String :=
  match splitScheme uri.toList with
  | none => uri
  | some (sch, rest) => sch.text ++ "://" ++ newAuthority ++ String.ofList (rest.dropWhile (· != '/'))

/-- The consumer (resp. the producer, for notifications) uses the address of the new NF as authority
of subsequent URIs. -/
@[req "REQ-29501-4.6.1.4-001" "REQ-29501-4.6.2.4-001"]
def nextUri (uri newAuthority : String) : String := exchangeAuthority uri newAuthority

/-- An AMF of the set either handles the request or answers `307` with the right URI. -/
@[req "REQ-29501-4.6.1.4-002" "REQ-29501-4.6.2.4-002"]
def amfHandling (handles : Bool) (redirectTo : String) : Nat × Option String :=
  if handles then (200, none) else (307, some redirectTo)

/-- The consumer accepts notifications from any producer of the set supporting seamless changes. -/
@[req "REQ-29501-4.6.1.4-003"]
def acceptsNotificationFrom (producerSet : List Nat) (source : Nat) : Bool := producerSet.contains source

/-- An unhandled request is always redirected. -/
@[req "REQ-29501-4.6.1.4-002"]
theorem unhandled_redirects (u : String) : (amfHandling false u).1 = 307 := rfl

end FiveGLean.TS29501
