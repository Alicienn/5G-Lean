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
@[req "REQ-29501-4.6.2.2.2-001"]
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

/-- Expiry rules of a reply: a confirmed expiry time is a future timestamp, does not exceed the
suggested one, and is present when a suggestion was made. -/
def confirmedExpiryOk (now : Nat) (suggested confirmed : Option Nat) : Bool :=
  (match confirmed with | none => true | some c => now < c) &&
  (match suggested, confirmed with | some s, some c => c ≤ s | _, _ => true) &&
  (suggested.isNone || confirmed.isSome)

/-- The expiry time the producer confirms: a future timestamp set by its policy (a lifetime of
`lifetime` seconds, at least one), not later than the suggested one when that one is still in the
future. -/
@[req "REQ-29501-4.6.2.2.2-007" "REQ-29501-4.6.2.2.2-008" "REQ-29501-4.6.2.2.2-009"]
def confirmExpiry (now lifetime : Nat) (suggested : Option Nat) : Option Nat :=
  let ends := now + max lifetime 1
  match suggested with
  | some s => if now < s then some (min s ends) else some ends
  | none => some ends

/-- The confirmed expiry time satisfies the expiry rules whenever the suggested time (if any) is
in the future. -/
theorem confirmExpiry_ok (now lifetime : Nat) (suggested : Option Nat)
    (hs : ∀ s, suggested = some s → now < s) :
    confirmedExpiryOk now suggested (confirmExpiry now lifetime suggested) = true := by
  cases suggested with
  | none =>
    simp [confirmExpiry, confirmedExpiryOk]
    omega
  | some s =>
    have h := hs s rfl
    simp [confirmExpiry, confirmedExpiryOk, h]
    omega

/-- Success of a creation: `201 Created`, the created subscription in the content and the
`Location` header, and the expiry rules. -/
def subscribeReplyOk (now : Nat) (r : SubscribeRequest) (p : SubscribeReply) : Bool :=
  p.status == 201 && p.hasSubscription && p.location.isSome &&
  confirmedExpiryOk now r.suggestedExpiry p.confirmedExpiry

/-- The success reply of a subscription creation: `201 Created`, the URI of the created resource in
`Location` and the representation of the subscription as content. -/
def subscriptionCreatedReply (uri representation : String) : Reply := createdReply uri representation

/-- The success reply of a subscription creation is `201 Created`, with the URI of the created
resource in the `Location` header and the representation of the subscription as content. -/
@[req "REQ-29501-4.6.2.2.2-003"]
theorem subscriptionCreatedReply_form (uri representation : String) :
    (subscriptionCreatedReply uri representation).status = 201 ∧
    (subscriptionCreatedReply uri representation).location = some uri ∧
    (subscriptionCreatedReply uri representation).body = some representation :=
  ⟨rfl, rfl, rfl⟩

/-- The subscription is served by the instance that received the request, unless a specific use case
allows another one, and an `https` `Location` has an FQDN authority. -/
@[req "REQ-29501-4.6.2.2.2-004" "REQ-29501-4.6.2.2.2-005" "REQ-29501-4.6.2.2.2-006"]
def subscribeServingOk (receiver server : Nat) (allowsOther : Bool) (idInResponse : Option Nat)
    (scheme : Scheme) (host : String) : Bool :=
  servingInstanceOk receiver server allowsOther idInResponse && locationAuthorityOk scheme host

/-- A subscription is active while its expiry time (if any) lies in the future; without an expiry
time it stays valid. -/
@[req "REQ-29501-4.6.2.2.3.1-011"]
def subscriptionActive (now : Nat) (expiry : Option Nat) : Bool :=
  match expiry with | none => true | some e => now < e

/-- An event produces a notification when it passes the filter of the subscription (no criteria: all
events) and the expiry time has not been reached. -/
def emitsNotification (now : Nat) (filter : List String) (expiry : Option Nat) (event : String) :
    Bool :=
  subscriptionActive now expiry && (filter.isEmpty || filter.contains event)

/-- The expiry time a request may carry is a hint: the producer may confirm an earlier one, and no
event is notified from the suggested time on. -/
@[req "REQ-29501-4.6.2.2.2-002"]
theorem no_notification_after_suggestion (r : SubscribeRequest) (now later lifetime s : Nat)
    (hr : r.suggestedExpiry = some s) (h : now < s) (hl : s ≤ later) (event : String) :
    emitsNotification later r.filter (confirmExpiry now lifetime r.suggestedExpiry) event =
      false := by
  have e : ¬ later < min s (now + max lifetime 1) := by omega
  simp [hr, confirmExpiry, h, emitsNotification, subscriptionActive, e]

/-- Whatever the request suggests, the confirmed expiry time lies in the future and the
subscription is invalid from that time on. -/
@[req "REQ-29501-4.6.2.2.2-007"]
theorem confirmed_expiry_ends_subscription (now lifetime : Nat) (suggested : Option Nat) :
    ∃ c, confirmExpiry now lifetime suggested = some c ∧ now < c ∧
      ∀ later, c ≤ later → subscriptionActive later (some c) = false := by
  have ends : ∀ c later : Nat, c ≤ later → subscriptionActive later (some c) = false := by
    intro c later h
    have e : ¬ later < c := by omega
    simp [subscriptionActive, e]
  cases suggested with
  | none => exact ⟨now + max lifetime 1, rfl, by omega, ends _⟩
  | some s =>
    by_cases h : now < s
    · exact ⟨min s (now + max lifetime 1), by simp [confirmExpiry, h], by omega, ends _⟩
    · exact ⟨now + max lifetime 1, by simp [confirmExpiry, h], by omega, ends _⟩

/-- Once the subscription has expired, a consumer that still wants notifications creates a new one. -/
@[req "REQ-29501-4.6.2.2.2-010" "REQ-29501-4.6.2.2.3.1-009" "REQ-29501-4.6.2.2.3.2-009"]
def consumerMustResubscribe (now : Nat) (expiry : Option Nat) (wantsNotifications : Bool) : Bool :=
  wantsNotifications && !subscriptionActive now expiry

/-- No expiry time is shared by more than `many` subscriptions. -/
@[req "REQ-29501-4.6.2.2.2-011" "REQ-29501-4.6.2.2.3.1-010" "REQ-29501-4.6.2.2.3.2-010"]
def expiriesSpread (many : Nat) (expiries : List Nat) : Bool :=
  expiries.all (fun e => expiries.count e ≤ many)

/-- The failure reply of the creation, modification and deletion of a subscription: an error status
code and additional error information. -/
def subscriptionFailureReply (errorStatus : Nat) (errorInfo : String) : Reply :=
  failureReply errorStatus errorInfo

/-- The failure reply of the creation, modification or deletion of a subscription carries the status code indicating the
error (`500` if the given code is not a 4xx or 5xx code) and the additional error information in its
body. -/
@[req "REQ-29501-4.6.2.2.2-012" "REQ-29501-4.6.2.2.3.1-013" "REQ-29501-4.6.2.2.3.2-011"
  "REQ-29501-4.6.2.2.4-005"]
theorem subscriptionFailureReply_form (errorStatus : Nat) (errorInfo : String) :
    (400 ≤ errorStatus ∧ errorStatus < 600 →
      (subscriptionFailureReply errorStatus errorInfo).status = errorStatus) ∧
    (400 ≤ (subscriptionFailureReply errorStatus errorInfo).status ∧
      (subscriptionFailureReply errorStatus errorInfo).status < 600) ∧
    (subscriptionFailureReply errorStatus errorInfo).body = some errorInfo :=
  failureReply_form errorStatus errorInfo

/-! ## Update by PUT (4.6.2.2.3.1) and by PATCH (4.6.2.2.3.2) -/

/-- The content of a request on an individual subscription. -/
inductive UpdateContent where
  /-- The complete subscription information, filter criteria included (PUT). -/
  | replacement (info : SubscribeRequest)
  /-- Modification instructions (PATCH). -/
  | modification (instructions : List (String × Option String))
  deriving DecidableEq, Repr

/-- A request on an individual subscription. -/
structure UpdateRequest where
  /-- Method used. -/
  method : Method
  /-- Target URI. -/
  target : String
  /-- Content; `none` for an empty body. -/
  content : Option UpdateContent
  /-- Expiry time (hint for PUT, request for PATCH). -/
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- A complete replacement: PUT on the individual subscription with the subscription information,
filter criteria included, and possibly an updated expiry time. -/
@[req "REQ-29501-4.6.2.2.3.1-001" "REQ-29501-4.6.2.2.3.1-002" "REQ-29501-4.6.2.2.3.1-003"
  "REQ-29501-4.6.2.2.3.1-004"]
def putSubscriptionRequest (subscriptionUri : String) (info : SubscribeRequest) : UpdateRequest :=
  { method := .put, target := subscriptionUri, content := some (.replacement info),
    expiry := info.suggestedExpiry }

/-- A partial replacement: PATCH on the individual subscription with the modification instructions,
and possibly a requested expiry time. -/
@[req "REQ-29501-4.6.2.2.3.2-001" "REQ-29501-4.6.2.2.3.2-002" "REQ-29501-4.6.2.2.3.2-003"
  "REQ-29501-4.6.2.2.3.2-004"]
def patchSubscriptionRequest (subscriptionUri : String)
    (instructions : List (String × Option String)) (requestedExpiry : Option Nat) : UpdateRequest :=
  { method := .patch, target := subscriptionUri, content := some (.modification instructions),
    expiry := requestedExpiry }

/-- The outcome of an update as seen by the consumer. -/
structure UpdateReply where
  /-- Status code. -/
  status : Nat
  /-- Response body. -/
  body : Option String := none
  /-- Expiry time in the response. -/
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- The success reply of a PUT: `204 No Content` when the producer accepts the request as it is,
otherwise `200 OK` with the current representation and the expiry time the producer sets by its
policy, not later than a requested one. -/
@[req "REQ-29501-4.6.2.2.3.1-005" "REQ-29501-4.6.2.2.3.1-006" "REQ-29501-4.6.2.2.3.1-007"
  "REQ-29501-4.6.2.2.3.1-008"]
def putSubscriptionReply (now lifetime : Nat) (req : UpdateRequest) (acceptsAsRequested : Bool)
    (current : String) : UpdateReply :=
  if acceptsAsRequested then { status := 204 }
  else { status := 200, body := some current, expiry := confirmExpiry now lifetime req.expiry }

/-- The expiry time in force after a PUT: with `204` the requested one (none requested: none set);
with `200` the one of the response. -/
def expiryAfterPut (req : UpdateRequest) (p : UpdateReply) : Option Nat :=
  if p.status == 204 then req.expiry else p.expiry

/-- How a consumer reads a `204 No Content` answer to a PUT: the producer has accepted the whole
representation of the request, and its expiry time becomes the one of the subscription (none
proposed: none set). Any other status carries no such meaning (`none`). -/
@[req "REQ-29501-4.6.2.2.3.1-012"]
def acceptedByNoContent (req : UpdateRequest) (p : UpdateReply) :
    Option (Option UpdateContent × Option Nat) :=
  if p.status == 204 then some (req.content, req.expiry) else none

/-- The success reply of a PATCH: `204 No Content`, or `200 OK` with the modified subscription and,
when the request had an expiry time, the one set by the producer. -/
@[req "REQ-29501-4.6.2.2.3.2-005" "REQ-29501-4.6.2.2.3.2-007" "REQ-29501-4.6.2.2.3.2-008"]
def patchSubscriptionReply (now lifetime : Nat) (req : UpdateRequest) (acceptsAsRequested : Bool)
    (modified : String) : UpdateReply :=
  putSubscriptionReply now lifetime req acceptsAsRequested modified

/-- The expiry time in force after a PATCH: with `204` a requested expiry time is accepted by the
producer (without one the current expiry time stays). -/
@[req "REQ-29501-4.6.2.2.3.2-006"]
def expiryAfterPatch (current : Option Nat) (req : UpdateRequest) (p : UpdateReply) : Option Nat :=
  if p.status == 204 then req.expiry.or current else p.expiry

/-- Refusal of an update: `403 Forbidden` with error information when the consumer may not update,
`404 Not Found` when the subscription does not exist. -/
@[req "REQ-29501-4.6.2.2.3.1-014" "REQ-29501-4.6.2.2.3.1-015"]
def updateRefusal (exists_ allowed : Bool) (errorInfo : String) : Option Reply :=
  if !exists_ then some { status := 404 }
  else if !allowed then some { status := 403, body := some errorInfo }
  else none

/-! ## Deletion (4.6.2.2.4) -/

/-- Unsubscribing: DELETE to the individual subscription with an empty body. -/
@[req "REQ-29501-4.6.2.2.4-001" "REQ-29501-4.6.2.2.4-002"]
def unsubscribeRequest (subscriptionUri : String) : UpdateRequest :=
  { method := .delete, target := subscriptionUri, content := none }

/-- The success reply of an unsubscription: `204 No Content` with an empty body. -/
def unsubscribeReply : Reply := deleteReply

/-- The success reply of an unsubscription is `204 No Content` with an empty body. -/
@[req "REQ-29501-4.6.2.2.4-003" "REQ-29501-4.6.2.2.4-004"]
theorem unsubscribeReply_form : unsubscribeReply.status = 204 ∧ unsubscribeReply.body = none :=
  ⟨rfl, rfl⟩

/-! ## Notification (4.6.2.3) -/

/-- A notification: a POST on the callback URI with the notification content. -/
@[req "REQ-29501-4.6.2.3-001" "REQ-29501-4.6.2.3-003"]
def notificationRequest (callbackUri content : String) : Method × String × String :=
  (.post, callbackUri, content)

/-- The success reply to a notification: `200 OK` when information is returned, otherwise
`204 No Content` with empty content. -/
@[req "REQ-29501-4.6.2.3-006"]
def notificationReply (information : Option String) : Reply :=
  match information with
  | some i => { status := 200, body := some i }
  | none => { status := 204 }

/-- A default notification subscription can be given when registering with the NRF. -/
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

/-- The failure reply to a notification: an error status code and additional error information. -/
def notificationFailureReply (errorStatus : Nat) (errorInfo : String) : Reply :=
  failureReply errorStatus errorInfo

/-- The failure reply of a notification carries the status code indicating the
error (`500` if the given code is not a 4xx or 5xx code) and the additional error information in its
body. -/
@[req "REQ-29501-4.6.2.3-007"]
theorem notificationFailureReply_form (errorStatus : Nat) (errorInfo : String) :
    (400 ≤ errorStatus ∧ errorStatus < 600 →
      (notificationFailureReply errorStatus errorInfo).status = errorStatus) ∧
    (400 ≤ (notificationFailureReply errorStatus errorInfo).status ∧
      (notificationFailureReply errorStatus errorInfo).status < 600) ∧
    (notificationFailureReply errorStatus errorInfo).body = some errorInfo :=
  failureReply_form errorStatus errorInfo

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

/-- An AMF of the set receiving an update or a notification for a resource it may no longer serve:
it handles it, or redirects with `307` to the new NF, or answers another error such as `404`. -/
@[req "REQ-29501-4.6.1.4-002" "REQ-29501-4.6.2.4-002"]
def amfHandling (handles : Bool) (handled : Reply) (newTarget : Option String) : Reply :=
  if handles then handled
  else match newTarget with
    | some u => { status := 307, location := some u }
    | none => { status := 404 }

/-- The consumer accepts notifications from any producer of the set supporting seamless changes. -/
@[req "REQ-29501-4.6.1.4-003"]
def acceptsNotificationFrom (producerSet : List Nat) (source : Nat) : Bool := producerSet.contains source

end FiveGLean.TS29501
