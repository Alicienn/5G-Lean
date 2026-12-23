/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Types

/-!
# TS 29.222: state of the CAPIF core function and event delivery

The procedures of clause 5 are state transformers on `Ccf`. What the specification leaves to
operator policy or to TS 33.122 is a field of `Cfg`. Every notification that the CAPIF core
function sends is appended to `Ccf.outbox`.
-/

namespace FiveGLean.TS29222

/-- An error response: the status code and, where a table defines one, the cause. -/
structure Err where
  status : Nat
  cause : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- What an operator decides. -/
structure Cfg where
  /-- Identifier of this CAPIF core function. -/
  ccfId : Id
  /-- Whether the API publishing function may publish the API. -/
  mayPublish : Id → ServiceAPIDescription → Bool
  /-- Whether the consumer may discover service APIs. -/
  mayDiscover : Id → Bool
  /-- Discovery policy: whether the API is shown to the consumer. -/
  visible : Id → ServiceAPIDescription → Bool
  /-- Whether the CCF can decide an onboarding request without the administrator. -/
  automatic : APIInvokerEnrolmentDetails → Bool
  /-- Whether the onboarding or update request is authorized (TS 33.122). -/
  mayOnboard : APIInvokerEnrolmentDetails → Bool
  /-- Whether the invoker may use the API: the allowed API list is derived from it. -/
  allows : Id → String → Bool
  /-- The security method chosen for an interface that supports the given methods
  (TS 33.122). -/
  choose : SecurityInformation → List SecurityMethod → Option SecurityMethod
  /-- Whether the API is published with topology hiding. -/
  hides : ServiceAPIDescription → Bool
  /-- AEF that stands for the hidden ones. -/
  hidingAef : Id
  /-- Lifetime of an access token in seconds. -/
  tokenLifetime : Nat

/-- An API provider domain and its functions, each with the identifier the CCF assigned. -/
structure Provider where
  apiProvDomId : Id
  funcs : List (Id × ApiProviderFuncRole)
  deriving DecidableEq, Repr

/-- A published service API resource. -/
structure PublishedApi where
  apfId : Id
  apiId : Id
  api : ServiceAPIDescription
  deriving DecidableEq, Repr

/-- An onboarded API invoker. -/
structure Invoker where
  apiInvokerId : Id
  details : APIInvokerEnrolmentDetails
  /-- Names of the service APIs of the allowed API list. -/
  allowed : List String
  deriving DecidableEq, Repr

/-- An onboarding or update request that waits for the CAPIF administrator. -/
structure PendingRequest where
  handle : Id
  /-- The invoker to update; `none` for a new onboarding. -/
  target : Option Id
  details : APIInvokerEnrolmentDetails
  deriving DecidableEq, Repr

/-- A security context: the resource under `trustedInvokers/{apiInvokerId}`. -/
structure Context where
  apiInvokerId : Id
  security : ServiceSecurity
  /-- APIs whose authorization has been revoked. -/
  revoked : List Id := []
  deriving DecidableEq, Repr

/-- An access token that the CCF issued. -/
structure Token where
  apiInvokerId : Id
  /-- Granted (AEF, API identifier) pairs. -/
  grants : List (Id × Id)
  expiresAt : Time
  deriving DecidableEq, Repr

/-- An event subscription resource. -/
structure Subscription where
  subscriberId : Id
  subscriptionId : Id
  body : EventSubscription
  deriving DecidableEq, Repr

/-- What an event is about. -/
structure Facts where
  apiIds : List Id := []
  apiInvokerIds : List Id := []
  aefIds : List Id := []
  /-- The information that an event can carry in its detail. -/
  serviceAPIDescriptions : List ServiceAPIDescription := []
  apiTopoHide : Option TopologyHiding := none
  accCtrlPolList : Option AccessControlPolicyListExt := none
  invocationLogs : List InvocationLog := []
  onboardingCriteria : List OnboardingCriteria := []
  onboardedCount : List ApiInvokerCount := []
  discoveryCount : List DiscoveryCount := []
  deriving DecidableEq, Repr

/-- A message that the CCF sends. -/
inductive Notification
  /-- `EventNotification` to the destination of a subscription. -/
  | event (subscriptionId : Id) (destination : String) (event : CAPIFEvent) (facts : Facts)
  /-- `OnboardingNotification`. -/
  | onboarding (destination : String) (body : OnboardingNotification)
  /-- `SecurityNotification` to the API invoker. -/
  | security (destination : String) (body : SecurityNotification)
  /-- Revocation request to an API exposing function. -/
  | aefRevoke (aefId : Id) (apiInvokerId : Id) (apiIds : List Id)
  deriving DecidableEq, Repr

/-- State of a CAPIF core function. -/
structure Ccf where
  providers : List Provider := []
  published : List PublishedApi := []
  invokers : List Invoker := []
  /-- Onboarding and update requests that wait for the administrator. -/
  pending : List PendingRequest := []
  security : List Context := []
  tokens : List Token := []
  subs : List Subscription := []
  logs : List InvocationLog := []
  /-- Access control policy entries, keyed by service API identifier. -/
  policies : List (Id × ApiInvokerPolicy) := []
  outbox : List Notification := []
  /-- Stored API topology hiding information. -/
  hidden : List TopologyHiding := []
  /-- Next identifier that the CCF assigns. -/
  next : Id := 0

variable (s : Ccf)

/-- Whether an identifier is a registered function of the given role. -/
def Ccf.hasRole (f : Id) (r : ApiProviderFuncRole) : Bool :=
  s.providers.any fun p => p.funcs.any fun x => x.1 == f && x.2 == r

/-- Whether an API invoker is onboarded. -/
def Ccf.onboarded (i : Id) : Bool := s.invokers.any (·.apiInvokerId == i)

/-- The published service API with the identifier. -/
def Ccf.findApi (apiId : Id) : Option PublishedApi := s.published.find? (·.apiId == apiId)

/-- The security context of an API invoker. -/
def Ccf.context (i : Id) : Option Context := s.security.find? (·.apiInvokerId == i)

/-! ## Event delivery -/

/-- Whether a filter list, empty meaning "no restriction", accepts the identifiers. -/
def accepts (filter facts : List Id) : Bool :=
  filter.isEmpty || facts.any filter.contains

/-- Whether an event filter accepts the facts of an event. -/
def CAPIFEventFilter.matches (f : CAPIFEventFilter) (x : Facts) : Bool :=
  accepts f.apiIds x.apiIds && accepts f.apiInvokerIds x.apiInvokerIds &&
    accepts f.aefIds x.aefIds

/-- Whether a subscription asks for the event. The n-th filter belongs to the n-th event; an
event without filter entry, or with an empty one, is not restricted. -/
@[req "REQ-29222-8.3.4.2.2-001" "REQ-29222-8.3.4.2.2-002" "REQ-29222-8.3.4.2.8-001"
  "REQ-29222-8.3.4.2.8-002"]
def EventSubscription.wants (e : EventSubscription) (ev : CAPIFEvent) (x : Facts) : Bool :=
  (List.range e.events.length).any fun n =>
    e.events[n]? == some ev && (e.eventFilters[n]?.getD {}).matches x

/-- The notifications of one event: one for each subscription that asks for it. -/
def Ccf.notices (ev : CAPIFEvent) (x : Facts) : List Notification :=
  (s.subs.filter fun sub => sub.body.wants ev x).map fun sub =>
    .event sub.subscriptionId sub.body.notificationDestination ev x

/-- Sends the event only to the subscriptions of one consumer: the topology hiding events go to
the exposing function that is responsible for the hiding. -/
def Ccf.emitTo (who : Id) (ev : CAPIFEvent) (x : Facts) : Ccf :=
  { s with outbox := s.outbox ++
      ((s.subs.filter fun sub => sub.subscriberId == who && sub.body.wants ev x).map fun sub =>
        .event sub.subscriptionId sub.body.notificationDestination ev x) }

/-- Sends the notifications of one event. -/
def Ccf.emit (ev : CAPIFEvent) (x : Facts) : Ccf :=
  { s with outbox := s.outbox ++ s.notices ev x }

/-- A notification of an event is only ever sent for a subscription that asks for it, to its
notification destination. -/
theorem Ccf.mem_notices (ev : CAPIFEvent) (x : Facts) (n : Notification)
    (h : n ∈ s.notices ev x) :
    ∃ sub ∈ s.subs, sub.body.wants ev x = true ∧
      n = .event sub.subscriptionId sub.body.notificationDestination ev x := by
  obtain ⟨sub, hm, rfl⟩ := List.mem_map.mp h
  have hf := List.mem_filter.mp hm
  exact ⟨sub, hf.1, hf.2, rfl⟩

@[simp] theorem Ccf.emitTo_next (who : Id) (ev : CAPIFEvent) (x : Facts) :
    (s.emitTo who ev x).next = s.next := rfl
@[simp] theorem Ccf.emitTo_published (who : Id) (ev : CAPIFEvent) (x : Facts) :
    (s.emitTo who ev x).published = s.published := rfl

@[simp] theorem Ccf.emit_next (ev : CAPIFEvent) (x : Facts) : (s.emit ev x).next = s.next := rfl
@[simp] theorem Ccf.emit_invokers (ev : CAPIFEvent) (x : Facts) :
    (s.emit ev x).invokers = s.invokers := rfl
@[simp] theorem Ccf.emit_security (ev : CAPIFEvent) (x : Facts) :
    (s.emit ev x).security = s.security := rfl
@[simp] theorem Ccf.emit_tokens (ev : CAPIFEvent) (x : Facts) :
    (s.emit ev x).tokens = s.tokens := rfl
@[simp] theorem Ccf.emit_published (ev : CAPIFEvent) (x : Facts) :
    (s.emit ev x).published = s.published := rfl
@[simp] theorem Ccf.emit_providers (ev : CAPIFEvent) (x : Facts) :
    (s.emit ev x).providers = s.providers := rfl
@[simp] theorem Ccf.emit_pending (ev : CAPIFEvent) (x : Facts) :
    (s.emit ev x).pending = s.pending := rfl
@[simp] theorem Ccf.emit_subs (ev : CAPIFEvent) (x : Facts) : (s.emit ev x).subs = s.subs := rfl

end FiveGLean.TS29222
