/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Subscriptions
import FiveGLean.TS29501.Methods

/-!
# TS 29.505 clauses 5.3 and 5.4.2.6: notifications of the UDR

Data change, data removal and stale check notifications: which URI is called, what the
`DataChangeNotify` holds, and what the UE context resources send.
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29501 (Method)

/-! ## The notifications -/

/-- The kinds of notification of the UDR to the NF service consumers that subscribed, explicitly
or implicitly. -/
@[req "REQ-29505-5.3.1-001"]
inductive NotificationKind where
  | dataChange | dataRemoval | staleCheck
  deriving DecidableEq, Repr

/-- How the consumer subscribed. -/
inductive SubscriptionKind where
  /-- A resource under `subs-to-notif`, created by the consumer. -/
  | explicit
  /-- Implied by a registration of the UDM. -/
  | implicit
  deriving DecidableEq, Repr

/-- Every notification of the UDR is a `POST`. -/
@[req "REQ-29505-5.3.2-001" "REQ-29505-5.3.3-001" "REQ-29505-5.3.4-001"]
def NotificationKind.method (_ : NotificationKind) : Method := .post

/-- The success answer to a notification is `204 No Content`. -/
@[req "REQ-29505-5.3.2-006" "REQ-29505-5.3.3-006" "REQ-29505-5.3.4-003"]
def NotificationKind.successStatus (_ : NotificationKind) : Nat := 204

/-- What the UDR knows about where the UDM wants to be notified. -/
structure UdmCallbacks where
  /-- Given in the explicit subscription. -/
  subscriptionUri : Option String := none
  /-- Configured in the UDR. -/
  configured : Option String := none
  /-- Default notification URI registered by the UDM in the NRF, at NF profile level. -/
  nrfDefault : Option String := none
  deriving DecidableEq, Repr

/-- The URI called: the one of an explicit subscription; for an implicit one the configured URI,
else the default one of the NRF profile. -/
@[req "REQ-29505-5.3.2-002" "REQ-29505-5.3.2-003"]
def notificationUri (k : SubscriptionKind) (c : UdmCallbacks) : Option String :=
  match k with
  | .explicit => c.subscriptionUri
  | .implicit => c.configured.or c.nrfDefault

/-- The data removal notification uses the configured or the NRF default URI. -/
@[req "REQ-29505-5.3.3-002"]
def removalUri (c : UdmCallbacks) : Option String := notificationUri .implicit c

/-- The NF profile of a UDM: the default notification URI and, per service, others. -/
structure UdmProfile where
  defaultNotificationUri : Option String := none
  perServiceNotificationUris : List String := []
  deriving DecidableEq, Repr

/-- A UDM that uses implicit subscriptions registers one default URI for the whole NF profile,
none per service. -/
@[req "REQ-29505-5.3.2-004" "REQ-29505-5.3.3-003"]
def UdmProfile.implicitOk (p : UdmProfile) : Bool :=
  p.defaultNotificationUri.isSome && p.perServiceNotificationUris.isEmpty

/-- A UDM that registered correctly can always be reached by an implicit notification. -/
theorem notificationUri_implicit_some (p : UdmProfile) (conf : Option String)
    (h : p.implicitOk = true) :
    (notificationUri .implicit
      { configured := conf, nrfDefault := p.defaultNotificationUri }).isSome = true := by
  simp only [UdmProfile.implicitOk, Bool.and_eq_true] at h
  cases conf <;> simp [notificationUri, h.1]

/-! ## `DataChangeNotify` (clause 5.4.2.6) -/

/-- The changes of one resource. -/
structure Change where
  resource : List String
  removed : Bool := false
  deriving DecidableEq

/-- `DataChangeNotify`. -/
structure DataChangeNotify where
  originalCallbackReference : List String := []
  ueId : Option String := none
  notifyItems : List Change := []
  sdmSubscription : Option SdmEntry := none
  additionalSdmSubscriptions : List SdmEntry := []
  subscriptionDataSubscriptions : List DataSubscription := []
  additionalData : List (String × String) := []
  deriving DecidableEq

/-- The SDM subscriptions of the matching subscriptions, without repetition. -/
def sdmOf (subs : List DataSubscription) : List SdmEntry :=
  (subs.filterMap (·.sdmSubscription)).eraseDups

/-- The notification of changes to the matching subscriptions. The original callbacks are those
of the NFs behind the subscriptions of the UDM; the `ueId` is that of the subscriptions. With
`listSubscriptions`, the subscriptions are conveyed and the single `sdmSubscription` is left out,
else the first SDM subscription goes in `sdmSubscription` and the others in the additional
ones. -/
@[req "REQ-29505-5.4.2.6-001" "REQ-29505-5.4.2.6-002" "REQ-29505-5.4.2.6-003"
  "REQ-29505-5.4.2.6-004"]
def dataChangeNotify (listSubscriptions : Bool) (subs : List DataSubscription)
    (changes : List Change) : DataChangeNotify :=
  let sdm := sdmOf subs
  { originalCallbackReference := (subs.filterMap (·.originalCallbackReference)).eraseDups
    ueId := subs.findSome? (·.ueId)
    notifyItems := changes
    sdmSubscription := if listSubscriptions then none else sdm.head?
    additionalSdmSubscriptions := if listSubscriptions then sdm else sdm.tail
    subscriptionDataSubscriptions := if listSubscriptions then subs else [] }

/-- The `sdmSubscription` attribute is absent when the subscriptions are conveyed. -/
theorem sdm_omitted (subs : List DataSubscription) (c : List Change) :
    (dataChangeNotify true subs c).sdmSubscription = none := rfl

/-- Every original callback of a subscription is in the notification. -/
theorem original_present (b : Bool) (subs : List DataSubscription) (c : List Change)
    (s : DataSubscription) (hs : s ∈ subs) (u : String)
    (h : s.originalCallbackReference = some u) :
    u ∈ (dataChangeNotify b subs c).originalCallbackReference := by
  simp only [dataChangeNotify, List.mem_eraseDups, List.mem_filterMap]
  exact ⟨s, hs, h⟩

/-- Together, `sdmSubscription` and the additional ones hold every SDM subscription. -/
theorem sdm_complete (subs : List DataSubscription) (c : List Change) (e : SdmEntry)
    (he : e ∈ sdmOf subs) :
    some e = (dataChangeNotify false subs c).sdmSubscription ∨
      e ∈ (dataChangeNotify false subs c).additionalSdmSubscriptions := by
  simp only [dataChangeNotify, Bool.false_eq_true, ite_false]
  cases h : sdmOf subs with
  | nil => simp [h] at he
  | cons a t =>
    rw [h] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr he

/-- When the notification for a monitored resource is sent, the representations of the
additional data references of the subscriptions may go in `additionalData`, keyed by their URI. -/
@[req "REQ-29505-5.4.2.5-017"]
def withAdditionalData (current : String → Option String) (subs : List DataSubscription)
    (n : DataChangeNotify) : DataChangeNotify :=
  let refs := (subs.flatMap (·.additionalDataRefs)).eraseDups
  { n with additionalData := refs.filterMap fun u => (current u).map (u, ·) }

/-- With two or more SDM subscriptions, the additional ones are present. -/
@[req "REQ-29505-5.4.2.6-005"]
theorem additional_present (subs : List DataSubscription) (c : List Change)
    (h : 2 ≤ (sdmOf subs).length) :
    (dataChangeNotify false subs c).additionalSdmSubscriptions ≠ [] := by
  simp only [dataChangeNotify, Bool.false_eq_true, ite_false]
  intro e
  have := congrArg List.length e
  simp at this
  omega

/-- A notification as sent. -/
structure Request where
  method : Method
  uri : String
  body : DataChangeNotify

/-- The notification request of the `callback` clause of the OpenAPI file, for explicit and
implicit subscriptions alike. -/
@[req "REQ-29505-5.3.2-005" "REQ-29505-5.3.3-004"]
def notificationRequest (uri : String) (body : DataChangeNotify) : Request := ⟨.post, uri, body⟩

/-! ## Data removal (clause 5.3.3) -/

/-- The resources whose removal a data removal notification announces. -/
def removalResources : List (List String) :=
  [["context-data", "amf-3gpp-access"], ["context-data", "amf-non-3gpp-access"]]

/-- A data removal notification: the items say that AMF registrations were deleted. -/
@[req "REQ-29505-5.3.3-005"]
def removalNotify (removed : List (List String)) : DataChangeNotify :=
  { notifyItems := (removed.filter (removalResources.contains ·)).map fun r => ⟨r, true⟩ }

/-- Each item of a removal notification is the deletion of an AMF registration. -/
theorem removalNotify_items (l : List (List String)) (i : Change)
    (h : i ∈ (removalNotify l).notifyItems) : i.removed = true ∧ i.resource ∈ removalResources := by
  simp only [removalNotify, List.mem_map, List.mem_filter] at h
  obtain ⟨r, ⟨_, hr⟩, rfl⟩ := h
  exact ⟨rfl, by simpa using hr⟩

/-! ## Collections and stores (clause 5.3.2, table 5.3.2-4) -/

/-- A notification about a collection or a store carries the whole current value, not a
difference: here the current entries of a map or of an array. -/
@[req "REQ-29505-5.3.2-007" "REQ-29505-5.3.2-008" "REQ-29505-5.3.2-009"
  "REQ-29505-5.3.2-010"]
def completeReplacement {α : Type} (_old new : List α) : List α := new

theorem completeReplacement_current {α : Type} (old new : List α) :
    completeReplacement old new = new := rfl

/-! ## Stale checks (clause 5.3.4) -/

/-- An SMF registration with the last time the UDR saw it confirmed. -/
structure SmfSeen where
  pduSessionId : Nat
  lastSeen : Nat
  deriving DecidableEq, Repr

/-- A time based mechanism: the registrations not confirmed for more than `maxAge` are suspected
to be stale. -/
@[req "REQ-29505-5.3.4-002"]
def staleRegistrations (now maxAge : Nat) (l : List SmfSeen) : List SmfSeen :=
  l.filter fun r => r.lastSeen + maxAge < now

/-- A registration confirmed now is never suspected. -/
theorem fresh_not_stale (now maxAge : Nat) (l : List SmfSeen) (r : SmfSeen)
    (h : r.lastSeen = now) : r ∉ staleRegistrations now maxAge l := by
  intro hm
  simp only [staleRegistrations, List.mem_filter, decide_eq_true_eq] at hm
  omega

end FiveGLean.TS29505
