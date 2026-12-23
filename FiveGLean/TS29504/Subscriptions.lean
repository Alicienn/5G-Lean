/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29504.DataRepository
import FiveGLean.TS29501.Subscription

/-!
# TS 29.504 clauses 5.2.2.6 to 5.2.2.9 and 6.1.5: subscriptions and notifications

Subscriptions to data changes, their expiry, the stateless UDM variant, data change notifications
and data restoration notifications. Time is a natural number.
-/

namespace FiveGLean.TS29504

open FiveGLean.Spec
open FiveGLean.TS29501 (Method validCallbackUri subscriptionActive confirmedExpiryOk)

/-! ## Expiry chosen by the UDR -/

/-- The latest time in `(now, upper]` that no other subscription has been given. -/
def latestFree (now : Nat) (used : List Nat) : Nat → Option Nat
  | 0 => none
  | u + 1 => if u + 1 ≤ now then none
             else if used.contains (u + 1) then latestFree now used u else some (u + 1)

/-- The expiry time the UDR confirms: from the suggestion and the operator limit, never the same as
another subscription. `none` means unlimited (no suggestion and no operator limit). -/
@[req "REQ-29504-5.2.2.6.2-005" "REQ-29504-5.2.2.6.2-009" "REQ-29504-5.2.2.6.3-007"
  "REQ-29504-5.2.2.6.3-011"]
def confirmExpiry (now : Nat) (suggested operatorLimit : Option Nat) (used : List Nat) :
    Option Nat :=
  match suggested, operatorLimit with
  | none, none => none
  | some s, none => latestFree now used s
  | none, some m => latestFree now used m
  | some s, some m => latestFree now used (min s m)

/-- The chosen time is a future timestamp, at most the bound, and not already used. -/
theorem latestFree_spec (now : Nat) (used : List Nat) (u x : Nat)
    (h : latestFree now used u = some x) : now < x ∧ x ≤ u ∧ used.contains x = false := by
  induction u with
  | zero => simp [latestFree] at h
  | succ n ih =>
    unfold latestFree at h
    split at h
    · simp at h
    · split at h
      · obtain ⟨a, b, c⟩ := ih h
        exact ⟨a, Nat.le_succ_of_le b, c⟩
      · rename_i h1 h2
        obtain rfl := Option.some.inj h
        exact ⟨by omega, Nat.le_refl _, by simpa using h2⟩

/-- A confirmed expiry never exceeds the suggested one, and lies in the future. -/
@[req "REQ-29504-5.2.2.6.2-006" "REQ-29504-5.2.2.6.3-008"]
theorem confirmed_within_suggestion (now s : Nat) (limit : Option Nat) (used : List Nat) (x : Nat)
    (h : confirmExpiry now (some s) limit used = some x) : now < x ∧ x ≤ s := by
  cases limit with
  | none => obtain ⟨a, b, _⟩ := latestFree_spec _ _ _ _ h; exact ⟨a, b⟩
  | some m =>
    obtain ⟨a, b, _⟩ := latestFree_spec _ _ _ _ h
    exact ⟨a, Nat.le_trans b (Nat.min_le_left _ _)⟩

/-- Two subscriptions do not get the same expiry time. -/
theorem confirmed_fresh (now : Nat) (s m : Option Nat) (used : List Nat) (x : Nat)
    (h : confirmExpiry now s m used = some x) : used.contains x = false := by
  cases s <;> cases m <;> simp [confirmExpiry] at h <;>
    exact (latestFree_spec _ _ _ _ h).2.2

/-! ## Subscription to data changes (5.2.2.6) -/

/-- A monitored resource URI as received: the part before the API (scheme and authority, possibly
rewritten by an SCP; `none` for a relative reference) and the path below the API root. -/
structure MonitoredUri where
  base : Option String := none
  path : List String
  deriving DecidableEq, Repr

/-- The UDR handles only the relative path part and ignores the base URI. -/
@[req "REQ-29504-5.2.2.6.2-002" "REQ-29504-5.2.2.6.2-003"]
def MonitoredUri.handled (u : MonitoredUri) : List String := u.path

/-- The base URI part has no influence on what is monitored. -/
theorem base_ignored (a b : Option String) (p : List String) :
    MonitoredUri.handled ⟨a, p⟩ = MonitoredUri.handled ⟨b, p⟩ := rfl

/-- The body of a subscribe request and of the created subscription. -/
structure SubData where
  callbackReference : String
  /-- Callback of the NF that first triggered the subscription (stateless UDM). -/
  originalCallbackReference : Option String := none
  monitored : List MonitoredUri := []
  expiry : Option Nat := none
  immediateReport : Bool := false
  supportedFeatures : List String := []
  deriving DecidableEq, Repr

/-- A subscription held by the UDR. Its URI is a child of the data set resource:
`/<data-set>/subs-to-notif/{subsId}`. -/
structure Subscription where
  dataSet : DataSet
  id : Nat
  data : SubData
  deriving DecidableEq, Repr

/-- The subscription resource: a child of the data set, identified at the sub-level. -/
@[req "REQ-29504-5.2.2.1-002" "REQ-29504-5.2.2.1-003" "REQ-29504-5.2.2.6.2-004"
  "REQ-29504-5.2.2.6.3-006"]
def Subscription.uri (s : Subscription) : ResourceId := ⟨s.dataSet, ["subs-to-notif", toString s.id]⟩

/-- The subscription store. -/
structure Subs where
  list : List Subscription := []
  nextId : Nat := 1
  deriving Repr

/-- The reply to a subscribe request. -/
structure SubscribeResponse where
  status : Nat
  cause : Option String := none
  location : Option ResourceId := none
  subscription : Option SubData := none
  /-- Representations of the monitored resources (immediate report). -/
  report : List Record := []
  deriving Repr

/-- What the data sets currently hold under the monitored paths. -/
def immediateReportOf (store : Store) (ds : DataSet) (mon : List MonitoredUri) : List Record :=
  mon.filterMap fun u => (store.find ⟨ds, u.handled⟩).map (·.data)

/-- Subscribe: the UDR allocates the identifier, confirms an expiry, keeps the supported features
it shares with the consumer and returns `201 Created` with the `Location`. With the
`ImmediateReport` flag the monitored representations are returned in the response. -/
@[req "REQ-29504-5.2.2.6.2-001" "REQ-29504-6.1.8-004" "REQ-29504-6.1.8-005"
  "REQ-29504-5.2.2.6.3-005"]
def subscribe (store : Store) (subs : Subs) (now : Nat) (limit : Option Nat)
    (udrFeatures : List String) (ds : DataSet) (d : SubData) : Subs × SubscribeResponse :=
  if !validCallbackUri d.callbackReference then
    (subs, { status := 400, cause := some "MANDATORY_IE_INCORRECT" })
  else
    let used := subs.list.filterMap (·.data.expiry)
    let d' := { d with expiry := confirmExpiry now d.expiry limit used,
                       supportedFeatures := d.supportedFeatures.filter (udrFeatures.contains ·) }
    let s : Subscription := ⟨ds, subs.nextId, d'⟩
    ({ list := s :: subs.list, nextId := subs.nextId + 1 },
      { status := 201, location := some s.uri, subscription := some d',
        report := if d.immediateReport then immediateReportOf store ds d.monitored else [] })

/-- The body a stateless UDM sends: what triggers the notification, its callback on the FQDN of the
UDM set and the original callback of the NF behind the subscription. -/
@[req "REQ-29504-5.2.2.6.3-001" "REQ-29504-5.2.2.6.3-002" "REQ-29504-5.2.2.6.3-003"
  "REQ-29504-5.2.2.6.3-004"]
def statelessSubData (udmSetFqdn path originalCallback : String) (monitored : List MonitoredUri) :
    SubData :=
  { callbackReference := "https://" ++ udmSetFqdn ++ "/" ++ path,
    originalCallbackReference := some originalCallback, monitored }

/-- Updating a subscription (for example to extend its lifetime) with PUT or PATCH: the new expiry
is confirmed again. -/
@[req "REQ-29504-5.2.2.6.2-010" "REQ-29504-5.2.2.6.3-012"]
def update (subs : Subs) (now : Nat) (limit : Option Nat) (m : Method) (id : Nat)
    (suggested : Option Nat) : Subs × Nat :=
  if m != .put && m != .patch then (subs, 405)
  else if subs.list.all (·.id != id) then (subs, 404)
  else
    let used := (subs.list.filter (·.id != id)).filterMap (·.data.expiry)
    ({ subs with list := subs.list.map fun s =>
        if s.id == id then { s with data.expiry := confirmExpiry now suggested limit used } else s },
      204)

/-- Once expired, a consumer that still wants notifications has to subscribe again: the UDR no
longer serves the subscription. -/
@[req "REQ-29504-5.2.2.6.2-008" "REQ-29504-5.2.2.6.3-010"]
def Subscription.live (s : Subscription) (now : Nat) : Bool := subscriptionActive now s.data.expiry

/-- When the request suggests an expiry, the response of `subscribe` carries a confirmed one as
long as a future time is free. -/
@[req "REQ-29504-5.2.2.6.2-007" "REQ-29504-5.2.2.6.3-009"]
theorem suggested_is_confirmed (now s : Nat) (h : now < s) :
    (confirmExpiry now (some s) none []).isSome = true := by
  cases s with
  | zero => omega
  | succ n =>
    have : ¬ n + 1 ≤ now := by omega
    simp [confirmExpiry, latestFree, this]

/-- Unsubscribe: DELETE on the subscription URI given at creation, answered `204 No Content`. -/
def unsubscribe (subs : Subs) (uri : ResourceId) : Subs × Nat :=
  if subs.list.any (·.uri == uri) then
    ({ subs with list := subs.list.filter (·.uri != uri) }, 204)
  else (subs, 404)

/-! ## Permanent subscription data (5.2.2.6.1) -/

/-- How subscription data changes. Permanent data (sub-resources of `ProvisionedData`) only by
provisioning at the UDR. -/
inductive ChangeOrigin where
  | provisioning | service
  deriving DecidableEq, Repr

@[req "REQ-29504-5.2.2.6.1-001"]
def changeAllowed (permanent : Bool) (origin : ChangeOrigin) : Bool :=
  !permanent || origin == .provisioning

/-- A UDM known through NRF discovery, with the callback URI the NRF returned. -/
structure DiscoveredUdm where
  instanceId : String
  callback : String
  available : Bool
  deriving Repr

/-- When provisioning changes permanent data that a serving node must learn about, the UDR picks
one suitable and available UDM and notifies it on the callback URI from discovery. -/
@[req "REQ-29504-5.2.2.6.1-002"]
def udmToNotify (servingNodes : List String) (udms : List DiscoveredUdm) : Option String :=
  if servingNodes.isEmpty then none else (udms.find? (·.available)).map (·.callback)

/-! ## Data change notification (5.2.2.8 and 6.1.5.2) -/

/-- A change of an attribute. Arrays are sent whole; if every element is removed the original array
is given in `origValue`. -/
structure ChangeItem where
  path : String
  newValue : List String
  origValue : Option (List String) := none
  deriving DecidableEq, Repr

/-- The representation of a changed array attribute. -/
@[req "REQ-29504-5.2.2.8.3-002" "REQ-29504-5.2.2.8.3-003"]
def arrayChange (name : String) (old new : List String) : ChangeItem :=
  { path := name, newValue := new,
    origValue := if new.isEmpty && !old.isEmpty then some old else none }

/-- An emptied array is never sent without its original content. -/
theorem emptied_array_keeps_original (a : String) (x : String) (old : List String) :
    (arrayChange a (x :: old) []).origValue = some (x :: old) := rfl

/-- A data change notification: POST on the callback URI with the changed data and, for a stateless
UDM, the original callback URI. -/
structure Notification where
  method : Method
  uri : String
  originalCallbackReference : Option String
  changed : List ResourceId
  deriving DecidableEq, Repr

/-- Whether a monitored path covers a resource. -/
def covers (mon : List MonitoredUri) (r : ResourceId) : Bool :=
  mon.any fun u => u.handled.isPrefixOf r.path

/-- The notifications of a change: one per live subscription that monitors the resource. -/
@[req "REQ-29504-6.1.5.2-001" "REQ-29504-6.1.5.2-002" "REQ-29504-5.2.2.8.3-001"]
def notifications (subs : Subs) (now : Nat) (changed : ResourceId) : List Notification :=
  (subs.list.filter fun s =>
      s.live now && s.dataSet == changed.dataSet && covers s.data.monitored changed).map fun s =>
    ⟨.post, s.data.callbackReference, s.data.originalCallbackReference, [changed]⟩

/-- Only subscribers to the data set are notified, and always with POST. -/
theorem notifications_post (subs : Subs) (now : Nat) (r : ResourceId) (n : Notification)
    (h : n ∈ notifications subs now r) : n.method = .post := by
  simp only [notifications, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- The notification mechanisms of the data sets. -/
@[req "REQ-29504-6.1.5.1-001"]
def notifiableDataSets : List DataSet := [.subscription, .policy, .exposure, .application, .aiot]

/-! ## Data restoration (5.2.2.9 and 6.1.5.3) -/

/-- Data restoration notification: attributes of `DataRestorationNotification`. -/
structure RestorationData where
  supiRanges : List (String × String) := []
  udrRediscoveryInd : Bool := false
  noResynchronizationRequired : Option Bool := none
  recoveryTime : Option Nat := none
  deriving DecidableEq, Repr

/-- `noResynchronizationRequired` only comes with `udrRediscoveryInd` set to true. -/
@[req "REQ-29504-6.1.5.3-010"]
def restorationDataOk (d : RestorationData) : Bool :=
  d.noResynchronizationRequired.isNone || d.udrRediscoveryInd

/-- Consumers the UDR has seen, with their default subscription on restoration. -/
structure RestorationSubs where
  subscribed : List String := []
  deriving Repr

/-- On the first access of an NF, identified by the instance ID in `3gpp-Sbi-NF-Peer-Info`, the UDR
may create a default subscription on data restoration (implicit subscription). -/
@[req "REQ-29504-5.2.2.9.2-001" "REQ-29504-5.2.2.9.2-002"]
def onAccess (createDefault : Bool) (s : RestorationSubs) (peerInstanceId : String) :
    RestorationSubs :=
  if createDefault && !s.subscribed.contains peerInstanceId then
    ⟨peerInstanceId :: s.subscribed⟩ else s

/-- Accessing again creates nothing new. -/
theorem onAccess_idempotent (s : RestorationSubs) (p : String) :
    onAccess true (onAccess true s p) p = onAccess true s p := by
  by_cases h : p ∈ s.subscribed <;> simp [onAccess, h]

/-- A restoration notification is a POST on the callback URI discovered from the NRF. -/
@[req "REQ-29504-6.1.5.3-001"]
def restorationNotification (discoveredCallback : String) (d : RestorationData) :
    Method × String × RestorationData := (.post, discoveredCallback, d)

/-- A redirection of a restoration notification (307 or 308). -/
structure Redirect where
  status : Nat
  location : String
  deriving Repr

/-- A redirected notification response: a `Location` with a different URI, an alternative instance
of the same NF or NF set; between SCPs it may repeat the URI or point to the consumer. -/
@[req "REQ-29504-6.1.5.3-003" "REQ-29504-6.1.5.3-004" "REQ-29504-6.1.5.3-006"
  "REQ-29504-6.1.5.3-007"]
def redirectOk (current : String) (betweenScps : Bool) (alternatives : List String)
    (r : Redirect) : Bool :=
  (r.status == 307 || r.status == 308) &&
  (betweenScps || (r.location != current && alternatives.contains r.location))

/-- Between SCPs the `Location` is the same URI or another one towards the consumer. -/
@[req "REQ-29504-6.1.5.3-005" "REQ-29504-6.1.5.3-008"]
def scpRedirectLocationOk (current consumerEndpoint location : String) : Bool :=
  location == current || location == consumerEndpoint

/-- Response of the consumer to a restoration notification: empty body on success, and the
application errors of the response table. -/
@[req "REQ-29504-6.1.5.3-002" "REQ-29504-6.1.5.3-009"]
def restorationReplyOk (status : Nat) (body : Option String) (cause : Option String) : Bool :=
  (status == 204 && body.isNone) || (status == 404 && cause == some "CONTEXT_NOT_FOUND")

/-- A missing context is answered with `404` and `CONTEXT_NOT_FOUND`. -/
@[req "REQ-29504-6.1.5.3-011"]
theorem restorationReplyOk_contextNotFound (body : Option String) :
    restorationReplyOk 404 body (some "CONTEXT_NOT_FOUND") = true := by
  simp [restorationReplyOk]

end FiveGLean.TS29504
