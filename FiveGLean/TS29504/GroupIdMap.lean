/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29504.Protocol
import FiveGLean.TS29504.Subscriptions

/-!
# TS 29.504 clauses 5.3 and 6.2: the Nudr_GroupIDmap service

Which NF Group serves a subscriber, which Routing Indicators an NF Group serves, subscriptions to
changes of the mapping and their notifications.
-/

namespace FiveGLean.TS29504.GroupIdMap

open FiveGLean.Spec
open FiveGLean.TS29501 (Method)

/-! ## API, protocol and security (6.2.1, 6.2.2, 6.2.8, 6.2.9) -/

/-- The API: `nudr-group-id-map`, version `v1`, at `{apiRoot}`. -/
@[req "REQ-29504-6.2.1-001" "REQ-29504-6.2.1-002"]
def api : ApiId := ⟨"nudr-group-id-map", "v1"⟩

/-- HTTP/2 over TCP, as for the other services of TS 29.500. -/
@[req "REQ-29504-6.2.2.1-001" "REQ-29504-6.2.2.1-002" "REQ-29504-6.2.2.2.1-001"]
def httpVersion : Nat := FiveGLean.TS29504.httpVersion

/-- Bodies follow the OpenAPI definition of Annex A.3. -/
@[req "REQ-29504-6.2.2.1-003" "REQ-29504-A.3-001"]
def openApiAnnex : String := "A.3"

/-- The content types of this service (no JSON merge patch). -/
@[req "REQ-29504-6.2.2.2.2-001" "REQ-29504-6.2.2.2.2-002" "REQ-29504-6.2.2.2.2-003"
  "REQ-29504-6.2.2.2.2-005"]
def contentTypes : List ContentType := [.json, .problemJson, .jsonPatch]

/-- The media types signalled for them. -/
@[req "REQ-29504-6.2.2.2.2-004" "REQ-29504-6.2.2.2.2-006"]
def mediaTypes : List String := contentTypes.map ContentType.mediaType

example : mediaTypes =
    ["application/json", "application/problem+json", "application/json-patch+json"] := by decide

/-- The response headers of a cacheable representation. -/
@[req "REQ-29504-6.2.2.2.3-001" "REQ-29504-6.2.2.2.3-002" "REQ-29504-6.2.2.2.3-003"
  "REQ-29504-6.2.2.2.4-001"]
def responseHeaders (configuredMaxAge version modified : Nat) : CacheHeaders :=
  cacheHeaders configuredMaxAge version modified

/-- The `ETag` is a strong validator, sent together with `Last-Modified`. -/
@[req "REQ-29504-6.2.2.2.4-002" "REQ-29504-6.2.2.2.6-001" "REQ-29504-6.2.2.2.8-001"]
theorem responseHeaders_has_both (a v m : Nat) :
    (responseHeaders a v m).etag.isSome = true ∧
      (responseHeaders a v m).lastModified.isSome = true :=
  cacheHeaders_has_both a v m

/-- A consumer's conditional GET: `If-None-Match` with an entity tag, else `If-Modified-Since`. -/
@[req "REQ-29504-6.2.2.2.5-001" "REQ-29504-6.2.2.2.7-001" "REQ-29504-6.2.2.2.8-002"]
def conditionalGet (h : CacheHeaders) : Conditions := conditionsFor .get h

/-- The security of the API: OAuth2 with a single scope, the service name. -/
@[req "REQ-29504-6.2.8-001" "REQ-29504-6.2.8-002"]
def mayConsume (s : Security) (tokenScopes : List String) : Bool :=
  !s.oauth2 || tokenScopes.contains api.apiName

/-- Features use the negotiation of TS 29.500. -/
@[req "REQ-29504-6.2.9-001"]
def features (consumer udr : List String) : List String := negotiate consumer udr

/-! ## Resources (6.2.3) -/

/-- The variables of each resource of the API. -/
@[req "REQ-29504-6.2.3.2.2-001" "REQ-29504-6.2.3.3.2-001" "REQ-29504-6.2.3.4.2-001"
  "REQ-29504-6.2.3.5.2-001"]
def resourceVariables : List (String × List String) :=
  [("nf-group-ids", ["apiRoot", "apiVersion"]), ("routing-ids", ["apiRoot", "apiVersion"]),
   ("nf-group-ids/subscriptions", ["apiRoot", "apiVersion"]),
   ("nf-group-ids/subscriptions/{subscriptionId}", ["apiRoot", "apiVersion", "subscriptionId"])]

/-- The query parameters of an operation (name, mandatory). -/
@[req "REQ-29504-6.2.3.2.3.1-001" "REQ-29504-6.2.3.3.3.1-001" "REQ-29504-6.2.3.4.3.1-001"
  "REQ-29504-6.2.3.5.3.1-001"]
def queryParameters : String → Method → List (String × Bool)
  | "nf-group-ids", .get => [("nf-type", true), ("subscriberId", true)]
  | "routing-ids", .get => [("nf-type", true), ("nf-group-id", true)]
  | "nf-group-ids/subscriptions", .post => [("supported-features", false)]
  | "nf-group-ids/subscriptions/{subscriptionId}", .patch => [("supported-features", false)]
  | _, _ => []

/-- The request body and the response body of each operation (`none`: empty). -/
@[req "REQ-29504-6.2.3.2.3.1-002" "REQ-29504-6.2.3.3.3.1-002" "REQ-29504-6.2.3.4.3.1-002"
  "REQ-29504-6.2.3.5.3.1-002"]
def bodies : String → Method → Option String × Option String
  | "nf-group-ids", .get => (none, some "map(NfGroupId)")
  | "routing-ids", .get => (none, some "RoutingIdResult")
  | "nf-group-ids/subscriptions", .post => (some "SubscriptionData", some "SubscriptionData")
  | "nf-group-ids/subscriptions/{subscriptionId}", .get => (none, some "SubscriptionData")
  | "nf-group-ids/subscriptions/{subscriptionId}", .patch =>
    (some "array(PatchItem)", some "SubscriptionData")
  | _, _ => (none, none)

/-- The request and response structures of PATCH and DELETE on an individual subscription. -/
@[req "REQ-29504-6.2.3.5.3.2-001" "REQ-29504-6.2.3.5.3.2-002" "REQ-29504-6.2.3.5.3.3-001"
  "REQ-29504-6.2.3.5.3.3-002"]
def individualSubscriptionBodies : List (Method × Option String × Option String) :=
  [(.patch, (bodies "nf-group-ids/subscriptions/{subscriptionId}" .patch)),
   (.delete, (bodies "nf-group-ids/subscriptions/{subscriptionId}" .delete))]

/-! ## Data model (6.2.6) -/

/-- The kinds of subscription identifier of the `SubscriberId` pattern. -/
inductive IdKind where
  | imsi | nai | msisdn | extid | impi | impu | routingIndicator | other
  deriving DecidableEq, Repr

private def digitsBetween (lo hi : Nat) (s : String) : Bool :=
  lo ≤ s.length && s.length ≤ hi && s.all Char.isDigit

/-- Split a `SubscriberId` into its kind and value, following the pattern of the simple type. The
final alternative `.+` accepts any other non-empty string. -/
@[req "REQ-29504-6.2.6.3.2-001"]
def parseSubscriberId (s : String) : Option (IdKind × String) :=
  let after (p : String) : Option String :=
    if s.startsWith p then some (s.drop p.length).toString else none
  if s.isEmpty then none
  else match after "imsi-", after "nai-", after "msisdn-", after "extid-", after "impi-",
      after "impu-", after "rid-" with
    | some v, _, _, _, _, _, _ =>
      if digitsBetween 5 15 v then some (.imsi, v) else some (.other, s)
    | _, some v, _, _, _, _, _ => if v.isEmpty then some (.other, s) else some (.nai, v)
    | _, _, some v, _, _, _, _ =>
      if digitsBetween 5 15 v then some (.msisdn, v) else some (.other, s)
    | _, _, _, some v, _, _, _ =>
      if (v.splitOn "@").length == 2 && (v.splitOn "@").all (!·.isEmpty) then some (.extid, v)
      else some (.other, s)
    | _, _, _, _, some v, _, _ => if v.isEmpty then some (.other, s) else some (.impi, v)
    | _, _, _, _, _, some v, _ => if v.isEmpty then some (.other, s) else some (.impu, v)
    | _, _, _, _, _, _, some v =>
      if digitsBetween 1 4 v then some (.routingIndicator, v) else some (.other, s)
    | _, _, _, _, _, _, _ => some (.other, s)

/-- A range of identities (the digits of the identifier). -/
structure IdRange where
  start : String
  stop : String
  deriving DecidableEq, Repr

/-- Whether a number of the same length is in the range. -/
def IdRange.contains (r : IdRange) (v : String) : Bool :=
  r.start.length == v.length && r.stop.length == v.length &&
    r.start.toNat?.getD 0 ≤ v.toNat?.getD 0 && v.toNat?.getD 0 ≤ r.stop.toNat?.getD 0

/-- `SubscriptionData` of the subscriptions to mapping changes. -/
structure SubscriptionData where
  notificationUri : String
  nfType : String
  nfGroupId : String
  subscriptionId : Option Nat := none
  expiry : Option Nat := none
  deriving DecidableEq, Repr

/-- The meaning of the mandatory attributes: where to notify and which NF Group to monitor. -/
@[req "REQ-29504-6.2.6.2.4-001" "REQ-29504-6.2.6.2.4-002" "REQ-29504-6.2.6.2.4-003"]
def SubscriptionData.monitors (d : SubscriptionData) (nfType group : String) : Bool :=
  d.nfType == nfType && d.nfGroupId == group

/-- The `subscriptionId` is absent from requests and present in responses. -/
@[req "REQ-29504-6.2.6.2.4-004"]
def subscriptionIdOk (request : Bool) (d : SubscriptionData) : Bool :=
  if request then d.subscriptionId.isNone else d.subscriptionId.isSome

/-- `GroupIdMapNotify`. -/
structure Notify where
  subscriberId : String
  nfType : String
  nfGroupId : String
  identityRanges : List IdRange := []
  deriving DecidableEq, Repr

/-- With `identityRanges`, `subscriberId` is one of the identities of the ranges. -/
@[req "REQ-29504-6.2.6.2.5-001"]
def Notify.ok (n : Notify) : Bool :=
  n.identityRanges.isEmpty ||
    match parseSubscriberId n.subscriberId with
    | some (_, v) => n.identityRanges.any (·.contains v)
    | none => false

/-- The example of the specification: two SUPI ranges moved from `UDM_GROUP_1` to
`UDM_GROUP_2`. -/
@[req "REQ-29504-6.2.6.2.5-002"]
def exampleNotify : Notify :=
  { subscriberId := "imsi-12345600000", nfType := "UDM", nfGroupId := "UDM_GROUP_2",
    identityRanges := [⟨"12345600000", "12345600099"⟩, ⟨"12345699990", "12345699999"⟩] }

/-! ## The service (5.3 and 6.2.3) -/

/-- The identities that one NF Group of one NF type serves. -/
structure Assignment where
  nfType : String
  kind : IdKind
  range : IdRange
  group : String
  deriving DecidableEq, Repr

/-- The mapping held by the UDR. -/
structure State where
  assignments : List Assignment := []
  /-- Routing Indicators served by each (NF type, NF Group). -/
  routingIds : List ((String × String) × List String) := []
  subscriptions : List SubscriptionData := []
  nextId : Nat := 1
  /-- Identifier kinds the UDR supports. -/
  kinds : List IdKind := [.imsi, .msisdn, .routingIndicator]
  deriving Repr

/-- The group serving an identity, for one NF type. A Routing Indicator stands for the set of
subscribers sharing it. -/
def groupOf (s : State) (nfType : String) (kind : IdKind) (v : String) : Option String :=
  (s.assignments.find? fun a => a.nfType == nfType && a.kind == kind && a.range.contains v).map
    (·.group)

/-- A response of the service. -/
structure Response where
  status : Nat
  cause : Option String := none
  /-- Map from NF type to NF Group ID. -/
  groups : List (String × String) := []
  routing : List String := []
  location : Option Nat := none
  subscription : Option SubscriptionData := none
  deriving Repr

private def notFound : Response := { status := 404, cause := some "USER_NOT_FOUND" }

/-- GET `nf-group-ids`: for the requested NF types, the NF Group serving the subscriber (or the
set of subscribers of a Routing Indicator), as a map with the NF type as key. Unknown users and
unsupported identifier forms give `404 USER_NOT_FOUND`. -/
@[req "REQ-29504-5.3.1.1-001" "REQ-29504-5.3.2.2.2-002" "REQ-29504-6.2.3.2.3.1-003"
  "REQ-29504-6.2.3.2.3.1-004"]
def getGroupIds (s : State) (nfTypes : List String) (subscriberId : String) : Response :=
  match parseSubscriberId subscriberId with
  | none => { status := 400, cause := some "MANDATORY_QUERY_PARAM_INCORRECT" }
  | some (k, v) =>
    if !s.kinds.contains k then notFound
    else
      let groups := nfTypes.filterMap fun t => (groupOf s t k v).map (t, ·)
      if groups.isEmpty then notFound else { status := 200, groups }

/-- GET `routing-ids`: the Routing Indicators served by an NF Group. -/
@[req "REQ-29504-5.3.1.1-002" "REQ-29504-5.3.2.3.2-001" "REQ-29504-5.3.2.3.2-002"
  "REQ-29504-6.2.3.3.3.1-003"]
def getRoutingIds (s : State) (nfType group : String) : Response :=
  match s.routingIds.lookup (nfType, group) with
  | some l => { status := 200, routing := l }
  | none => { status := 404, cause := some "DATA_NOT_FOUND" }

/-- The application errors of the service. -/
@[req "REQ-29504-6.2.3.2.3.1-005" "REQ-29504-6.2.7.3-001"]
def applicationErrors : List (String × Nat) := [("USER_NOT_FOUND", 404)]

/-- An unknown user is reported as `USER_NOT_FOUND`. -/
@[req "REQ-29504-6.2.3.2.3.1-006"]
theorem userNotFound_is_error : ("USER_NOT_FOUND", 404) ∈ applicationErrors := by
  simp [applicationErrors]

/-- Errors: the HTTP and protocol error handling of TS 29.500. -/
@[req "REQ-29504-6.2.7.1-001" "REQ-29504-6.2.7.2-001" "REQ-29504-5.3.2.2.2-004"
  "REQ-29504-5.3.2.3.2-004"]
theorem lookup_failure_has_cause (s : State) (ts : List String) (id : String)
    (h : (getGroupIds s ts id).status ≠ 200) : (getGroupIds s ts id).cause.isSome = true := by
  revert h
  unfold getGroupIds notFound
  split
  · simp
  · split
    · simp
    · dsimp only; split <;> simp

/-- A successful lookup answers `200 OK` with the data. -/
@[req "REQ-29504-5.3.2.2.2-001" "REQ-29504-5.3.2.2.2-003" "REQ-29504-5.3.2.3.2-003"]
theorem found_is_200 (s : State) (t id : String) (k : IdKind) (v g : String)
    (hp : parseSubscriberId id = some (k, v)) (hk : s.kinds.contains k = true)
    (hg : groupOf s t k v = some g) : (getGroupIds s [t] id).status = 200 ∧
      (getGroupIds s [t] id).groups = [(t, g)] := by
  have hk' : k ∈ s.kinds := by simpa using hk
  simp [getGroupIds, hp, hk', hg]

/-! ### Subscriptions (5.3.2.4 to 5.3.2.6) -/

/-- Subscribe: POST with the monitored NF type and group and a notification URI. The UDR confirms
an expiry that differs from the others, allocates the identifier and answers `201 Created` with
the `Location`. -/
@[req "REQ-29504-5.3.2.4.2-001" "REQ-29504-5.3.2.4.2-002" "REQ-29504-5.3.2.4.2-003"
  "REQ-29504-5.3.2.4.2-007"]
def subscribe (s : State) (now : Nat) (limit : Option Nat) (d : SubscriptionData) :
    State × Response :=
  if !subscriptionIdOk true d then
    (s, { status := 400, cause := some "MANDATORY_IE_INCORRECT" })
  else
    let d' := { d with subscriptionId := some s.nextId,
                       expiry := confirmExpiry now d.expiry limit
                         (s.subscriptions.filterMap (·.expiry)) }
    ({ s with subscriptions := d' :: s.subscriptions, nextId := s.nextId + 1 },
      { status := 201, location := some s.nextId, subscription := some d' })

/-- A suggested expiry is never exceeded and is answered with a confirmed one. -/
@[req "REQ-29504-5.3.2.4.2-004" "REQ-29504-5.3.2.4.2-005" "REQ-29504-6.2.6.2.4-007"
  "REQ-29504-6.2.6.2.4-008"]
theorem subscription_expiry_within (now sug x : Nat) (limit : Option Nat) (used : List Nat)
    (h : confirmExpiry now (some sug) limit used = some x) : now < x ∧ x ≤ sug :=
  confirmed_within_suggestion now sug limit used x h

/-- The meaning of `expiry` in requests (suggestion) and responses (confirmation). -/
@[req "REQ-29504-6.2.6.2.4-005" "REQ-29504-6.2.6.2.4-006"]
def responseExpiry (now : Nat) (limit : Option Nat) (used : List Nat) (request : SubscriptionData) :
    Option Nat :=
  confirmExpiry now request.expiry limit used

/-- GET of an individual subscription returns its data. -/
@[req "REQ-29504-6.2.3.4.3.1-003" "REQ-29504-6.2.3.5.3.1-003"]
def getSubscription (s : State) (id : Nat) : Response :=
  match s.subscriptions.find? (·.subscriptionId == some id) with
  | some d => { status := 200, subscription := some d }
  | none => { status := 404 }

/-- PATCH of the expiry of an individual subscription. -/
@[req "REQ-29504-5.3.2.4.2-008"]
def patchExpiry (s : State) (now : Nat) (limit : Option Nat) (id suggested : Nat) :
    State × Response :=
  match s.subscriptions.find? (·.subscriptionId == some id) with
  | none => (s, { status := 404 })
  | some d =>
    let used := (s.subscriptions.filter (·.subscriptionId != some id)).filterMap (·.expiry)
    let d' := { d with expiry := confirmExpiry now (some suggested) limit used }
    ({ s with subscriptions := s.subscriptions.map fun x =>
        if x.subscriptionId == some id then d' else x },
      { status := 200, subscription := some d' })

/-- A subscription past its expiry is gone; the consumer creates a new one. -/
@[req "REQ-29504-5.3.2.4.2-006"]
def liveAt (d : SubscriptionData) (now : Nat) : Bool :=
  FiveGLean.TS29501.subscriptionActive now d.expiry

/-- Unsubscribe: DELETE with an empty request body, answered `204` with an empty body. -/
@[req "REQ-29504-6.2.3.5.3.3-003" "REQ-29504-6.2.3.5.3.3-004"]
def unsubscribe (s : State) (id : Nat) (body : Option String) : State × Response :=
  if body.isSome then (s, { status := 400 })
  else if s.subscriptions.any (·.subscriptionId == some id) then
    ({ s with subscriptions := s.subscriptions.filter (·.subscriptionId != some id) },
      { status := 204 })
  else (s, { status := 404 })

/-- Move a range of identities of one NF type to another NF Group. -/
def migrate (s : State) (a : Assignment) : State :=
  { s with assignments := a :: s.assignments.filter (fun x =>
      !(x.nfType == a.nfType && x.kind == a.kind && x.range == a.range)) }

/-- The notifications of a mapping change: POST to every live subscription monitoring the group
that now serves (or served) the identities. No notification when the group does not change. -/
@[req "REQ-29504-6.2.5.2-001"]
def mappingNotifications (s : State) (now : Nat) (subscriberId : String) (a : Assignment)
    (old : Option String) : List (String × Notify) :=
  if old == some a.group then []
  else (s.subscriptions.filter fun d =>
      liveAt d now && d.nfType == a.nfType &&
        (d.nfGroupId == a.group || some d.nfGroupId == old)).map fun d =>
    (d.notificationUri,
      { subscriberId, nfType := a.nfType, nfGroupId := a.group, identityRanges := [a.range] })

theorem no_notification_without_change (s : State) (now : Nat) (id : String) (a : Assignment) :
    mappingNotifications s now id a (some a.group) = [] := by
  simp [mappingNotifications]

/-- The consumer answers a notification with an empty `204` body. -/
@[req "REQ-29504-6.2.5.2-002"]
def notifyReplyOk (status : Nat) (body : Option String) : Bool := status == 204 && body.isNone

end FiveGLean.TS29504.GroupIdMap
