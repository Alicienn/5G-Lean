/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Discovery

/-!
# TS 23.558 clauses 8.6, 8.7 and 8.10: capability exposure

* the capabilities of the 3GPP core network that the ECS, the EES and the CES use (clause 8.10)
  and re-expose (clause 8.7);
* UE location, with its cache and granularity (clause 8.6.2);
* AC information (clause 8.6.4) and the UE identifier (clause 8.6.5);
* sessions with QoS (clause 8.6.6).

The ACR management events of clause 8.6.3 are in `AcrEvents`.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge)
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## Capabilities of the core network (clauses 8.7 and 8.10) -/

/-- The entity of the Edge Enabler Layer that uses a capability. -/
inductive CoreUser where
  | ecs
  | ees
  | ces
  deriving Repr, DecidableEq

/-- The capabilities of the 3GPP core network that clause 8.10 lists. -/
inductive CoreCapability where
  | userPlanePathEvents
  | ueLocation
  | applicationTriggering
  | trafficInfluence
  | sessionWithQos
  | ueBehaviourAnalytics
  | monitoring
  | afSpecificUeId
  deriving Repr, DecidableEq

/-- The ECS may use user plane path management events, the location of the UE and application
triggering. -/
@[req "REQ-23558-8.10.2-001" "REQ-23558-8.10.2-002" "REQ-23558-8.10.2-003"
  "REQ-23558-8.10.2-004"]
def ecsCapabilities : List CoreCapability :=
  [.userPlanePathEvents, .ueLocation, .applicationTriggering]

/-- The EES and the CES may use traffic influence, the UE location, sessions with QoS, UE
behaviour analytics, monitoring, application triggering and the AF specific UE ID. -/
@[req "REQ-23558-8.10.3-001" "REQ-23558-8.10.3-002" "REQ-23558-8.10.3-003"
  "REQ-23558-8.10.3-004"]
def eesCapabilities : List CoreCapability :=
  [.trafficInfluence, .userPlanePathEvents, .ueLocation, .sessionWithQos,
    .ueBehaviourAnalytics, .monitoring, .applicationTriggering, .afSpecificUeId]

/-- Which entity may use which capability. -/
@[req "REQ-23558-8.10.3-005" "REQ-23558-8.10.3-006" "REQ-23558-8.10.3-007"
  "REQ-23558-8.10.3-008"]
def mayUse (u : CoreUser) (c : CoreCapability) : Bool :=
  match u with
  | .ecs => ecsCapabilities.contains c
  | .ees | .ces => eesCapabilities.contains c

/-- Whatever the ECS may use, the EES may use too. -/
theorem mayUse_ecs_ees (c : CoreCapability) (h : mayUse .ecs c = true) : mayUse .ees c = true := by
  cases c <;> revert h <;> decide

/-- How a request of an EAS for a network capability is served. -/
inductive ExposurePath where
  /-- The EAS acts as an AF towards the 3GPP core network itself. -/
  | direct
  /-- The EES exposes the capability, as the API exposing function of CAPIF. -/
  | viaEes
  deriving Repr, DecidableEq

/-- What the EES calls to satisfy an invocation that an EAS makes on it. -/
inductive Northbound where
  | scef
  | nef
  | pcf
  deriving Repr, DecidableEq

/-- The EAS may access the core network directly, or through the EES, which then acts as the
API exposing function and calls the northbound API provider or a core network entity. -/
@[req "REQ-23558-8.7.2-001" "REQ-23558-8.7.3-001" "REQ-23558-8.7.3-003"]
def serveCapability (path : ExposurePath) (preferPcf : Bool) : List Northbound :=
  match path with
  | .direct => []
  | .viaEes => if preferPcf then [.pcf] else [.nef]

/-- The EES may itself offer the functions of a northbound service API provider. -/
@[req "REQ-23558-8.7.3-004" "REQ-23558-5.2.5.2-001"]
def exposedByEes (supported : List CoreCapability) : List CoreCapability :=
  supported.filter (mayUse .ees)

/-- The EES exposes to EASs only what it may use itself. -/
theorem exposedByEes_usable (s : List CoreCapability) (c : CoreCapability)
    (h : c ∈ exposedByEes s) : mayUse .ees c = true := (List.mem_filter.mp h).2

/-- The capabilities that an EAS can use: those of the EES, and those that the other EASs
expose (pairs of EAS and capability). -/
@[req "REQ-23558-5.2.5.2-002" "REQ-23558-5.2.5.2-003"]
def capabilitiesFor (consumer : String) (ees : List String) (eas : List (String × String)) :
    List String :=
  ees ++ (eas.filter (·.1 != consumer)).map (·.2)

/-- What another EAS exposes is visible. -/
theorem capabilitiesFor_other (c : String) (ees : List String) (eas : List (String × String))
    (o cap : String) (h : (o, cap) ∈ eas) (hne : o ≠ c) : cap ∈ capabilitiesFor c ees eas :=
  List.mem_append_right _
    (List.mem_map.mpr ⟨(o, cap), List.mem_filter.mpr ⟨h, by simpa using hne⟩, rfl⟩)

/-! ## UE location (clause 8.6.2) -/

/-- The formats in which a location can be requested. -/
inductive Granularity where
  | gps
  | cellId
  | trackingArea
  | civic
  deriving Repr, DecidableEq

/-- A UE location in one format. -/
inductive FormattedLocation where
  | gps (lat lon : Int)
  | cellId (cell : String)
  | trackingArea (tai : String)
  | civic (address : String)
  deriving Repr, DecidableEq

/-- Convert a location to the requested granularity, when the EES can. -/
@[req "REQ-23558-8.6.2.2.2-002" "REQ-23558-8.6.2.2.2-004" "REQ-23558-8.6.2.2.3.2-002"
  "REQ-23558-8.6.2.2.3.3-003"]
def formatLocation (geocode : Location → Option String) (g : Granularity) (l : Location) :
    Option FormattedLocation :=
  match g with
  | .gps => some (.gps l.lat l.lon)
  | .cellId => some (.cellId l.cell)
  | .trackingArea => some (.trackingArea l.tai)
  | .civic => (geocode l).map .civic

/-- A location reported with its UE, type, accuracy and time. -/
structure LocationReport where
  ueId : String
  location : FormattedLocation
  accuracyMeters : Option Nat := none
  timestamp : Option Nat := none
  deriving Repr, DecidableEq

/-- The cached locations of an EES, with the time of each. -/
abbrev LocationCache := Store (Location × Nat)

/-- A location request names the UE. -/
structure LocationRequest where
  ueId : String
  granularity : Granularity := .gps
  deriving Repr, DecidableEq

/-- The EES answers from a cached location that is still valid, and asks the core network
otherwise. -/
@[req "REQ-23558-8.6.2.2.2-001" "REQ-23558-8.6.2.2.2-003"]
def locationOf (cache : LocationCache) (now validity : Nat) (core : String → Option Location)
    (r : LocationRequest) : Option Location :=
  match cache.get r.ueId with
  | some (l, t) => if now ≤ t + validity then some l else core r.ueId
  | none => core r.ueId

theorem locationOf_cached (cache : LocationCache) (now v : Nat) (core : String → Option Location)
    (r : LocationRequest) (l : Location) (t : Nat) (h : cache.get r.ueId = some (l, t))
    (hv : now ≤ t + v) : locationOf cache now v core r = some l := by
  simp [locationOf, h, hv]

/-- The EES caches a detected location with its timestamp as the latest one. -/
@[req "REQ-23558-8.6.2.2.3.3-001"]
def cacheLocation (cache : LocationCache) (ueId : String) (l : Location) (now : Nat) :
    LocationCache :=
  cache.put ueId (l, now)

theorem cacheLocation_latest (c : LocationCache) (u : String) (l : Location) (t : Nat) :
    (cacheLocation c u l t).get u = some (l, t) := Store.get_put c u (l, t)

/-- A location notification aggregates the latest cached location of each UE of the group. -/
@[req "REQ-23558-8.6.2.2.3.3-002"]
def locationReports (cache : LocationCache) (group : List String)
    (geocode : Location → Option String) (g : Granularity) : List LocationReport :=
  group.filterMap fun u => (cache.get u).bind fun (l, t) =>
    (formatLocation geocode g l).map fun f => { ueId := u, location := f, timestamp := some t }

theorem locationReports_group (c : LocationCache) (group : List String)
    (gc : Location → Option String) (g : Granularity) (r : LocationReport)
    (h : r ∈ locationReports c group gc g) : r.ueId ∈ group := by
  obtain ⟨u, hu, hr⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨l, t⟩, _, hf⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.mp hf
  exact hu

/-- A location subscription names a UE or a group of UEs, and the format. -/
structure LocationSubscription where
  ueIds : List String
  granularity : Granularity := .gps
  qos : Option String := none
  deriving Repr, DecidableEq

/-- The location subscriptions of an EES. -/
abbrev LocationSubs := Subs LocationSubscription

/-- The EAS subscribes for a UE or a group, with a proposed expiration time; the answer carries
the identifier and may carry the expiration time. -/
@[req "REQ-23558-8.6.2.2.3.2-001" "REQ-23558-8.6.2.2.3.2-004" "REQ-23558-5.2.7.2-005"]
def subscribeLocation (s : LocationSubs) (id : String) (eas : String) (address : String)
    (sub : LocationSubscription) (expiry : Option Nat) :
    Option (LocationSubs × String × Option Nat) :=
  if sub.ueIds.isEmpty then none
  else some (Subs.subscribe s id { subscriber := eas, target := .url address, filter := sub }
    expiry)

/-- For its own subscription in the core network the EES may also subscribe to the UE mobility
analytics of the NWDAF, for each UE of the subscription. -/
@[req "REQ-23558-8.6.2.2.3.2-003" "REQ-23558-8.6.2.2.3.4-003"]
def mobilityAnalytics (available : Bool) (sub : LocationSubscription) : List String :=
  if available then sub.ueIds else []

/-- An authorized update changes the granularity, the QoS and the expiration time, and the EES
updates its own subscription in the core network. -/
@[req "REQ-23558-8.6.2.2.3.4-001" "REQ-23558-8.6.2.2.3.4-002"]
def updateLocationSubscription (authorized : Bool) (now : Nat) (s : LocationSubs) (id : String)
    (sub : LocationSubscription) (expiry : Option Nat) : Option LocationSubs :=
  if authorized then Subs.update now s id (fun old => { old with filter := sub }) expiry
  else none

/-- The EAS sends the update before the expiration time. -/
@[req "REQ-23558-8.6.2.2.3.2-005"]
def locationRefreshDue (sent : Nat) (expiry : Option Nat) : Bool :=
  FiveGLean.TS29558.refreshInTime sent expiry

/-- Otherwise the EES treats the EAS as implicitly unsubscribed. -/
@[req "REQ-23558-8.6.2.2.3.2-006"]
def currentLocationSubs (now : Nat) (s : LocationSubs) : LocationSubs := Subs.current now s

/-! ## AC information (clause 8.6.4) -/

/-- What an EAS subscribes to about ACs: parameters of the AC profile, UEs and locations. -/
structure AcInfoFilter where
  acTypes : List String := []
  ueIds : List String := []
  area : ServiceArea := {}
  deriving Repr, DecidableEq

/-- The information about one AC of a UE. -/
structure AcInfo where
  ueId : String
  profile : AcProfile
  location : Location
  deriving Repr, DecidableEq

/-- The filter selects ACs by profile, UE identifier and location range. -/
@[req "REQ-23558-8.6.4.2.2-001" "REQ-23558-8.6.4.2.4-001"]
def AcInfoFilter.selects (f : AcInfoFilter) (i : AcInfo) : Bool :=
  (f.acTypes.isEmpty || f.acTypes.contains i.profile.acType) &&
  (f.ueIds.isEmpty || f.ueIds.contains i.ueId) && f.area.covers i.location

/-- AC information subscriptions of an EES. -/
abbrev AcInfoSubs := Subs AcInfoFilter

/-- A subscription to AC information. -/
def subscribeAcInfo (s : AcInfoSubs) (id eas address : String) (f : AcInfoFilter)
    (expiry : Option Nat) : AcInfoSubs :=
  (Subs.subscribe s id { subscriber := eas, target := .url address, filter := f } expiry).1

/-- The EES notifies the matching AC information at the Notification Target Address of the
EAS. -/
@[req "REQ-23558-8.6.4.3.2-001" "REQ-23558-5.2.7.2-004"]
def notifyAcInfo (now : Nat) (s : AcInfoSubs) (infos : List AcInfo) :
    List (Target × List AcInfo) :=
  (Subs.current now s).map fun e => (e.2.value.target, infos.filter e.2.value.filter.selects)

/-- A notification only carries what the subscription selects. -/
theorem notifyAcInfo_selected (now : Nat) (s : AcInfoSubs) (infos : List AcInfo)
    (n : Target × List AcInfo) (h : n ∈ notifyAcInfo now s infos) (i : AcInfo) (hi : i ∈ n.2) :
    ∃ e ∈ s, e.2.value.filter.selects i = true := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp hi).2⟩

/-! ## UE identifier (clause 8.6.5) -/

/-- Who calls the UE Identifier API of the EES. -/
inductive IdCaller where
  | eas (easId : String)
  | eec
  deriving Repr, DecidableEq

/-- The user information of a UE identifier request. -/
structure UeAddress where
  ip : String
  port : Option Nat := none
  /-- The address is public: the UE is behind a NAT. -/
  behindNat : Bool := false
  deriving Repr, DecidableEq

/-- The identifier returned: one that the core network assigns to the AF, or an Edge UE ID that
the EES generates. -/
inductive UeIdentifier where
  | afSpecific (id : String)
  | edge (id : String)
  deriving Repr, DecidableEq

/-- An EAS that finds that the UE address is public includes the port and the associated
address. -/
@[req "REQ-23558-8.6.5.2-003"]
def userInformation (a : UeAddress) : Bool := !a.behindNat || a.port.isSome

/-- The AF identifier that the EES uses towards the NEF: its own when the EEC asks with only an
IP address, and possibly the EASID when an EAS asks. -/
@[req "REQ-23558-8.6.5.2-004" "REQ-23558-8.6.5.2-005"]
def afIdentifier (eesAfId : String) (useEasId : Bool) : IdCaller → String
  | .eec => eesAfId
  | .eas e => if useEasId then e else eesAfId

/-- When the EEC asks, the identifier is specific to the EES. -/
theorem afIdentifier_eec (a : String) (b : Bool) : afIdentifier a b .eec = a := rfl

/-- The outcome of the UE Identifier API. -/
inductive IdResult where
  | found (id : UeIdentifier)
  | notFound
  deriving Repr, DecidableEq

/-- The EES asks the NEF (`Nnef_UEId_Get`); an address that the core network cannot resolve,
for example a public IPv4 address behind a NAT, gives "UE ID not found". The identifier may be
the AF specific one of the core network or an Edge UE ID. -/
@[req "REQ-23558-8.6.5.1-001" "REQ-23558-8.6.5.2-006"]
def ueIdentifier (nef : String → UeAddress → Option String) (edgeId : Option String)
    (afId : String) (a : UeAddress) : IdResult :=
  match nef afId a with
  | some id => .found (match edgeId with | some e => .edge e | none => .afSpecific id)
  | none => .notFound

/-- The IPv6 address that the EEC gives may be translated or not. A translated one is not used
for two UEs at the same time: the table of assignments has each address once. -/
@[req "REQ-23558-8.6.5.2-001" "REQ-23558-8.6.5.2-002"]
def assignAddress (table : Store String) (ipv6 ueId : String) : Option (Store String) :=
  match table.get ipv6 with
  | none => some (table.put ipv6 ueId)
  | some u => if u = ueId then some table else none

/-- An address that is assigned to a UE cannot be assigned to another one. -/
theorem assignAddress_exclusive (t t' : Store String) (ip a b : String)
    (h : assignAddress t ip a = some t') (hab : a ≠ b) : assignAddress t' ip b = none := by
  unfold assignAddress at h
  split at h
  · cases h
    simp [assignAddress, Store.get_put, hab]
  · rename_i u hu
    split at h
    · rename_i hua
      cases h
      subst hua
      simp [assignAddress, hu, hab]
    · cases h

/-- When the UE ID is not found for the EAS, the EAS may make its AC trigger the query on the
EEC, which invokes the API with the addresses that the core network assigned. -/
@[req "REQ-23558-8.6.5.1-002" "REQ-23558-8.6.5.1-003"]
def queryViaEec (nef : String → UeAddress → Option String) (edgeId : Option String)
    (eesAfId : String) (assigned : UeAddress) (first : IdResult) : IdResult :=
  match first with
  | .found i => .found i
  | .notFound => ueIdentifier nef edgeId eesAfId assigned

theorem queryViaEec_found (nef : String → UeAddress → Option String) (e : Option String)
    (af : String) (a : UeAddress) (i : UeIdentifier) :
    queryViaEec nef e af a (.found i) = .found i := rfl

/-! ## Sessions with QoS (clause 8.6.6) -/

/-- A request for a data session with a specific QoS. -/
structure QosRequest where
  /-- UE IP address, UE ID or UE group ID. -/
  ue : String
  dnn : String
  snssai : String
  /-- QoS references in order of priority. -/
  qosReferences : List String
  /-- IP flow description, domain description or URI, for PFD management. -/
  flows : List String := []
  notifyAddress : String := ""
  events : List String := []
  deriving Repr, DecidableEq

/-- The EAS gives the UE, the DNN and the S-NSSAI of the data session. -/
@[req "REQ-23558-8.6.6.2.2-002"]
def QosRequest.wellFormed (r : QosRequest) : Bool :=
  !r.ue.isEmpty && !r.dnn.isEmpty && !r.snssai.isEmpty && !r.qosReferences.isEmpty

/-- With alternative QoS references in priority order, the first one that the network accepts
is used. -/
@[req "REQ-23558-8.6.6.2.2-001"]
def chooseQos (accepts : String → Bool) (refs : List String) : Option String :=
  refs.find? accepts

theorem chooseQos_first (accepts : String → Bool) (a : String) (l : List String)
    (h : accepts a = true) : chooseQos accepts (a :: l) = some a := by
  simp [chooseQos, h]

/-- A service of the 3GPP core network that the EES invokes for a session. -/
inductive SessionService where
  | pfdManagement (applicationId : String) (flow : String)
  | pduSessionStatusMonitoring
  | policyAuthorizationCreate (applicationId : String) (qos : String)
  | afSessionWithQos (applicationId : String) (qos : String)
  | eventSubscription (event : String)
  deriving Repr, DecidableEq

/-- The services that an authorized EES uses to create a session: PFD management with an
application identifier for the flows, PDU session status monitoring, then the policy
authorization at the PCF or the AF session with QoS at the NEF, with the same application
identifier. -/
@[req "REQ-23558-8.6.6.2.2-005" "REQ-23558-8.6.6.2.2-006" "REQ-23558-8.6.6.2.2-007"
  "REQ-23558-8.6.6.2.2-009"]
def sessionServices (appId : String) (usePcf : Bool) (r : QosRequest) (qos : String) :
    List SessionService :=
  r.flows.map (.pfdManagement appId ·) ++
  .pduSessionStatusMonitoring ::
  (if usePcf then .policyAuthorizationCreate appId qos else .afSessionWithQos appId qos) ::
  r.events.map .eventSubscription

/-- A session of an EAS. -/
structure QosSession where
  eas : String
  request : QosRequest
  qos : String
  deriving Repr, DecidableEq

/-- The sessions of an EES, by context identifier. -/
abbrev QosSessions := Store QosSession

/-- An authorized request for a data session, with the event notifications that go with it. -/
@[req "REQ-23558-8.6.6.2.2-003" "REQ-23558-8.6.6.2.2-004" "REQ-23558-8.6.6.2.2-008"
  "REQ-23558-8.6.6.4.2-001"]
def createSession (authorized : Bool) (accepts : String → Bool) (appId : String)
    (usePcf : Bool) (s : QosSessions) (contextId eas : String) (r : QosRequest) :
    Option (QosSessions × List SessionService) :=
  if authorized && r.wellFormed then
    (chooseQos accepts r.qosReferences).map fun q =>
      (s.put contextId { eas, request := r, qos := q }, sessionServices appId usePcf r q)
  else none

theorem createSession_unauthorized (accepts : String → Bool) (a : String) (u : Bool)
    (s : QosSessions) (c e : String) (r : QosRequest) :
    createSession false accepts a u s c e r = none := rfl

/-- An update names the context and may change the QoS and the event subscriptions. -/
@[req "REQ-23558-8.6.6.2.3-001" "REQ-23558-8.6.6.2.3-002" "REQ-23558-8.6.6.2.3-003"
  "REQ-23558-8.6.6.4.3-001"]
def updateSession (s : QosSessions) (contextId : String) (qos : String)
    (events : List String) : Option QosSessions :=
  (s.get contextId).map fun old =>
    s.put contextId { old with qos, request := { old.request with events } }

/-- The event notifications of a session go to the Notification Target Address of the EAS, and
only for events that it subscribed to. -/
@[req "REQ-23558-8.6.6.3.2-001"]
def sessionNotification (s : QosSessions) (contextId event : String) :
    Option (String × String) :=
  (s.get contextId).bind fun x =>
    if x.request.events.contains event then some (x.request.notifyAddress, event) else none

theorem sessionNotification_subscribed (s : QosSessions) (c e : String) (n : String × String)
    (h : sessionNotification s c e = some n) :
    ∃ x, s.get c = some x ∧ e ∈ x.request.events ∧ n = (x.request.notifyAddress, e) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i he
    exact ⟨x, hx, List.contains_iff_mem.mp he, (Option.some.inj h).symm⟩
  · cases h

/-- A revocation names the context. -/
@[req "REQ-23558-8.6.6.2.4-001"]
def revokeSession (s : QosSessions) (contextId : String) : QosSessions := s.del contextId

theorem revokeSession_gone (s : QosSessions) (c : String) :
    (revokeSession s c).get c = none := Store.get_del s c

/-- The other alternative to the API of the EES: the EAS acts as an AF and requests the AF
session with QoS from the core network itself. -/
@[req "REQ-23558-8.6.6.1-002"]
def directSessionService (appId : String) (usePcf : Bool) (qos : String) : SessionService :=
  if usePcf then .policyAuthorizationCreate appId qos else .afSessionWithQos appId qos

/-- The alternative chosen for each data session. -/
abbrev QosChoices := Store ExposurePath

/-- For one data session the EAS uses only one of the alternatives: once chosen it stays. -/
@[req "REQ-23558-8.6.6.1-003"]
def chooseAlternative (s : QosChoices) (session : String) (a : ExposurePath) :
    Option QosChoices :=
  match s.get session with
  | none => some (s.put session a)
  | some b => if a = b then some s else none

theorem chooseAlternative_only_one (s s' : QosChoices) (k : String) (a b : ExposurePath)
    (h : chooseAlternative s k a = some s') (hab : b ≠ a) : chooseAlternative s' k b = none := by
  unfold chooseAlternative at h
  split at h
  · cases h
    simp [chooseAlternative, Store.get_put, hab]
  · rename_i c hc
    split at h
    · cases h
      rename_i hac
      subst hac
      simp [chooseAlternative, hc, hab]
    · simp at h

/-- The level of support of the session API may change when the UE moves between 5GC and
EPC. -/
inductive CoreKind where
  | fiveGc
  | epc
  deriving Repr, DecidableEq

@[req "REQ-23558-8.6.6.1-001" "REQ-23558-8.6.3.1-002"]
def supportedEvents (core : CoreKind) (fiveGcOnly events : List String) : List String :=
  match core with
  | .fiveGc => events
  | .epc => events.filter (!fiveGcOnly.contains ·)

end FiveGLean.TS23558
