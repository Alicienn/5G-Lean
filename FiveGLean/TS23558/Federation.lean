/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Client

/-!
# TS 23.558 clauses 8.17 to 8.20 and 10: several ECSs, ECSPs and EESs

* roaming and federation with the ECS repository (ECS-ER, clause 8.17);
* the EEC service through a leading and a partner ECSP (clause 8.18);
* the announcement and storage of the common EAS of an application group (clauses 8.19, 8.20
  and annex E);
* sets of equivalent edge servers (clause 10).
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge)
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## Roaming and federation (clause 8.17) -/

/-- How a roaming UE reaches an ECS. -/
inductive EcsAccess where
  | visited
  | homeLocalBreakout
  | homeRouted
  deriving Repr, DecidableEq

/-- A UE may be served by a V-ECS, or by an H-ECS through local breakout or through a home
routed session, and it may use federation services whether or not it roams. -/
@[req "REQ-23558-8.17.1-001" "REQ-23558-8.17.1-002" "REQ-23558-8.17.1-003"]
def ecsAccessOptions (roaming : Bool) : List EcsAccess :=
  if roaming then [.visited, .homeLocalBreakout, .homeRouted] else [.homeLocalBreakout]

/-- The profile that an ECS registers at the ECS-ER. -/
structure EcsProfile where
  address : String
  ecsp : String := ""
  plmns : List String := []
  /-- DNN and S-NSSAI for roaming UEs. -/
  session : Option SessionInfo := none
  /-- Partner ECSPs that may receive this information; empty means all partners. -/
  allowedEcsps : List String := []
  deriving Repr, DecidableEq

/-- The ECS registrations of the ECS-ER. -/
abbrev EcsRepository := Registry EcsProfile

/-- An ECS registers with a proposed expiration time, the partner ECSPs that may receive its
information and, for roaming UEs, the DNN and S-NSSAI; the ECS-ER may give the expiration
time. -/
@[req "REQ-23558-8.17.2.2.2-001" "REQ-23558-8.17.2.2.2-002" "REQ-23558-8.17.2.2.2-003"]
def registerEcs (s : EcsRepository) (p : EcsProfile) (proposed granted : Option Nat) :
    EcsRepository × Option Nat :=
  let expiry := granted.or proposed
  (Registry.register s p.address p expiry, expiry)

/-- An authorized update may carry a new profile and a proposed expiration time; the ECS-ER may
give an updated one. -/
@[req "REQ-23558-8.17.2.2.3-001" "REQ-23558-8.17.2.2.3-002" "REQ-23558-8.17.2.2.3-003"]
def updateEcs (authorized : Bool) (now : Nat) (s : EcsRepository) (id : String)
    (profile : Option EcsProfile) (proposed granted : Option Nat) : Option EcsRepository :=
  if authorized then
    Registry.refresh now s id (fun old => profile.getD old) (granted.or proposed)
  else none

/-- The partner ECSs that a requesting ECSP may learn about, in the home or the visited PLMN of
the UE. -/
@[req "REQ-23558-8.17.2.3.2-001"]
def discoverPartnerEcs (now : Nat) (s : EcsRepository) (requester : String)
    (homePlmn servingPlmn : String) : List EcsProfile :=
  ((purge now s).map (·.2.value)).filter fun p =>
    (p.allowedEcsps.isEmpty || p.allowedEcsps.contains requester) &&
    (p.plmns.contains homePlmn || p.plmns.contains servingPlmn)

/-- An ECS only receives the profiles that may be given to its ECSP. -/
theorem discoverPartnerEcs_allowed (now : Nat) (s : EcsRepository) (r h v : String)
    (p : EcsProfile) (hp : p ∈ discoverPartnerEcs now s r h v) :
    p.allowedEcsps = [] ∨ r ∈ p.allowedEcsps := by
  have := (List.mem_filter.mp hp).2
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem]
    at this
  exact this.1

/-- What an ECS asks to be told about the partner ECSs. -/
structure EcsDiscoveryFilter where
  acProfiles : List AcProfile := []
  location : Option Location := none
  plmn : Option String := none
  deriving Repr, DecidableEq

/-- ECS discovery subscriptions of the ECS-ER. -/
abbrev EcsDiscoverySubs := Subs EcsDiscoveryFilter

/-- The ECS-ER answers a subscription with the identifier and may give the expiration time. -/
@[req "REQ-23558-8.17.2.3.3.2-001"]
def subscribeEcsDiscovery (s : EcsDiscoverySubs) (id ecs address : String)
    (f : EcsDiscoveryFilter) (expiry : Option Nat) : EcsDiscoverySubs × String × Option Nat :=
  Subs.subscribe s id { subscriber := ecs, target := .url address, filter := f } expiry

/-- The update is sent before the expiration time (the sentence says "EEC"; AMB-2355802). -/
@[req "REQ-23558-8.17.2.3.3.2-002"]
def ecsDiscoveryRefreshDue (sent : Nat) (expiry : Option Nat) : Bool :=
  FiveGLean.TS29558.refreshInTime sent expiry

/-- Otherwise the ECS-ER treats the ECS as implicitly unsubscribed. -/
@[req "REQ-23558-8.17.2.3.3.2-003"]
def currentEcsDiscoverySubs (now : Nat) (s : EcsDiscoverySubs) : EcsDiscoverySubs :=
  Subs.current now s

/-- A notification carries the profiles of the partner ECSs asked for, with the information
that roaming UEs need. -/
@[req "REQ-23558-8.17.2.3.3.3-001"]
def notifyEcsDiscovery (now : Nat) (s : EcsDiscoverySubs)
    (profiles : EcsDiscoveryFilter → List EcsProfile) : List (Target × List EcsProfile) :=
  (currentEcsDiscoverySubs now s).map fun e => (e.2.value.target, profiles e.2.value.filter)

/-- An update carries the security information of the ECS and may change the AC profiles, the
location and the PLMN; the ECS-ER may give a new expiration time. -/
@[req "REQ-23558-8.17.2.3.3.4-001" "REQ-23558-8.17.2.3.3.4-002"]
def updateEcsDiscovery (authorized : Bool) (now : Nat) (s : EcsDiscoverySubs) (id : String)
    (f : EcsDiscoveryFilter) (expiry : Option Nat) :
    Option (EcsDiscoverySubs × Option Nat) :=
  if authorized then
    (Subs.update now s id (fun old => { old with filter := f }) expiry).map (·, expiry)
  else none

/-! ## Retrieval of provisioning information from a partner ECS (clause 8.17.2.4) -/

/-- Provisioning information about the EDNs of a partner, with its lifetime. -/
structure EdnInfo where
  eess : List EesProfile
  lifetime : Option Nat := none
  deriving Repr, DecidableEq

/-- The partner ECS answers with the EDNs that satisfy the query. -/
@[req "REQ-23558-8.17.2.4.2.2-001"]
def retrieveEdnInfo (query : RetrieveEesRequest) (eess : List EesProfile)
    (lifetime : Option Nat) : EdnInfo :=
  { eess := retrieveEes query eess, lifetime }

/-- With a Lifetime the ECS reuses the information only for that long. -/
@[req "REQ-23558-8.17.2.4.2.2-002" "REQ-23558-8.17.2.4.2.3.3-002"]
def reuseEdnInfo (now received : Nat) (i : EdnInfo) : Option (List EesProfile) :=
  ({ value := i.eess, received, lifetime := i.lifetime } : Cached (List EesProfile)).use now

/-- What an ECS subscribes to at a partner ECS. -/
structure EdnInfoFilter where
  query : RetrieveEesRequest
  federation : Option String := none
  deriving Repr, DecidableEq

/-- Service provisioning information subscriptions of a partner ECS. -/
abbrev EdnInfoSubs := Subs EdnInfoFilter

@[req "REQ-23558-8.17.2.4.2.3.2-001"]
def subscribeEdnInfo (s : EdnInfoSubs) (id ecs address : String) (f : EdnInfoFilter)
    (expiry : Option Nat) : EdnInfoSubs × String × Option Nat :=
  Subs.subscribe s id { subscriber := ecs, target := .url address, filter := f } expiry

/-- The ECS sends the update before the expiration time. -/
@[req "REQ-23558-8.17.2.4.2.3.2-002" "REQ-23558-8.17.2.4.2.3.4-003"]
def ednInfoRefreshDue (sent : Nat) (expiry : Option Nat) : Bool :=
  FiveGLean.TS29558.refreshInTime sent expiry

/-- Otherwise the partner ECS treats the ECS as implicitly unsubscribed. -/
@[req "REQ-23558-8.17.2.4.2.3.2-003" "REQ-23558-8.17.2.4.2.3.4-004"]
def currentEdnInfoSubs (now : Nat) (s : EdnInfoSubs) : EdnInfoSubs := Subs.current now s

/-- A notification carries the updated information and may give its lifetime. -/
@[req "REQ-23558-8.17.2.4.2.3.3-001"]
def notifyEdnInfo (now : Nat) (s : EdnInfoSubs) (eess : List EesProfile)
    (lifetime : Option Nat) : List (Target × EdnInfo) :=
  (currentEdnInfoSubs now s).map fun e =>
    (e.2.value.target, retrieveEdnInfo e.2.value.filter.query eess lifetime)

/-- An update carries the security information and the identifier, and may change the target,
the federation information, the filters, the location and the PLMN; the answer may give the new
expiration time. -/
@[req "REQ-23558-8.17.2.4.2.3.4-001" "REQ-23558-8.17.2.4.2.3.4-002"]
def updateEdnInfoSubscription (authorized : Bool) (now : Nat) (s : EdnInfoSubs) (id : String)
    (address : Option String) (f : EdnInfoFilter) (expiry : Option Nat) :
    Option (EdnInfoSubs × Option Nat) :=
  if authorized then
    (Subs.update now s id (fun old => { old with
      filter := f, target := (address.map .url).getD old.target }) expiry).map (·, expiry)
  else none

/-- The subscription requests to the ECS-ER and to a partner ECS carry the Notification Target
Address of the ECS. -/
@[req "REQ-23558-8.17.3.10-001" "REQ-23558-8.17.3.13-001" "REQ-23558-8.17.3.19-001"
  "REQ-23558-8.17.3.22-001"]
def ecsTarget (address : String) : Target := .url address

/-! ## Leading and partner ECSP (clause 8.18) -/

/-- An EAS discovery request towards an EES of ECSP B, with possibly the EES of a partner ECSP
that the ECS gave. -/
structure FederatedDiscovery where
  request : DiscoveryRequest
  partnerEes : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-23558-8.18.2.3.2-001"]
def federatedDiscovery (request : DiscoveryRequest) (partnerEes : Option String) :
    FederatedDiscovery := { request, partnerEes }

/-- The EES may use edge node sharing (ENS) when the request names an EES of a partner or the
EAS is not available; without the partner information it may retrieve it from its ECS. -/
inductive EnsStep where
  | serveLocally
  | askPartner (ees : String)
  | retrievePartnerEes (ensIndication : Bool)
  deriving Repr, DecidableEq

@[req "REQ-23558-8.18.2.3.2-002" "REQ-23558-8.18.2.3.2-003" "REQ-23558-8.18.2.3.2-004"]
def ensStep (available : Bool) (r : FederatedDiscovery) : EnsStep :=
  match r.partnerEes with
  | some p => .askPartner p
  | none => if available then .serveLocally else .retrievePartnerEes true

theorem ensStep_local (r : FederatedDiscovery) (h : r.partnerEes = none) :
    ensStep true r = .serveLocally := by
  simp [ensStep, h]

/-- A message relayed between the leading and the partner EES. -/
structure Relayed where
  body : String
  ecspId : String
  eesId : String
  deriving Repr, DecidableEq

/-- EDGE-1 and EDGE-3 messages may be relayed over EDGE-9 between the leading and the partner
EES, with the identifiers of the sender; so the AC can change EAS within a partner ECSP, to
another one or back to the leading ECSP. -/
@[req "REQ-23558-8.18.2.4.1-001" "REQ-23558-8.18.2.4.1-002"]
def relay (body ecspId eesId : String) : Relayed := { body, ecspId, eesId }

/-- A partner EES that may subscribe to the core network of the leading operator interacts with
it as the events require. -/
@[req "REQ-23558-8.18.2.4.6-001"]
def partnerCoreAccess (policyAllows subscribed : Bool) : Bool := policyAllows && subscribed

/-! ## The common EAS (clauses 8.19, 8.20 and annex E) -/

/-- The EESs that receive an announcement: pre-configured ones of the same EDN, or those that
the EEC gave during EAS information provisioning. -/
@[req "REQ-23558-8.19.2-001" "REQ-23558-8.19.2-002"]
def announcementReceivers (preconfigured fromEec : List String) : List String :=
  if preconfigured.isEmpty then fromEec else preconfigured

/-- The receiving EES accepts the announcement, or answers with a failure and the reason. -/
@[req "REQ-23558-8.19.2-003"]
def receiveAnnouncement (known : Store EasKey) (group : String) (eas : EasKey) :
    Store EasKey × Option String :=
  match known.get group with
  | none => (known.put group eas, none)
  | some k => (known, if k = eas then none else some "a different common EAS is stored")

/-- The information on a common EAS in the ECS-ER. -/
structure CommonEasInfo where
  edn : String
  eesId : String
  eas : EasKey
  groupId : String
  kpiMs : Option Nat := none
  deriving Repr, DecidableEq

/-- A request to obtain the common EAS names the EASID and the group, and may name the bundle
and its main EAS. -/
structure ObtainEasRequest where
  easId : String
  groupId : String
  bundleEasIds : List String := []
  mainEasId : Option String := none
  bundleId : Option String := none
  deriving Repr, DecidableEq

/-- The common EASs of the groups. -/
abbrev CommonEasStore := List CommonEasInfo

/-- The stored information of a group for an EASID. -/
@[req "REQ-23558-8.20.2.2-001"]
def obtainEas (s : CommonEasStore) (r : ObtainEasRequest) : Option CommonEasInfo :=
  s.find? fun i => i.eas.easId == r.easId && i.groupId == r.groupId

/-- The ECS-ER stores the common EAS of a group, or rejects the request with the information
already stored. -/
@[req "REQ-23558-8.20.2.3-001" "REQ-23558-8.20.2.3-002" "REQ-23558-8.20.3.5-001"]
def storeCommonEas (s : CommonEasStore) (i : CommonEasInfo) :
    CommonEasStore × Option CommonEasInfo :=
  match obtainEas s { easId := i.eas.easId, groupId := i.groupId } with
  | some k => (s, some k)
  | none => (i :: s, none)

/-- Once stored, the common EAS of a group and EASID does not change: every later request
obtains the same one. -/
theorem storeCommonEas_stable (s : CommonEasStore) (i j k : CommonEasInfo)
    (h : (storeCommonEas s i).2 = none) (hj : (storeCommonEas (storeCommonEas s i).1 j).2 = some k)
    (he : j.eas.easId = i.eas.easId) (hg : j.groupId = i.groupId) : k = i := by
  unfold storeCommonEas at h
  split at h
  · simp at h
  · rename_i hn
    have h1 : (storeCommonEas s i).1 = i :: s := by
      simp [storeCommonEas, hn]
    have h2 : obtainEas (i :: s) { easId := j.eas.easId, groupId := j.groupId } = some i := by
      simp [obtainEas, he, hg]
    rw [h1] at hj
    simp only [storeCommonEas, h2, Option.some.injEq] at hj
    exact hj.symm

/-- The procedures that support a common EAS: those of every deployment, then the announcement
without an ECS-ER, or the obtention and storage with one. -/
inductive CommonEasProcedure where
  | serviceProvisioning
  | easDiscovery
  | easInfoProvisioning
  | retrieveTEes
  | announcement
  | obtain
  | store
  deriving Repr, DecidableEq

@[req "REQ-23558-E.2.1-001" "REQ-23558-E.2.1-002" "REQ-23558-E.2.1-003"
  "REQ-23558-E.2.1-004"]
def baseProcedures : List CommonEasProcedure :=
  [.serviceProvisioning, .easDiscovery, .easInfoProvisioning, .retrieveTEes]

@[req "REQ-23558-E.2.1-005" "REQ-23558-E.2.1-006" "REQ-23558-E.2.1-007"
  "REQ-23558-E.2.1-008"]
def commonEasProcedures (ecsEr : Bool) : List CommonEasProcedure :=
  baseProcedures ++ if ecsEr then [.obtain, .store] else [.announcement]

/-- Without the repository function the request carries the application group profile, the
answer contains one common EES or several EESs, and the EES may already know the common EAS. -/
@[req "REQ-23558-E.2.2-001" "REQ-23558-E.2.2-002" "REQ-23558-E.2.2-003"]
def groupProvisioning (announced : Store EasKey) (group : String) (eess : List EesProfile) :
    List EesProfile × Option EasKey :=
  (eess, announced.get group)

/-! ## Edge server sets (clause 10) -/

/-- A set of equivalent edge servers, which share their context data and may be deployed in
different locations. -/
structure ServerSet where
  members : List (String × String)
  context : Store String := []
  deriving Repr, DecidableEq

/-- Any member of a set serves a request with the shared context: the members are
interchangeable. -/
@[req "REQ-23558-10.1-001" "REQ-23558-10.1-002"]
def ServerSet.serve (s : ServerSet) (member key : String) : Option String :=
  if s.members.any (·.1 == member) then s.context.get key else none

theorem ServerSet.serve_interchangeable (s : ServerSet) (a b k : String)
    (ha : s.members.any (·.1 == a) = true) (hb : s.members.any (·.1 == b) = true) :
    s.serve a k = s.serve b k := by
  simp [ServerSet.serve, ha, hb]

end FiveGLean.TS23558
