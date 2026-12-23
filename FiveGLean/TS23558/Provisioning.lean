/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Registration

/-!
# TS 23.558 clause 8.3: service provisioning

The EEC learns from an Edge Configuration Server (ECS) which EESs can serve it.

* where the EEC finds the address of the ECS (clauses 8.3.1 and 8.3.2);
* how the ECS identifies the EESs, asks a partner ECS, or rejects the request (clause
  8.3.3.2.2);
* the subscription form of the procedure (clause 8.3.3.2.3);
* what the EEC does with the answer: cache, lifetime, roaming, selection.

The satellite cases of clause 11 are at the end.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge)
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## The ECS address (clauses 8.3.1 and 8.3.2) -/

/-- The sources of ECS configuration information that an EEC can have. -/
structure EcsSources where
  /-- Delivered by the 5GC to a UE that can pass it to the EEC. -/
  from5gc : Option String := none
  /-- Delivered by an edge-aware AC over EDGE-5. -/
  fromAc : Option String := none
  /-- Pre-configured with the EEC, possibly for several ECSPs. -/
  preconfigured : List String := []
  deriving Repr, DecidableEq

/-- The 5GC delivers the ECS configuration information only to a UE that can pass it to the
EEC, and an AC only when it is configured with it and can communicate with the EEC. -/
@[req "REQ-23558-8.3.2.1-001" "REQ-23558-8.3.2.1-002"]
def deliveredSources (core : Option String) (ueCanDeliver : Bool) (ac : Option String)
    (acReachesEec : Bool) (preconfigured : List String) : EcsSources :=
  { from5gc := if ueCanDeliver then core else none,
    fromAc := if acReachesEec then ac else none,
    preconfigured }

/-- For the initial provisioning the EEC uses the information of the 5GC when it has it, and
otherwise a pre-configured address. -/
@[req "REQ-23558-8.3.2.1-003" "REQ-23558-8.3.2.1-004" "REQ-23558-8.3.1-001"]
def initialEcs (s : EcsSources) : Option String :=
  s.from5gc.or (s.preconfigured.head?.or s.fromAc)

theorem initialEcs_prefers_core (s : EcsSources) (a : String) (h : s.from5gc = some a) :
    initialEcs s = some a := by
  simp [initialEcs, h]

theorem initialEcs_preconfigured (s : EcsSources) (a : String) (l : List String)
    (h : s.from5gc = none) (hp : s.preconfigured = a :: l) : initialEcs s = some a := by
  simp [initialEcs, h, hp]

/-- An EEC that knows the ECS addresses of several ECSPs performs the provisioning once with
each ECS. -/
@[req "REQ-23558-8.3.1-002"]
def provisioningTargets (s : EcsSources) : List String :=
  (s.from5gc.toList ++ s.fromAc.toList ++ s.preconfigured).eraseDups

/-- Events after which provisioning is requested again. -/
inductive ProvisioningTrigger where
  | ueTriggered
  | ecsTriggered
  | eecReinstalled
  deriving Repr, DecidableEq

/-- While the UE consumes edge services, the UE or the ECS may trigger a new provisioning
request. A re-installed EEC has lost the information that it cached. The first component is what
remains of the cache, the second says that the provisioning is requested again. -/
@[req "REQ-23558-8.3.1-003" "REQ-23558-8.3.1-004"]
def onProvisioningTrigger {α : Type} (t : ProvisioningTrigger) (cache : Option α) :
    Option α × Bool :=
  (if t = .eecReinstalled then none else cache, true)

/-! ## The request -/

/-- A service provisioning request. -/
structure ProvisioningRequest where
  eecId : String
  credentials : Option String := none
  ueId : Option String := none
  /-- PLMN of the connectivity information. -/
  servingPlmn : Option String := none
  location : Option Location := none
  continuitySupport : Bool := false
  acProfiles : List AcProfile := []
  desiredEcsps : List String := []
  /-- Expected area of the application group. -/
  groupArea : Option Location := none
  /-- Latest time at which the UE may reach the predicted location (clause 8.3.3.3.2). -/
  predictionExpiry : Option Nat := none
  satelliteId : Option String := none
  deriving Repr, DecidableEq

/-- The request of an EEC that has been authorized, with the ECSPs that it prefers and, for an
application group, the expected area of the group profile. -/
@[req "REQ-23558-8.3.3.2.2-001" "REQ-23558-8.3.3.2.2-002" "REQ-23558-8.3.3.3.2-001"
  "REQ-23558-E.2.2-001"]
def provisioningRequest (eecId credential : String) (ueId : Option String)
    (plmn : Option String) (location : Option Location) (acs : List AcProfile)
    (preferred : List String) (predictionExpiry : Option Nat)
    (groupArea : Option Location := none) : ProvisioningRequest :=
  { eecId, credentials := some credential, ueId, servingPlmn := plmn, location,
    acProfiles := acs, desiredEcsps := preferred, predictionExpiry, groupArea }

/-! ## What the ECS knows -/

/-- An ECS that belongs to a partner ECSP. -/
structure PartnerEcs where
  address : String
  ecsp : String := ""
  /-- PLMNs whose UEs the partner serves. -/
  plmns : List String := []
  deriving Repr, DecidableEq

/-- The policy and configuration of an ECS. -/
structure EcsConfig where
  validCredential : String → Bool
  /-- Partner ECSs pre-configured or configured by OAM. -/
  configuredPartners : List PartnerEcs := []
  /-- Partner ECSs found through the ECS-ER. -/
  repositoryPartners : List PartnerEcs := []
  /-- The ECSP policy asks to retrieve provisioning information from the partner ECS. -/
  retrieveFromPartner : Bool := false
  homePlmn : String := ""
  /-- Lifetime of the provisioning information. -/
  lifetime : Option Nat := none

/-- The UE location: the one of the request, or else the one that the 3GPP core network gives. -/
@[req "REQ-23558-8.3.3.2.2-003" "REQ-23558-8.3.3.2.3.3-001" "REQ-23558-8.3.3.2.3.2-004"
  "REQ-23558-8.3.3.2.3.4-002"]
def resolveLocation (core : String → Option Location) (r : ProvisioningRequest) :
    Option Location :=
  r.location.or (r.ueId.bind core)

/-- The serving PLMN: the one that the EEC gives, or else the one that the NEF monitoring event
gives together with the roaming status. -/
@[req "REQ-23558-8.3.3.2.2-004" "REQ-23558-8.3.3.2.3.3-002"]
def resolvePlmn (nef : String → Option String) (r : ProvisioningRequest) : Option String :=
  r.servingPlmn.or (r.ueId.bind nef)

/-- The partner ECSs that the ECS knows: configured ones, those of the ECS-ER or both. -/
@[req "REQ-23558-8.3.3.2.2-013" "REQ-23558-8.3.3.2.3.3-005"]
def knownPartners (c : EcsConfig) : List PartnerEcs :=
  c.configuredPartners ++ c.repositoryPartners

/-- For a roaming UE the ECS determines the partner ECS (V-ECS) from the serving PLMN. -/
@[req "REQ-23558-8.3.3.2.2-005" "REQ-23558-8.3.3.2.3.3-003"]
def roamingPartners (c : EcsConfig) (plmn : Option String) : List PartnerEcs :=
  match plmn with
  | some p => if p = c.homePlmn then [] else (knownPartners c).filter (·.plmns.contains p)
  | none => []

/-! ## Identifying the EESs -/

/-- The EES offers an EASID: the EAS is registered there, or it can be instantiated there
before the UE is expected. -/
@[req "REQ-23558-8.3.3.2.2-006"]
def offersEas (horizon : Option Nat) (e : EesProfile) (easId : String) : Bool :=
  e.easIds.contains easId ||
    horizon.any fun t => e.instantiable.any fun i => i.easId == easId && i.deploymentTime ≤ t

/-- An EES is suitable for a request when its ECSP is acceptable, it offers one of the EASIDs of
the AC profiles and the UE (and the application group) are inside its service area. -/
@[req "REQ-23558-8.3.3.2.2-007" "REQ-23558-8.2.2-001"]
def suitable (r : ProvisioningRequest) (loc : Option Location) (e : EesProfile) : Bool :=
  (r.desiredEcsps.isEmpty || r.desiredEcsps.contains e.ecsp) &&
  (let wanted := r.acProfiles.flatMap (·.easIds)
   wanted.isEmpty || wanted.any (offersEas r.predictionExpiry e)) &&
  loc.all e.serves && r.groupArea.all e.serves

/-- The order of preference: EESs that support service continuity when the EEC needs it, then
the least loaded. -/
def preferredTo (continuityNeeded : Bool) (a b : EesProfile) : Bool :=
  let rank (e : EesProfile) : Nat := if continuityNeeded && !e.continuity then 1 else 0
  rank a < rank b || (rank a = rank b && a.load ≤ b.load)

/-- The EESs that the ECS identifies, the preferred ones first. -/
@[req "REQ-23558-8.3.3.2.2-010" "REQ-23558-8.3.3.2.2-011"]
def identifyEes (r : ProvisioningRequest) (loc : Option Location) (eess : List EesProfile) :
    List EesProfile :=
  (eess.filter (suitable r loc)).mergeSort (preferredTo r.continuitySupport)

theorem mem_identifyEes (r : ProvisioningRequest) (loc : Option Location)
    (eess : List EesProfile) (e : EesProfile) :
    e ∈ identifyEes r loc eess ↔ e ∈ eess ∧ suitable r loc e = true := by
  rw [identifyEes, List.mem_mergeSort, List.mem_filter]

/-- An identified EES serves the location of the UE. -/
theorem identifyEes_serves (r : ProvisioningRequest) (l : Location) (eess : List EesProfile)
    (e : EesProfile) (h : e ∈ identifyEes r (some l) eess) : e.serves l = true := by
  have hs := ((mem_identifyEes r (some l) eess e).mp h).2
  simp only [suitable, Option.all_some, Bool.and_eq_true] at hs
  exact hs.1.2

/-- For an application group the DNAI of the EES has to be among the candidate DNAIs that are
common to all the UEs of the group. -/
def atCommonDnai (candidates : List (List String)) (e : EesProfile) : Bool :=
  candidates.isEmpty || e.dnais.any fun d => candidates.all (·.contains d)

/-- The EESs for an application group, from the area of the group and the response time that the
AC requires, taking the candidate DNAIs of the UEs into account. -/
@[req "REQ-23558-8.3.3.2.2-009"]
def identifyGroupEes (r : ProvisioningRequest) (dnais : List (List String))
    (eess : List EesProfile) : List EesProfile :=
  (identifyEes r none eess).filter fun e => atCommonDnai dnais e &&
    r.acProfiles.all fun ac => ac.minimumResponseMs.all fun m => e.responseMs.all (· ≤ m)

/-- The EES information that the ECS-ER holds for application groups. -/
abbrev GroupRepository := Store (List EesProfile)

/-- The ECS takes the EES information of an application group from the ECS-ER when it is there,
and otherwise identifies the EESs and stores them there. -/
@[req "REQ-23558-8.3.3.2.2-008" "REQ-23558-E.2.2-002"]
def eesForGroup (repo : GroupRepository) (group : String) (identified : List EesProfile) :
    GroupRepository × List EesProfile :=
  match repo.get group with
  | some known => (repo, known)
  | none => (repo.put group identified, identified)

/-- All UEs of a group obtain the same EESs, whatever each of them would have selected. -/
theorem eesForGroup_common (repo : GroupRepository) (g : String) (a b : List EesProfile) :
    (eesForGroup (eesForGroup repo g a).1 g b).2 = (eesForGroup repo g a).2 := by
  cases h : repo.get g with
  | some k => simp [eesForGroup, h]
  | none => simp [eesForGroup, h, Store.get_put]

/-! ## The answer of the ECS -/

/-- The information that a roaming UE needs to establish a PDU session with an ECS. -/
structure SessionInfo where
  dnn : String
  snssai : String
  deriving Repr, DecidableEq

/-- The answer to a service provisioning request. -/
inductive ProvisioningResponse where
  | success (eess : List EesProfile) (partners : List PartnerEcs)
      (sessionInfo : Option SessionInfo) (lifetime : Option Nat)
  | reject (cause : String)
  deriving Repr, DecidableEq

/-- The list of partner ECSs when no suitable EES is found. -/
@[req "REQ-23558-8.3.3.2.2-012" "REQ-23558-8.3.3.2.3.3-004"]
def fallbackPartners (c : EcsConfig) (found : List EesProfile) (plmn : Option String) :
    List PartnerEcs :=
  if found.isEmpty then
    match roamingPartners c plmn with
    | [] => knownPartners c
    | l => l
  else roamingPartners c plmn

/-- The ECS answers with the identified EESs and partner ECSs, or rejects the request when it
has neither. -/
@[req "REQ-23558-8.3.3.2.2-017" "REQ-23558-8.3.3.2.3.2-008" "REQ-23558-5.2.6.2-001"
  "REQ-23558-5.2.2.2-001"]
def provision (c : EcsConfig) (core : String → Option Location) (nef : String → Option String)
    (eess : List EesProfile) (roamingInfo : Option SessionInfo) (r : ProvisioningRequest) :
    ProvisioningResponse :=
  if !r.credentials.any c.validCredential then .reject "not authorized"
  else
    let found := identifyEes r (resolveLocation core r) eess
    let plmn := resolvePlmn nef r
    let partners := fallbackPartners c found plmn
    if found.isEmpty && partners.isEmpty then .reject "no suitable EES or partner ECS"
    else .success found partners (if partners.isEmpty then none else roamingInfo) c.lifetime

/-- A successful answer always gives the EEC somewhere to go: an EES or a partner ECS. -/
theorem provision_useful (c : EcsConfig) (core : String → Option Location)
    (nef : String → Option String) (eess : List EesProfile) (info : Option SessionInfo)
    (r : ProvisioningRequest) (es : List EesProfile) (ps : List PartnerEcs)
    (si : Option SessionInfo) (lt : Option Nat)
    (h : provision c core nef eess info r = .success es ps si lt) : es ≠ [] ∨ ps ≠ [] := by
  unfold provision at h
  split at h
  · simp at h
  · simp only at h
    split at h
    · simp at h
    · rename_i hne
      cases h
      simp only [Bool.and_eq_true, List.isEmpty_iff, not_and] at hne
      by_cases he : identifyEes r (resolveLocation core r) eess = []
      · exact .inr (hne he)
      · exact .inl he

/-- A roaming UE that is sent to a partner ECS gets the information for the PDU session. -/
@[req "REQ-23558-8.3.3.2.2-016" "REQ-23558-8.3.3.2.3.3-007"]
def sessionInfoFor (partners : List PartnerEcs) (info : Option SessionInfo) :
    Option SessionInfo :=
  if partners.isEmpty then none else info

/-- When the policy asks for it, the ECS completes the EESs with those that the partner ECSs
return to a provisioning information retrieval. -/
@[req "REQ-23558-8.3.3.2.2-014" "REQ-23558-8.3.3.2.3.3-006"]
def withPartnerEes (c : EcsConfig) (query : PartnerEcs → List EesProfile)
    (partners : List PartnerEcs) (found : List EesProfile) : List EesProfile :=
  if c.retrieveFromPartner then found ++ partners.flatMap query else found

/-- For a bundle, the answer gives each EES together with the EASIDs of the bundle. -/
@[req "REQ-23558-8.3.3.2.2-015" "REQ-23558-8.3.3.2.3.3-008"]
def associatedEes (b : Bundle) (eess : List EesProfile) : List (String × List String) :=
  eess.filterMap fun e =>
    let held := b.members.filter e.easIds.contains
    if held.isEmpty then none else some (e.eesId, held)

/-! ## The behaviour of the EEC -/

/-- After an answer with a list of ECSs, the EEC may run the provisioning with them. -/
@[req "REQ-23558-8.3.3.2.2-018" "REQ-23558-8.3.3.2.3.3-009"]
def followUpEcs (r : ProvisioningResponse) : List String :=
  match r with
  | .success _ ps _ _ => ps.map (·.address)
  | .reject _ => []

/-- A UE that roams into a PLMN that the V-ECS supports may connect to that V-ECS. -/
@[req "REQ-23558-8.3.3.2.2-019"]
def visitedEcs (vPlmn : String) (partners : List PartnerEcs) : Option PartnerEcs :=
  partners.find? (·.plmns.contains vPlmn)

/-- Information cached by an entity, with the time at which it was received. -/
structure Cached (α : Type) where
  value : α
  received : Nat
  lifetime : Option Nat := none
  deriving Repr, DecidableEq

/-- Cached information may be reused, and only for the lifetime that came with it. -/
@[req "REQ-23558-8.3.3.2.2-020" "REQ-23558-8.3.3.2.2-021"]
def Cached.use {α : Type} (now : Nat) (c : Cached α) : Option α :=
  if c.lifetime.all (now < c.received + ·) then some c.value else none

theorem Cached.use_expired {α : Type} (now d : Nat) (c : Cached α) (h : c.lifetime = some d)
    (hn : c.received + d ≤ now) : c.use now = none := by
  simp [Cached.use, h]
  omega

/-- The EEC may prefer an EES that supports service continuity when it selects one for
registration, EAS discovery or T-EAS discovery. -/
@[req "REQ-23558-8.3.3.2.2-022" "REQ-23558-8.3.3.2.3.3-010"]
def selectEes (continuityNeeded : Bool) (eess : List EesProfile) : Option EesProfile :=
  (if continuityNeeded then eess.find? (·.continuity) else none).or eess.head?

theorem selectEes_continuity (eess : List EesProfile) (e : EesProfile) (he : e ∈ eess)
    (hc : e.continuity = true) : ∃ s, selectEes true eess = some s ∧ s.continuity = true := by
  cases hf : eess.find? (·.continuity) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    exact absurd hc this
  | some s => exact ⟨s, by simp [selectEes, hf], by simpa using List.find?_some hf⟩

/-! ## Subscription to service provisioning (clause 8.3.3.2.3) -/

/-- The EEC gives either a Notification Target Address or, when it needs the EEC triggering
service, the triggering request. -/
@[req "REQ-23558-8.3.3.2.3.2-003" "REQ-23558-8.16.1-001"]
def eecTarget (address ueId : String) (needsTriggering : Bool) : Target :=
  if needsTriggering then .trigger ueId else .url address

/-- The provisioning subscriptions of an ECS. -/
abbrev ProvisioningSubs := Subs ProvisioningRequest

/-- The ECS accepts the subscription of an authorized EEC and answers with the identifier and,
possibly, the expiration time. -/
@[req "REQ-23558-8.3.3.2.3.2-001" "REQ-23558-8.3.3.2.3.2-002" "REQ-23558-8.3.3.2.3.2-005"
  "REQ-23558-5.2.7.2-003"]
def subscribeProvisioning (c : EcsConfig) (s : ProvisioningSubs) (id : String) (target : Target)
    (r : ProvisioningRequest) (expiry : Option Nat) :
    Option (ProvisioningSubs × String × Option Nat) :=
  if r.credentials.any c.validCredential then
    some (Subs.subscribe s id { subscriber := r.eecId, target, filter := r } expiry)
  else none

/-- An update carries the identifier and may change the UE information, the AC profiles and the
expiration time; the answer may carry the new expiration time. -/
@[req "REQ-23558-8.3.3.2.3.4-001" "REQ-23558-8.3.3.2.3.4-003"]
def updateProvisioning (now : Nat) (s : ProvisioningSubs) (id : String)
    (r : ProvisioningRequest) (expiry : Option Nat) : Option (ProvisioningSubs × Option Nat) :=
  (Subs.update now s id (fun old => { old with filter := r }) expiry).map (·, expiry)

/-- The EEC has to send the update before the expiration time. -/
@[req "REQ-23558-8.3.3.2.3.2-006" "REQ-23558-8.3.3.2.3.4-004"]
def provisioningRefreshDue (sent : Nat) (expiry : Option Nat) : Bool :=
  FiveGLean.TS29558.refreshInTime sent expiry

/-- Otherwise the ECS treats the EEC as implicitly unsubscribed. -/
@[req "REQ-23558-8.3.3.2.3.2-007" "REQ-23558-8.3.3.2.3.4-005"]
def currentProvisioningSubs (now : Nat) (s : ProvisioningSubs) : ProvisioningSubs :=
  Subs.current now s

/-- The notifications that the ECS sends when its knowledge changes: to each current subscriber,
at its Notification Target Address, the new answer to its request. -/
@[req "REQ-23558-8.3.3.3.4-001"]
def notifyProvisioning (now : Nat) (answer : ProvisioningRequest → ProvisioningResponse)
    (s : ProvisioningSubs) : List (Target × ProvisioningResponse) :=
  (currentProvisioningSubs now s).map fun e =>
    (e.2.value.target, answer e.2.value.filter)

/-- No notification goes to an expired subscription. -/
theorem notifyProvisioning_live (now : Nat)
    (answer : ProvisioningRequest → ProvisioningResponse) (s : ProvisioningSubs)
    (n : Target × ProvisioningResponse) (h : n ∈ notifyProvisioning now answer s) :
    ∃ e ∈ s, e.2.live now = true ∧ n.1 = e.2.value.target := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2, rfl⟩

/-! ## Satellite access (clause 11) -/

/-- Without the UE serving satellite identifier in the request, the answer lists the EESs with
their satellite identifiers, and the EEC picks the one of its serving satellite if it knows it. -/
@[req "REQ-23558-11.1.1-002"]
def satelliteEes (serving : Option String) (eess : List EesProfile) : List EesProfile :=
  match serving with
  | some id => eess.filter (·.satelliteIds.contains id)
  | none => eess

/-- The ECS may ask an external server for the satellite and trajectory identifiers of the UE
location and route, and keeps the EESs whose profile matches them. -/
@[req "REQ-23558-11.1.2-002"]
def eesOnRoute (server : Location → Location → List String × List String)
    (current predicted : Location) (eess : List EesProfile) : List EesProfile :=
  let ids := server current predicted
  eess.filter fun e =>
    e.satelliteIds.any ids.1.contains && e.trajectoryIds.any ids.2.contains

/-- Without the serving satellite identifier, the EEC determines the EES from what it has, such
as the location and the time for which the UE stays under coverage. -/
@[req "REQ-23558-11.1.2-003"]
def eesByCoverage (location : Location) (stayFor : EesProfile → Nat) (eess : List EesProfile) :
    Option EesProfile :=
  (eess.filter (·.serves location)).foldl
    (fun best e => match best with
      | none => some e
      | some b => if stayFor b < stayFor e then some e else some b) none

end FiveGLean.TS23558
