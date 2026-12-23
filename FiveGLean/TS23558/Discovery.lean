/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Instantiation
import FiveGLean.TS23558.Provisioning

/-!
# TS 23.558 clause 8.5: EAS discovery

The EEC (also an EAS, an EES or a CAS) asks an EES for the EASs that can serve it.

* `discover` is the processing of a discovery request: authorization, the EEC registration
  policy, the filters, the service areas, the ACR scenarios and dynamic instantiation;
* the subscription and notification form of the procedure;
* what the EEC does with the answer.

The main guarantee is `discover_serves`: every EAS that is returned serves the current or the
predicted location of the UE.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge)
open FiveGLean.Spec

/-! ## Requests -/

/-- The EAS discovery filters. An empty list or `none` filters nothing. -/
structure DiscoveryFilter where
  easIds : List String := []
  category : Option String := none
  /-- Geographical locations (an area or a route) where the service should be available. -/
  route : List Location := []
  /-- Topological area where the service should be available. -/
  topo : Option TopoArea := none
  /-- Longest acceptable response time. -/
  maxResponseMs : Option Nat := none
  deriving Repr, DecidableEq

/-- An EAS discovery request. -/
structure DiscoveryRequest where
  /-- EEC identifier, or the identifier of another requestor. -/
  requestor : String
  credentials : Option String := none
  filter : DiscoveryFilter := {}
  location : Option Location := none
  predicted : Option Location := none
  /-- Latest time at which the UE may reach the predicted location. -/
  predictionExpiry : Option Nat := none
  continuityRequired : Bool := false
  /-- ACR scenarios supported by the AC, the preferred ones first, and by the EEC. -/
  acScenarios : List AcrScenario := []
  acPreferred : List AcrScenario := []
  eecScenarios : List AcrScenario := []
  selectionRequested : Bool := false
  suppressInstantiation : Bool := false
  dynamicEec : Bool := false
  deriving Repr, DecidableEq

/-- Indication that instantiation is not to be triggered: instantiable EAS information is
returned instead (and the EES does not instantiate). -/
@[req "REQ-23558-8.5.3.2-001" "REQ-23558-8.5.3.4-003"]
def suppressRequest (r : DiscoveryRequest) : DiscoveryRequest :=
  { r with suppressInstantiation := true }

/-- The request carries the latest time at which the UE may reach the predicted location. -/
@[req "REQ-23558-8.5.3.2-002" "REQ-23558-8.5.2.2-001"]
def discoveryRequest (requestor credential : String) (filter : DiscoveryFilter)
    (continuity : Bool) (location predicted : Option Location) (expiry : Option Nat) :
    DiscoveryRequest :=
  { requestor, credentials := some credential, filter, continuityRequired := continuity,
    location, predicted, predictionExpiry := expiry }

/-! ## What the EES knows -/

/-- What an authorization covers: one EAS, a category of EASs or the whole EDN. -/
inductive AuthScope where
  | eas (easId : String)
  | category (name : String)
  | edn
  deriving Repr, DecidableEq

/-- The authorization check may apply to an individual EAS, to a category or to the EDN. -/
@[req "REQ-23558-8.5.2.2-003" "REQ-23558-8.5.2.3.2-003"]
def AuthScope.covers : AuthScope → EasProfile → Bool
  | .eas i, p => p.key.easId == i
  | .category c, p => p.category == c
  | .edn, _ => true

/-- The policy of an EES for discovery. -/
structure DiscoveryPolicy where
  validCredential : String → Bool
  grants : String → List AuthScope := fun _ => [.edn]
  requireRegistration : Bool := false
  /-- The EES supports the suppression of the instantiation triggering. -/
  supportsSuppress : Bool := true
  /-- The EES can ask the ECSP management system to instantiate. -/
  canInstantiate : Bool := true
  lifetime : Option Nat := none

/-- The knowledge of an EES for discovery. -/
structure DiscoveryServer where
  eass : EasRegistry := []
  registeredEecs : List String := []
  /-- EASs that can be instantiated, and how long it takes. -/
  instantiable : List Instantiable := []
  /-- Scenarios supported by the EES itself. -/
  scenarios : List AcrScenario := []

/-! ## Selection of EASs -/

/-- The EAS matches the filters: EASID, category, response time and the required area or route. -/
@[req "REQ-23558-8.5.2.2-015" "REQ-23558-8.5.2.3.3-005"]
def matchesFilter (f : DiscoveryFilter) (p : EasProfile) : Bool :=
  (f.easIds.isEmpty || f.easIds.contains p.key.easId) &&
  f.category.all (· == p.category) &&
  f.maxResponseMs.all (fun m => p.responseMs.all (· ≤ m)) &&
  (f.route.isEmpty || f.route.any p.serves) &&
  f.topo.all (fun t => p.area.topo.all fun a =>
    t.cells.any a.cells.contains || t.tais.any a.tais.contains)

/-- An EAS can serve the UE at its current or at its predicted location. With no location at all
the area excludes nothing. -/
def servesUe (location predicted : Option Location) (p : EasProfile) : Bool :=
  match location, predicted with
  | none, none => true
  | l, m => l.any p.serves || m.any p.serves

/-- When the UE location and the predicted location are both outside the service area of an EAS,
the EES does not include that EAS in the answer. -/
@[req "REQ-23558-8.5.2.2-020" "REQ-23558-8.5.2.3.3-003"]
def excludeOutOfArea (location predicted : Option Location) (l : List EasProfile) :
    List EasProfile :=
  l.filter (servesUe location predicted)

/-- With a predicted location the answer may contain an EAS that cannot serve the UE where it is
now. -/
@[req "REQ-23558-8.5.2.2-021"]
theorem excludeOutOfArea_predicted (here there : Location) (p : EasProfile)
    (l : List EasProfile) (hp : p ∈ l) (h : p.serves there = true) :
    p ∈ excludeOutOfArea (some here) (some there) l :=
  List.mem_filter.mpr ⟨hp, by simp [servesUe, h]⟩

/-- The scenarios common to the AC, the EEC, the EES and the EAS, those that the AC prefers
first. -/
@[req "REQ-23558-8.5.2.2-004" "REQ-23558-8.5.2.3.3-002"]
def discoveryScenarios (r : DiscoveryRequest) (ees : List AcrScenario) (p : EasProfile) :
    List AcrScenario :=
  let common := commonScenarios r.acScenarios [r.eecScenarios, ees, p.scenarios]
  common.filter r.acPreferred.contains ++ common.filter (!r.acPreferred.contains ·)

/-- When service continuity is required, an EAS is only returned if a scenario is supported by
all of the AC, the EEC, the EES and the EAS. -/
def continuityOk (r : DiscoveryRequest) (ees : List AcrScenario) (p : EasProfile) : Bool :=
  !r.continuityRequired || !(discoveryScenarios r ees p).isEmpty

/-- The EASs registered at the EES that the request may receive. -/
def candidates (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) : List EasProfile :=
  excludeOutOfArea r.location r.predicted <|
    (EasRegistry.alive now s.eass).filter fun p =>
      matchesFilter r.filter p && (policy.grants r.requestor).any (·.covers p) &&
      continuityOk r s.scenarios p

/-- With the EAS selection request indicator the EES returns one selected EAS. -/
@[req "REQ-23558-8.5.2.2-002"]
def applySelection (selection : Bool) (l : List EasProfile) : List EasProfile :=
  if selection then l.take 1 else l

/-- An instantiable EAS may be identified as target when it can be running before the UE is
expected. -/
@[req "REQ-23558-8.5.2.2-006"]
def deployableInTime (horizon : Option Nat) (i : Instantiable) : Bool :=
  horizon.all (i.deploymentTime ≤ ·)

/-- The instantiable EASs that match the requested EASIDs. -/
def instantiableFor (s : DiscoveryServer) (r : DiscoveryRequest) : List Instantiable :=
  s.instantiable.filter fun i =>
    r.filter.easIds.contains i.easId && deployableInTime r.predictionExpiry i

/-! ## Processing a discovery request -/

/-- The answer of the EES. -/
inductive DiscoveryResponse where
  | success (eas : List EasProfile) (instantiable : List Instantiable)
      (inProgress : List Instantiable) (lifetime : Option Nat)
  | reject (cause : String)
  deriving Repr, DecidableEq

/-- The failure cause that asks the EEC to register first. -/
def registrationRequired : String := "EEC registration required"

/-- The EES processes a discovery request. It refuses an unauthorized requestor and, when its
policy requires it, one that is not registered. It returns the matching EASs. When there is
none, it either triggers the instantiation of the instantiable ones (the answer says that it is
in progress and how long it takes), or, if the triggering is suppressed and it supports that,
reports them as instantiable; otherwise it rejects the request. -/
@[req "REQ-23558-8.5.2.2-018" "REQ-23558-8.5.2.2-019" "REQ-23558-8.5.2.2-014"
  "REQ-23558-5.2.4.2-001"]
def discover (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) : DiscoveryResponse :=
  if !r.credentials.any policy.validCredential then .reject "not authorized"
  else if policy.requireRegistration && !s.registeredEecs.contains r.requestor then
    .reject registrationRequired
  else
    let found := applySelection r.selectionRequested (candidates policy now s r)
    let possible := instantiableFor s r
    if !found.isEmpty then .success found [] [] policy.lifetime
    else if possible.isEmpty then .reject "EAS cannot be determined"
    else if r.suppressInstantiation && policy.supportsSuppress then
      .success [] possible [] policy.lifetime
    else if !r.suppressInstantiation && policy.canInstantiate then
      .success [] [] possible policy.lifetime
    else .reject "EAS cannot be determined"

/-- Every EAS returned is one of the candidates. -/
theorem discover_candidates (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (l : List EasProfile) (a b : List Instantiable) (t : Option Nat)
    (h : discover policy now s r = .success l a b t) (p : EasProfile) (hp : p ∈ l) :
    p ∈ candidates policy now s r := by
  have sel : ∀ q, q ∈ applySelection r.selectionRequested (candidates policy now s r) →
      q ∈ candidates policy now s r := by
    intro q hq
    unfold applySelection at hq
    split at hq
    · exact List.mem_of_mem_take hq
    · exact hq
  unfold discover at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; exact sel p hp)
    | (cases h; simp at hp)
    | (simp at h)

/-- Every EAS that a discovery returns serves the current or the predicted location. -/
theorem discover_serves (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (l : List EasProfile) (a b : List Instantiable) (t : Option Nat)
    (h : discover policy now s r = .success l a b t) (p : EasProfile) (hp : p ∈ l) :
    servesUe r.location r.predicted p = true :=
  (List.mem_filter.mp (discover_candidates policy now s r l a b t h p hp)).2

/-- With the selection indicator at most one EAS is returned. -/
theorem discover_selected (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (l : List EasProfile) (a b : List Instantiable) (t : Option Nat)
    (hs : r.selectionRequested = true) (h : discover policy now s r = .success l a b t) :
    l.length ≤ 1 := by
  have key : (applySelection r.selectionRequested (candidates policy now s r)).length ≤ 1 := by
    simp only [applySelection, hs, ite_true, List.length_take]
    omega
  unfold discover at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; exact key)
    | (cases h; simp)
    | (simp at h)

/-- When the triggering is suppressed, the answer never says that an instantiation is in
progress: nothing was triggered. -/
theorem discover_suppressed (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (l : List EasProfile) (a b : List Instantiable) (t : Option Nat)
    (hs : r.suppressInstantiation = true) (h : discover policy now s r = .success l a b t) :
    b = [] := by
  unfold discover at h
  simp only [hs, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ite_false] at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (simp at h)

/-- Soundness of the whole answer. A returned EAS is registered and alive, passes every filter,
is covered by an authorization of the requestor, supports a common ACR scenario when
continuity is required, and serves the UE. -/
theorem discover_sound (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (l : List EasProfile) (a b : List Instantiable) (t : Option Nat)
    (h : discover policy now s r = .success l a b t) (p : EasProfile) (hp : p ∈ l) :
    p ∈ EasRegistry.alive now s.eass ∧ matchesFilter r.filter p = true ∧
      (∃ c ∈ policy.grants r.requestor, c.covers p = true) ∧
      (r.continuityRequired = true → discoveryScenarios r s.scenarios p ≠ []) ∧
      servesUe r.location r.predicted p = true := by
  have hc := discover_candidates policy now s r l a b t h p hp
  obtain ⟨hf, hs⟩ := List.mem_filter.mp hc
  obtain ⟨halive, hcond⟩ := List.mem_filter.mp hf
  simp only [Bool.and_eq_true, List.any_eq_true] at hcond
  refine ⟨halive, hcond.1.1, hcond.1.2, ?_, hs⟩
  intro hr hempty
  have := hcond.2
  simp [continuityOk, hr, hempty] at this

/-- Nothing is returned to a requestor without a valid credential, and nothing to an
unregistered EEC when the policy requires the registration. -/
theorem discover_authorized (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (l : List EasProfile) (a b : List Instantiable) (t : Option Nat)
    (h : discover policy now s r = .success l a b t) :
    (∃ c, r.credentials = some c ∧ policy.validCredential c = true) ∧
      (policy.requireRegistration = true → r.requestor ∈ s.registeredEecs) := by
  unfold discover at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i hr
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
      refine ⟨?_, fun hq => ?_⟩
      · cases hcr : r.credentials with
        | none => rw [hcr] at hc; cases hc
        | some c => exact ⟨c, rfl, by rw [hcr] at hc; simpa using hc⟩
      · simp only [hq, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false,
          List.contains_iff_mem] at hr
        exact hr

/-- Completeness: an authorized request without selection gets every registered EAS that is
alive, matches, is authorized, supports the continuity and serves the UE. -/
theorem discover_complete (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (r : DiscoveryRequest) (p : EasProfile)
    (hcred : r.credentials.any policy.validCredential = true)
    (hreg : policy.requireRegistration = true → r.requestor ∈ s.registeredEecs)
    (hsel : r.selectionRequested = false)
    (halive : p ∈ EasRegistry.alive now s.eass) (hm : matchesFilter r.filter p = true)
    (ha : ∃ c ∈ policy.grants r.requestor, c.covers p = true)
    (hcont : r.continuityRequired = true → discoveryScenarios r s.scenarios p ≠ [])
    (hserve : servesUe r.location r.predicted p = true) :
    ∃ l, discover policy now s r = .success l [] [] policy.lifetime ∧ p ∈ l := by
  have hok : continuityOk r s.scenarios p = true := by
    unfold continuityOk
    cases hr : r.continuityRequired with
    | false => rfl
    | true =>
      cases hd : discoveryScenarios r s.scenarios p with
      | nil => exact absurd hd (hcont hr)
      | cons _ _ => rfl
  have hcand : p ∈ candidates policy now s r := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨halive, ?_⟩, hserve⟩
    simp only [Bool.and_eq_true, List.any_eq_true]
    exact ⟨⟨hm, ha⟩, hok⟩
  have hfound : applySelection r.selectionRequested (candidates policy now s r) =
      candidates policy now s r := by simp [applySelection, hsel]
  have hreg' : (policy.requireRegistration && !s.registeredEecs.contains r.requestor) = false := by
    cases hq : policy.requireRegistration with
    | false => rfl
    | true =>
      have h1 : s.registeredEecs.contains r.requestor = true :=
        List.contains_iff_mem.mpr (hreg hq)
      rw [h1]
      rfl
  have hne : (candidates policy now s r).isEmpty = false := by
    cases h : candidates policy now s r with
    | nil => rw [h] at hcand; cases hcand
    | cons _ _ => rfl
  refine ⟨candidates policy now s r, ?_, hcand⟩
  simp only [discover, hcred, Bool.not_true, Bool.false_eq_true, ite_false, hreg', hfound, hne,
    Bool.not_false, ite_true]

/-- The EES triggers the instantiation only when the EEC did not suppress it. -/
@[req "REQ-23558-8.5.2.2-012" "REQ-23558-8.5.2.2-013" "REQ-23558-8.5.2.2-016"]
def triggersInstantiation (policy : DiscoveryPolicy) (r : DiscoveryRequest)
    (status : InstStatus) : Bool :=
  shouldTrigger .discoveryRequest status r.suppressInstantiation && policy.canInstantiate

/-- The EES may collect analytics to check that an EAS meets the KPIs that the AC requires. -/
@[req "REQ-23558-8.5.2.2-011"]
def meetsKpi (measuredMs : EasKey → Option Nat) (limit : Option Nat) (p : EasProfile) : Bool :=
  limit.all fun m => (measuredMs p.key).all (· ≤ m)

/-- The EES may influence the traffic in advance for the selected EAS when the service needs a
response time and the EAS does not influence the traffic itself. -/
@[req "REQ-23558-8.5.2.2-005"]
def influenceInAdvance (desiredResponseMs : Option Nat) (p : EasProfile) : Bool :=
  desiredResponseMs.isSome && !p.influencesTraffic

/-- The EAS of an application group has its DNAI among the candidate DNAIs common to all UEs. -/
@[req "REQ-23558-8.5.2.2-007" "REQ-23558-8.5.2.2-010"]
def groupCandidates (common : List String) (l : List EasProfile) : List EasProfile :=
  l.filter fun p => p.dnais.any common.contains

/-- The EES may already know the common EAS of an application group; a newly selected one is
announced to the other EESs when there is no ECS-ER. -/
@[req "REQ-23558-8.5.2.2-008" "REQ-23558-8.5.2.2-009" "REQ-23558-E.2.2-003"]
def commonEas (stored : Option EasKey) (selected : EasKey) (ecsEr : Bool)
    (others : List String) : EasKey × List (String × EasKey) :=
  match stored with
  | some k => (k, [])
  | none => (selected, if ecsEr then [] else others.map (·, selected))

theorem commonEas_stored (k sel : EasKey) (er : Bool) (o : List String) :
    (commonEas (some k) sel er o).1 = k := rfl

/-! ## The EEC with the answer -/

/-- What the EEC does next. -/
inductive EecAction where
  | useEndpoint (eas : List EasKey)
  | waitAndRetry (delay : Nat)
  | registerThenResend
  | resend
  | provisionEasInfo (easId : String)
  | subscribe
  deriving Repr, DecidableEq

/-- The EEC selects among the discovered EASs; it may select one or more of them for an AC. -/
@[req "REQ-23558-8.5.1-002"]
def eecSelect (wanted : EasProfile → Bool) (discovered : List EasProfile) : List EasKey :=
  (discovered.filter wanted).map (·.key)

/-- The EEC uses the end point of an instantiated EAS for the outgoing application traffic; for
an instantiation in progress it waits for the time given in the answer and asks again, or
subscribes. -/
@[req "REQ-23558-8.5.2.2-022" "REQ-23558-8.5.2.2-017" "REQ-23558-8.5.2.2-026"
  "REQ-23558-5.2.4.2-002"]
def eecOnDiscovery (subscribed : Bool) (r : DiscoveryResponse) : List EecAction :=
  match r with
  | .success eas _ inProgress _ =>
    if !eas.isEmpty then [.useEndpoint (eas.map (·.key))]
    else match inProgress with
      | i :: _ => if subscribed then [.waitAndRetry i.deploymentTime]
                  else [.subscribe, .waitAndRetry i.deploymentTime]
      | [] => []
  | .reject c => if c = registrationRequired then [.registerThenResend] else [.resend]

/-- A rejection for lack of registration makes the EEC register before it resends. -/
@[req "REQ-23558-8.5.2.2-027" "REQ-23558-8.5.2.2-028"]
theorem eecOnDiscovery_registration (s : Bool) :
    eecOnDiscovery s (.reject registrationRequired) = [.registerThenResend] := by
  simp [eecOnDiscovery]

/-- The same rules apply to a failed subscription request. -/
@[req "REQ-23558-8.5.2.3.2-011" "REQ-23558-8.5.2.3.2-012"]
def eecOnSubscriptionFailure (cause : String) : EecAction :=
  if cause = registrationRequired then .registerThenResend else .resend

/-- The EEC may cache the EAS information and, when a Lifetime came with it, only for that
long. -/
@[req "REQ-23558-8.5.2.2-024" "REQ-23558-8.5.2.2-025" "REQ-23558-8.5.2.3.3-008"
  "REQ-23558-8.5.2.3.3-009"]
def cacheEas (now : Nat) (r : DiscoveryResponse) : Option (Cached (List EasProfile)) :=
  match r with
  | .success eas _ _ lifetime => some { value := eas, received := now, lifetime }
  | .reject _ => none

/-- The EEC may use the overlap of the EAS geographical service areas to prepare continuity:
the EASs that also serve the predicted location. -/
@[req "REQ-23558-8.5.2.2-023" "REQ-23558-8.5.2.3.3-007"]
def overlapping (next : Location) (discovered : List EasProfile) : List EasProfile :=
  discovered.filter (·.serves next)

/-- A connection to a selected EAS, which may use the EDN configuration information. -/
structure Connection where
  eas : EasKey
  eesId : String
  dnn : Option String
  acrSubscription : Bool
  deriving Repr, DecidableEq

@[req "REQ-23558-8.5.1-004"]
def connect (eas : EasKey) (eesId : String) (edn : Option SessionInfo) (wantsAcrEvents : Bool) :
    Connection :=
  { eas, eesId, dnn := edn.map (·.dnn), acrSubscription := wantsAcrEvents }

/-! ## Discovery subscriptions (clause 8.5.2.3) -/

/-- The events to which an EEC can subscribe. -/
inductive DiscoveryEvent where
  | availabilityChange
  | dynamicInfoChange
  deriving Repr, DecidableEq

/-- What a discovery subscription asks for. -/
structure DiscoverySubscription where
  event : DiscoveryEvent
  request : DiscoveryRequest
  /-- The EEC asks for the instantiation of the EAS to be triggered. -/
  trigger : Bool := false
  /-- EAS end points that the EES is to monitor. -/
  monitored : List String := []
  notifyEndpointChange : Bool := false
  deriving Repr, DecidableEq

/-- The discovery subscriptions of an EES. -/
abbrev DiscoverySubs := Subs DiscoverySubscription

/-- The subscription of an EEC: the identifier, the event, the filters and where to notify; the
EES answers with the identifier and may give an expiration time. -/
@[req "REQ-23558-8.5.2.3.2-001" "REQ-23558-8.5.2.3.2-002" "REQ-23558-8.5.2.3.2-005"]
def subscribeDiscovery (s : DiscoverySubs) (id : String) (target : Target)
    (sub : DiscoverySubscription) (expiry : Option Nat) :
    DiscoverySubs × String × Option Nat :=
  Subs.subscribe s id { subscriber := sub.request.requestor, target, filter := sub } expiry

/-- The EES accepts the subscription, unless the EEC has to register first, or the request is
for dynamic information and no instantiated EAS can be determined. -/
@[req "REQ-23558-8.5.2.3.2-009" "REQ-23558-8.5.2.3.2-010"]
def screenSubscription (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (sub : DiscoverySubscription) : Option String :=
  if policy.requireRegistration && !s.registeredEecs.contains sub.request.requestor then
    some registrationRequired
  else if sub.event = .dynamicInfoChange && (candidates policy now s sub.request).isEmpty then
    some "EAS cannot be determined"
  else none

/-- What the EES does about a requested EAS that is not running, on a subscription: with the
triggering indication it may instantiate it, with the suppress indication it only reports the
instantiable information, and otherwise it does neither. -/
inductive InstAnswer where
  | trigger
  | report
  | nothing
  deriving Repr, DecidableEq

@[req "REQ-23558-8.5.2.3.2-008" "REQ-23558-8.5.3.4-002"]
def onInstantiationIndication (sub : DiscoverySubscription) (status : InstStatus) : InstAnswer :=
  if sub.trigger then
    if status = .instantiable then .trigger else .nothing
  else if sub.request.suppressInstantiation then .report
  else .nothing

theorem onInstantiationIndication_suppress (sub : DiscoverySubscription) (s : InstStatus)
    (h : sub.trigger = false) : onInstantiationIndication sub s ≠ .trigger := by
  unfold onInstantiationIndication
  simp only [h, Bool.false_eq_true, ite_false]
  split <;> simp

/-- The EES may use the capabilities of the core network, such as the UE location, for the
subscription. -/
@[req "REQ-23558-8.5.2.3.2-004" "REQ-23558-8.5.2.3.4-002"]
def withCoreLocation (core : String → Option Location) (ueId : String)
    (sub : DiscoverySubscription) : DiscoverySubscription :=
  { sub with request := { sub.request with location := sub.request.location.or (core ueId) } }

/-- An update may change the filters and the expiration time. -/
@[req "REQ-23558-8.5.2.3.4-001" "REQ-23558-8.5.2.3.4-003"]
def updateDiscoverySubscription (now : Nat) (s : DiscoverySubs) (id : String)
    (sub : DiscoverySubscription) (expiry : Option Nat) :
    Option (DiscoverySubs × Option Nat) :=
  (Subs.update now s id (fun old => { old with filter := sub }) expiry).map (·, expiry)

/-- The EEC sends the update before the expiration time. -/
@[req "REQ-23558-8.5.2.3.2-006" "REQ-23558-8.5.2.3.4-004"]
def discoveryRefreshDue (sent : Nat) (expiry : Option Nat) : Bool :=
  FiveGLean.TS29558.refreshInTime sent expiry

/-- Otherwise the EES treats the EEC as implicitly unsubscribed. -/
@[req "REQ-23558-8.5.2.3.2-007" "REQ-23558-8.5.2.3.4-005"]
def currentDiscoverySubs (now : Nat) (s : DiscoverySubs) : DiscoverySubs := Subs.current now s

/-- A discovery notification: the EASs that now answer the subscription and the instantiable
information. -/
structure DiscoveryNotification where
  target : Target
  eas : List EasProfile
  instantiable : List Instantiable := []
  deriving Repr, DecidableEq

/-- The notifications to the current subscribers, at their Notification Target Address; an EAS
outside whose service area the UE is is not in the list. -/
@[req "REQ-23558-8.5.3.4-001" "REQ-23558-8.5.2.3.3-004" "REQ-23558-5.2.7.2-001" "REQ-23558-5.2.7.2-002"]
def notifyDiscovery (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (subs : DiscoverySubs) : List DiscoveryNotification :=
  (currentDiscoverySubs now subs).map fun e =>
    { target := e.2.value.target,
      eas := candidates policy now s e.2.value.filter.request,
      instantiable := instantiableFor s e.2.value.filter.request }

/-- No notification carries an EAS that does not serve the UE of the subscription. -/
theorem notifyDiscovery_serves (policy : DiscoveryPolicy) (now : Nat) (s : DiscoveryServer)
    (subs : DiscoverySubs) (n : DiscoveryNotification)
    (h : n ∈ notifyDiscovery policy now s subs) (p : EasProfile) (hp : p ∈ n.eas) :
    ∃ e ∈ subs, e.2.live now = true ∧
      servesUe e.2.value.filter.request.location e.2.value.filter.request.predicted p = true := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2, (List.mem_filter.mp hp).2⟩

/-- For the change of dynamic information the EES may monitor, with analytics, the end points
that the EEC gave, or else all registered ones. -/
@[req "REQ-23558-8.5.2.3.3-001" "REQ-23558-8.5.3.4-004"]
def monitoredEndpoints (sub : DiscoverySubscription) (registered : List String) : List String :=
  if sub.monitored.isEmpty then registered else sub.monitored

/-- On a notification the EEC uses the end point of an instantiated EAS that it selects; for one
that is not yet instantiated it may send an EAS information provisioning request with the
selected EASID. -/
@[req "REQ-23558-8.5.2.3.3-006" "REQ-23558-8.5.2.3.3-010"]
def eecOnNotification (n : DiscoveryNotification) : List EecAction :=
  if !n.eas.isEmpty then [.useEndpoint (n.eas.map (·.key))]
  else (n.instantiable.map fun i => .provisionEasInfo i.easId)

end FiveGLean.TS23558
