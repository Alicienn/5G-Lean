/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Relocation

/-!
# TS 23.558 clause 8.8.3: the procedures of service continuity

Discovery of the T-EAS and retrieval of the T-EES, ACR launching, ACR information
subscription, EEL managed ACR, ACR status update, ACR parameters and the selected EES
declaration.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge)
open FiveGLean.Spec

/-! ## Discover T-EAS (clause 8.8.3.2) -/

/-- A T-EAS discovery request of an S-EAS or an S-EES. -/
structure TEasDiscovery where
  requester : String
  easId : String
  ueId : Option String := none
  location : Option Location := none
  appGroupId : Option String := none
  contentSync : Bool := false
  predictionExpiry : Option Nat := none
  expectedKpiMs : Option Nat := none
  minimumKpiMs : Option Nat := none
  deriving Repr, DecidableEq

/-- The S-EAS uses the procedure when it transfers the context itself, and the S-EES when it
decides to execute the ACR; a prediction expiration time may be included. -/
@[req "REQ-23558-8.8.3.2-001" "REQ-23558-8.8.3.2-002"]
def tEasDiscovery (requester easId : String) (predictionExpiry : Option Nat) : TEasDiscovery :=
  { requester, easId, predictionExpiry }

/-- The EAS may ask for the EASs that serve an application group with its EASID, in order to
synchronize content with them: the UEs of a group in different EDNs may use several common
EASs. -/
@[req "REQ-23558-8.8.3.2-003" "REQ-23558-4.13-001"]
def syncDiscovery (easId groupId : String) (servers : List EasProfile) : List EasProfile :=
  servers.filter fun p => p.key.easId == easId && p.appGroupId == some groupId

/-- Every EAS found serves the requested group with the requested EASID. -/
theorem syncDiscovery_group (e g : String) (l : List EasProfile) (p : EasProfile)
    (h : p ∈ syncDiscovery e g l) : p.key.easId = e ∧ p.appGroupId = some g := by
  have := (List.mem_filter.mp h).2
  simpa [Bool.and_eq_true] using this

/-- When the S-EES does not know the UE location it may obtain it from the core network. -/
@[req "REQ-23558-8.8.3.2-004"]
def withUeLocation (core : String → Option Location) (d : TEasDiscovery) : TEasDiscovery :=
  { d with location := d.location.or (d.ueId.bind core) }

/-- The S-EES puts into the filter the prediction expiration time and the KPIs that it received
from the EEC or the S-EAS. -/
@[req "REQ-23558-8.8.3.2-008"]
def forwardedFilter (fromEec fromSEas : TEasDiscovery) : TEasDiscovery :=
  { fromSEas with
    predictionExpiry := fromSEas.predictionExpiry.or fromEec.predictionExpiry
    expectedKpiMs := fromSEas.expectedKpiMs.or fromEec.expectedKpiMs
    minimumKpiMs := fromSEas.minimumKpiMs.or fromEec.minimumKpiMs }

/-- Which figures are used to evaluate a KPI. -/
inductive KpiBasis where
  | statistics
  | prediction
  deriving Repr, DecidableEq

/-- The S-EES and the T-EES choose statistics or predictions from the situation of the
discovery: predictions when the relocation is for a later time. -/
@[req "REQ-23558-8.8.3.2-006" "REQ-23558-8.8.3.2-011"]
def kpiBasis (predictionExpiry : Option Nat) : KpiBasis :=
  if predictionExpiry.isSome then .prediction else .statistics

/-- The EESs may collect the edge load performance to keep the T-EASs that satisfy the
expected or minimum KPIs of the AC. -/
@[req "REQ-23558-8.8.3.2-005" "REQ-23558-8.8.3.2-010" "REQ-23558-5.2.8.2-002"]
def kpiCandidates (measuredMs : EasKey → Option Nat) (d : TEasDiscovery)
    (l : List EasProfile) : List EasProfile :=
  l.filter (meetsKpi measuredMs (d.minimumKpiMs.or d.expectedKpiMs))

/-- With a prediction expiration time, an instantiable EAS may be identified as T-EAS when it
can be deployed in time. -/
@[req "REQ-23558-8.8.3.2-007"]
def instantiableTargets (d : TEasDiscovery) (l : List Instantiable) : List Instantiable :=
  l.filter fun i => i.easId == d.easId && deployableInTime d.predictionExpiry i

/-- The T-EES may trigger the instantiation of the T-EAS; the answer may then say that it is in
progress. -/
@[req "REQ-23558-8.8.3.2-009" "REQ-23558-8.8.3.2-013"]
def tEesInstantiate (i : List Instantiable) (canInstantiate : Bool) : DiscoveryResponse :=
  if canInstantiate && !i.isEmpty then .success [] [] i none else .reject "no T-EAS"

/-- The S-EES may cache the T-EAS information; on an instantiation in progress it subscribes or
asks again later. -/
@[req "REQ-23558-8.8.3.2-012" "REQ-23558-8.8.3.2-014"]
def sEesOnTEasAnswer (now : Nat) (subscribed : Bool) (r : DiscoveryResponse) :
    Option (Cached (List EasProfile)) × List EecAction :=
  (cacheEas now r, eecOnDiscovery subscribed r)

/-! ## Retrieve T-EES (clause 8.8.3.3) -/

/-- The retrieval of a T-EES from the ECS. -/
structure RetrieveEesRequest where
  sEesId : String
  easIds : List String
  location : Option Location := none
  continuitySupport : Bool := false
  predictionExpiry : Option Nat := none
  deriving Repr, DecidableEq

/-- The provisioning request that the retrieval amounts to. -/
def RetrieveEesRequest.asProvisioning (r : RetrieveEesRequest) : ProvisioningRequest :=
  { eecId := r.sEesId, location := r.location, continuitySupport := r.continuitySupport,
    predictionExpiry := r.predictionExpiry, acProfiles := [{ acId := "", easIds := r.easIds }] }

/-- The request may carry the continuity support of the AC and the EEC, with which the ECS then
prefers T-EESs that support continuity; the ECS takes the EAS load into account, and with a
prediction expiration time it may identify a T-EES whose EAS can be instantiated in time. -/
@[req "REQ-23558-8.8.3.3-001" "REQ-23558-8.8.3.3-002" "REQ-23558-8.8.3.3-003"
  "REQ-23558-8.8.3.3-004"]
def retrieveEes (r : RetrieveEesRequest) (eess : List EesProfile) : List EesProfile :=
  identifyEes r.asProvisioning r.location eess

theorem retrieveEes_serves (r : RetrieveEesRequest) (l : Location) (h : r.location = some l)
    (eess : List EesProfile) (e : EesProfile) (he : e ∈ retrieveEes r eess) :
    e.serves l = true := by
  refine identifyEes_serves r.asProvisioning l eess e ?_
  simpa [retrieveEes, h] using he

/-- When no suitable EES is found, the ECS determines a partner ECS, from its configuration,
the ECS-ER or both, and may retrieve from it the provisioning information. -/
@[req "REQ-23558-8.8.3.3-005" "REQ-23558-8.8.3.3-006" "REQ-23558-8.8.3.3-007"]
def retrieveWithPartners (c : EcsConfig) (query : PartnerEcs → List EesProfile)
    (plmn : Option String) (found : List EesProfile) : List EesProfile × List PartnerEcs :=
  let partners := fallbackPartners c found plmn
  (withPartnerEes c query partners found, partners)

/-- The answer gives the T-EES information with the bundle, and a list of ECSs with which the
S-EES may repeat the retrieval. -/
@[req "REQ-23558-8.8.3.3-008" "REQ-23558-8.8.3.3-009"]
def retrieveFollowUp (b : Bundle) (tEes : List EesProfile) (partners : List PartnerEcs) :
    List (String × List String) × List String :=
  (associatedEes b tEes, if tEes.isEmpty then partners.map (·.address) else [])

/-! ## ACR launching (clause 8.8.3.4) -/

/-- Which EES receives the ACR request. -/
inductive AcrReceiver where
  | sEes
  | tEes
  deriving Repr, DecidableEq

/-- An ACR request. -/
structure AcrRequest where
  id : AcrId
  receiver : AcrReceiver := .sEes
  predicted : Option Location := none
  expectedArea : Option GeoArea := none
  predictionExpiry : Option Nat := none
  /-- Simultaneous EAS connectivity information of the AC profile. -/
  simultaneousConnectivity : Option Bool := none
  /-- Initiation data: notify the EAS to start the ACR. -/
  easNotification : Bool := false
  /-- Initiation data of a previous notification to be cancelled. -/
  previousTarget : Option String := none
  bundleTargets : List String := []
  deriving Repr, DecidableEq

/-- The request may carry the predicted location or expected area, so that the EES detects in
the clean-up phase whether the UE got there, and the simultaneous connectivity information of
the AC profile. -/
@[req "REQ-23558-8.8.3.4-001" "REQ-23558-8.8.3.4-002"]
def acrRequest (id : AcrId) (predicted : Option Location) (area : Option GeoArea)
    (acConnectivity : Option Bool) : AcrRequest :=
  { id, predicted, expectedArea := area, simultaneousConnectivity := acConnectivity }

/-- What the EES does on the request. -/
inductive LaunchAction where
  | influenceTraffic (tEas : String)
  | notifyActStart (eas : String) (predictionExpiry : Option Nat)
  | notifyActStop (eas : String)
  | useBundleTargets (tEas : List String)
  deriving Repr, DecidableEq

/-- The actions of the EES: traffic influence towards the T-EAS when applicable; at the S-EES
an ACT start notification to the subscribed EAS, and an ACT stop notification when a previous
ACR is cancelled; at the T-EES an ACT start notification to the subscribed T-EAS with the ACR
parameters; with a direct bundle the received bundle targets are used. -/
@[req "REQ-23558-8.8.3.4-003" "REQ-23558-8.8.3.4-004" "REQ-23558-8.8.3.4-005"
  "REQ-23558-8.8.3.4-006"]
def launch (applicable : Bool) (subscribed : String → Bool) (r : AcrRequest) :
    List LaunchAction :=
  (if applicable then [.influenceTraffic r.id.tEas] else []) ++
  (match r.receiver with
  | .sEes =>
    (if r.easNotification && subscribed r.id.sEas then
      [.notifyActStart r.id.sEas r.predictionExpiry] else []) ++
    (match r.previousTarget with
      | some t => if subscribed t then [.notifyActStop t] else []
      | none => [])
  | .tEes =>
    if subscribed r.id.tEas then [.notifyActStart r.id.tEas r.predictionExpiry] else []) ++
  (if r.bundleTargets.isEmpty then [] else [.useBundleTargets r.bundleTargets])

/-- Only subscribed EASs are notified. -/
theorem launch_start_subscribed (a : Bool) (s : String → Bool) (r : AcrRequest) (e : String)
    (t : Option Nat) (h : LaunchAction.notifyActStart e t ∈ launch a s r) : s e = true := by
  unfold launch at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · split at h <;> simp at h
  · cases hr : r.receiver <;> simp only [hr] at h
    · rcases List.mem_append.mp h with h | h
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [List.mem_singleton, LaunchAction.notifyActStart.injEq] at h
          rw [h.1]
          exact hc.2
        · simp at h
      · cases hp : r.previousTarget with
        | none => simp [hp] at h
        | some t =>
          simp only [hp] at h
          split at h <;> simp at h
    · split at h
      · rename_i hc
        simp only [List.mem_singleton, LaunchAction.notifyActStart.injEq] at h
        rw [h.1]
        exact hc
      · simp at h
  · split at h <;> simp at h

/-- The estimated latest time at which the UE may reach the predicted location or service area
travels with the ACR, retrieval and parameter requests. -/
@[req "REQ-23558-8.8.4.4-001" "REQ-23558-8.8.4.4-002" "REQ-23558-8.8.4.6-001"
  "REQ-23558-8.8.4.24-001"]
def predictionTimes (a : AcrRequest) (r : RetrieveEesRequest) (now : Nat) : Bool :=
  a.predictionExpiry.all (now ≤ ·) && r.predictionExpiry.all (now ≤ ·)

/-- For a direct bundle, the T-EES may use the T-EASs of the bundle that it received. -/
@[req "REQ-23558-8.8.3.4-007"]
def directBundleTargets (b : Bundle) (received : List String) (own : String) : List String :=
  if b.direct && !received.isEmpty then received else [own]

/-! ## ACR information subscription (clause 8.8.3.5) -/

/-- What an EEC subscribes to: the ACs for which it needs ACR information. -/
structure AcrInfoFilter where
  acIds : List String
  deriving Repr, DecidableEq

/-- ACR information subscriptions of an EES. -/
abbrev AcrInfoSubs := Subs AcrInfoFilter

/-- The EEC names the ACIDs that it serves; the answer carries the identifier and may carry the
expiration time. -/
@[req "REQ-23558-8.8.3.5.2-001" "REQ-23558-8.8.3.5.2-002"]
def subscribeAcrInfo (s : AcrInfoSubs) (id eecId address : String) (f : AcrInfoFilter)
    (expiry : Option Nat) : AcrInfoSubs × String × Option Nat :=
  Subs.subscribe s id { subscriber := eecId, target := .url address, filter := f } expiry

/-- The EEC sends the update before the expiration time. -/
@[req "REQ-23558-8.8.3.5.2-003"]
def acrInfoRefreshDue (sent : Nat) (expiry : Option Nat) : Bool :=
  FiveGLean.TS29558.refreshInTime sent expiry

/-- Otherwise the EES treats the EEC as implicitly unsubscribed. -/
@[req "REQ-23558-8.8.3.5.2-004"]
def currentAcrInfoSubs (now : Nat) (s : AcrInfoSubs) : AcrInfoSubs := Subs.current now s

/-- An ACR information notification: the ACID whose relocation is complete and whether it
succeeded. -/
structure AcrInfoNotification where
  acId : String
  success : Bool
  selected : List AcrScenario := []
  deriving Repr, DecidableEq

/-- The notifications of a completed ACR go to the current subscribers that serve that AC. -/
@[req "REQ-23558-8.8.3.5.3-001" "REQ-23558-5.2.7.2-006"]
def notifyAcrComplete (now : Nat) (s : AcrInfoSubs) (n : AcrInfoNotification) :
    List (Target × AcrInfoNotification) :=
  (currentAcrInfoSubs now s).filterMap fun e =>
    if e.2.value.filter.acIds.contains n.acId then some (e.2.value.target, n) else none

/-- After a successful ACR without a selected scenario list, the EEC selects one from the
scenarios of the AC, the EEC, the T-EES and the T-EAS, or asks the T-EES to select it. -/
inductive ScenarioChoice where
  | eecSelects (scenarios : List AcrScenario)
  | askTEes
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.3.5.3-002"]
def onAcrComplete (eecCanSelect : Bool) (ac eec tEes tEas : List AcrScenario)
    (n : AcrInfoNotification) : Option ScenarioChoice :=
  if n.success && n.selected.isEmpty then
    some (if eecCanSelect then .eecSelects (commonScenarios ac [eec, tEes, tEas]) else .askTEes)
  else none

/-! ## EEL managed ACR (clauses 8.8.3.6 and 8.8.5.6.2) -/

/-- A request of the S-EAS to the S-EES to manage an ACR. -/
structure EelManagedRequest where
  id : AcrId
  /-- Where the S-EES can get the application context that the S-EAS generated. -/
  contextAddress : Option String := none
  /-- The ASP and the ECSP agreed on a shared application context storage. -/
  sharedStorageAgreement : Bool
  deriving Repr, DecidableEq

/-- The S-EAS may initiate the request on various triggers and may give the address of the
application context. -/
@[req "REQ-23558-8.8.3.6.2.2-001" "REQ-23558-8.8.3.6.2.2-002"]
def eelManagedRequest (id : AcrId) (address : Option String) (agreement : Bool) :
    EelManagedRequest :=
  { id, contextAddress := address, sharedStorageAgreement := agreement }

/-- The service operations of the S-EES for an EEL managed ACR. -/
inductive ManagedStep where
  | detect
  | decide
  | discoverTarget
  | transferContext
  | notifyTarget
  | notifyNetwork
  | notifyEec
  deriving Repr, DecidableEq

/-- The S-EES detects, decides, discovers the T-EAS, transfers the context, and notifies the
T-EAS, the 3GPP network and the subscribed EEC. It does this only with the agreement on a
shared storage that keeps the privacy of the user. -/
@[req "REQ-23558-8.8.3.6.1-001" "REQ-23558-8.8.5.6.2-001"]
def manageAcr (eecSubscribed : Bool) (r : EelManagedRequest) : Option (List ManagedStep) :=
  if r.sharedStorageAgreement then
    some ([.detect, .decide, .discoverTarget, .transferContext, .notifyTarget,
      .notifyNetwork] ++ (if eecSubscribed then [.notifyEec] else []))
  else none

theorem manageAcr_agreement (b : Bool) (r : EelManagedRequest) (l : List ManagedStep)
    (h : manageAcr b r = some l) : r.sharedStorageAgreement = true := by
  unfold manageAcr at h
  split at h
  · assumption
  · simp at h

/-- The declaration of the selected T-EAS names it and may name the AC for which it is. -/
structure TEasDeclaration where
  tEas : EasKey
  acId : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.3.7-001"]
def declareTEas (tEas : EasKey) (acId : Option String) : TEasDeclaration := { tEas, acId }

/-! ## ACR status update (clause 8.8.3.8) -/

/-- An ACR status update request of an EAS. -/
structure AcrStatusUpdate where
  fromTarget : Bool
  actSuccess : Option Bool := none
  ueId : Option String := none
  otherEas : Option String := none
  /-- EDGE-3 subscriptions whose notification address the T-EAS wants to update. -/
  subscriptionIds : List String := []
  notificationAddress : Option String := none
  deriving Repr, DecidableEq

/-- A request that reports the result of the ACT also names the UE and the other EAS. -/
@[req "REQ-23558-8.8.3.8-002" "REQ-23558-8.8.3.8-005"]
def AcrStatusUpdate.wellFormed (u : AcrStatusUpdate) : Bool :=
  u.actSuccess.isNone || (u.ueId.isSome && u.otherEas.isSome)

/-- A T-EAS that is told that the ACT succeeded may start the ACR status update. -/
@[req "REQ-23558-8.8.3.6.2.4-001"]
def onActStatus (success : Bool) (ueId sEas : String) : Option AcrStatusUpdate :=
  if success then
    some { fromTarget := true, actSuccess := some true, ueId := some ueId, otherEas := some sEas }
  else none

theorem onActStatus_wellFormed (b : Bool) (u e : String) (x : AcrStatusUpdate)
    (h : onActStatus b u e = some x) : x.wellFormed = true := by
  unfold onActStatus at h
  split at h
  · cases h; rfl
  · simp at h

/-- An EDGE-3 subscription at the T-EES: identifier and notification address. -/
abbrev Edge3Subs := List (String × String)

/-- In the clean-up phase the EAS reports the status of the ACT to its EES, and the T-EAS may
update the notification address of the EDGE-3 subscriptions that are available at the T-EES or
were relocated with the EEC context. -/
@[req "REQ-23558-8.8.3.8-001" "REQ-23558-8.8.3.8-003" "REQ-23558-8.8.3.8-004"]
def updateEdge3 (u : AcrStatusUpdate) (subs : Edge3Subs) : Edge3Subs :=
  match u.fromTarget, u.notificationAddress with
  | true, some a => subs.map fun s => if u.subscriptionIds.contains s.1 then (s.1, a) else s
  | _, _ => subs

/-- An update never removes or renames a subscription. -/
theorem updateEdge3_ids (u : AcrStatusUpdate) (s : Edge3Subs) :
    (updateEdge3 u s).map (·.1) = s.map (·.1) := by
  unfold updateEdge3
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    split <;> rfl
  · rfl

/-- The T-EES may send the ACR selection notification to a subscribed T-EAS. -/
@[req "REQ-23558-8.8.3.8-006"]
def selectionOnStatus (subscribed : Bool) (s : AcrEventSubscription) (ue ac : String)
    (l : List AcrScenario) : Option AcrNotification :=
  if subscribed then selectionNotification s ue ac l else none

/-! ## ACR parameters, selected EES and ACR event subscription (clauses 8.8.3.9 to 8.8.3.11) -/

/-- The ACR parameters that the S-EES provides to the T-EES and the T-EAS. -/
structure AcrParameters where
  predictionExpiry : Option Nat := none
  deriving Repr, DecidableEq

/-- The parameters are provided at the beginning of the ACR execution and may be updated during
an ongoing ACR. -/
@[req "REQ-23558-8.8.3.9-001" "REQ-23558-8.8.3.9-002"]
def setParameters (s : FiveGLean.TS29122.Procs.Store AcrParameters) (acr : String)
    (p : AcrParameters) : FiveGLean.TS29122.Procs.Store AcrParameters :=
  s.put acr p

/-- When the request is authorized and the T-EAS subscribed, the EES notifies it with an ACT
start event that carries the parameters. -/
@[req "REQ-23558-8.8.3.9-003"]
def notifyParameters (authorized subscribed : Bool) (ue other : String) (p : AcrParameters) :
    Option AcrNotification :=
  if authorized then actNotification subscribed ue other p.predictionExpiry else none

/-- The declaration of the selected EES names it and may name the AC. -/
structure EesDeclaration where
  eesId : String
  acId : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.3.10-001"]
def declareEes (eesId : String) (acId : Option String) : EesDeclaration := { eesId, acId }

/-- A CAS that knows the selected EES may subscribe to the ACT status notifications of an EEL
managed ACR, or start continuity procedures towards that EES. -/
inductive CasNext where
  | subscribeActStatus (eesId : String)
  | startContinuity (eesId : String)
  deriving Repr, DecidableEq

@[req "REQ-23558-8.8.3.10-002"]
def casOnSelectedEes (eelManaged : Bool) (d : EesDeclaration) : CasNext :=
  if eelManaged then .subscribeActStatus d.eesId else .startContinuity d.eesId

/-- The EES unsubscribes from the ACR events of the ECS, which terminates the subscription. -/
@[req "REQ-23558-8.8.3.11-001"]
def unsubscribeAcrEvents (s : Subs (List AcrEvent)) (id : String) : Subs (List AcrEvent) :=
  Subs.unsubscribe s id

end FiveGLean.TS23558
