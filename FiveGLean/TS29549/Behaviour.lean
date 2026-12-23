/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29549.Constraints

/-!
# TS 29.549 clause 5: server behaviour beyond the request and response pattern

`Procedures/` covers the common shape of the service operations. This module
formalizes what individual operations add: preserved identifiers, immediate
reporting, partial failures, location criteria of groups, query filtering and
event authorization. Data obtained from other network functions is a parameter.
-/

namespace FiveGLean.TS29549

open FiveGLean.Spec

/-! ## Identifiers preserved by updates -/

/-- An update is accepted when it leaves the key identifier as it was. -/
def keepsKey (old new : String) : Bool := decide (old = new)

/-- An accepted update preserves the identifier. -/
theorem keepsKey_eq (old new : String) (h : keepsKey old new = true) : new = old :=
  (of_decide_eq_true h).symm

/-- An HTTP PUT on a location report configuration, a VAL services
configuration, a digital asset profile or a digital asset media keeps the
`valServerId`. -/
@[req "REQ-29549-5.2.1.2.4.2-004" "REQ-29549-5.9.1.2.4.2-002"
  "REQ-29549-5.14.1.2.4.2-004" "REQ-29549-5.14.3.2.4.2-004"]
def serverIdUpdateOk (oldServerId newServerId : String) : Bool :=
  keepsKey oldServerId newServerId

/-- A VAL group document. -/
structure GroupDoc where
  valGroupId : String
  members : List String := []
  deriving DecidableEq, Repr

/-- Update of a group document: applied only for an authorized VAL server and a
matching `valGroupId`, which the update cannot replace. -/
@[req "REQ-29549-5.3.1.2.3.2-002" "REQ-29549-5.3.1.2.3.2-007"]
def updateGroup (authorized : Bool) (stored new : GroupDoc) : Option GroupDoc :=
  if authorized && keepsKey stored.valGroupId new.valGroupId then some new else none

/-- An applied update keeps the group identifier. -/
theorem updateGroup_id (a : Bool) (s n r : GroupDoc) (h : updateGroup a s n = some r) :
    r.valGroupId = s.valGroupId := by
  unfold updateGroup at h
  split at h
  · rename_i hk
    cases h
    exact keepsKey_eq _ _ (by simpa using (Bool.and_eq_true _ _ ▸ hk).2)
  · simp at h

/-! ## Location management -/

/-- Outcome of a location information request made through the events API. -/
structure LocationAnswer where
  /-- Destination of later notifications, if they are used. -/
  notifyTo : Option String
  eventDetails : Option String
  deriving DecidableEq, Repr

/-- With `immRep` true the notification destination is ignored and the event
details, if available, are returned in the response. -/
@[req "REQ-29549-5.2.3-001"]
def locationInfoRequest (immRep : Bool) (notificationDestination : String)
    (available : Option String) : LocationAnswer :=
  if immRep then { notifyTo := none, eventDetails := available }
  else { notifyTo := some notificationDestination, eventDetails := none }

/-- Immediate reporting never keeps the notification destination. -/
theorem locationInfoRequest_immRep (d : String) (a : Option String) :
    (locationInfoRequest true d a).notifyTo = none := rfl

/-- Where the server takes the location of a monitored VAL UE from. -/
inductive LocationSource
  /-- The SEAL location reporting and area information APIs. -/
  | sealApis
  /-- `MonitoringEvent` of the core network, including area of interest. -/
  | coreMonitoring
  /-- A third party location management server. -/
  | thirdParty
  deriving DecidableEq, Repr

/-- Sources used periodically during location deviation monitoring. -/
@[req "REQ-29549-5.2.5-003" "REQ-29549-5.2.5-004"]
def deviationSources (useThirdParty : Bool) : List LocationSource :=
  [.sealApis, .coreMonitoring] ++ (if useThirdParty then [.thirdParty] else [])

/-- A deviation subscription is accepted when every target UE is verified and
the server can satisfy the request; otherwise an error status is returned. -/
@[req "REQ-29549-5.2.5-001" "REQ-29549-5.2.5-002" "REQ-29549-5.2.5-005"]
def deviationSubscribe (known : String → Bool) (canSatisfy : Bool) (tgtUes : List String) :
    Except Nat (List String) :=
  if !tgtUes.all known then .error 400
  else if !canSatisfy then .error 500
  else .ok tgtUes

/-- An accepted subscription monitors only verified UEs. -/
theorem deviationSubscribe_known (k : String → Bool) (c : Bool) (t u : List String)
    (h : deviationSubscribe k c t = .ok u) : u.all k = true := by
  unfold deviationSubscribe at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hk _
      cases h
      simpa using hk

/-- The optional periodic interval of the reporting requirements decides when a
notification is due; without it none is scheduled. -/
@[req "REQ-29549-5.2.6-001"]
def periodicDue (interval : Option Nat) (elapsed : Nat) : Bool :=
  match interval with
  | some i => decide (i ≤ elapsed)
  | none => false

/-! ## Group management events -/

/-- A VAL server is told of a new group when the VAL services enabled for the
group are all among those allowed for its `subscriberId`. -/
@[req "REQ-29549-5.3.2-001"]
def mayNotifyGroupCreate (allowedServices groupServices : List String) : Bool :=
  groupServices.all allowedServices.contains

/-- Membership changes are delivered through a `GM_GROUP_INFO_CHANGE`
subscription that an interested VAL server may add. -/
@[req "REQ-29549-5.3.2-002"]
def subscribeMembership (interested : Bool) (server : String)
    (subscriptions : List (String × String)) : List (String × String) :=
  if interested then (server, "GM_GROUP_INFO_CHANGE") :: subscriptions else subscriptions

/-- An interested VAL server may then be notified of the event. -/
theorem subscribeMembership_notify (server : String) (s : List (String × String)) :
    mayNotify (subscribeMembership true server s) server "GM_GROUP_INFO_CHANGE" = true := by
  simp [mayNotify, subscribeMembership]

/-- The VAL server applies the message filters received with a group change to
its own communication. -/
@[req "REQ-29549-5.3.2-003"]
def applyFilters (filters : List (String → Bool)) (message : String) : Bool :=
  filters.all fun f => f message

/-- Members of a group created with location criteria: those of the location
management server, completed with the VAL services it did not cover, whose data
come from the configuration management server. -/
@[req "REQ-29549-5.3.1.2.4.2-006" "REQ-29549-5.3.1.2.4.2-007"]
def locationGroupMembers (wanted : List String) (fromLm : List (String × List String))
    (fromCm : String → List String) : List String :=
  let missed := wanted.filter fun s => !(fromLm.map (·.1)).contains s
  (fromLm.flatMap (·.2) ++ missed.flatMap fromCm).eraseDups

/-- Without requested services only the location management answer counts. -/
theorem locationGroupMembers_noServices (lm : List (String × List String))
    (cm : String → List String) :
    locationGroupMembers [] lm cm = (lm.flatMap (·.2)).eraseDups := by
  simp [locationGroupMembers]

/-! ## Query filtering -/

/-- VAL service data when both `val-tgt-ues` and `val-service-ids` are given:
the requested services that are common to the requested users or UEs. -/
@[req "REQ-29549-5.4.3.2.2.2-005"]
def commonServices (servicesOf : String → List String) (tgtUes serviceIds : List String) :
    List String :=
  serviceIds.filter fun s => tgtUes.all fun u => (servicesOf u).contains s

/-- Every returned service was requested and belongs to each requested UE. -/
theorem commonServices_spec (f : String → List String) (u ids : List String) (s : String)
    (h : s ∈ commonServices f u ids) : s ∈ ids ∧ ∀ x ∈ u, s ∈ f x := by
  simpa [commonServices] using h

/-- A stored VAL services configuration. -/
structure ServicesConfig where
  configId : String
  valServerId : String
  deriving DecidableEq, Repr

/-- Retrieval of VAL services configurations: the optional VAL server
identifier and configuration identifiers filter the answer. -/
@[req "REQ-29549-5.9.1.2.3.2-002" "REQ-29549-5.9.1.2.3.2-004"]
def queryConfigs (server : Option String) (ids : List String) (store : List ServicesConfig) :
    List ServicesConfig :=
  store.filter fun c =>
    (server.all (· == c.valServerId)) && (ids.isEmpty || ids.contains c.configId)

/-- Each query parameter only restricts. -/
theorem queryConfigs_narrows (server : Option String) (ids : List String)
    (store : List ServicesConfig) :
    (queryConfigs server ids store).Sublist (queryConfigs none ids store) ∧
      (queryConfigs server ids store).Sublist (queryConfigs server [] store) := by
  refine ⟨FiveGLean.Optional.filter_mono _ fun c h => ?_, FiveGLean.Optional.filter_mono _ fun c h => ?_⟩
  all_goals simp only [Bool.and_eq_true, Option.all_none, List.isEmpty_nil, Bool.true_or,
    Bool.true_and, Bool.and_true] at h ⊢
  · exact h.2
  · exact h.1

/-- Without query parameters every configuration is returned. -/
theorem queryConfigs_all (store : List ServicesConfig) : queryConfigs none [] store = store := by
  simp [queryConfigs]

/-- Digital asset discovery: the assets matching every filter criterion of the
query parameters. -/
@[req "REQ-29549-5.14.2.2.2.2-001"]
def discoverAssets {α} (criteria : List (α → Bool)) (assets : List α) : List α :=
  assets.filter fun a => criteria.all fun c => c a

/-! ## Partial failure of event subscriptions -/

/-- Result of a subscription over several target identifiers. -/
structure PartialResult where
  processed : List String
  /-- Content of `partialFailRep`. -/
  failed : List String
  deriving DecidableEq, Repr

/-- When partial failure is supported, the verified identifiers are processed
and the others are reported; otherwise any failure rejects the request. -/
@[req "REQ-29549-5.6.1.2.2.2-006" "REQ-29549-5.6.1.2.5.2-004"]
def subscribeTargets (partialSupported : Bool) (verified : String → Bool)
    (targets : List String) : Option PartialResult :=
  if targets.all verified then some ⟨targets, []⟩
  else if partialSupported && targets.any verified then
    some ⟨targets.filter verified, targets.filter fun t => !verified t⟩
  else none

/-- Processed identifiers are verified, reported ones are not. -/
theorem subscribeTargets_spec (p : Bool) (v : String → Bool) (t : List String)
    (r : PartialResult) (h : subscribeTargets p v t = some r) :
    (∀ x ∈ r.processed, v x = true) ∧ (∀ x ∈ r.failed, v x = false) := by
  unfold subscribeTargets at h
  split at h
  · rename_i hall
    cases h
    exact ⟨fun x hx => List.all_eq_true.mp hall x hx, by simp⟩
  · split at h
    · cases h
      simp
    · cases h

/-! ## Unicast QoS monitoring -/

/-- Reporting requirement of a monitoring subscription. -/
structure MonitoringRequest where
  immRep : Bool := false
  oneTime : Bool := false
  targets : List String
  deriving Repr

/-- The reporting a request asks for: `reportingMode` `ONE_TIME`, or an
immediate report (`immRep`). -/
inductive ReportingKind
  | oneTime
  | immediate
  deriving DecidableEq, Repr

/-- What the VAL server asks for: immediate reporting, or one-time reporting,
which needs `immRep` as well. -/
@[req "REQ-29549-5.5.3.2.2.2-003" "REQ-29549-5.5.3.2.2.2-004"
  "REQ-29549-5.5.3.2.2.2-005"]
def reportingKind (r : MonitoringRequest) : Option ReportingKind :=
  if r.oneTime && r.immRep then some .oneTime
  else if r.immRep then some .immediate
  else none

/-- Report returned with the created subscription. -/
structure MonitoringAnswer where
  /-- `monRep`. -/
  report : List (String × String) := []
  /-- `failureRep`: targets and failure reasons. -/
  failures : List (String × String) := []
  deriving Repr

/-- Immediate reporting returns the available data; targets for which the data
could not be obtained are listed with their reasons. -/
@[req "REQ-29549-5.5.3.2.2.2-012" "REQ-29549-5.5.3.2.2.2-013"]
def monitoringAnswer (r : MonitoringRequest) (data : String → Except String String) :
    MonitoringAnswer :=
  { report := if r.immRep then
      r.targets.filterMap fun t => match data t with
        | .ok d => some (t, d)
        | .error _ => none
      else []
    failures := r.targets.filterMap fun t => match data t with
      | .ok _ => none
      | .error c => some (t, c) }

/-- Without immediate reporting no data is returned. -/
theorem monitoringAnswer_noImm (r : MonitoringRequest) (d : String → Except String String)
    (h : r.immRep = false) : (monitoringAnswer r d).report = [] := by
  simp [monitoringAnswer, h]

/-- APIs of the exposure function used to set up the underlying monitoring. -/
@[req "REQ-29549-5.5.3.2.2.2-009" "REQ-29549-5.5.2-001"]
def monitoringBackends (eventsOfInterest : List String) : List String :=
  if eventsOfInterest.isEmpty then [] else ["Nnef_AnalyticsExposure", "AsSessionWithQoS"]

/-- State of a monitoring subscription and of the stored data. -/
structure MonitoringState where
  active : Bool := true
  stored : List String := []
  deriving Repr

/-- Reporting stops and the subscription ends once the termination condition is
met; before that each measurement may be stored for later retrieval. -/
@[req "REQ-29549-5.5.3.2.4.2-001" "REQ-29549-5.5.3.2.4.2-002"]
def monitoringStep (conditionMet storeData : Bool) (measurement : String)
    (s : MonitoringState) : MonitoringState :=
  if conditionMet then { s with active := false }
  else if storeData then { s with stored := measurement :: s.stored }
  else s

/-- A met condition terminates the subscription. -/
theorem monitoringStep_stop (st : Bool) (m : String) (s : MonitoringState) :
    (monitoringStep true st m s).active = false := rfl

/-! ## Retrieval through a subscription -/

/-- Retrieval of analytics data is a subscription that asks for one immediate
report of historical data. -/
@[req "REQ-29549-5.11.6.2.5.2-001" "REQ-29549-5.11.7.2.5.2-001"]
def retrievalRequest (targets : List String) : MonitoringRequest :=
  { immRep := true, oneTime := true, targets := targets }

/-- Such a request is a one-time report. -/
theorem retrievalRequest_kind (t : List String) :
    reportingKind (retrievalRequest t) = some .oneTime := rfl

/-! ## Time-sensitive communication streams -/

/-- Data the NRM server holds before a discovery or creation request. -/
structure TscBridge where
  /-- Connectivity between source and destination DS-TT ports. -/
  connected : String → String → Bool
  /-- DS-TTs of a stream that are already time synchronized. -/
  synchronized : String → Bool

/-- Schedule computed from the information collected from the 5GS, with the
time synchronization that must be activated. -/
structure TscPlan where
  dstts : List String
  /-- DS-TTs on which time synchronization is activated. -/
  activate : List String
  deriving DecidableEq, Repr

/-- Planning of a stream: already synchronized DS-TTs are not activated again;
each VAL UE gets an uplink and a downlink QoS flow through the PCC
procedures. -/
@[req "REQ-29549-5.5.1.2.7.2-005" "REQ-29549-5.5.1.2.7.2-006"
  "REQ-29549-5.5.1.2.7.2-008"]
def tscPlan (b : TscBridge) (dstts : List String) : TscPlan :=
  { dstts := dstts, activate := dstts.filter fun d => !b.synchronized d }

/-- No synchronized DS-TT is activated. -/
theorem tscPlan_noResync (b : TscBridge) (ds : List String) (d : String)
    (h : d ∈ (tscPlan b ds).activate) : b.synchronized d = false := by
  simp [tscPlan] at h
  exact h.2

/-- QoS flows requested from the policy function for each VAL UE. -/
@[req "REQ-29549-5.5.1.2.7.2-007"]
def tscFlows (ues : List String) : List (String × String) :=
  ues.flatMap fun u => [(u, "UL"), (u, "DL")]

/-- Creation of the stream resource: it exists only when the policy function
answers successfully. -/
@[req "REQ-29549-5.5.1.2.7.2-010"]
def createStream (pcfOk : Bool) (streamId : String) (streams : List String) :
    Except Nat (List String) :=
  if pcfOk then .ok (streamId :: streams) else .error 500

/-- The DS-TT MAC addresses of a stored stream. -/
@[req "REQ-29549-5.5.1.2.8.2-003"]
def streamMacs (stored : List (String × List String)) (streamId : String) : List String :=
  (stored.filter (·.1 == streamId)).flatMap (·.2)

/-- Calls made to the policy function when a stream is deleted: per VAL UE,
deactivate time synchronization, then delete the QoS flows of the stream's MAC
addresses. -/
@[req "REQ-29549-5.5.1.2.8.2-004" "REQ-29549-5.5.1.2.8.2-005"
  "REQ-29549-5.5.1.2.8.2-006"]
def tscDeleteCalls (ues macs : List String) : List (String × String × List String) :=
  ues.flatMap fun u =>
    [("Npcf_PolicyAuthorization_Update", u, macs), ("Npcf_PolicyAuthorization_Delete", u, macs)]

/-- Deletion of the stream resource keeps it when the policy function reports
an error. -/
@[req "REQ-29549-5.5.1.2.8.2-009"]
def deleteStream (pcfOk : Bool) (streamId : String) (streams : List String) :
    Except Nat (List String) :=
  if pcfOk then .ok (streams.filter (· != streamId)) else .error 500

/-- A successful deletion removes the stream. -/
theorem deleteStream_removed (id : String) (s r : List String)
    (h : deleteStream true id s = .ok r) : id ∉ r := by
  simp only [deleteStream, ite_true, Except.ok.injEq] at h
  subst h
  simp

/-- Answer of the stream availability discovery: 200 with the matching stream
specifications, 204 when there is none, an error when the information needed to
process the request is not available. -/
@[req "REQ-29549-5.5.1.2.9.2-006" "REQ-29549-5.5.1.2.9.2-007"]
def discoverStreams (info : Option (List String)) (matching : String → Bool) :
    Nat × List String :=
  match info with
  | none => (500, [])
  | some specs =>
    let found := specs.filter matching
    if found.isEmpty then (204, []) else (200, found)

/-- Discovery needs the bridge and port information collected beforehand and
checks the connectivity between the DS-TT ports. -/
@[req "REQ-29549-5.5.1.2.9.2-004" "REQ-29549-5.5.1.2.9.2-005"]
def availableStreams (bridge : Option TscBridge) (src dst : String)
    (specs : List String) : Option (List String) :=
  bridge.map fun b => if b.connected src dst then specs else []

/-- A 204 answer has no body. -/
theorem discoverStreams_204 (i : Option (List String)) (m : String → Bool)
    (h : (discoverStreams i m).1 = 204) : (discoverStreams i m).2 = [] := by
  unfold discoverStreams at h ⊢
  cases i with
  | none => rfl
  | some s =>
    simp only at h ⊢
    split at h
    · rename_i he
      simp [he]
    · simp at h

end FiveGLean.TS29549
