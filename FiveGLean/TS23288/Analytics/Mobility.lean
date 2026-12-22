/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Analytics.Common
import FiveGLean.TS23288.Analytics.Experience

/-!
# TS 23.288 clauses 6.7.1 to 6.7.4: UE mobility and UE communication analytics
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- The behaviour analytics are about one UE or a group of UEs. -/
@[req "REQ-23288-6.7.4.1-004"]
def Target.isUeOrGroup : Target → Bool
  | .ues supis => supis.length == 1
  | .groups ids => !ids.isEmpty
  | _ => false

theorem Target.anyUe_not_ueOrGroup : Target.anyUe.isUeOrGroup = false := rfl

/-- The analytics that describe the behaviour of a UE: mobility and communication,
requested separately or together. -/
@[req "REQ-23288-6.7.1-001" "REQ-23288-6.7.4.1-001" "REQ-23288-6.7.4.1-002"
  "REQ-23288-6.7.4.1-003"]
def behaviourRequestOk (ids : List AnalyticsId) (r : Request) : Bool :=
  !ids.isEmpty && ids.all (fun a => a == .ueMobility || a == .ueCommunication) &&
    r.target.isUeOrGroup

/-- The expected UE behaviour parameters of TS 23.502 come from both analytics. -/
@[req "REQ-23288-6.7.1-002"]
def expectedBehaviourInputs : List AnalyticsId := [.ueMobility, .ueCommunication]

theorem expectedBehaviour_ok (r : Request) (h : r.target.isUeOrGroup = true) :
    behaviourRequestOk expectedBehaviourInputs r = true := by
  simp [behaviourRequestOk, expectedBehaviourInputs, h]

/-- The consumer is told the result as in clause 6.7.4.3: one entry per analytics
requested. -/
@[req "REQ-23288-6.7.4.1-005"]
def behaviourNotification (ids : List AnalyticsId) (results : AnalyticsId → List String) :
    List (AnalyticsId × List String) := ids.map (fun a => (a, results a))

/-! ## UE mobility (clause 6.7.2) -/

/-- A request for "UE Mobility". -/
structure MobilityRequest extends Request where
  visitedAreas : List String := []
  linearDistanceThresholds : List Nat := []
  /-- Ask for the UE locations in time order. -/
  locationOrder : Bool := false
  granularity : Option LocationGranularity := none

/-- The request: target one UE or a group; with visited areas the period is in the
past, so only statistics are possible. -/
@[req "REQ-23288-6.7.2.1-003" "REQ-23288-6.7.2.1-004" "REQ-23288-6.7.2.1-005"
  "REQ-23288-6.7.2.1-006"]
def MobilityRequest.ok (now : Int) (r : MobilityRequest) : Bool :=
  r.toRequest.common ["time slot start"] && r.target.isUeOrGroup &&
    (r.visitedAreas.isEmpty || r.period.isStatistics now)

@[req "REQ-23288-6.7.2.1-008"]
theorem MobilityRequest.visited_is_statistics (now : Int) (r : MobilityRequest)
    (h : r.ok now = true) (hv : r.visitedAreas ≠ []) : r.period.isStatistics now = true := by
  simp only [MobilityRequest.ok, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
  exact h.2.resolve_left hv

/-- With fine granularity the area may be a geographical area of TS 23.273, and the
location comes from the GMLC, as it does when linear distance thresholds are given. -/
@[req "REQ-23288-6.7.2.1-007" "REQ-23288-6.7.2.4-004"]
def MobilityRequest.locationSources (r : MobilityRequest) : List Nf :=
  if (r.granularity.getD .cell).isFine || !r.linearDistanceThresholds.isEmpty then
    [.amf, .gmlc] else [.amf]

/-- The collection of UE mobility information: from NFs, OAM and AFs. -/
@[req "REQ-23288-6.7.2.1-001" "REQ-23288-6.7.2.1-002" "REQ-23288-6.7.2.2-001"
  "REQ-23288-6.7.2.3-001"]
def mobilitySources : List Nf := [.amf, .smf, .af, .oam]

/-- The consumers of UE mobility analytics ask for the locations in time order with the
UE Location order indicator. -/
@[req "REQ-23288-6.7.2.1-009"]
def orderedLocations (r : MobilityRequest) (history : List (Nat × String)) : List String :=
  if r.locationOrder then (orderBy (·.1) .ascending history).map (·.2)
  else history.map (·.2)

theorem orderedLocations_length (r : MobilityRequest) (h : List (Nat × String)) :
    (orderedLocations r h).length = h.length := by
  unfold orderedLocations
  split
  · simpa using (orderBy_perm _ _ h).length_eq
  · simp

/-- UEs that share a type allocation code (TAC) usually behave alike: a UE that visits a
place none of its peers visits is a candidate abnormal UE. -/
@[req "REQ-23288-6.7.2.2-002" "REQ-23288-6.7.2.2-003" "REQ-23288-6.7.3.2-002"
  "REQ-23288-6.7.3.2-003"]
def unlikePeers (peers : List (List String)) (observed : List String) : Bool :=
  observed.any (fun a => !peers.any (fun p => p.contains a))

theorem unlikePeers_of_peer (peers : List (List String)) (p : List String) (h : p ∈ peers) :
    unlikePeers peers p = false := by
  have : ∀ a ∈ p, ∃ q ∈ peers, a ∈ q := fun a ha => ⟨p, h, ha⟩
  simpa [unlikePeers] using this

/-- The number of mobility registration updates within `m` time units after instant
`t`. -/
def updatesWithin (m t : Nat) (updates : List Nat) : Nat :=
  updates.countP (fun u => decide (t ≤ u ∧ u < t + m))

/-- A stationary UE may reselect between cells of different registration areas; `n` or
more mobility registration updates within `m` point at ping-ponging (`n` and `m` are
operator configurable). -/
@[req "REQ-23288-6.7.2.2-004" "REQ-23288-6.7.2.2-005" "REQ-23288-6.7.2.2-006"
  "REQ-23288-6.22.2-004"]
def pingPong (n m : Nat) (updates : List Nat) : Bool :=
  updates.any (fun t => decide (n ≤ updatesWithin m t updates))

theorem pingPong_mono {n n' m : Nat} (h : n' ≤ n) (updates : List Nat)
    (hp : pingPong n m updates = true) : pingPong n' m updates = true := by
  simp only [pingPong, List.any_eq_true, decide_eq_true_eq] at hp ⊢
  obtain ⟨t, ht, hn⟩ := hp
  exact ⟨t, ht, Nat.le_trans h hn⟩

/-- A predicted or observed location with its ratio. -/
structure TimeSlot where
  start : Nat
  locations : List (String × Nat)

/-- The output: time slots in time order, possibly overlapping, each with its locations
by decreasing ratio, cut to the list size (the least probable are dropped). -/
@[req "REQ-23288-6.7.2.3-002" "REQ-23288-6.7.2.3-003" "REQ-23288-6.7.2.3-004"
  "REQ-23288-6.7.2.3-005"]
def mobilityOutput (size : Nat) (slots : List TimeSlot) : List TimeSlot :=
  (orderBy (·.start) .ascending slots).map (fun s =>
    { s with locations := (orderBy (·.2) .descending s.locations).take size })

theorem mobilityOutput_time_order (n : Nat) (slots : List TimeSlot) :
    (mobilityOutput n slots).Pairwise (fun a b => a.start ≤ b.start) := by
  rw [mobilityOutput, List.pairwise_map]
  refine (orderBy_sorted (·.start) .ascending slots).imp ?_
  intro a b h
  simpa [byKey] using h

theorem mobilityOutput_ratio_order (n : Nat) (slots : List TimeSlot) :
    ∀ s ∈ mobilityOutput n slots, s.locations.Pairwise (fun a b => b.2 ≤ a.2) ∧
      s.locations.length ≤ n := by
  intro s hs
  simp only [mobilityOutput, List.mem_map] at hs
  obtain ⟨s0, _, rfl⟩ := hs
  refine ⟨?_, ?_⟩
  · refine ((orderBy_sorted (·.2) .descending s0.locations).sublist
      (List.take_sublist _ _)).imp ?_
    intro a b h
    simpa [byKey] using h
  · simp only [List.length_take]
    exact Nat.min_le_left _ _

/-- The UEs that are in the area of interest now and were in one of the visited areas
during the period: each entry is a UE, its current area and the areas visited. -/
@[req "REQ-23288-6.7.2.4-001"]
def currentAndVisited (ues : List (String × String × List String)) (aoi visited : List String) :
    List String :=
  (ues.filter (fun u => aoi.contains u.2.1 && u.2.2.any visited.contains)).map (·.1)

/-- The data collection: subscribe to the serving AMFs, skipped when the analytics is
already available, and generate new analytics on each notification. -/
@[req "REQ-23288-6.7.2.4-002" "REQ-23288-6.7.2.4-003" "REQ-23288-6.7.2.4-005"]
def mobilityCollection (authorised available : Bool) (servingAmfs : List String) :
    List String :=
  if authorised && !available then servingAmfs else []

/-! ## UE communication (clause 6.7.3) -/

/-- A request for "UE Communication". -/
structure CommunicationRequest extends Request where

/-- The request: target one UE or a group; order by start time or duration; spatial
granularity only if an area is given. -/
@[req "REQ-23288-6.7.3.1-003" "REQ-23288-6.7.3.1-004" "REQ-23288-6.7.3.1-005"
  "REQ-23288-6.7.3.1-014"]
def CommunicationRequest.ok (r : CommunicationRequest) : Bool :=
  r.toRequest.common ["start time", "duration"] && r.target.isUeOrGroup &&
    (r.spatialGranularity.isNone || !r.areas.isEmpty)

@[req "REQ-23288-6.7.3.1-017"]
theorem CommunicationRequest.granularity_needs_area (r : CommunicationRequest)
    (h : r.ok = true) (hg : r.spatialGranularity.isSome = true) : r.areas ≠ [] := by
  intro ha
  simp only [CommunicationRequest.ok, ha, Bool.and_eq_true] at h
  cases hs : r.spatialGranularity <;> simp_all

/-- A communication of a UE with an application, as collected from the AF or the 5GC. -/
structure Communication where
  appId : String
  dnn : String
  snssai : String
  start : Nat
  duration : Nat
  /-- Probability of a predicted communication, in percent. -/
  probability : Nat := 100

/-- The filters on slice, DNN and application. -/
@[req "REQ-23288-6.7.3.1-006" "REQ-23288-6.7.3.1-007" "REQ-23288-6.7.3.1-008"
  "REQ-23288-6.7.3.1-009"]
def communicationFilter (r : CommunicationRequest) (c : Communication) : Bool :=
  (r.snssais.isEmpty || r.snssais.contains c.snssai) &&
    (r.dnns.isEmpty || r.dnns.contains c.dnn) && (r.appIds.isEmpty || r.appIds.contains c.appId)

/-- The output: the filtered communications, the least probable ones dropped when the
list is too long, in time order (they may overlap). -/
@[req "REQ-23288-6.7.3.3-003" "REQ-23288-6.7.3.3-004" "REQ-23288-6.7.3.1-016"]
def communicationOutput (r : CommunicationRequest) (size : Nat) (cs : List Communication) :
    List Communication :=
  orderBy (·.start) .ascending
    ((orderBy (·.probability) .descending (cs.filter (communicationFilter r))).take size)

theorem communicationOutput_length (r : CommunicationRequest) (n : Nat)
    (cs : List Communication) : (communicationOutput r n cs).length ≤ n := by
  unfold communicationOutput
  rw [(orderBy_perm _ _ _).length_eq, List.length_take]
  exact Nat.min_le_left _ _

/-- Accuracy, subsets, period, ordering direction and subscription data of a
communication request. -/
@[req "REQ-23288-6.7.3.1-010" "REQ-23288-6.7.3.1-011" "REQ-23288-6.7.3.1-012"
  "REQ-23288-6.7.3.1-013"]
def communicationPreferences (r : CommunicationRequest) :
    List String × Period × Option Nat × List (String × Nat) :=
  (r.subsets, r.period, r.accuracy, r.subsetAccuracy)

@[req "REQ-23288-6.7.3.1-015" "REQ-23288-6.7.3.1-018"]
theorem CommunicationRequest.subscription_complete (r : CommunicationRequest) (h : r.ok = true)
    (hs : r.subscription = true) :
    r.correlationId.isSome = true ∧ r.notificationAddress.isSome = true := by
  simp only [CommunicationRequest.ok, Bool.and_eq_true] at h
  exact Request.common_notification h.1.1 hs

/-- The NWDAF may analyse the communication pattern and user plane traffic, with data
from the 5GC, the AMF and, per application, the AF. -/
@[req "REQ-23288-6.7.3.1-001" "REQ-23288-6.7.3.1-002" "REQ-23288-6.7.3.2-001"
  "REQ-23288-6.7.3.4-002"]
def communicationSources (appIds : List String) : List (Nf × String) :=
  [(.smf, "communication information"), (.upf, "user plane traffic"), (.amf, "UE information")] ++
    appIds.map (fun a => (.af, a))

/-- The spatial validity may be a subset of the requested area. -/
@[req "REQ-23288-6.7.3.3-001" "REQ-23288-6.7.3.3-002" "REQ-23288-6.7.3.4-001"]
def communicationValidity (r : CommunicationRequest) (computed : List String) : List String :=
  if r.areas.isEmpty then computed else spatialValidityOf r.areas computed
where spatialValidityOf (requested computed : List String) : List String :=
  computed.filter requested.contains

theorem communicationValidity_subset (r : CommunicationRequest) (c : List String)
    (h : r.areas ≠ []) : ∀ a ∈ communicationValidity r c, a ∈ r.areas := by
  intro a ha
  simp only [communicationValidity, List.isEmpty_iff, h, ite_false,
    communicationValidity.spatialValidityOf, List.mem_filter] at ha
  simpa using ha.2

/-- Data may be collected on samples of UEs or times, depending on the requested
accuracy. -/
@[req "REQ-23288-6.7.2.2-007" "REQ-23288-6.7.3.2-004"]
def sampleUes (accuracyHigh : Bool) (rate : Nat) (ues : List String) : List String :=
  if accuracyHigh then ues else ues.take (ues.length * rate / 100)

theorem sampleUes_sublist (a : Bool) (rate : Nat) (ues : List String) :
    (sampleUes a rate ues).Sublist ues := by
  unfold sampleUes
  split
  · exact List.Sublist.refl _
  · exact List.take_sublist _ _

end FiveGLean.TS23288
