/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: member UE selection assistance (clause 4.15.13)
-/

namespace FiveGLean.TS23502.MemberSelection

open FiveGLean.Spec

/-- A filtering criterion with its value. -/
structure Criterion where
  kind : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- A selection assistance subscription. -/
structure Subscription where
  criteria : List Criterion
  targets : List Nat
  expiry : Option Nat
  timeWindow : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The AF may update the criteria, their values, add some or remove some. -/
@[req "REQ-23502-4.15.13.0-001" "REQ-23502-4.15.13.0-003" "REQ-23502-4.15.13.0-004"]
def update (s : Subscription) (add : List Criterion) (remove : List Nat)
    (expiry : Option Nat) : Subscription :=
  { s with criteria := (s.criteria.filter fun c => !remove.contains c.kind) ++ add,
           expiry := expiry.orElse fun _ => s.expiry }

/-- An update may also change parameters such as the expiry time and the time
window; what it does not give stays as it was. -/
@[req "REQ-23502-4.15.13.0-002"]
def updateParameters (s : Subscription) (expiry : Option Nat) (window : Option (Nat × Nat)) :
    Subscription :=
  { s with expiry := expiry.orElse fun _ => s.expiry,
           timeWindow := window.orElse fun _ => s.timeWindow }

/-- Updating criteria never changes the target list. -/
theorem update_targets (s : Subscription) (a : List Criterion) (r : List Nat)
    (e : Option Nat) : (update s a r e).targets = s.targets := rfl

/-- A later Subscribe with the Subscription Correlation ID only replaces the
criteria of that subscription: the target list is not given again. -/
@[req "REQ-23502-4.15.13.1-001"]
def updateByCorrelation (subs : List (Nat × Subscription)) (correlation : Nat)
    (criteria : List Criterion) : List (Nat × Subscription) :=
  subs.map fun e => if e.1 == correlation then (e.1, { e.2 with criteria }) else e

/-- The AF may delete a previous subscription. -/
@[req "REQ-23502-4.15.13.0-006"]
def delete (subs : List (Nat × Subscription)) (id : Nat) : List (Nat × Subscription) :=
  subs.filter (·.1 != id)

/-- The NEF may derive recommended time windows within the requested ones from the
analytics validity; they may be a subset of the windows of the AF. -/
@[req "REQ-23502-4.15.13.1-002" "REQ-23502-4.15.13.1-003"]
def recommendedWindows (requested : List (Nat × Nat)) (validUntil : Nat) :
    List (Nat × Nat) :=
  (requested.filter fun w => w.1 < validUntil).map fun w => (w.1, min w.2 validUntil)

/-- A recommended window stays within a requested one. -/
theorem recommendedWindows_within (r : List (Nat × Nat)) (v : Nat) :
    ∀ w ∈ recommendedWindows r v, ∃ q ∈ r, w.1 = q.1 ∧ w.2 ≤ q.2 := by
  intro w hw
  simp only [recommendedWindows, List.mem_map, List.mem_filter] at hw
  obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hw
  exact ⟨q, hq, rfl, Nat.min_le_left _ _⟩

/-- The members comply with a minimum separation distance between each other. -/
@[req "REQ-23502-4.15.13.2-003"]
def separated (minimum : Nat) (positions : List Nat) : Bool :=
  positions.all fun a => positions.all fun b =>
    a == b || minimum ≤ (max a b - min a b)

/-- The members, given with their moving direction, include different directions. -/
@[req "REQ-23502-4.15.13.2-002"]
def differentDirections (members : List (Nat × Nat)) : Bool :=
  members.any fun a => members.any fun b => a.2 != b.2

/-- With a QoS criterion the UEs meeting or exceeding it are listed. -/
@[req "REQ-23502-4.15.13.3.1-001"]
def qosCandidates (threshold : Nat) (measured : List (Nat × Nat)) : List Nat :=
  (measured.filter fun m => threshold ≤ m.2).map (·.1)

/-- Every listed UE meets the threshold. -/
theorem qosCandidates_meet (t : Nat) (m : List (Nat × Nat)) :
    ∀ u ∈ qosCandidates t m, ∃ q, (u, q) ∈ m ∧ t ≤ q := by
  intro u hu
  simp only [qosCandidates, List.mem_map, List.mem_filter] at hu
  obtain ⟨⟨a, q⟩, ⟨h1, h2⟩, rfl⟩ := hu
  exact ⟨q, h1, by simpa using h2⟩

/-- An SMF found through the UDM and the NRF. -/
structure MonitoringSmf where
  id : Nat
  areas : List Nat
  serves : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The SMFs deployed in the Area of Interest; the NEF may also keep only those
serving a given S-NSSAI and DNN combination. -/
@[req "REQ-23502-4.15.13.3.3-001"]
def discoverSmfs (smfs : List MonitoringSmf) (area : Nat) (restriction : Option (Nat × Nat)) :
    List Nat :=
  (smfs.filter fun s => s.areas.contains area && restriction.all (s.serves.contains ·)).map (·.id)

/-- Where the NEF sends its QoS monitoring subscription. -/
inductive MonitoringTarget
  | smf (id : Nat)
  | udm
  deriving DecidableEq, Repr

/-- The NEF subscribes at each target SMF, or alternatively at the UDM. -/
@[req "REQ-23502-4.15.13.3.3-002"]
def monitoringTargets (throughUdm : Bool) (smfs : List Nat) : List MonitoringTarget :=
  if throughUdm then [.udm] else smfs.map .smf

/-- The SMF sends an N4 Session Modification to the UPF only when some flows to
monitor are not monitored there yet. -/
@[req "REQ-23502-4.15.13.3.3-003"]
def monitoringModification (flows monitored : List Nat) : Option (List Nat) :=
  let missing := flows.filter fun f => !monitored.contains f
  if missing.isEmpty then none else some missing

/-- Selection by location may give sub-areas with a maximum per sub-area. -/
@[req "REQ-23502-4.15.13.4-001"]
def perArea (quota : Nat) (inArea : List Nat) : List Nat := inArea.take quota

/-- The NEF tracks UEs that may leave the coverage area, updating the candidates
and notifying the AF. -/
@[req "REQ-23502-4.15.13.4-002" "REQ-23502-4.15.13.4-003"]
def dropLeaving (candidates leaving : List Nat) : List Nat × Bool :=
  (candidates.filter fun u => !leaving.contains u, candidates.any leaving.contains)

/-- A contribution weight of a Service Experience filtering criteria, for a
location (AoI or DNAI), a time window, an application and a Service Experience type. -/
structure Weight where
  location : Nat
  window : Nat × Nat
  application : Nat
  experienceType : Nat
  weight : Nat
  deriving DecidableEq, Repr

/-- The end-to-end data volume transfer time asked for a data volume in one
direction between UE and AF. -/
structure TransferCriteria where
  volume : Nat
  uplink : Bool
  maxAverage : Option Nat
  maxVariance : Option Nat
  deriving DecidableEq, Repr

/-- How often the data is to be transmitted. -/
inductive RepetitionTarget
  | repetitions (count : Nat)
  | interval (time : Nat)
  deriving DecidableEq, Repr

/-- An optional parameter of a member UE selection request. -/
inductive SelectionParam
  | experienceCriteria (threshold : Nat)
  | areaOfInterest (area : Nat)
  | timeWindow (start stop : Nat)
  | contributionWeights (weights : List Weight)
  | experienceType (ty : Nat)
  | transferCriteria (criteria : TransferCriteria)
  | dataVolume (uplink downlink : Option Nat)
  | repetitionTarget (target : RepetitionTarget)
  | geographicalDistribution
  deriving DecidableEq, Repr

/-- Besides the mandatory parameters, the AF may give Service Experience criteria,
the location area of the candidates and a time window with start and stop. -/
@[req "REQ-23502-4.15.13.5.1-003" "REQ-23502-4.15.13.5.1-004"
  "REQ-23502-4.15.13.5.1-005"]
def experienceParams (criteria area : Option Nat) (window : Option (Nat × Nat)) :
    List SelectionParam :=
  criteria.toList.map .experienceCriteria ++ area.toList.map .areaOfInterest ++
    window.toList.map fun w => .timeWindow w.1 w.2

/-- The AF may also give contribution weights and a Service Experience type. -/
@[req "REQ-23502-4.15.13.5.1-006" "REQ-23502-4.15.13.5.1-007"]
def experienceWeightParams (weights : Option (List Weight)) (ty : Option Nat) :
    List SelectionParam :=
  weights.toList.map .contributionWeights ++ ty.toList.map .experienceType

/-- A Service Experience measured for a UE. -/
structure ExperienceSample where
  ue : Nat
  location : Nat
  time : Nat
  application : Nat
  experienceType : Nat
  measured : Nat
  deriving DecidableEq, Repr

/-- The weight given for the location, time window, application and type of a
sample; one when the AF gave none for it. -/
def weightOf (weights : List Weight) (s : ExperienceSample) : Nat :=
  ((weights.find? fun w => w.location == s.location && w.window.1 ≤ s.time &&
    s.time ≤ w.window.2 && w.application == s.application &&
    w.experienceType == s.experienceType).map (·.weight)).getD 1

/-- The UEs whose Service Experience of the requested type, interpreted as a MoS by
operator policy and weighted as the AF asked, reaches the threshold. -/
@[req "REQ-23502-4.15.13.5.1-001" "REQ-23502-4.15.13.5.1-008"
  "REQ-23502-4.15.13.5.2-001" "REQ-23502-4.15.13.5.2-002"]
def experienceCandidates (threshold : Nat) (requested : Option Nat) (weights : List Weight)
    (policy : Nat → Nat → Nat) (samples : List ExperienceSample) : List Nat :=
  ((samples.filter fun s => requested.all (· == s.experienceType) &&
    threshold ≤ weightOf weights s * policy s.experienceType s.measured).map (·.ue)).eraseDups

/-- The AF may give transfer time criteria (average, variance or both, for a data
volume), the location area of the candidates and a time window. -/
@[req "REQ-23502-4.15.13.6.1-003" "REQ-23502-4.15.13.6.1-004"
  "REQ-23502-4.15.13.6.1-005"]
def transferParams (criteria : Option TransferCriteria) (area : Option Nat)
    (window : Option (Nat × Nat)) : List SelectionParam :=
  (criteria.toList.filter fun c => c.maxAverage.isSome || c.maxVariance.isSome).map
      .transferCriteria ++ area.toList.map .areaOfInterest ++
    window.toList.map fun w => .timeWindow w.1 w.2

/-- The AF may also give the uplink and downlink data volumes, a target number of
repetitions or time interval, and ask for a geographical distribution. -/
@[req "REQ-23502-4.15.13.6.1-006" "REQ-23502-4.15.13.6.1-007"
  "REQ-23502-4.15.13.6.1-008"]
def transferExtraParams (uplink downlink : Option Nat) (target : Option RepetitionTarget)
    (geographic : Bool) : List SelectionParam :=
  (if uplink.isSome || downlink.isSome then [.dataVolume uplink downlink] else []) ++
    target.toList.map .repetitionTarget ++
    (if geographic then [.geographicalDistribution] else [])

/-- A transfer time measured for a UE. -/
structure TransferSample where
  ue : Nat
  uplink : Bool
  volume : Nat
  average : Nat
  variance : Nat
  deriving DecidableEq, Repr

/-- A UE meets a criterion with a measurement of that volume and direction within
the average and variance bounds that are given. -/
def meetsTransfer (samples : List TransferSample) (ue : Nat) (c : TransferCriteria) : Bool :=
  samples.any fun s => s.ue == ue && s.uplink == c.uplink && s.volume == c.volume &&
    c.maxAverage.all (s.average ≤ ·) && c.maxVariance.all (s.variance ≤ ·)

/-- The candidates are the UEs that meet every transfer time criterion of the AF. -/
@[req "REQ-23502-4.15.13.6.1-001" "REQ-23502-4.15.13.6.2-001"]
def transferCandidates (criteria : List TransferCriteria) (ues : List Nat)
    (samples : List TransferSample) : List Nat :=
  ues.filter fun u => criteria.all (meetsTransfer samples u)

end FiveGLean.TS23502.MemberSelection
