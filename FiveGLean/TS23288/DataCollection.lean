/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Discovery

/-!
# TS 23.288 clauses 6.2.1 to 6.2.3: data collection from NFs and OAM

Which NF instances hold the data about a UE, a group or any UE, how the NWDAF subscribes to
them, what it answers when it lacks data, and user consent.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## General principles (clause 6.2.1) -/

/-- The sources of input data. -/
inductive DataService where
  | oamManagement
  | oamPerformance
  | oamFault
  | nfExposure
  | otherNfService
  | dccfDataManagement
  deriving DecidableEq, Repr

/-- The NWDAF uses at least one of the collection services. -/
@[req "REQ-23288-6.2.1-001" "REQ-23288-6.2.1-002" "REQ-23288-6.2.1-003"
  "REQ-23288-6.2.1-004"]
def usesCollectionService (used : List DataService) : Bool := !used.isEmpty

@[req "REQ-23288-6.2.1-005"]
def DataService.all : List DataService :=
  [.oamManagement, .oamPerformance, .oamFault, .nfExposure, .otherNfService,
    .dccfDataManagement]

/-- A deployed NF instance with the slices and area it serves and the UEs it serves. -/
structure NfInstance where
  id : String
  type : Nf
  snssais : List String := []
  area : List String := []
  ues : List String := []
  events : List String := []
  deriving DecidableEq, Repr

def NfInstance.matchesSlice (n : NfInstance) (snssai : Option String) : Bool :=
  snssai.all n.snssais.contains

def NfInstance.matchesArea (n : NfInstance) (aoi : List String) : Bool :=
  aoi.isEmpty || n.area.any aoi.contains

/-- The instances of the relevant types that serve the target, within the slice and area of
interest. -/
@[req "REQ-23288-6.2.1-006" "REQ-23288-6.2.1-007"]
def servingInstances (all : List NfInstance) (types : List Nf) (target : Target)
    (groupMembers : String → List String) (snssai : Option String) (aoi : List String) :
    List NfInstance :=
  all.filter fun n =>
    types.contains n.type && n.matchesSlice snssai && n.matchesArea aoi &&
      match target with
      | .anyUe => true
      | .ues us => us.any n.ues.contains
      | .groups gs => gs.any fun g => (groupMembers g).any n.ues.contains
      | .nfInstances ids => ids.contains n.id

theorem servingInstances_area {all types t gm s aoi n}
    (h : n ∈ servingInstances all types t gm s aoi) : n.matchesArea aoi = true := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true] at this
  exact this.1.2

/-- A subscription at a data source. -/
structure SourceSubscription where
  source : String
  event : String
  target : Target
  deriving DecidableEq, Repr

/-- The NWDAF invokes the event exposure of the determined instances, and triggers the OAM
procedure for OAM measurements. -/
@[req "REQ-23288-6.2.1-008"]
def collect (instances : List NfInstance) (event : String) (target : Target)
    (needOam : Bool) : List SourceSubscription × Bool :=
  (instances.map fun n => ⟨n.id, event, target⟩, needOam)

/-- An AF may collect data from the UE when the request needs it. -/
@[req "REQ-23288-6.2.1-009"]
def afCollectsFromUe (needsUeData : Bool) : Bool := needsUeData

/-- The NWDAF discovers the events an NF supports. -/
@[req "REQ-23288-6.2.1-010"]
def supportsEvent (n : NfInstance) (event : String) : Bool := n.events.contains event

/-- Data missing for statistics and predictions of the target period, and for model
training. -/
structure DataStatus where
  sufficient : Bool
  /-- Data on the monitoring period in the past is available. -/
  periodAvailable : Bool
  /-- Longer periods are available for model training. -/
  trainingAvailable : Bool
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.1-011" "REQ-23288-6.2.1-012" "REQ-23288-6.2.1-013"
  "REQ-23288-6.2.1-014"]
def DataStatus.missing (s : DataStatus) : Bool :=
  !s.sufficient || !s.periodAvailable || !s.trainingAvailable

/-- What the NWDAF answers. -/
inductive Answer where
  /-- A prediction with a confidence. -/
  | prediction (confidence : Nat)
  /-- Wait for more data before the first notification. -/
  | wait
  deriving DecidableEq, Repr

/-- A prediction carries its confidence; without enough data before the deadline it is zero,
otherwise the NWDAF may wait for data. The confidence grows with the data collected. -/
@[req "REQ-23288-6.2.1-015" "REQ-23288-6.2.1-016" "REQ-23288-6.2.1-017"
  "REQ-23288-6.2.1-018"]
def answerWith (enough deadlineReached : Bool) (confidence : Nat) : Answer :=
  if enough then .prediction confidence
  else if deadlineReached then .prediction 0 else .wait

/-- At the deadline without enough data the service returns a zero confidence. -/
@[req "REQ-23288-6.2.1-019" "REQ-23288-6.2.1-020"]
theorem answerWith_zero (c : Nat) : answerWith false true c = .prediction 0 := rfl

theorem answerWith_waits (c : Nat) : answerWith false false c = .wait := rfl

/-- The NWDAF may collect data on its own initiative, per operator configuration. -/
@[req "REQ-23288-6.2.1-021"]
def proactiveCollection (operatorEnabled : Bool) (samples : List String) : List String :=
  if operatorEnabled then samples else []

/-- Ways of reducing the signalling load of data collection. -/
structure CollectionPlan where
  requests : List (String × Nat)
  /-- Percentage of UEs sampled. -/
  samplingRatio : Nat := 100
  partitioning : List String := []
  variablePeriodicity : Bool := false
  deriving DecidableEq, Repr

/-- Lower-priority requests are dropped first and the sampling ratio lowered; partitioning
criteria let the NFs split the UEs before sampling. -/
@[req "REQ-23288-6.2.1-022" "REQ-23288-6.2.1-023" "REQ-23288-6.2.1-024"
  "REQ-23288-6.2.1-025"]
def reducePlan (p : CollectionPlan) (keep : Nat) (ratio : Nat) (criteria : List String) :
    CollectionPlan :=
  { requests := p.requests.take keep, samplingRatio := min ratio p.samplingRatio,
    partitioning := criteria, variablePeriodicity := true }

theorem reducePlan_smaller (p k r c) : (reducePlan p k r c).samplingRatio ≤ p.samplingRatio ∧
    (reducePlan p k r c).requests.length ≤ p.requests.length := by
  simp [reducePlan, Nat.min_le_right, Nat.min_le_right]

/-- The collection phase is skipped when the NWDAF already has enough information. -/
@[req "REQ-23288-6.2.1-026" "REQ-23288-6.2.1-027"]
def mustCollect (haveEnough : Bool) : Bool := !haveEnough

/-- AMF and SMF subscriptions that must survive removal or creation of UE contexts may be
made through UDM. -/
@[req "REQ-23288-6.2.1-028" "REQ-23288-6.2.1-029"]
def subscribeVia (mustSurvive : Bool) (source : Nf) : Nf :=
  if mustSurvive && (source == .amf || source == .smf) then .udm else source

/-- In a hierarchy the same data should not be collected twice. -/
@[req "REQ-23288-6.2.1-030"]
def deduplicate (requests : List (String × Target)) : List (String × Target) :=
  requests.eraseDups

/-! ## Discovering the data sources (clause 6.2.2.1) -/

/-- Without an area of interest, the NWDAF determines which instances serve the UE, unless it
knows them from recent operations. -/
@[req "REQ-23288-6.2.2.1-001"]
def needsDiscovery (aoi : List String) (known : Bool) : Bool := aoi.isEmpty && !known

/-- How each serving instance is determined. -/
@[req "REQ-23288-6.2.2.1-002" "REQ-23288-6.2.2.1-003"]
def resolver : Nf → Option Nf
  | .udm => some .nrf
  | .amf | .smf => some .udm
  | .pcf => some .bsf
  | _ => some .nrf

/-- An SMF of a particular PDU session is obtained with its DNN and S-NSSAI, otherwise the
answer may list several SMFs. -/
@[req "REQ-23288-6.2.2.1-004" "REQ-23288-6.2.2.1-005"]
def smfsOf (sessions : List (String × String × String)) (dnn snssai : Option String) :
    List String :=
  (sessions.filter fun s => dnn.all (s.2.1 == ·) && snssai.all (s.2.2 == ·)).map (·.1)

theorem smfsOf_unfiltered (ss) : smfsOf ss none none = ss.map (·.1) := by
  unfold smfsOf
  rw [List.filter_eq_self.mpr]
  intro _ _
  rfl

/-- For a group, the instances of the needed types are discovered in the area of interest, or
in the whole network. -/
@[req "REQ-23288-6.2.2.1-006" "REQ-23288-6.2.2.1-007"]
def groupSources (all : List NfInstance) (aoi : List String) : List NfInstance :=
  all.filter fun n => [Nf.amf, .smf, .udm, .pcf, .nef, .af].contains n.type && n.matchesArea aoi

/-- Data is then collected with the group as target from every instance of a type, directly
from AMF and SMF or through UDM. -/
@[req "REQ-23288-6.2.2.1-008" "REQ-23288-6.2.2.1-009"]
def groupSubscriptions (instances : List NfInstance) (group event : String) :
    List SourceSubscription :=
  instances.map fun n => ⟨n.id, event, .groups [group]⟩

theorem groupSubscriptions_all (is g e) : (groupSubscriptions is g e).length = is.length := by
  simp [groupSubscriptions]

/-- The indirect method is needed when the subscription must survive context removal. -/
@[req "REQ-23288-6.2.2.1-010"]
def requiresIndirect (mustSurvive : Bool) : Bool := mustSurvive

/-- The NEF serving a slice or application is found in the NRF. -/
@[req "REQ-23288-6.2.2.1-011"]
def nefFor (nefs : List NfInstance) (snssai : Option String) : List NfInstance :=
  nefs.filter fun n => n.type == .nef && n.matchesSlice snssai

/-- Data from an AF outside the operator's domain goes through NEF, with a SUPI or group as
target. -/
@[req "REQ-23288-6.2.2.1-012"]
def afPath (outsideDomain : Bool) : Nf := if outsideDomain then .nef else .af

/-- Data is collected from the UPF for a UE, a group or any UE, directly or through the SMF. -/
@[req "REQ-23288-6.2.2.1-013" "REQ-23288-6.2.2.1-014"]
def upfSubscription (viaSmf : Bool) (target : Target) : List Nf × Target :=
  (if viaSmf then [.smf, .upf] else [.upf], target)

/-- For any UE, the event target is "any UE" and the filters follow the analytics filter. -/
@[req "REQ-23288-6.2.2.1-015"]
def anyUeSubscriptions (instances : List NfInstance) (event : String) :
    List SourceSubscription :=
  instances.map fun n => ⟨n.id, event, .anyUe⟩

/-- For UE data via an AF, the NWDAF may target "any UE" or the list of UEs determined by AMF
or SMF. -/
@[req "REQ-23288-6.2.2.1-016"]
def afTargets (consumer : Target) (determined : Option (List String)) : Target :=
  match consumer, determined with
  | .anyUe, some ues => .ues ues
  | t, _ => t

/-- Data about "any UE" under a filter: first determine the instances matching the filter. -/
@[req "REQ-23288-6.2.2.1-017"]
def matchingInstances (all : List NfInstance) (snssai : Option String) (aoi : List String) :
    List NfInstance :=
  all.filter fun n => n.matchesSlice snssai && n.matchesArea aoi

/-- The mapping of cells and slices per TAI can change; it is configured or subscribed at the
AMF. -/
structure TaiMapping where
  tai : String
  cells : List String
  snssais : List String
  restricted : List String := []
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.2.1-018" "REQ-23288-6.2.2.1-019" "REQ-23288-6.2.2.1-020"
  "REQ-23288-6.2.2.1-021"]
def slicesInCells (mapping : List TaiMapping) (cells : List String) : List String :=
  ((mapping.filter fun m => m.cells.any cells.contains).map (·.snssais)).flatten.eraseDups

/-- SMF data for any UE with applications, DNNs, DNAIs and area: discover the SMF serving the
area in the NRF, then target any PDU session with the same filters. -/
@[req "REQ-23288-6.2.2.1-022" "REQ-23288-6.2.2.1-023"]
def smfSubscription (smfs : List NfInstance) (aoi : List String) (filters : List String) :
    List (SourceSubscription × List String) :=
  (smfs.filter fun n => n.type == .smf && n.matchesArea aoi).map fun n =>
    (⟨n.id, "any PDU session", .anyUe⟩, filters)

/-- An SMF that does not receive UE locations but maps PDU sessions to TAs subscribes at the
AMF to "UE moving in or out of Area of Interest". -/
@[req "REQ-23288-6.2.2.1-024"]
def smfNeedsAmfMobility (getsLocation mapsSessionsPerTa : Bool) : Bool :=
  !getsLocation && mapsSessionsPerTa

/-- For UE analytics, UDM tells whether another NWDAF already collects data about the UE. -/
@[req "REQ-23288-6.2.2.1-025" "REQ-23288-6.2.2.1-026"]
def collectingNwdaf (regs : List (String × String)) (ue : String) : Option String :=
  udmServingNwdaf regs ue

/-! ## Collection from NFs and user consent (clauses 6.2.2.2 and 6.2.9) -/

/-- The collection state of the NWDAF. -/
structure Collector where
  consent : List String := []
  /-- (event, SUPI) subscriptions at sources. -/
  subscriptions : List (String × String) := []
  /-- UEs for which UDM consent updates are subscribed. -/
  watched : List String := []
  deriving DecidableEq, Repr

/-- Data about a UE is collected only with consent, when the local regulation requires it. -/
@[req "REQ-23288-6.2.2.2-001" "REQ-23288-6.2.9-001"]
def Collector.subscribe (c : Collector) (consentRequired : Bool) (event supi : String) :
    Collector :=
  if !consentRequired || c.consent.contains supi then
    { c with subscriptions := (event, supi) :: c.subscriptions, watched := supi :: c.watched }
  else c

/-- Events between two notifications of a source are inferred at the granularity of
dynamics. -/
@[req "REQ-23288-6.2.2.2-002" "REQ-23288-6.2.2.3-001"]
def inferBetween (granularity : Nat) (last : Int × String) (next : Int × String) :
    List (Int × String) :=
  if granularity = 0 ∨ next.1 ≤ last.1 then [last, next]
  else (List.range ((next.1 - last.1).toNat / granularity + 1)).map (fun (k : Nat) =>
    (last.1 + (k : Int) * granularity, last.2)) ++ [next]

/-- The inferred series ends with the latest notification. -/
theorem inferBetween_last (g last next) : (inferBetween g last next).getLast? = some next := by
  unfold inferBetween
  split <;> simp

/-- UDM may report a withdrawal of consent at any time; the NWDAF then unsubscribes every
event for that SUPI and may stop watching the consent. -/
@[req "REQ-23288-6.2.2.2-003" "REQ-23288-6.2.2.2-004" "REQ-23288-6.2.2.2-005"
  "REQ-23288-6.2.9-002"]
def Collector.revoke (c : Collector) (supi : String) : Collector :=
  { consent := c.consent.filter (· != supi),
    subscriptions := c.subscriptions.filter (·.2 != supi),
    watched := c.watched.filter (· != supi) }

/-- After a withdrawal no subscription concerns the UE, and none can be created again. -/
theorem Collector.revoke_clears (c : Collector) (supi : String) :
    (∀ s ∈ (c.revoke supi).subscriptions, s.2 ≠ supi) ∧
      ∀ e, (c.revoke supi).subscribe true e supi = c.revoke supi := by
  refine ⟨fun s hs => ?_, fun e => ?_⟩
  · simpa [Collector.revoke] using (List.mem_filter.mp hs).2
  · simp [Collector.subscribe, Collector.revoke]

/-! ## Collection from the NRF and exposure framework (clauses 6.2.2.4 and 6.2.2.5) -/

/-- NRF services used to discover NFs, periodically or on events, and to follow their status,
keeping the list of TAs when a consistent map is needed. -/
@[req "REQ-23288-6.2.2.4-001" "REQ-23288-6.2.2.4-002" "REQ-23288-6.2.2.4-003"]
def nrfServices : List String := ["Nnrf_NFDiscovery", "Nnrf_NFManagement"]

@[req "REQ-23288-6.2.2.4-004" "REQ-23288-6.2.2.4-005" "REQ-23288-6.2.2.4-006"]
def statusSubscription (consistentMap : Bool) (tais : List String) :
    String × List String :=
  ("Nnrf_NFManagement_NFStatusSubscribe", if consistentMap then tais else [])

/-- The event exposure framework of TS 23.502 carries all subscriptions and unsubscriptions. -/
@[req "REQ-23288-6.2.2.5-001"]
def exposureService (source : Nf) (subscribe : Bool) : Nf × String :=
  (source, if subscribe then "EventExposure_Subscribe" else "EventExposure_Unsubscribe")

/-! ## Collection from OAM (clause 6.2.3) -/

/-- The OAM management services the NWDAF uses, as configured by the operator, for the NF
resource usage and configuration data. -/
@[req "REQ-23288-6.2.3.1-001" "REQ-23288-6.2.3.1-002" "REQ-23288-6.2.3.1-003"
  "REQ-23288-6.2.3.1-004"]
def oamData (configured : List String) : List String :=
  configured.filter fun d =>
    ["performance assurance", "fault supervision", "NF resources usage",
      "NF resource configuration"].contains d

/-- The services used are those of TS 28.532, 28.550 and 28.545, and OAM sets up what keeps
the collection continuous. -/
@[req "REQ-23288-6.2.3.2-001" "REQ-23288-6.2.3.2-002"]
def oamJob (measurements : List String) (continuous : Bool) : List (String × Bool) :=
  measurements.map (·, continuous)

end FiveGLean.TS23288
