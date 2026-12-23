/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.Extensions

/-!
# TS 26.501 clauses 4.7, 5.11 and 6.8: data collection, reporting and exposure

The data collection clients of 5GMS (the Media Session Handler and the 5GMS AS), the reports they
send to the Data Collection AF, the access records, the processing restrictions of the Data Access
Profiles and the events exposed to consumers.
-/

namespace FiveGLean.TS26501

/-! ## Reporting procedures (clauses 4.7.1, 4.7.2.1 and 4.7.2.2) -/

/-- The kinds of UE data. -/
inductive UeData where
  | qoeMetrics | consumption | dynamicPolicy | afAssistance | accessActivity | anbrAssistance
  deriving DecidableEq, Repr

/-- Who produces each kind of data: the Direct Data Collection Client of the Media Session
Handler, the AF logging its own procedures, or the AS. -/
inductive Reporter where
  | sessionHandlerClient | afLog | asClient
  deriving DecidableEq, Repr

@[req "REQ-26501-4.7.2.1-001" "REQ-26501-4.7.2.1-002" "REQ-26501-4.7.2.1-003"
  "REQ-26501-4.7.2.1-004"]
def reporter : UeData → Reporter
  | .qoeMetrics | .consumption | .anbrAssistance => .sessionHandlerClient
  | .dynamicPolicy | .afAssistance => .afLog
  | .accessActivity => .asClient

/-- The procedures used for each kind of data in each direction. -/
@[req "REQ-26501-4.7.2.1-005" "REQ-26501-4.7.2.1-007" "REQ-26501-4.7.2.2-002"
  "REQ-26501-4.7.2.2-004"]
def reportingClauses : UeData → Direction → List String
  | .qoeMetrics, _ => ["5.5"]
  | .consumption, _ => ["5.6"]
  | .dynamicPolicy, _ => ["5.8"]
  | .afAssistance, .downlink => ["5.9.2"]
  | .afAssistance, .uplink => ["6.5"]
  | .accessActivity, .downlink => ["5.11.1", "5.11.2"]
  | .accessActivity, .uplink => ["6.8.1", "6.8.2"]
  | .anbrAssistance, .downlink => ["5.11.2A", "5.11.2B"]
  | .anbrAssistance, .uplink => ["6.8.2A", "6.8.2B"]

/-- The parameters of each report are those of clause 4.7.2.4 for access activity and of clause
4.7.2.5 for ANBR-based assistance. -/
@[req "REQ-26501-4.7.2.1-006" "REQ-26501-4.7.2.1-008" "REQ-26501-4.7.2.2-003"
  "REQ-26501-4.7.2.2-005"]
def parameterClause : UeData → String
  | .accessActivity => "4.7.2.4"
  | .anbrAssistance => "4.7.2.5"
  | _ => "4.7.2.3"

/-- AF-based uplink Network Assistance is logged by the AF during active sessions. -/
@[req "REQ-26501-4.7.2.2-001"]
def logAssistance (active : Bool) (invocations : List String) : List String :=
  if active then invocations else []

/-- The Data Collection AF is instantiated in the 5GMS AF and may be trusted or external. -/
@[req "REQ-26501-4.7.1-001"]
def dataCollectionAccess (d : Deployment) : CoreAccess := coreAccess d

/-! ## Report parameters (clauses 4.7.2.3 to 4.7.2.5) -/

/-- The mandatory parameters of every UE data report (table 4.7.2.3-1). -/
def baselineParameters : List String :=
  ["External Application Identifier", "Date-time", "UE identity",
    "Media delivery session identifier"]

/-- The further mandatory parameters of an access activity report (table 4.7.2.4-1). -/
def accessParameters : List String :=
  ["5GMS AS service endpoint", "HTTP request method", "HTTP request URL",
    "HTTP request version", "HTTP request size", "HTTP response code", "HTTP response size",
    "HTTP response body size"]

/-- The further mandatory parameter of an ANBR-based assistance report (table 4.7.2.5-1). -/
def anbrParameters : List String := ["Recommended bit rate"]

/-- The mandatory parameters of a report of each kind. -/
def mandatory : UeData → List String
  | .accessActivity => baselineParameters ++ accessParameters
  | .anbrAssistance => baselineParameters ++ anbrParameters
  | _ => baselineParameters

/-- A report is complete when it has every mandatory parameter of its kind. -/
@[req "REQ-26501-4.7.2.3-001" "REQ-26501-4.7.2.4-001" "REQ-26501-4.7.2.4-002"
  "REQ-26501-4.7.2.5-001"]
def completeReport (k : UeData) (parameters : List (String × String)) : Bool :=
  (mandatory k).all (fun n => parameters.any (·.1 == n))

/-- Every complete report identifies the media delivery session. -/
theorem complete_has_session (k : UeData) (p : List (String × String))
    (h : completeReport k p = true) : ∃ v, ("Media delivery session identifier", v) ∈ p := by
  have hm : "Media delivery session identifier" ∈ mandatory k := by
    cases k <;> simp [mandatory, baselineParameters]
  have := List.all_eq_true.1 h _ hm
  obtain ⟨⟨n, v⟩, hv, he⟩ := List.any_eq_true.1 this
  simp at he
  exact ⟨v, he ▸ hv⟩

/-- A baseline report alone is not a complete access report. -/
theorem access_needs_more :
    completeReport .accessActivity (baselineParameters.map (fun n => (n, ""))) = false := by
  decide

/-! ## Access activity (clauses 5.11 and 6.8) -/

/-- One media streaming access handled by the AS; the bodies may be empty. -/
structure Access where
  sessionId : Nat
  url : String
  requestBytes : Nat
  responseBytes : Nat
  status : Nat
  deriving Repr, DecidableEq

/-- The request and response body sizes, which may be zero. -/
@[req "REQ-26501-4.7.4.8-003" "REQ-26501-4.7.4.8-004"]
def bodySizes (a : Access) : Nat × Nat := (a.requestBytes, a.responseBytes)

/-- Every logged access is one record of a report to the Data Collection AF at R4, in either
direction. -/
@[req "REQ-26501-5.11.2-002" "REQ-26501-5.11.2-003" "REQ-26501-6.8.2-002" "REQ-26501-6.8.2-003"]
def accessReport (log : List Access) : List Access := log

/-- The report has exactly one record per access. -/
theorem one_record_per_access (log : List Access) : (accessReport log).length = log.length := rfl

/-- What a data collection client is configured to report. -/
structure ClientConfiguration where
  report : Bool
  intervalSeconds : Nat
  deriving Repr, DecidableEq

/-- The AS uses the reporting procedure when its configuration says so, and the Direct Data
Collection Client likewise, in either direction. -/
@[req "REQ-26501-5.11.2-001" "REQ-26501-5.11.2B-001" "REQ-26501-6.8.2-001"
  "REQ-26501-6.8.2B-001"]
def submit {α : Type} (c : ClientConfiguration) (records : List α) : Option (List α) :=
  if c.report && !records.isEmpty then some records else none

theorem not_configured_no_report {α : Type} (i : Nat) (r : List α) :
    submit ⟨false, i⟩ r = none := rfl

/-- The configuration is refreshed periodically and changes are applied. -/
@[req "REQ-26501-5.11.1-001" "REQ-26501-5.11.2A-001" "REQ-26501-6.8.1-001"
  "REQ-26501-6.8.2A-001"]
def refresh (current : ClientConfiguration) (fetched : Option ClientConfiguration) :
    ClientConfiguration :=
  fetched.getD current

theorem refresh_applies (c n : ClientConfiguration) : refresh c (some n) = n := rfl

/-! ## Processing and exposure (clauses 4.7.3, 4.7.4, 5.11.3 and 6.8.3) -/

/-- A Data Access Profile: restrictions that the Application Provider sets on an event. -/
structure DataAccessProfile where
  maxReports : Option Nat := none
  maxDuration : Option Nat := none
  samplingRatio : Option Nat := none
  allowedUes : Option (List String) := none
  aggregation : Option String := none
  deriving Repr

/-- The restriction dimensions and aggregation functions of TS 26.531 clause 4.5.2 are applied
before exposure. -/
@[req "REQ-26501-4.7.3.1-001" "REQ-26501-4.7.3.2-001"]
def applyProfile {α : Type} (p : DataAccessProfile) (ue : α → String) (aggregate : String → List α → List α)
    (records : List α) : List α :=
  let permitted := match p.allowedUes with
    | some l => records.filter (fun r => l.contains (ue r))
    | none => records
  match p.aggregation with
  | some f => aggregate f permitted
  | none => permitted

/-- The parameters of an event subscription. -/
structure EventSubscription where
  maxReports : Nat
  maxDuration : Nat
  targetUes : List String
  deriving Repr

/-- The limit of a subscription parameter is the stricter of the request and the profile. -/
def limit (requested : Nat) : Option Nat → Nat
  | some m => min requested m
  | none => requested

/-- The subscription parameters and the UE targeting of the consumer are limited or superseded by
those of the Data Access Profile, in both directions. -/
@[req "REQ-26501-5.11.3-002" "REQ-26501-5.11.3-003" "REQ-26501-6.8.3-002"
  "REQ-26501-6.8.3-003"]
def restrict (p : DataAccessProfile) (s : EventSubscription) : EventSubscription :=
  { maxReports := limit s.maxReports p.maxReports
    maxDuration := limit s.maxDuration p.maxDuration
    targetUes := match p.allowedUes with
      | some l => s.targetUes.filter l.contains
      | none => s.targetUes }

/-- The restricted subscription never exceeds the profile. -/
theorem restrict_within (p : DataAccessProfile) (s : EventSubscription) (m : Nat)
    (h : p.maxReports = some m) : (restrict p s).maxReports ≤ m := by
  simp only [restrict, limit, h]
  exact Nat.min_le_right _ _

theorem restrict_targets (p : DataAccessProfile) (s : EventSubscription) (l : List String)
    (h : p.allowedUes = some l) (u : String) (hu : u ∈ (restrict p s).targetUes) :
    u ∈ l ∧ u ∈ s.targetUes := by
  simp only [restrict, h] at hu
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
  exact ⟨by simpa using h2, h1⟩

/-- Event reporting follows TS 23.502 clause 4.15.1. -/
@[req "REQ-26501-5.11.3-001" "REQ-26501-6.8.3-001"]
def eventProcedureClause : String := "TS 23.502 4.15.1"

/-- The aggregation functions of an event collection. -/
inductive Aggregation where
  | none | count | mean | minimum | maximum | sum
  deriving DecidableEq, Repr

/-- The functions that apply to each kind of event (tables 4.7.4.4-1 to 4.7.4.8-1). -/
def applicable : UeData → Aggregation → Bool
  | .qoeMetrics, _ => true
  | .consumption, a | .dynamicPolicy, a | .accessActivity, a => a == .none || a == .count
  | .afAssistance, a | .anbrAssistance, a => a != .sum

/-- A data sample with its date-time, direction and value. -/
structure Sample where
  time : Nat
  direction : Direction
  value : Nat
  deriving Repr, DecidableEq

/-- An exposed event collection (table 4.7.4.3-1). -/
structure EventCollection where
  collectionTime : Nat
  startTime : Nat
  endTime : Nat
  sampleCount : Nat
  direction : Direction
  aggregation : Aggregation
  records : List Nat
  deriving Repr, DecidableEq

/-- The record values of a collection under an aggregation function. -/
def aggregate (a : Aggregation) (values : List Nat) : List Nat :=
  match a with
  | .none => values
  | .count => []
  | .mean => [values.sum / values.length]
  | .minimum => values.min?.toList
  | .maximum => values.max?.toList
  | .sum => [values.sum]

/-- Builds the collection of the samples of one direction: the baseline parameters and the
records. Refused when the function does not apply or there is no sample. -/
@[req "REQ-26501-4.7.4.3-001" "REQ-26501-4.7.4.4-001" "REQ-26501-4.7.4.5-001"
  "REQ-26501-4.7.4.6-001"]
def collect (k : UeData) (now : Nat) (d : Direction) (a : Aggregation) (samples : List Sample) :
    Option EventCollection :=
  let own := samples.filter (·.direction == d)
  if !applicable k a then Option.none else
    match (own.map (·.time)).min?, (own.map (·.time)).max? with
    | some first, some last =>
      some ⟨now, first, last, own.length, d, a, aggregate a (own.map (·.value))⟩
    | _, _ => Option.none

@[req "REQ-26501-4.7.4.7-001" "REQ-26501-4.7.4.8-001"]
theorem collect_refuses_inapplicable (now : Nat) (d : Direction) (s : List Sample) :
    collect .accessActivity now d .mean s = Option.none ∧
    collect .afAssistance now d .sum s = Option.none := by
  simp [collect, applicable]

/-- The sample count is that of the direction of the collection. -/
theorem collect_count (k : UeData) (now : Nat) (d : Direction) (a : Aggregation)
    (s : List Sample) (c : EventCollection) (h : collect k now d a s = some c) :
    c.sampleCount = (s.filter (·.direction == d)).length ∧ c.direction = d := by
  simp only [collect] at h
  split at h
  · simp at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl⟩
  · simp at h

/-- The mandatory parameters of each record (table 4.7.4.3-2); the identifiers of the session, the
Provisioning Session and the UE are only present in individual records. -/
@[req "REQ-26501-4.7.4.4-002" "REQ-26501-4.7.4.5-002" "REQ-26501-4.7.4.6-002"
  "REQ-26501-4.7.4.7-002"]
def recordParameters (individual : Bool) : List String :=
  ["Record type", "Record timestamp", "Application Identifier"] ++
    (if individual then ["Provisioning Session identifier", "Media delivery session identifier",
      "UE identification"] else [])

/-- Summary records identify no UE. -/
theorem summary_anonymous : "UE identification" ∉ recordParameters false := by
  decide

@[req "REQ-26501-4.7.4.8-002"]
theorem record_parameters_extend (i : Bool) :
    "Record timestamp" ∈ recordParameters i := by
  cases i <;> decide

/-- A service data flow description in a record gives a domain name or a packet filter. -/
@[req "REQ-26501-4.7.4.6-003" "REQ-26501-4.7.4.7-003"]
def validFlow (domainName packetFilter : Option String) : Bool :=
  domainName.isSome || packetFilter.isSome

/-! ## Presentation formats (clause 4.7.4.8) -/

/-- A presentation: a manifest format and the media resources it describes. -/
structure Presentation where
  format : String
  resources : List String

/-- Formats may or may not share media resources; provisioning and ingest support serving several
formats and sharing files such as CMAF segments. -/
@[req "REQ-26501-4.7.4.8-005" "REQ-26501-4.7.4.8-006" "REQ-26501-4.7.4.8-007"
  "REQ-26501-4.7.4.8-008"]
def storedResources (ps : List Presentation) : List String := (ps.flatMap (·.resources)).eraseDups

#guard storedResources [⟨"DASH", ["a", "b"]⟩, ⟨"HLS", ["a", "b"]⟩] == ["a", "b"]

end FiveGLean.TS26501
