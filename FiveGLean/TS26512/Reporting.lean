/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Streaming

/-!
# TS 26.512 clauses 4.9.2, 4.11, 11, 17 and 18: metrics, consumption and data reporting

The metrics collection job of the Media Session Handler, the access activity and network
assistance records sent to the Data Collection AF, the consumption and metrics reports of
clause 11, and the events that the AF exposes, including the packing of CMCD information.

The `contentId|representationId` value of `mediaConsumed` is proved to be decodable.
-/

namespace FiveGLean.TS26512

/-! ## In-band metrics reporting (clause 4.9.2) -/

/-- A client metrics configuration found in the media manifest. -/
structure ManifestMetrics where
  /-- Percentage of sessions that report. -/
  samplePercentage : Nat
  reportingInterval : Nat
  metrics : List String
  serverAddresses : List String
  dnn : String
  cmcd : Bool := false
  deriving Repr

/-- A metrics collection job held by the Media Player. -/
structure MetricsJob where
  reference : Nat
  metrics : List String
  /-- In-band CMCD transmission mode, if CMCD is configured. -/
  cmcdMode : Option String
  interval : Nat
  deriving Repr

/-- The Media Session Handler's state for one streaming session. -/
structure HandlerState where
  configuration : Option ManifestMetrics := none
  job : Option MetricsJob := none
  next : Nat := 0
  deriving Repr

/-- Sampling decision: `draw` is uniform in `0..99`. -/
@[req "REQ-26512-4.9.2-004" "REQ-26512-4.9.2-005"]
def reportsSession (m : ManifestMetrics) (draw : Nat) : Bool := draw < m.samplePercentage

theorem all_sessions_report (m : ManifestMetrics) (h : 100 ≤ m.samplePercentage) (d : Nat)
    (hd : d < 100) : reportsSession m d = true := by
  unfold reportsSession
  simp
  omega

/-- The CMCD transmission mode: request headers by default, overridable by the application. -/
@[req "REQ-26512-4.9.2-010" "REQ-26512-4.9.2-011"]
def cmcdMode (m : ManifestMetrics) (override : Option String) : Option String :=
  if m.cmcd then some (override.getD "headers") else none

/-- A session starts: the handler looks for a configuration in the manifest and, if the session is
sampled, creates and configures a job (only the `metrics` attribute of the L.2 format is used). -/
@[req "REQ-26512-4.9.2-001" "REQ-26512-4.9.2-002" "REQ-26512-4.9.2-003"
  "REQ-26512-4.9.2-006"]
def startSession (s : HandlerState) (manifest : Option ManifestMetrics) (draw : Nat)
    (override : Option String) : HandlerState :=
  match manifest with
  | none => { s with configuration := none, job := none }
  | some m =>
    if reportsSession m draw then
      { configuration := some m,
        job := some ⟨s.next, m.metrics, cmcdMode m override, m.reportingInterval⟩,
        next := s.next + 1 }
    else { s with configuration := some m, job := none }

theorem no_configuration_no_job (s : HandlerState) (d : Nat) (o : Option String) :
    (startSession s none d o).job = none := rfl

theorem job_iff_sampled (s : HandlerState) (m : ManifestMetrics) (d : Nat) (o : Option String) :
    (startSession s (some m) d o).job.isSome = reportsSession m d := by
  unfold startSession
  by_cases h : reportsSession m d = true
  · simp [h]
  · simp [h]

/-- The job reference returned by the player is used for later actions, and the job is configured
with the manifest's metrics. -/
@[req "REQ-26512-4.9.2-007" "REQ-26512-4.9.2-008" "REQ-26512-4.9.2-009"]
theorem job_configured (s : HandlerState) (m : ManifestMetrics) (d : Nat) (o : Option String)
    (j : MetricsJob) (h : (startSession s (some m) d o).job = some j) :
    j.reference = s.next ∧ j.metrics = m.metrics ∧ j.interval = m.reportingInterval := by
  unfold startSession at h
  by_cases hr : reportsSession m d = true
  · simp [hr] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · simp [hr] at h

/-- The times at which the handler requests the collected metrics during a session. -/
@[req "REQ-26512-4.9.2-012"]
def requestTimes (j : MetricsJob) (duration : Nat) : List Nat :=
  if j.interval = 0 then [] else (List.range (duration / j.interval)).map
    (fun i => (i + 1) * j.interval)

theorem requestTimes_within (j : MetricsJob) (d t : Nat) (h : t ∈ requestTimes j d) : t ≤ d := by
  unfold requestTimes at h
  split at h
  · simp at h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at hi
    calc (i + 1) * j.interval ≤ (d / j.interval) * j.interval := Nat.mul_le_mul_right _ hi
      _ ≤ d := Nat.div_mul_le_self _ _

/-- The collected metrics are forwarded to the servers named in the configuration over its DNN. -/
@[req "REQ-26512-4.9.2-013"]
def forward (m : ManifestMetrics) (report : String) : List (String × String × String) :=
  m.serverAddresses.map (fun a => (m.dnn, a, report))

/-- When the session finishes the job is deleted. -/
@[req "REQ-26512-4.9.2-014"]
def finishSession (s : HandlerState) : HandlerState := { s with job := none, configuration := none }

theorem finished_has_no_job (s : HandlerState) : (finishSession s).job = none := rfl

/-! ## Data collection and reporting to the Data Collection AF (clauses 4.11 and 4.11A) -/

/-- The data reporting domains of 5G Media Streaming. -/
inductive Domain where
  | accessActivity | anbrAssistance
  deriving DecidableEq, Repr

def Domain.id : Domain → String
  | .accessActivity => "MS_ACCESS_ACTIVITY"
  | .anbrAssistance => "MS_ANBR_NETWORK_ASSISTANCE"

/-- `ReportingCondition.type`. -/
inductive ConditionType where
  | interval | threshold | event | off
  deriving DecidableEq, Repr

/-- The condition types of each domain. -/
@[req "REQ-26512-4.11.2-005" "REQ-26512-4.11A.2-003"]
def validCondition : Domain → ConditionType → Bool
  | .accessActivity, .interval | .accessActivity, .threshold | .accessActivity, .off => true
  | .anbrAssistance, .event | .anbrAssistance, .off => true
  | _, _ => false

theorem assistance_is_event_based (t : ConditionType)
    (h : validCondition .anbrAssistance t = true) : t = .event ∨ t = .off := by
  cases t <;> simp [validCondition] at h <;> simp

/-- The data reporting session declares the supported domain. -/
structure DataReportingSession where
  supportedDomains : List Domain
  /-- Keys and condition types of `reportingConditions`. -/
  reportingConditions : List (Domain × ConditionType)
  deriving Repr

/-- The AF requests reporting for every declared domain under the same key. -/
@[req "REQ-26512-4.11.2-004" "REQ-26512-4.11A.2-002"]
def configureReporting (declared : List Domain) (condition : Domain → ConditionType) :
    DataReportingSession :=
  ⟨declared, declared.map (fun d => (d, condition d))⟩

theorem every_declared_domain_requested (declared : List Domain) (c : Domain → ConditionType)
    (d : Domain) (h : d ∈ declared) :
    (d, c d) ∈ (configureReporting declared c).reportingConditions :=
  List.mem_map.2 ⟨d, h, rfl⟩

/-- How a client in a trusted or untrusted domain reaches the Data Collection AF: directly with
`Ndcaf_DataReporting`, or through the NEF with `Nnef_DataReporting`. -/
@[req "REQ-26512-4.11.2-001" "REQ-26512-4.11.2-002" "REQ-26512-4.11.2-003"
  "REQ-26512-4.11.3-002"]
def reportingService (sameTrustDomain : Bool) : String × String :=
  if sameTrustDomain then ("Data Collection AF", "Ndcaf_DataReporting")
  else ("NEF", "Nnef_DataReporting")

@[req "REQ-26512-4.11.3-001" "REQ-26512-4.11.3-003"]
theorem untrusted_reports_via_nef : reportingService false = ("NEF", "Nnef_DataReporting") ∧
    reportingService true = ("Data Collection AF", "Ndcaf_DataReporting") := ⟨rfl, rfl⟩

/-- The configuration is refreshed by the procedures of TS 26.532 clause 4.2.5.3 (AS) and
4.3.2.3 (Media Session Handler). -/
@[req "REQ-26512-4.11.2-006" "REQ-26512-4.11A.2-004" "REQ-26512-4.11A.2-001"
  "REQ-26512-4.11A.3-001"]
def refreshClause : Domain → String
  | .accessActivity => "4.2.5.3"
  | .anbrAssistance => "4.3.2.3"

/-- The record types of clauses 17 and 17A. -/
inductive Record where
  | access (sessionId : String) (fields : List (String × String))
  | anbrInvocation (sessionId : String) (fields : List (String × String))
  deriving Repr

/-- A `DataReport`: one or more records of one domain. -/
structure DataReport where
  records : List Record
  deriving Repr

/-- The record type reported in each domain, with the `Ndcaf_DataReporting_Report` operation. -/
@[req "REQ-26512-17.1-001" "REQ-26512-17.2-001" "REQ-26512-17.2-004" "REQ-26512-17.2-005"]
def recordDomain : Record → Domain
  | .access .. => .accessActivity
  | .anbrInvocation .. => .anbrAssistance

/-- The request: an HTTP `POST` of a `DataReport` with at least one record of the domain. -/
@[req "REQ-26512-4.11.3-004" "REQ-26512-4.11.3-005" "REQ-26512-4.11A.3-002"
  "REQ-26512-4.11A.3-003"]
def submitReport (d : Domain) (r : DataReport) : Option (String × DataReport) :=
  if !r.records.isEmpty && r.records.all (fun x => recordDomain x == d) then some ("POST", r)
  else none

theorem empty_report_refused (d : Domain) : submitReport d ⟨[]⟩ = none := rfl

/-- The Data Collection AF acknowledges successful processing with 200. -/
@[req "REQ-26512-4.11.3-006" "REQ-26512-4.11A.3-004"]
def acknowledge (processed : Bool) : Nat := if processed then 200 else 400

/-- A session identifier for the access record: the client's, or a salted hash of the transport
connection identifier or 5-tuple. -/
@[req "REQ-26512-17.2-002"]
def accessSessionId (hash : String → String) (salt connection : String) (provided : Option String) :
    String :=
  provided.getD (hash (salt ++ connection))

theorem provided_sid_kept (h : String → String) (s c p : String) :
    accessSessionId h s c (some p) = p := rfl

/-- The access properties are filled in by the AS. -/
@[req "REQ-26512-17.2-003"]
def asRecord (hash : String → String) (salt connection : String) (provided : Option String)
    (observed : List (String × String)) : Record :=
  .access (accessSessionId hash salt connection provided) observed

/-! ## Consumption reporting (clause 11.3.3) -/

/-- The URL of the Media Player Entry after following redirects. -/
def followRedirects (redirect : String → Option String) : Nat → String → String
  | 0, u => u
  | n + 1, u => match redirect u with
    | some v => followRedirects redirect n v
    | none => u

/-- `mediaPlayerEntry` is the URL finally retrieved. -/
@[req "REQ-26512-11.3.3.1-001"]
def mediaPlayerEntry (redirect : String → Option String) (requested : String) : String :=
  followRedirects redirect 16 requested

theorem mediaPlayerEntry_no_redirect (u : String) : mediaPlayerEntry (fun _ => none) u = u := rfl

/-- Identifiers are lists of characters here. -/
abbrev Ident := List Char

/-- `mediaConsumed`: the content identifier, a pipe and the representation identifier, or the
representation identifier alone when the content identifier is unknown. -/
@[req "REQ-26512-11.3.3.2-001" "REQ-26512-11.3.3.2-002" "REQ-26512-11.3.3.2-003"]
def mediaConsumed (content : Option Ident) (representation : Ident) : Option Ident :=
  if representation.contains '|' then none else
    match content with
    | none => some representation
    | some c => if c.contains '|' then none else some (c ++ '|' :: representation)

/-- Reads a `mediaConsumed` value back. -/
def parseConsumed (v : Ident) : Option Ident × Ident :=
  if '|' ∈ v then (some (v.takeWhile (· != '|')), (v.dropWhile (· != '|')).drop 1)
  else (none, v)

theorem parse_pipe (c r : Ident) (hc : '|' ∉ c) : parseConsumed (c ++ '|' :: r) = (some c, r) := by
  have h : ∀ x ∈ c, (x != '|') = true := by
    intro x hx
    simp
    rintro rfl
    exact hc hx
  have hm : '|' ∈ c ++ '|' :: r := by simp
  simp [parseConsumed, hm, List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]

/-- The value determines both identifiers. -/
theorem parse_mediaConsumed (c : Option Ident) (r v : Ident)
    (h : mediaConsumed c r = some v) : parseConsumed v = (c, r) := by
  unfold mediaConsumed at h
  split at h
  · simp at h
  rename_i hr
  simp at hr
  cases c with
  | none =>
    simp at h
    subst h
    simp [parseConsumed, hr]
  | some c =>
    simp at h
    obtain ⟨hc, rfl⟩ := h
    exact parse_pipe c r hc

/-- One consumption reporting unit per DASH Adaptation Set selected for presentation. -/
@[req "REQ-26512-11.3.3.1-002"]
def consumptionUnits (selected : List (Nat × Ident)) (content : Option Ident) :
    List (Nat × Option Ident) :=
  selected.map (fun s => (s.1, mediaConsumed content s.2))

theorem one_unit_per_set (sel : List (Nat × Ident)) (c : Option Ident) :
    (consumptionUnits sel c).map (·.1) = sel.map (·.1) := by
  simp [consumptionUnits, List.map_map, Function.comp_def]

/-! ## Metrics reports (clause 11.4) -/

/-- Who submits the metrics report of a scheme, to whom and over which reference point. -/
@[req "REQ-26512-11.4.1-001" "REQ-26512-11.4.1-002" "REQ-26512-11.4.1-003"
  "REQ-26512-11.4.1-004"]
def metricsReportRoute : Scheme → Option (String × String × String)
  | .qm10 | .vr => some ("Media Session Handler", "5GMSd AF", "M5d")
  | .cmcd _ => some ("5GMSd AS", "5GMSd AF", "M3d")
  | .other _ => none

theorem only_cmcd_from_as (s : Scheme) (r : String × String × String)
    (h : metricsReportRoute s = some r) : r.1 = "5GMSd AS" ↔ s.isCmcd = true := by
  cases s <;> simp [metricsReportRoute] at h <;> subst h <;> simp [Scheme.isCmcd]

/-- The body format and `Content-Type` of a report are those of its scheme: TS 26.247 clause
10.6.1 for QoE reports, extended by TS 26.118 for virtual reality, and the JSON envelope of
TS 26.510 clause 9.5.3.2 for client data. -/
@[req "REQ-26512-11.4.3.1-001" "REQ-26512-11.4.3.1-002"]
def reportContentType : Scheme → Option String
  | .qm10 => some "application/3gpdash-qoe-report+xml"
  | .vr => some "application/3gpdash-qoe-report+xml"
  | .cmcd _ => some "application/3gpp-media-delivery-metrics-report+json"
  | .other _ => none

/-- A QoE reception report for DASH (TS 26.247 clause 10.5). -/
structure ReceptionReport where
  clientID : String
  recordingSessionId : String
  qoeScheme : String
  deriving Repr

/-- `clientID` is the GPSI when the handler has it, else a stable unique string, and the
recording session identifier is the media delivery session identifier. -/
@[req "REQ-26512-11.4.3.2-001" "REQ-26512-11.4.3.2-002" "REQ-26512-11.4.3.2-003"
  "REQ-26512-11.4.3.2-004"]
def receptionReport (gpsi : Option String) (stableId sessionId : String) : ReceptionReport :=
  ⟨gpsi.getD stableId, sessionId, "urn:3GPP:ns:PSS:DASH:QM10"⟩

theorem clientID_stable (s sid sid' : String) :
    (receptionReport none s sid).clientID = (receptionReport none s sid').clientID := rfl

/-- The CMCD data objects of a sample. -/
structure ClientData where
  sessionInfo : List (String × String) := []
  objectInfo : List (String × String) := []
  requestInfo : List (String × String) := []
  statusInfo : List (String × String) := []
  deriving Repr

/-- A sample of the JSON reporting envelope (TS 26.510 clause 9.5.3.2). -/
structure MetricsSample where
  mediaStreamingClientData : ClientData
  deriving Repr

/-- A valid envelope: every sample carries the client data property and at least one of the four
objects is populated. -/
@[req "REQ-26512-11.4.3.3.1-001" "REQ-26512-11.4.3.3.1-002" "REQ-26512-11.4.3.3.2-001"]
def validEnvelope (samples : List MetricsSample) : Bool :=
  samples.all (fun s =>
    let d := s.mediaStreamingClientData
    !d.sessionInfo.isEmpty || !d.objectInfo.isEmpty || !d.requestInfo.isEmpty ||
      !d.statusInfo.isEmpty)

theorem empty_data_rejected : validEnvelope [⟨{}⟩] = false := rfl

/-- Key-value pairs transmitted in alphabetical order of key name. -/
@[req "REQ-26512-11.4.3.3.2-002" "REQ-26512-18.3.3.1-010"]
def sortByKey (l : List (String × String)) : List (String × String) :=
  l.mergeSort (fun a b => a.1 ≤ b.1)

theorem sortByKey_perm (l : List (String × String)) : (sortByKey l).Perm l := List.mergeSort_perm _ _

theorem sortByKey_sorted (l : List (String × String)) :
    (sortByKey l).Pairwise (fun a b => a.1 ≤ b.1) := by
  have := List.pairwise_mergeSort (le := fun a b : String × String => decide (a.1 ≤ b.1))
    (fun a b c hab hbc => by
      simp at hab hbc ⊢
      exact Std.le_trans hab hbc)
    (fun a b => by
      simp
      exact Std.le_total) l
  simpa [sortByKey] using this

/-! ## Event exposure by the Data Collection AF (clause 18) -/

/-- The 5G Media Streaming event types. -/
inductive MsEvent where
  | qoe3gpp | qoeOther | consumption | networkAssistance | dynamicPolicy | access
  deriving DecidableEq, Repr

/-- Event consumers subscribe with `Naf_EventExposure`; notifications are `AfEventNotification`
objects. The QoE event covers 3GPP and non-3GPP metrics. -/
@[req "REQ-26512-18.1-001" "REQ-26512-18.1-002" "REQ-26512-18.1-003" "REQ-26512-18.1-004"]
def subscribe (subscriptions : List MsEvent) (e : MsEvent) : List MsEvent := e :: subscriptions

/-- The clause that specifies each event. -/
@[req "REQ-26512-18.1-005" "REQ-26512-18.1-006" "REQ-26512-18.1-007" "REQ-26512-18.1-008"]
def MsEvent.clause : MsEvent → String
  | .qoe3gpp | .qoeOther => "18.3"
  | .consumption => "18.4"
  | .networkAssistance => "18.5"
  | .dynamicPolicy => "18.6"
  | .access => "18.7"

/-- The optional features of TS 29.517 negotiated with a consumer: those both support. -/
@[req "REQ-26512-18.1-009"]
def negotiatedFeatures (afSupports consumer : List String) : List String :=
  consumer.filter afSupports.contains

theorem negotiated_supported (a c : List String) (f : String) (h : f ∈ negotiatedFeatures a c) :
    f ∈ a := by
  simp [negotiatedFeatures] at h
  exact h.2

/-- Data types that are only building blocks. -/
inductive DataType where
  | baseEventCollection | baseEventRecord | eventCollection | eventRecord
  deriving DecidableEq, Repr

/-- Base types are never exposed by the AF. -/
@[req "REQ-26512-18.2.1-001" "REQ-26512-18.2.2-001"]
def exposable : DataType → Bool
  | .baseEventCollection | .baseEventRecord => false
  | .eventCollection | .eventRecord => true

/-- A value occurs at most once in the parent array. -/
@[req "REQ-26512-18.3.2-001"]
def uniqueValues (l : List String) : Prop := l.Nodup

/-- When present, the location array of an event record holds exactly one location. -/
@[req "REQ-26512-18.5.2-001" "REQ-26512-18.6.2-001" "REQ-26512-18.7.2-001"]
def validLocations (locations : Option (List String)) : Bool :=
  match locations with
  | none => true
  | some l => l.length == 1

theorem two_locations_invalid (a b : String) : validLocations (some [a, b]) = false := rfl

/-! ## CMCD version 1 information as QoE metrics events (clause 18.3.3.1) -/

/-- One HTTP request seen by the AS at M4d, with its CMCD keys and values; a Boolean key may have
no value. -/
structure CmcdRequestSeen where
  timestamp : Nat
  sid : String
  pairs : List (CmcdClass × String × Option String)

/-- A `QoEMetricsEvent` record with one individual sample. -/
structure QoeRecord where
  recordTimestamp : Nat
  appId : String
  sessionId : String
  metricType : String
  recordType : String
  /-- The metrics of the single sample. -/
  metrics : List (String × String)
  /-- Omitted for individual records: the record timestamp stands for all metrics. -/
  sampleTimestamp : Option Nat := none
  sampleDuration : Option Nat := none
  mediaTimestamp : Option Nat := none
  deriving Repr

/-- The fully-qualified term identifier of a CMCD class. -/
def metricTypeOf (c : CmcdClass) : String :=
  "urn:3gpp:5gms:event-exposure:common-media-client-data#" ++ c.term

/-- The reserved pairs of one class, a missing value meaning `true`. -/
def classPairs (c : CmcdClass) (q : CmcdRequestSeen) : List (String × String) :=
  (q.pairs.filter (fun p => p.1 == c && c.keys.contains p.2.1)).map
    (fun p => (p.2.1, p.2.2.getD "true"))

/-- Packs the information of one class from one request into a record. -/
@[req "REQ-26512-18.3.3.1-001" "REQ-26512-18.3.3.1-002" "REQ-26512-18.3.3.1-003"
  "REQ-26512-18.3.3.1-004"]
def packRecord (externalId : String) (c : CmcdClass) (q : CmcdRequestSeen) : QoeRecord where
  recordTimestamp := q.timestamp
  appId := externalId
  sessionId := q.sid
  metricType := metricTypeOf c
  recordType := "INDIVIDUAL_SAMPLE"
  metrics := sortByKey (classPairs c q)

@[req "REQ-26512-18.3.3.1-005" "REQ-26512-18.3.3.1-006" "REQ-26512-18.3.3.1-007"]
theorem packRecord_shape (e : String) (c : CmcdClass) (q : CmcdRequestSeen) :
    (packRecord e c q).metricType = metricTypeOf c ∧
      (packRecord e c q).recordType = "INDIVIDUAL_SAMPLE" ∧
      (packRecord e c q).sampleTimestamp = none ∧ (packRecord e c q).sampleDuration = none ∧
      (packRecord e c q).mediaTimestamp = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every key of a record is a reserved key of its class, taken from the request. -/
@[req "REQ-26512-18.3.3.1-008" "REQ-26512-18.3.3.1-009" "REQ-26512-18.3.3.1-011"
  "REQ-26512-18.3.3.1-012"]
theorem packRecord_keys (e : String) (c : CmcdClass) (q : CmcdRequestSeen) (k v : String)
    (h : (k, v) ∈ (packRecord e c q).metrics) :
    k ∈ c.keys ∧ ∃ o, (c, k, o) ∈ q.pairs ∧ v = o.getD "true" := by
  have h' : (k, v) ∈ classPairs c q := (sortByKey_perm _).mem_iff.1 h
  obtain ⟨p, hp, he⟩ := List.mem_map.1 h'
  obtain ⟨hm, hc⟩ := List.mem_filter.1 hp
  simp at hc
  obtain ⟨hc, hk⟩ := hc
  obtain ⟨pc, pk, pv⟩ := p
  simp only at hc hk he
  subst hc
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hk, pv, hm, rfl⟩

end FiveGLean.TS26512
