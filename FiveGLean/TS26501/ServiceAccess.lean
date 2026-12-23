/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.Architecture

/-!
# TS 26.501 clauses 4.0.6, 4.2.3 and 4.3.3: Policy Templates and Service Access Information

The information a 5GMS Client needs to run a session, with the default values of the reporting
configurations, and the provisioning rules of Policy Templates.
-/

namespace FiveGLean.TS26501

/-! ## Policy Templates (clause 4.0.6) -/

/-- A session context: a Data Network and a network slice. -/
structure SessionContext where
  dnn : Option String := none
  snssai : Option String := none
  deriving DecidableEq, Repr

/-- Background Data Transfer: time windows with a client quota and a volume quota. -/
structure BdtParameters where
  windows : List (Nat × Nat)
  maxClients : Nat
  maxVolume : Nat
  deriving Repr

/-- A Policy Template. -/
structure PolicyTemplate where
  externalReference : String
  contexts : List SessionContext := []
  maxBitRateKbps : Nat := 0
  bdtPolicyReference : Option String := none
  bdtParameters : Option BdtParameters := none
  l4sPreference : Bool := false
  qosMonitoring : Option (List String) := none
  deriving Repr

/-- A template applies to the listed contexts, and to every context when none is listed. -/
@[req "REQ-26501-4.0.6-001"]
def PolicyTemplate.appliesTo (t : PolicyTemplate) (c : SessionContext) : Bool :=
  t.contexts.isEmpty || t.contexts.contains c

/-- Provisioning is refused when the Network QoS is outside the locally configured bounds. Several
templates may share an external reference (a Service Operation Point). -/
@[req "REQ-26501-4.0.6-002"]
def provisionTemplate (maxAllowedKbps : Nat) (ts : List PolicyTemplate) (t : PolicyTemplate) :
    Option (List PolicyTemplate) :=
  if t.maxBitRateKbps ≤ maxAllowedKbps then some (ts ++ [t]) else none

theorem provisioned_within_bounds (m : Nat) (ts us : List PolicyTemplate) (t : PolicyTemplate)
    (h : provisionTemplate m ts t = some us) : t.maxBitRateKbps ≤ m ∧ t ∈ us := by
  unfold provisionTemplate at h
  split at h
  · rename_i hm
    obtain rfl := Option.some.inj h
    exact ⟨hm, by simp⟩
  · simp at h

/-- The Background Data Transfer policy of a template: an existing one, else one provisioned from
the parameters for this Provisioning Session. -/
@[req "REQ-26501-4.0.6-003" "REQ-26501-4.0.6-004" "REQ-26501-4.0.6-005"]
def bdtPolicyOf (existing : List String) (provision : BdtParameters → String)
    (t : PolicyTemplate) : Option String :=
  match t.bdtPolicyReference with
  | some r => if existing.contains r then some r else none
  | none => t.bdtParameters.map provision

/-- The template may carry an L4S preference and a QoS monitoring configuration, and a maximum
bit rate may be signalled to the client. -/
@[req "REQ-26501-4.0.6-006" "REQ-26501-4.0.6-007" "REQ-26501-4.0.6-009"]
def clientHints (t : PolicyTemplate) : Bool × List String × Nat :=
  (t.l4sPreference, t.qosMonitoring.getD [], t.maxBitRateKbps)

/-- The same Service Description may appear in several Media Entry Point documents. -/
@[req "REQ-26501-4.0.6-008"]
def sharedDescription (docs : List (List String)) (d : String) : Nat :=
  (docs.filter (·.contains d)).length

/-! ## Background Data Transfer (clause 4.0.6) -/

/-- The use of the current time window. -/
structure BdtUsage where
  clients : Nat := 0
  volume : Nat := 0
  deriving Repr

/-- A client asks for a transfer in a window with its estimated volume; the request is granted if
both quotas still hold. -/
@[req "REQ-26501-4.0.6-011" "REQ-26501-4.0.6-012"]
def bdtRequest (p : BdtParameters) (u : BdtUsage) (now estimate : Nat) : Option BdtUsage :=
  if p.windows.any (fun w => w.1 ≤ now && now < w.2) && u.clients < p.maxClients
      && u.volume + estimate ≤ p.maxVolume then
    some ⟨u.clients + 1, u.volume + estimate⟩
  else none

/-- A granted transfer never exceeds either quota. -/
theorem bdtRequest_within (p : BdtParameters) (u v : BdtUsage) (now e : Nat)
    (h : bdtRequest p u now e = some v) : v.clients ≤ p.maxClients ∧ v.volume ≤ p.maxVolume := by
  unfold bdtRequest at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.2, hc.2⟩
  · simp at h

/-- The warnings the client subscribed to: degraded performance, or the volume of the window
reached. -/
@[req "REQ-26501-4.0.6-010" "REQ-26501-4.0.6-013"]
def bdtWarnings (subscribed degraded : Bool) (p : BdtParameters) (volume : Nat) : List String :=
  if subscribed then
    (if degraded then ["performance degraded"] else []) ++
      (if p.maxVolume ≤ volume then ["volume reached"] else [])
  else []

/-! ## Service Access Information (clauses 4.2.3 and 4.3.3) -/

/-- A Media Player Entry or Media Streamer Entry. -/
structure MediaEntry where
  url : String
  contentType : String
  profiles : List String := []
  precedence : Option Nat := none
  serviceDescriptions : List String := []
  deriving Repr

/-- The consumption reporting configuration. -/
structure ConsumptionConfig where
  reportingInterval : Option Nat := none
  samplePercentage : Option Nat := none
  deriving Repr

/-- A dynamic policy invocation configuration. -/
structure PolicyBinding where
  externalReference : String
  l4sRequired : Bool := false
  sdfMethods : List String := []
  parameters : List (String × String) := []
  deriving DecidableEq, Repr

/-- A metrics configuration set. -/
structure MetricsSet where
  scheme : Option String := none
  servers : List String := []
  dnn : Option String := none
  slices : Option (List String) := none
  reportingInterval : Option Nat := none
  samplePercentage : Option Nat := none
  urlFilters : Option (List String) := none
  serviceTypes : Option (List String) := none
  metrics : List String := []
  deriving Repr

/-- The Service Access Information of a Provisioning Session. -/
structure ServiceAccessInformation where
  externalServiceId : String
  entries : List MediaEntry := []
  consumption : Option ConsumptionConfig := none
  policies : List PolicyBinding := []
  metrics : List MetricsSet := []
  assistanceServer : Option String := none
  /-- Configuration for accessing content from several service locations. -/
  serviceLocations : List String := []
  deriving Repr

/-- The service configuration lists the service locations, inside or outside the system. -/
@[req "REQ-26501-4.2.3-033"]
def usesSeveralLocations (i : ServiceAccessInformation) : Bool := 1 < i.serviceLocations.length

/-- How the information, or a reference to it, reaches the client. -/
inductive Announcement where
  /-- With other announcement information at M8. -/
  | full (info : ServiceAccessInformation)
  /-- A 3GPP Service URL identifying the Provisioning Session, maybe with an entry. -/
  | serviceUrl (externalServiceId : String) (entry : Option String)
  deriving Repr

/-- Both forms identify the service; the URL may embed a Media Entry. -/
@[req "REQ-26501-4.2.3-001" "REQ-26501-4.2.3-002" "REQ-26501-4.3.3-001" "REQ-26501-4.3.3-002"]
def Announcement.serviceId : Announcement → String
  | .full i => i.externalServiceId
  | .serviceUrl s _ => s

@[req "REQ-26501-4.2.3-005" "REQ-26501-4.3.3-005"]
def Announcement.embeddedEntry : Announcement → Option String
  | .full _ => none
  | .serviceUrl _ e => e

/-- A member may give a content type, profiles, a precedence and Service Descriptions, each
identified by an external reference. -/
@[req "REQ-26501-4.2.3-003" "REQ-26501-4.2.3-004" "REQ-26501-4.2.3-032" "REQ-26501-4.3.3-004"]
def matchingDescriptions (e : MediaEntry) (bs : List PolicyBinding) : List PolicyBinding :=
  bs.filter (fun b => e.serviceDescriptions.contains b.externalReference)

/-- The uplink set of entries has at least one member. -/
@[req "REQ-26501-4.3.3-006"]
def validUplinkInformation (i : ServiceAccessInformation) : Bool := !i.entries.isEmpty

/-- The additional parameters of an uplink configuration are present with the entry. -/
@[req "REQ-26501-4.3.3-003"]
def uplinkEntry (i : ServiceAccessInformation) (h : validUplinkInformation i = true) :
    MediaEntry :=
  i.entries.head (by simpa [validUplinkInformation] using h)

/-- Without a proportion every client reports consumption; percentages are in tenths. -/
@[req "REQ-26501-4.2.3-006" "REQ-26501-4.2.3-007"]
def reportsConsumption (c : ConsumptionConfig) (draw : Nat) : Bool :=
  draw < c.samplePercentage.getD 1000

theorem consumption_default (c : ConsumptionConfig) (h : c.samplePercentage = none) (d : Nat)
    (hd : d < 1000) : reportsConsumption c d = true := by
  simpa [reportsConsumption, h] using hd

/-- The recommended Service Data Flow description methods, such as 5-tuple or 2-tuple. -/
@[req "REQ-26501-4.2.3-008" "REQ-26501-4.3.3-007"]
def chooseSdfMethod (supported : List String) (b : PolicyBinding) : Option String :=
  match b.sdfMethods.find? supported.contains with
  | some m => some m
  | none => supported.head?

/-- One external reference may appear on several bindings of a Provisioning Session if their
parameters differ. -/
@[req "REQ-26501-4.2.3-009" "REQ-26501-4.3.3-008"]
def distinctBindings (bs : List PolicyBinding) : Prop :=
  (bs.map (fun b => (b.externalReference, b.parameters))).Nodup

/-- A template that requires L4S is not instantiated by a client that lacks it. -/
@[req "REQ-26501-4.2.3-010" "REQ-26501-4.3.3-009"]
def mayInstantiate (supportsL4s : Bool) (b : PolicyBinding) : Bool :=
  !b.l4sRequired || supportsL4s

theorem no_l4s_without_support (b : PolicyBinding) (h : b.l4sRequired = true) :
    mayInstantiate false b = false := by
  simp [mayInstantiate, h]

/-! ## Metrics configuration sets (clause 4.2.3) -/

/-- The 3GPP default scheme applies when none is given; schemes are URIs of 3GPP or of other
entities. -/
@[req "REQ-26501-4.2.3-012" "REQ-26501-4.2.3-013" "REQ-26501-4.2.3-014"]
def MetricsSet.effectiveScheme (s : MetricsSet) : String :=
  s.scheme.getD "urn:3GPP:ns:PSS:DASH:QM10"

/-- Reports of a set go to its servers, on its DNN or the default one. -/
@[req "REQ-26501-4.2.3-015" "REQ-26501-4.2.3-016" "REQ-26501-4.2.3-017"]
def MetricsSet.destination (s : MetricsSet) (defaultDnn : String) : List String × String :=
  (s.servers, s.dnn.getD defaultDnn)

/-- Slices: all of them by default. -/
@[req "REQ-26501-4.2.3-018" "REQ-26501-4.2.3-019"]
def MetricsSet.inSlice (s : MetricsSet) (slice : String) : Bool :=
  s.slices.all (·.contains slice)

/-- Without an interval one final report is sent after the session. -/
@[req "REQ-26501-4.2.3-020"]
def MetricsSet.reportCount (s : MetricsSet) (duration : Nat) : Nat :=
  match s.reportingInterval with
  | none => 1
  | some i => duration / i + 1

/-- Sessions: all of them by default. -/
@[req "REQ-26501-4.2.3-021" "REQ-26501-4.2.3-022"]
def MetricsSet.sampled (s : MetricsSet) (draw : Nat) : Bool := draw < s.samplePercentage.getD 1000

/-- Content URL patterns and communication service types: all by default. -/
@[req "REQ-26501-4.2.3-023" "REQ-26501-4.2.3-024" "REQ-26501-4.2.3-025"]
def MetricsSet.covers (s : MetricsSet) (matchUrl : String → String → Bool) (url serviceType : String) :
    Bool :=
  s.urlFilters.all (fun fs => fs.any (fun f => matchUrl f url)) &&
    s.serviceTypes.all (·.contains serviceType)

theorem default_covers_all (s : MetricsSet) (m : String → String → Bool) (u t : String)
    (h₁ : s.urlFilters = none) (h₂ : s.serviceTypes = none) : s.covers m u t = true := by
  simp [MetricsSet.covers, h₁, h₂]

/-- Each set is collected and reported separately, with its own metrics. -/
@[req "REQ-26501-4.2.3-011" "REQ-26501-4.2.3-026"]
def reportsFor (i : ServiceAccessInformation) (values : List (String × String)) :
    List (String × List (String × String)) :=
  i.metrics.map (fun s => (s.effectiveScheme, values.filter (fun v => s.metrics.contains v.1)))

theorem one_report_per_set (i : ServiceAccessInformation) (v : List (String × String)) :
    (reportsFor i v).length = i.metrics.length := by
  simp [reportsFor]

/-- For the 3GPP scheme the metrics and the reporting protocol are those of TS 26.247. -/
@[req "REQ-26501-4.2.3-027" "REQ-26501-4.2.3-028"]
def threeGppClauses (dash : Bool) : List String :=
  if dash then ["TS 26.247 10.4", "TS 26.247 10.5", "TS 26.247 10.6"]
  else ["TS 26.247 10.3"]

/-- In-band client data reporting and AF-based Network Assistance add parameters; the server
address is an opaque URL in the 5GMS URL format. -/
@[req "REQ-26501-4.2.3-029" "REQ-26501-4.2.3-030" "REQ-26501-4.2.3-031"]
def additionalParameters (inBand : Bool) (assistance : Option String) : List String :=
  (if inBand then ["CMCD configuration, ISO/IEC 23009-1 K.3.7"] else []) ++
    (assistance.map (fun a => "assistance server " ++ a)).toList

@[req "REQ-26501-4.3.3-010" "REQ-26501-4.3.3-011"]
def uplinkAssistanceServer (i : ServiceAccessInformation) : Option String := i.assistanceServer

end FiveGLean.TS26501
