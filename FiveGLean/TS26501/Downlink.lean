/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.Provisioning

/-!
# TS 26.501 clauses 5.2 and 5.5 to 5.9: downlink session procedures

Session establishment, multiple service locations, authorisation, metrics and consumption
reporting, dynamic policies with Background Data Transfer, L4S and QoS monitoring, network
slicing and Network Assistance.
-/

namespace FiveGLean.TS26501

/-! ## Session establishment (clause 5.2) -/

/-- What the Media Player initialises from the Media Player Entry. -/
structure EntryContent where
  streams : List String
  drm : Option String := none
  eventParameters : List (String × String) := []
  deriving Repr

/-- The player sets up one pipeline per media stream from the MPD, and the DRM client when DRM is
used; a notification may carry parameters of the MPD. -/
@[req "REQ-26501-5.2.3-001" "REQ-26501-5.2.3-002" "REQ-26501-5.2.3-003"]
def initialisePlayer (e : EntryContent) : List String × Option String × List (String × String) :=
  (e.streams, e.drm, e.eventParameters)

theorem one_pipeline_per_stream (e : EntryContent) :
    (initialisePlayer e).1.length = e.streams.length := rfl

/-- The same for steps of the multiple service location and Dynamic Policy call flows. -/
@[req "REQ-26501-5.7.4-001" "REQ-26501-5.7.4-002" "REQ-26501-5.7.4-003"
  "REQ-26501-5.10.2-001"]
theorem initialised_from_entry (e : EntryContent) :
    initialisePlayer e = (e.streams, e.drm, e.eventParameters) := rfl

/-- One transport session per media component, and maybe more for other representations. -/
@[req "REQ-26501-5.2.3-004" "REQ-26501-5.7.4-004"]
def transportSessions (components extra : List String) : List String := components ++ extra

/-- On-demand progressive download may use 3GP File Format, 3GP Timed Text or other formats. -/
@[req "REQ-26501-5.2.2-001" "REQ-26501-5.7.3-001"]
def progressiveFormats (other : List String) : List String := ["3GP", "3GP Timed Text"] ++ other

/-- The announcement includes the Service Access Information or a Media Entry Point URL for each
presentation, maybe with a precedence; a preferred format may be indicated. -/
@[req "REQ-26501-5.2.4-002" "REQ-26501-5.2.4-003" "REQ-26501-5.2.4-004"]
def preferredEntry (playable : String → Bool) (es : List MediaEntry) : Option MediaEntry :=
  let ok := es.filter (fun e => playable e.contentType)
  (ok.mergeSort (fun a b => a.precedence.getD 1000000 ≤ b.precedence.getD 1000000)).head?

theorem preferred_playable (p : String → Bool) (es : List MediaEntry) (e : MediaEntry)
    (h : preferredEntry p es = some e) : p e.contentType = true ∧ e ∈ es := by
  unfold preferredEntry at h
  have hm := List.mem_of_head? h
  have hf := (List.mergeSort_perm _ _).mem_iff.1 hm
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
  exact ⟨h2, h1⟩

/-! ## Multiple service locations (clause 5.2.6) -/

/-- Where the service location configuration is found. -/
inductive ConfigurationPlace where
  | embedded | alongside | entryReferencesPresentation
  deriving DecidableEq, Repr

@[req "REQ-26501-5.2.6-002" "REQ-26501-5.2.6-003" "REQ-26501-5.2.6-004" "REQ-26501-5.2.6-005"]
def configurationDocument (place : ConfigurationPlace) (entry separate : String) : String :=
  match place with
  | .embedded | .entryReferencesPresentation => entry
  | .alongside => separate

/-- Content hosted at two or more locations, inside the system or at the Application Provider;
the client switches by its own decision or by steering, or uses several at once. -/
@[req "REQ-26501-5.2.6-001" "REQ-26501-5.2.6-006" "REQ-26501-5.2.6-007"]
structure ServiceLocations where
  inside : List String
  outside : List String
  enough : 2 ≤ (inside ++ outside).length

/-- After provisioning and ingest the entries are created or updated; the Service Access
Information may list them with a precedence. -/
@[req "REQ-26501-5.2.6-008" "REQ-26501-5.2.6-009" "REQ-26501-5.2.6-010"]
def updatedEntries (es : List MediaEntry) (location : String) : List MediaEntry :=
  es.map (fun e => { e with profiles := location :: e.profiles })

theorem entries_preserved (es : List MediaEntry) (l : String) :
    (updatedEntries es l).map (·.url) = es.map (·.url) := by
  simp [updatedEntries]

/-- The player learns the locations and the access method from the entry, and initialises the
pipelines and the DRM client. -/
@[req "REQ-26501-5.2.6-011" "REQ-26501-5.2.6-012" "REQ-26501-5.2.6-013"]
def playerView (e : EntryContent) (locations : List String) : EntryContent × List String :=
  (e, locations)

/-- Transport sessions go to any of the locations, possibly several per component and location;
initialisation data and segments may come from any one of them or a combination. -/
@[req "REQ-26501-5.2.6-014" "REQ-26501-5.2.6-015" "REQ-26501-5.2.6-016" "REQ-26501-5.2.6-017"]
def acquire (locations : List String) (has : String → String → Bool) (resource : String) :
    Option String :=
  locations.find? (fun l => has l resource)

theorem acquired_has (ls : List String) (has : String → String → Bool) (r l : String)
    (h : acquire ls has r = some l) : has l r = true ∧ l ∈ ls :=
  ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

/-! ## Authorisation by access token (clause 5.2.5) -/

/-- An access token with its validity and maybe an embedded user identifier. -/
structure AccessToken where
  value : String
  expiresAt : Nat
  user : Option String := none
  deriving Repr, DecidableEq

/-- The application refreshes an expired token. -/
@[req "REQ-26501-5.2.5.1-001" "REQ-26501-5.2.5.1-006"]
def currentToken (t : AccessToken) (now : Nat) (refresh : AccessToken → AccessToken) :
    AccessToken :=
  if now < t.expiresAt then t else refresh t

theorem valid_token_kept (t : AccessToken) (now : Nat) (r : AccessToken → AccessToken)
    (h : now < t.expiresAt) : currentToken t now r = t := by
  simp [currentToken, h]

/-- A cached authorisation spares the user a new login. -/
@[req "REQ-26501-5.2.5.1-002"]
def needsLogin (cached : Option AccessToken) (now : Nat) : Bool :=
  !cached.any (fun t => now < t.expiresAt)

/-- The policy rights of the subscription come from the login credentials. -/
@[req "REQ-26501-5.2.5.1-004"]
def policyRights (subscriptions : List (String × String)) (credential : String) : Option String :=
  subscriptions.lookup credential

/-- The user identifier is in the token or passed separately, and the token may be a parameter of
the 3GPP Service URL. -/
@[req "REQ-26501-5.2.5.1-007" "REQ-26501-5.2.5.1-008"]
def userIdentifier (t : AccessToken) (separate : Option String) : Option String :=
  t.user.or separate

/-- Authorisation at M5 may involve the PCF or the NEF, according to where the AF is. -/
@[req "REQ-26501-5.2.5.1-009" "REQ-26501-5.2.5.3-001" "REQ-26501-6.3.3.3-001"]
def policyPath (d : Deployment) : Function × CoreAccess := (.af, coreAccess d)

/-! ## Metrics reporting (clause 5.5) -/

/-- The OAM defines areas, metrics and reporting; a slice scope may restrict a configuration. -/
structure MetricsJobConfig where
  areas : List String := []
  metrics : List String := []
  sliceScope : Option (List String) := none
  communicationServices : Option (List String) := none
  resolution : Nat := 1
  deriving Repr

/-- Whether the handler collects in the running session: the slice is in the scope and the
communication service matches. -/
@[req "REQ-26501-5.5.1-002" "REQ-26501-5.5.1-003" "REQ-26501-5.5.1-004"
  "REQ-26501-5.5.1-005"]
def collects (c : MetricsJobConfig) (runningSlice service : String) : Bool :=
  c.sliceScope.all (·.contains runningSlice) && c.communicationServices.all (·.contains service)

/-- A report under a slice scope includes the running slice. -/
@[req "REQ-26501-5.5.1-006"]
def sliceInReport (c : MetricsJobConfig) (runningSlice : String) : Option String :=
  c.sliceScope.map (fun _ => runningSlice)

/-- The job sent to the player: what to measure and the resolution interval. -/
@[req "REQ-26501-5.5.1-001" "REQ-26501-5.5.1-007"]
def playerJob (c : MetricsJobConfig) : List String × Nat := (c.metrics, c.resolution)

/-- The OAM derives per-slice metrics from the reports. -/
@[req "REQ-26501-5.5.1-008"]
def perSlice (reports : List (String × Nat)) (slice : String) : List Nat :=
  (reports.filter (·.1 == slice)).map (·.2)

/-- The reporting steps repeat during playback, for each scheme at its own frequency. -/
@[req "REQ-26501-5.5.3-001"]
def reportRounds (duration : Nat) (intervals : List Nat) : List Nat :=
  intervals.map (fun i => duration / i)

/-- AS-based metrics may come from in-band client data, which the configuration may require the
client to include in its requests. -/
@[req "REQ-26501-5.5.5-001" "REQ-26501-5.5.5-004" "REQ-26501-5.5.5-005"]
def requestClientData (required : Bool) (data : List (String × String)) : List (String × String) :=
  if required then data else []

/-- Outside CAPIF the invoked function is its own authorization server. -/
@[req "REQ-26501-5.5.5-002" "REQ-26501-5.5.5-003"]
theorem own_authorization_server (f : Function) : authorizationServer false f = some f := rfl

/-! ## Consumption reporting (clauses 5.6 and 5.10.3) -/

/-- The events that trigger a consumption report. -/
inductive ConsumptionEvent where
  | start | stop | interval | other
  deriving DecidableEq, Repr

/-- A report is sent when consumption reporting is supported and activated and the session starts
or stops, or the reporting interval elapses. -/
@[req "REQ-26501-5.6.3-001" "REQ-26501-5.6.3-002" "REQ-26501-5.6.3-003" "REQ-26501-5.6.3-004"]
def sendsReport (activated : Bool) (interval : Option Nat) : ConsumptionEvent → Bool
  | .start | .stop => activated
  | .interval => activated && interval.isSome
  | .other => false

theorem inactive_sends_nothing (i : Option Nat) (e : ConsumptionEvent) :
    sendsReport false i e = false := by
  cases e <;> rfl

/-- Parameters may be updated during playback, and the user may change preferences. -/
@[req "REQ-26501-5.6.1-001" "REQ-26501-5.6.1-002" "REQ-26501-5.10.3-001"
  "REQ-26501-5.10.3-002"]
def updateParameters (current : ConsumptionConfig) (fromAf : Option ConsumptionConfig)
    (userAllows : Bool) : Option ConsumptionConfig :=
  if userAllows then some (fromAf.getD current) else none

/-- A final report may be sent at the end. -/
@[req "REQ-26501-5.6.1-003" "REQ-26501-5.10.3-003" "REQ-26501-5.10.4-003"]
def finalReports (pending : List String) (send : Bool) : List String :=
  if send then pending else []

/-- For DASH the Adaptation Set identifier may name the consumed component. -/
@[req "REQ-26501-5.6.2-001"]
def consumedComponent (adaptationSetId : Option String) (representation : String) : String :=
  adaptationSetId.getD representation

/-! ## Dynamic policies (clauses 5.7 and 5.8) -/

/-- What a dynamic policy changes. -/
inductive PolicyEffect where
  | qos | charging
  deriving DecidableEq, Repr

/-- The TS 23.502 procedure and the services the AF uses to apply each effect. -/
@[req "REQ-26501-5.7.1-001" "REQ-26501-5.7.1-002" "REQ-26501-6.9.1-001"
  "REQ-26501-6.9.1-002"]
def procedureClause : PolicyEffect → String
  | .qos => "TS 23.502 4.15.6.6"
  | .charging => "TS 23.502 4.15.6.5"

/-- The AF interacts with the PCF directly, or through the NEF. -/
def coreService (d : Deployment) (e : PolicyEffect) : String :=
  match coreAccess d with
  | .direct => "Npcf_PolicyAuthorization"
  | .viaNef =>
    match e with
    | .qos => "Nnef_AFsessionWithQoS"
    | .charging => "Nnef_ChargeableParty"

@[req "REQ-26501-5.7.3-002" "REQ-26501-5.7.3-003" "REQ-26501-5.7.3-004"
  "REQ-26501-5.7.3-005"]
theorem external_uses_nef :
    coreService .externalDn .qos = "Nnef_AFsessionWithQoS" ∧
    coreService .externalDn .charging = "Nnef_ChargeableParty" := ⟨rfl, rfl⟩

@[req "REQ-26501-5.7.4-005" "REQ-26501-5.7.4-006" "REQ-26501-5.7.4-007"
  "REQ-26501-5.7.4-008"]
theorem trusted_uses_pcf (e : PolicyEffect) :
    coreService .trustedDn e = "Npcf_PolicyAuthorization" := rfl

/-- The template may contain sponsor information and a Background Data Transfer reference. -/
@[req "REQ-26501-5.7.3-006" "REQ-26501-5.7.4-009"]
structure ChargingSpecification where
  sponsorInformation : Option String := none
  bdtReferenceId : Option String := none

/-- Service Descriptions and Policy Templates may be derived from each other when one is
omitted. -/
@[req "REQ-26501-5.7.7.1-001" "REQ-26501-5.7.7.2-001"]
def descriptions (serviceDescriptions policyTemplates : Option (List String)) : List String :=
  (serviceDescriptions.or policyTemplates).getD []

/-! ## Background Data Transfer (clause 5.7.8) -/

/-- The windows recur regularly. -/
@[req "REQ-26501-5.7.8-001"]
def windowOpen (start length period now : Nat) : Bool :=
  start ≤ now && (now - start) % period < length

/-- The quotas of a window are those of the Background Data Transfer parameters of clause 4.0.6,
enforced by `bdtRequest`. -/
@[req "REQ-26501-5.7.8-002" "REQ-26501-5.7.8-003"]
theorem quotas_enforced (p : BdtParameters) (u v : BdtUsage) (now e : Nat)
    (h : bdtRequest p u now e = some v) : v.clients ≤ p.maxClients ∧ v.volume ≤ p.maxVolume :=
  bdtRequest_within p u v now e h

/-- The operator may have provisioned the policy in the PCF, which may consult the UDR. -/
@[req "REQ-26501-5.7.8-004" "REQ-26501-5.7.8-005"]
def operatorPolicy (provisioned : Option String) : Option String × List String :=
  (provisioned, ["PCF", "UDR"])

/-- The client is given the templates with their windows and endpoints, the PCF may warn that the
policy cannot be met, and the application may then cancel the transfer. -/
@[req "REQ-26501-5.7.8-006" "REQ-26501-5.7.8-007" "REQ-26501-5.7.8-008"]
def onBdtWarning (cancel : Bool) (inProgress : List String) : List String :=
  if cancel then [] else inProgress

/-! ## L4S and QoS monitoring (clauses 5.7.9 and 5.7.10) -/

/-- After activating an L4S policy the handler may inform the player, which may then use
congestion notifications to adapt early. -/
@[req "REQ-26501-5.7.9-001" "REQ-26501-5.7.9-002"]
def adaptRate (l4sActive congestion : Bool) (rate : Nat) : Nat :=
  if l4sActive && congestion then rate / 2 else rate

theorem adapt_never_raises (l c : Bool) (r : Nat) : adaptRate l c r ≤ r := by
  unfold adaptRate
  split
  · exact Nat.div_le_self _ _
  · exact Nat.le_refl _

/-- The handler sets the monitoring flag when the access function can consume the results; an AF
for an AS in the edge DN may also use local exposure. -/
@[req "REQ-26501-5.7.10-001" "REQ-26501-5.7.10-002"]
def monitoringFlag (canConsume : Bool) : Bool := canConsume

/-- Who may expose the results to the AF. -/
@[req "REQ-26501-5.7.10-003" "REQ-26501-5.7.10-004"]
def monitoringSources (d : Deployment) (edge : Bool) : List String :=
  (match coreAccess d with
    | .direct => ["Npcf_PolicyAuthorization_Notify"]
    | .viaNef => ["Nnef_EventExposure_Notify"]) ++
    (if edge then ["Nupf_EventExposure_Notify"] else [])

/-- The stream handler may use the results to choose when to request segments and at which rate;
the AF may pass them to the AS at M3, which may use them too. -/
@[req "REQ-26501-5.7.10-005" "REQ-26501-5.7.10-006" "REQ-26501-5.7.10-007"
  "REQ-26501-5.7.10-008"]
def chooseRate (rates : List Nat) (capacity : Nat) : Option Nat :=
  (rates.filter (· ≤ capacity)).max?

theorem chosen_rate_fits (rs : List Nat) (c r : Nat) (h : chooseRate rs c = some r) :
    r ≤ c ∧ r ∈ rs := by
  have := List.max?_mem h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 this
  exact ⟨by simpa using h2, h1⟩

/-! ## Network slicing (clause 5.8) -/

/-- The AF answers with the allowed S-NSSAIs, and the AS is reachable through the DNNs of the
slices. -/
@[req "REQ-26501-5.8.1-001" "REQ-26501-5.8.1-002" "REQ-26501-6.9.6-001"]
def allowedSlices (assigned : List (String × String)) : List String × List String :=
  (assigned.map (·.1), assigned.map (·.2))

/-- The AF may filter the Policy Templates by the selected slice and Data Network before giving
them to the client. -/
@[req "REQ-26501-5.8.1-003" "REQ-26501-5.8.1-004" "REQ-26501-6.9.6-002"
  "REQ-26501-6.9.6-003"]
def viableTemplates (c : SessionContext) (ts : List PolicyTemplate) : List PolicyTemplate :=
  ts.filter (·.appliesTo c)

theorem viable_apply (c : SessionContext) (ts : List PolicyTemplate) (t : PolicyTemplate)
    (h : t ∈ viableTemplates c ts) : t ∈ ts ∧ t.appliesTo c = true :=
  List.mem_filter.1 h

/-- The player announces the session and may ask for assistance; the information may include
slices, DNNs and pre-authorised guarantees. -/
@[req "REQ-26501-5.8.1-005" "REQ-26501-5.8.1-006" "REQ-26501-6.9.6-004"]
structure SessionInformation where
  slices : List String := []
  dnns : List String := []
  preAuthorisedQos : List String := []
  assistanceRequested : Bool := false

/-! ## Network Assistance (clause 5.9) -/

/-- The assistance of one session: at most one approach. -/
structure AssistanceSession where
  method : Option AssistanceMethod := none
  granted : Bool := false
  deriving Repr, DecidableEq

/-- Starting an approach: refused when the other one is in use on the session. -/
@[req "REQ-26501-5.9.1-005" "REQ-26501-6.1-006"]
def startAssistance (s : AssistanceSession) (m : AssistanceMethod) : Option AssistanceSession :=
  match s.method with
  | none => some { s with method := some m }
  | some m' => if m' = m then some s else none

/-- The two approaches are never combined. -/
theorem not_both (s t : AssistanceSession) (h : s.method = some .afBased)
    (ht : startAssistance s .anbr = some t) : False := by
  simp [startAssistance, h] at ht

/-- Assistance is offered through the AF, which talks to the PCF or NEF, or through ANBR RAN
signalling. -/
@[req "REQ-26501-5.9.1-002" "REQ-26501-5.9.1-003" "REQ-26501-5.9.1-004" "REQ-26501-6.1-003"]
def assistancePath (d : Deployment) : AssistanceMethod → List String
  | .afBased => ["AF", match coreAccess d with | .direct => "PCF" | .viaNef => "NEF"]
  | .anbr => ["RAN"]

@[req "REQ-26501-6.1-004" "REQ-26501-6.1-005"]
theorem anbr_bypasses_af (d : Deployment) : "AF" ∉ assistancePath d .anbr := by
  simp [assistancePath]

/-- Boosting may shorten the start of playback. -/
@[req "REQ-26501-5.9.1-001"]
def boostAtStart (starting boostAvailable : Bool) : Bool := starting && boostAvailable

/-- Only a client granted an assistance session may use bit rate recommendation and boost; it may
give the bit rates of the available media. -/
@[req "REQ-26501-5.9.2-001" "REQ-26501-5.9.2-002"]
def recommend (s : AssistanceSession) (mediaRates : List Nat) (capacity : Nat) : Option Nat :=
  if s.granted then chooseRate mediaRates capacity else none

theorem not_granted_no_recommendation (s : AssistanceSession) (h : s.granted = false)
    (r : List Nat) (c : Nat) : recommend s r c = none := by
  simp [recommend, h]

/-- With ANBR the RAN sends recommendations on its own or in answer to a boost request. -/
@[req "REQ-26501-5.9.3-001"]
def anbrRecommendation (spontaneous : Option Nat) (boostAnswer : Option Nat) : Option Nat :=
  boostAnswer.or spontaneous

end FiveGLean.TS26501
