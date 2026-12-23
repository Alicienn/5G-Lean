/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26501.DataCollection

/-!
# TS 26.501 clauses 5.1, 5.3, 5.4, 6.1, 6.2 and 7.1: provisioning and content hosting

The life of a Provisioning Session, the deployment of a content hosting or publishing
configuration on several AS instances with removal after a partial failure, and content
preparation.
-/

namespace FiveGLean.TS26501

/-! ## The Provisioning Session (clauses 5.1, 5.3 and 6.2) -/

/-- The contents a Provisioning Session may hold. -/
@[req "REQ-26501-5.1-002"]
inductive Feature where
  | contentHosting | contentPublishing | contentPreparation | serverCertificate | policyTemplate
  | consumptionReporting | metricsReporting | edgeResources | eventDataProcessing
  deriving DecidableEq, Repr

/-- A Provisioning Session. -/
structure ProvisioningSession where
  direction : Direction
  active : Bool := true
  features : List Feature := []
  terminateAt : Option Nat := none
  slices : List String := []
  deriving Repr

/-- The operations of the Application Provider. -/
inductive ProvisioningOp where
  | configure (f : Feature)
  | terminate
  | schedule (time : Nat)
  | clock (now : Nat)
  deriving Repr

/-- One operation. Interactions happen at any time while the session is active; afterwards they
have no effect. -/
@[req "REQ-26501-5.1-001" "REQ-26501-5.3.2-004" "REQ-26501-6.1-001" "REQ-26501-6.2.2.2-003"]
def applyOp (s : ProvisioningSession) (op : ProvisioningOp) : ProvisioningSession :=
  if !s.active then s else
    match op with
    | .configure f => { s with features := f :: s.features.filter (· != f) }
    | .terminate => { s with active := false, features := [] }
    | .schedule t => { s with terminateAt := some t }
    | .clock now =>
      if s.terminateAt.any (· ≤ now) then { s with active := false, features := [] } else s

/-- The provider may terminate manually at any time, and the content is then removed. -/
@[req "REQ-26501-5.3.2-006" "REQ-26501-5.3.2-007" "REQ-26501-6.2.2.2-004"
  "REQ-26501-6.2.2.2-005"]
theorem terminate_removes (s : ProvisioningSession) (h : s.active = true) :
    (applyOp s .terminate).active = false ∧ (applyOp s .terminate).features = [] := by
  simp [applyOp, h]

/-- A scheduled termination takes effect when its time is reached. -/
@[req "REQ-26501-5.3.2-008" "REQ-26501-6.2.2.2-006"]
theorem scheduled_terminates (s : ProvisioningSession) (h : s.active = true) (t now : Nat)
    (hn : t ≤ now) : (applyOp (applyOp s (.schedule t)) (.clock now)).active = false := by
  simp [applyOp, h, hn]

/-- A terminated session stays as it is. -/
theorem inactive_unchanged (s : ProvisioningSession) (h : s.active = false) (op : ProvisioningOp) :
    applyOp s op = s := by
  simp [applyOp, h]

/-- The baseline procedure with authorisation allows the same updates and termination. -/
@[req "REQ-26501-5.3.3-002" "REQ-26501-5.3.3-004" "REQ-26501-5.3.3-005" "REQ-26501-5.3.3-006"]
def runAuthorised (authorised : Bool) (s : ProvisioningSession) (ops : List ProvisioningOp) :
    ProvisioningSession :=
  if authorised then ops.foldl applyOp s else s

@[req "REQ-26501-6.2.2.3-001" "REQ-26501-6.2.2.3-002" "REQ-26501-6.2.2.3-003"
  "REQ-26501-6.2.2.3-004"]
theorem unauthorised_changes_nothing (s : ProvisioningSession) (ops : List ProvisioningOp) :
    runAuthorised false s ops = s := rfl

/-- The AF may notify the provider of events or periodically. -/
@[req "REQ-26501-5.3.2-005" "REQ-26501-5.3.3-003"]
def notifications (events : List String) (period : Option Nat) : List String :=
  events ++ (period.map (fun p => "periodic " ++ toString p)).toList

/-- Network slices may be requested for the session; with several, their list is conveyed to the
UEs through URSP, M5 or M8. -/
@[req "REQ-26501-5.3.2-009" "REQ-26501-5.3.2-010" "REQ-26501-5.3.3-007" "REQ-26501-5.3.3-008"]
def conveyedSlices (s : ProvisioningSession) : List String :=
  if 1 < s.slices.length then s.slices else []

@[req "REQ-26501-6.2.2.2-007" "REQ-26501-6.2.2.2-008" "REQ-26501-6.2.2.3-005"
  "REQ-26501-6.2.2.3-006"]
theorem several_slices_conveyed (s : ProvisioningSession) (h : 1 < s.slices.length) :
    conveyedSlices s = s.slices := by
  simp [conveyedSlices, h]

/-- A Policy Template may require L4S and QoS monitoring, listing the parameters to monitor. -/
structure PolicyProvisioning where
  l4s : Bool := false
  monitoring : Option (List String) := none

@[req "REQ-26501-5.3.2-001" "REQ-26501-5.3.2-002" "REQ-26501-6.2.2.2-001"
  "REQ-26501-6.2.2.2-002"]
def monitoringRequired (p : PolicyProvisioning) : List String := p.monitoring.getD []

/-- Content publishing may be configured once the Provisioning Session exists. -/
@[req "REQ-26501-6.2.3.1-001"]
def mayConfigurePublishing (s : Option ProvisioningSession) : Bool :=
  s.any (fun s => s.active && s.direction == .uplink)

/-! ## Domain model (clauses 5.3.1 and 6.2.2.1) -/

/-- A distribution or contribution configuration with the resources it references. -/
structure MediaConfiguration where
  serverCertificate : Option String := none
  preparationTemplate : Option String := none
  deriving Repr, DecidableEq

/-- The references of a configuration are to provisioned certificates and templates. -/
@[req "REQ-26501-5.3.1-001" "REQ-26501-6.2.2.1-001"]
def referencesValid (certificates templates : List String) (c : MediaConfiguration) : Bool :=
  c.serverCertificate.all certificates.contains && c.preparationTemplate.all templates.contains

/-! ## Deployment on AS instances (clauses 5.4 and 6.2.3) -/

/-- What an AS instance does for a configuration: whether it succeeds and supports the formats. -/
structure AsInstance where
  id : String
  succeeds : Bool
  formats : List String
  deriving Repr, DecidableEq

/-- The result of configuring the instances. -/
inductive Deployment' where
  | deployed (instances : List String)
  /-- The failure response lists the formats that could not be accommodated. -/
  | failed (unsupported : List String)
  deriving Repr, DecidableEq

/-- The configured instances after trying all of them: those that succeeded keep the
configuration only if all did. -/
@[req "REQ-26501-5.4.2-002" "REQ-26501-5.4.3-004" "REQ-26501-5.4.4-003"
  "REQ-26501-6.2.3.2-002"]
def configured (instances : List AsInstance) : List String :=
  if instances.all (·.succeeds) then instances.map (·.id) else []

/-- After a partial failure no instance keeps the configuration. -/
@[req "REQ-26501-6.2.3.3-003"]
theorem partial_failure_removes (l : List AsInstance) (i : AsInstance) (hi : i ∈ l)
    (hf : i.succeeds = false) : configured l = [] := by
  have : l.all (·.succeeds) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.1 h i hi
    rw [hf] at this
    exact Bool.noConfusion this
  simp [configured, this]

/-- The formats that no instance can accommodate. -/
def unsupported (instances : List AsInstance) (requested : List String) : List String :=
  requested.filter (fun f => !instances.all (·.formats.contains f))

/-- The deployment answer: the failure response indicates the unsupported formats. -/
@[req "REQ-26501-5.4.2-003" "REQ-26501-5.4.3-005" "REQ-26501-5.4.4-005"]
def deploy (instances : List AsInstance) (requested : List String) : Deployment' :=
  if (unsupported instances requested).isEmpty && instances.all (·.succeeds) then
    .deployed (instances.map (·.id))
  else .failed (unsupported instances requested)

theorem deployed_supports_all (l : List AsInstance) (r ids : List String)
    (h : deploy l r = .deployed ids) : ∀ f ∈ r, ∀ i ∈ l, f ∈ i.formats := by
  intro f hf i hi
  unfold deploy at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    have h1 := List.filter_eq_nil_iff.1 hc.1 f hf
    simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
    simpa using List.all_eq_true.1 h1 i hi
  · simp at h

/-- Configuring may also set caching rules, URL signature validation and access restrictions,
and start content preparation processes. -/
structure AsRules where
  caching : List String := []
  urlSignature : Bool := false
  geofencing : List String := []
  preparation : List String := []

@[req "REQ-26501-5.4.2-001" "REQ-26501-5.4.3-003" "REQ-26501-5.4.4-002"
  "REQ-26501-6.2.3.2-001"]
def instructions (r : AsRules) : List String :=
  r.caching ++ (if r.urlSignature then ["validate URL signatures"] else []) ++
    r.geofencing ++ r.preparation

@[req "REQ-26501-6.2.3.3-002" "REQ-26501-5.4.3-002"]
def configurationSteps (r : AsRules) : List (ReferencePoint × List String) :=
  [(.m3, instructions r)]

/-- The configuration may be updated, within the parameters the AF allows. -/
@[req "REQ-26501-5.4.2-006" "REQ-26501-5.4.2-007" "REQ-26501-5.4.3-008"
  "REQ-26501-5.4.3-009"]
def updateConfiguration (updatable : List String) (current : List (String × String))
    (name value : String) : Option (List (String × String)) :=
  if updatable.contains name then
    some ((name, value) :: current.filter (·.1 != name))
  else none

@[req "REQ-26501-5.4.4-011" "REQ-26501-5.4.4-012" "REQ-26501-6.2.3.2-004"
  "REQ-26501-6.2.3.2-005"]
theorem update_refused_outside (u : List String) (c : List (String × String)) (n v : String)
    (h : u.contains n = false) : updateConfiguration u c n v = none := by
  unfold updateConfiguration
  rw [h]
  rfl

@[req "REQ-26501-6.2.3.3-005" "REQ-26501-6.2.3.3-006"]
theorem update_applies (u : List String) (c : List (String × String)) (n v : String)
    (h : u.contains n = true) :
    updateConfiguration u c n v = some ((n, v) :: c.filter (·.1 != n)) := by
  unfold updateConfiguration
  rw [h]
  rfl

/-! ## Ingest, publication and egest -/

/-- The control part of ingest may go through the NEF. -/
@[req "REQ-26501-5.4.1-001"]
def ingestControlPath (d : Deployment) : List ReferencePoint × CoreAccess :=
  ([.m1, .m2], coreAccess d)

/-- After configuration the provider publishes the Media Player Entries at M8, and the AS starts
pulling or receiving the content. -/
@[req "REQ-26501-5.4.2-004" "REQ-26501-5.4.2-005" "REQ-26501-5.4.3-006"
  "REQ-26501-5.4.3-007"]
def afterConfiguration (pushMode : Bool) : List String :=
  ["publish Media Player Entries at M8", if pushMode then "receive content" else "pull content"]

@[req "REQ-26501-6.2.3.2-003" "REQ-26501-6.2.3.3-004"]
def egestStart (pushMode : Bool) : String :=
  if pushMode then "receive content at M2u" else "pull content at M2u"

/-- The authorization server: CAPIF, or outside its scope the invoked function itself. -/
@[req "REQ-26501-5.4.3-001" "REQ-26501-6.2.3.3-001"]
def authorizationServer (capif : Bool) (invoked : Function) : Option Function :=
  if capif then none else some invoked

/-! ## Multiple service locations (clause 5.4.4) -/

/-- The configuration of hosting with several service locations. -/
structure MultiLocation where
  domain : String
  locations : List ServiceLocation
  steering : Option String := none
  deriving Repr

/-- The information returned for the Media Player Entries: a base URL per location, and steering
information. -/
@[req "REQ-26501-5.4.4-001" "REQ-26501-5.4.4-004" "REQ-26501-5.4.4-006"
  "REQ-26501-5.4.4-007"]
def entryInformation (m : MultiLocation) : List String × Option String :=
  (m.locations.map (·.baseUrl), m.steering)

/-- The AS may chain at M10, and prepare content for each location, manipulating manifests or
encoding media objects. -/
@[req "REQ-26501-5.4.4-008" "REQ-26501-5.4.4-009" "REQ-26501-5.4.4-010"]
def preparationPerLocation (m : MultiLocation) (operations : List String) :
    List (String × List String) :=
  m.locations.map (fun l => (l.baseUrl, operations))

theorem every_location_prepared (m : MultiLocation) (o : List String) (l : ServiceLocation)
    (h : l ∈ m.locations) : (l.baseUrl, o) ∈ preparationPerLocation m o :=
  List.mem_map.2 ⟨l, h, rfl⟩

/-! ## Content availability and preparation (clauses 5.1, 6.1 and 7.1) -/

/-- The media may become available only later, or following a schedule; on-demand content may be
uploaded once and updated. -/
@[req "REQ-26501-5.1-003" "REQ-26501-5.1-006"]
def contentAvailable (from_ now : Option Nat) : Bool :=
  match from_, now with
  | some f, some n => f ≤ n
  | _, _ => true

/-- The client receives the Service Access Information or a reference to it. -/
@[req "REQ-26501-5.1-004" "REQ-26501-5.2.4-001"]
def announce (whole : Bool) (i : ServiceAccessInformation) : Announcement :=
  if whole then .full i else .serviceUrl i.externalServiceId (i.entries.head?.map (·.url))

/-- Content hosting and publishing involve the AF configuring the AS at M3. -/
@[req "REQ-26501-5.1-005" "REQ-26501-6.1-007" "REQ-26501-5.3.2-003" "REQ-26501-5.3.3-001"]
def m3Tasks (certificates preparation : Bool) : List String :=
  (if certificates then ["configure Server Certificates"] else []) ++
    (if preparation then ["configure Content Preparation Templates"] else []) ++
    ["allocate ingest and distribution resources"]

/-- Uplinked media is manipulated before egest when preparation was provisioned. -/
@[req "REQ-26501-6.1-008"]
def egestContent (preparation : Option (String → String)) (media : String) : String :=
  match preparation with
  | some f => f media
  | none => media

/-- The content preparation operations that may be available. -/
@[req "REQ-26501-7.1-004" "REQ-26501-7.1-005" "REQ-26501-7.1-006" "REQ-26501-7.1-007"]
inductive MediaProcessing where
  | adaptiveBitrateEncoding | encryption | encapsulation | manifestGeneration | packaging
  | manifestModification | enrichment | objectEncoding
  deriving DecidableEq, Repr

/-- Enrichment and object encoding are further operations. -/
@[req "REQ-26501-7.1-008" "REQ-26501-7.1-009"]
def enrichmentExamples : List String :=
  ["closed captions", "object detection", "content filtering"]

/-- The provider requests processing through templates; the system may allow only a shortlist. -/
@[req "REQ-26501-7.1-001" "REQ-26501-7.1-003" "REQ-26501-7.1-010"]
def acceptProcessing (shortlist : Option (List MediaProcessing)) (requested : List MediaProcessing) :
    Bool :=
  requested.all (fun p => shortlist.all (·.contains p))

theorem no_shortlist_accepts (r : List MediaProcessing) : acceptProcessing none r = true := by
  simp [acceptProcessing]

/-- A workflow of templates runs on one or several AS instances, depending on the configuration,
which may reference certificates configured at M3. -/
@[req "REQ-26501-7.1-002" "REQ-26501-7.1-011" "REQ-26501-7.1-012" "REQ-26501-7.1-014"]
structure Workflow where
  templates : List String
  instances : List String
  serverCertificate : Option String := none

/-- The procedures vary with the processing, its placement and the configuration. -/
@[req "REQ-26501-7.1-013"]
def runWorkflow (stages : List (String → String)) (media : String) : String :=
  stages.foldl (fun m f => f m) media

end FiveGLean.TS26501
