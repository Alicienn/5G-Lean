/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.M3Resources

/-!
# TS 26.512: provisioning, Application Server configuration and Service Access Information

Covers the M1 procedures of clause 4.3 (which delegate to TS 26.510 operations), the
synchronisation of the 5GMS AS at M3 (clauses 4.5 and 9), the population of the Service Access
Information (clauses 4.5.6 and 4.7.2), and the provisioning overviews of clauses 7.5 to 7.9.

The key names of the CMCD vocabulary of clause E.2.5 are taken from CTA-5004, which the converted
specification only cites (registry `docs/FROM_MEMORY.md`).
-/

namespace FiveGLean.TS26512

/-! ## Directions, features and the M1 operations -/

/-- Downlink or uplink media streaming. -/
inductive Direction where
  | downlink | uplink
  deriving DecidableEq, Repr, Inhabited

/-- What a 5GMS Application Provider can provision at reference point M1. -/
inductive Feature where
  | provisioningSession | contentHosting | contentPublishing | contentProtocols
  | contentPreparation | serverCertificate | policyTemplate | consumptionReporting
  | metricsReporting | edgeResources | eventDataProcessing
  deriving DecidableEq, Repr

/-- The clause of TS 26.510 whose operations realise a feature at M1. -/
@[req "REQ-26512-4.3.2.1-002" "REQ-26512-4.3.3.1-001" "REQ-26512-4.3.3A.1-001"
  "REQ-26512-4.3.4.1-001"]
def m1Clause : Feature → String
  | .provisioningSession => "5.2.2"
  | .serverCertificate => "5.2.4"
  | .contentPreparation => "5.2.5"
  | .edgeResources => "5.2.6"
  | .policyTemplate => "5.2.7"
  | .contentHosting => "5.2.8"
  | .contentPublishing => "5.2.9"
  | .metricsReporting => "5.2.11"
  | .consumptionReporting => "5.2.12"
  | .eventDataProcessing => "5.2.13"
  | .contentProtocols => "5.2.3"

/-- The reference point of a feature: M1d, M1u, or M1 for either direction. -/
def m1Point : Feature → Direction → String
  | .contentHosting, _ => "M1d"
  | .contentPublishing, _ => "M1u"
  | _, _ => "M1"

/-- The content preparation, certificate and policy template operations at M1. -/
@[req "REQ-26512-4.3.5.1-003" "REQ-26512-4.3.6.1-001" "REQ-26512-4.3.7.1-001"]
theorem m1_clauses_media : m1Clause .contentPreparation = "5.2.5" ∧
    m1Clause .serverCertificate = "5.2.4" ∧ m1Clause .policyTemplate = "5.2.7" :=
  ⟨rfl, rfl, rfl⟩

/-- The reporting, edge resource and data processing operations at M1. -/
@[req "REQ-26512-4.3.8.1-001" "REQ-26512-4.3.9.1-001" "REQ-26512-4.3.10.1-001"
  "REQ-26512-4.3.11.1-001"]
theorem m1_clauses_reporting : m1Clause .consumptionReporting = "5.2.12" ∧
    m1Clause .metricsReporting = "5.2.11" ∧ m1Clause .edgeResources = "5.2.6" ∧
    m1Clause .eventDataProcessing = "5.2.13" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Kinds of downlink session: DASH, progressive download, or another distribution (e.g. HLS). -/
@[req "REQ-26512-4.3.1-002"]
inductive DownlinkType where
  | dash | progressiveDownload | other (name : String)
  deriving DecidableEq, Repr

/-- Uplink content: not fully standardised, or HTTP streaming of CMAF fragments. -/
@[req "REQ-26512-4.3.1-003"]
inductive UplinkFormat where
  | providerDefined (name : String) | cmafHttp
  deriving DecidableEq, Repr

/-- A Provisioning Session at M1. -/
structure Session where
  id : String
  /-- The Application Provider that operates the session. -/
  provider : String
  /-- External service identifier. -/
  externalId : String
  direction : Direction
  features : List Feature := []
  deriving Repr

/-- The Provisioning Sessions held by the 5GMS AF. -/
structure M1State where
  sessions : List Session := []
  deriving Repr

/-- The session with a given identifier. -/
def M1State.find (s : M1State) (sid : String) : Option Session :=
  s.sessions.find? (fun x => x.id == sid)

/-- Creating a Provisioning Session. -/
def M1State.create (s : M1State) (x : Session) : M1State := { sessions := x :: s.sessions }

/-- Configures a feature of an existing session on behalf of its Application Provider. -/
@[req "REQ-26512-4.3.1-001"]
def M1State.configure (s : M1State) (caller sid : String) (f : Feature) : Option M1State :=
  match s.find sid with
  | none => none
  | some x =>
    if x.provider != caller then none
    else some { sessions := s.sessions.map
                  (fun y => if y.id == sid then { y with features := f :: y.features } else y) }

/-- Nothing can be configured before the Provisioning Session exists. -/
@[req "REQ-26512-4.3.2.1-001"]
theorem configure_requires_session (s : M1State) (caller sid : String) (f : Feature)
    (h : s.find sid = none) : s.configure caller sid f = none := by
  simp [M1State.configure, h]

/-- Configures several features in order. -/
def M1State.configureAll (s : M1State) (caller sid : String) : List Feature → Option M1State
  | [] => some s
  | f :: fs => (s.configure caller sid f).bind (fun t => t.configureAll caller sid fs)

theorem find_update (sid : String) (f : Feature) (l : List Session) (x : Session)
    (h : l.find? (fun y => y.id == sid) = some x) :
    (l.map (fun y => if y.id == sid then { y with features := f :: y.features } else y)).find?
      (fun y => y.id == sid) = some { x with features := f :: x.features } := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : (a.id == sid) = true
    · rw [List.find?_cons_of_pos (p := fun y : Session => y.id == sid) ha] at h
      obtain rfl := Option.some.inj h
      simp only [List.map_cons, ha, ite_true]
      exact List.find?_cons_of_pos (p := fun y : Session => y.id == sid) ha
    · rw [List.find?_cons_of_neg (p := fun y : Session => y.id == sid) ha] at h
      simp only [List.map_cons, ha]
      rw [List.find?_cons_of_neg (p := fun y : Session => y.id == sid) (by simpa using ha)]
      exact ih h

theorem find_configure (s t : M1State) (caller sid : String) (f : Feature) (x : Session)
    (hx : s.find sid = some x) (hp : x.provider = caller) (ht : s.configure caller sid f = some t) :
    t.find sid = some { x with features := f :: x.features } := by
  have hb : (x.provider != caller) = false := by simp [hp]
  simp only [M1State.configure, hx, hb] at ht
  obtain rfl := Option.some.inj ht
  exact find_update sid f s.sessions x hx

/-- Any combination of the provisioning procedures is available to the session's provider. -/
@[req "REQ-26512-4.3.1-004"]
theorem any_combination (fs : List Feature) (s : M1State) (caller sid : String) (x : Session)
    (hx : s.find sid = some x) (hp : x.provider = caller) :
    (s.configureAll caller sid fs).isSome := by
  induction fs generalizing s x with
  | nil => rfl
  | cons f fs ih =>
    have : ∃ t, s.configure caller sid f = some t := by
      simp [M1State.configure, hx, hp]
    obtain ⟨t, ht⟩ := this
    simp only [M1State.configureAll, ht, Option.bind_some]
    exact ih t _ (find_configure s t caller sid f x hx hp ht) hp

/-! ## Distribution and contribution configurations (clauses 6.0.2.2, 7.6.1 and 7.6A.1) -/

/-- Replaces every period with a hyphen. -/
def hyphenate (s : String) : String := s.replace "." "-"

/-- The canonical 5GMS AS domain name of a distribution or contribution configuration. -/
@[req "REQ-26512-6.0.2.2-001" "REQ-26512-4.3.3.1-002" "REQ-26512-4.3.3A.1-002"]
def canonicalDomain (configId externalId : String) : String :=
  hyphenate configId ++ "." ++ hyphenate externalId ++ ".ms.as.3gppservices.org"

#guard canonicalDomain "distributionA.service" "com.provider.service" ==
  "distributionA-service.com-provider-service.ms.as.3gppservices.org"
#guard canonicalDomain "contributionA.service" "com.provider.service" ==
  "contributionA-service.com-provider-service.ms.as.3gppservices.org"

/-- A media entry point of a configuration. -/
structure EntryPointPath where
  relativePath : String
  /-- Whether the document is a manifest such as an MPD. -/
  isManifest : Bool
  deriving DecidableEq, Repr

/-- The base URL nominated by the AF; `prefix_` is the AF's own additional path. -/
def nominateBaseURL (domain prefix_ : String) (entry : Option EntryPointPath) : String :=
  match entry with
  | some e => if e.isManifest then "https://" ++ domain ++ "/"
              else "https://" ++ domain ++ "/" ++ prefix_
  | none => "https://" ++ domain ++ "/" ++ prefix_

/-- For a manifest entry point nothing is prefixed to the relative path. -/
@[req "REQ-26512-4.3.3.1-003" "REQ-26512-4.3.3A.1-003"]
theorem no_prefix_for_manifest (domain prefix_ : String) (e : EntryPointPath)
    (h : e.isManifest = true) :
    nominateBaseURL domain prefix_ (some e) = "https://" ++ domain ++ "/" := by
  simp [nominateBaseURL, h]

/-- The behaviour a distribution or contribution configuration specifies for its media. -/
structure MediaConfig where
  configId : String
  /-- Identifier of a Content Preparation Template, if the media is processed. -/
  preparation : Option String := none
  /-- Cache directive name; `none` leaves the origin's directives. -/
  caching : Option String := none
  purgeable : Bool := true
  affinityGroup : Option String := none
  deriving DecidableEq, Repr

/-- A content hosting or publishing configuration: several media configurations. -/
structure ContentConfig where
  media : List MediaConfig
  /-- Ingest (hosting) or egest (publishing) protocol. -/
  protocol : String
  deriving Repr

/-- The behaviour of the media configuration with a given identifier. -/
@[req "REQ-26512-7.6.1-001" "REQ-26512-7.6A.1-001"]
def ContentConfig.behaviour (c : ContentConfig) (i : String) : Option MediaConfig :=
  c.media.find? (fun m => m.configId == i)

/-- Affinity groups declare how service locations of the configurations are deployed. -/
@[req "REQ-26512-7.6.1-002" "REQ-26512-7.6A.1-002"]
def ContentConfig.group (c : ContentConfig) (g : String) : List MediaConfig :=
  c.media.filter (fun m => m.affinityGroup == some g)

/-- Each configuration may specify its own behaviour: two identifiers can differ. -/
example : ∃ c : ContentConfig,
    (c.behaviour "a").map MediaConfig.caching ≠ (c.behaviour "b").map MediaConfig.caching :=
  ⟨⟨[⟨"a", none, some "x", true, none⟩, ⟨"b", none, some "y", true, none⟩], ""⟩, by decide⟩

/-- Media served by the AS: processed by the template if one is referenced. -/
@[req "REQ-26512-4.3.5.1-001" "REQ-26512-4.3.5.1-002"]
def processed {α : Type} (template : Option (α → α)) (media : α) : α :=
  match template with
  | some f => f media
  | none => media

/-! ## Synchronisation of the AS at M3 (clauses 4.5.1 to 4.5.5) -/

/-- The clause 9 API that realises each collection. -/
@[req "REQ-26512-4.5.1-002"]
def m3ApiClause : M3.Kind → String
  | .certificate => "9.2"
  | .template => "9.3"
  | .hosting => "9.4"
  | .publishing => "9.5"

/-- Requests that bring the AS resource `k` to the representation desired at M1. -/
def syncOps (desired : Option M3.Rep) (s : M3.State) (k : M3.Key) : List M3.Op :=
  match desired, s.find k with
  | some r, none => [.create k r]
  | some r, some _ => [.update k r true]
  | none, some _ => [.destroy k]
  | none, none => []

theorem find_has (s : M3.State) (k : M3.Key) : s.has k = (s.find k).isSome := by
  simp only [M3.State.has, M3.State.find]
  induction s.live with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, List.find?_cons]
    cases a.key == k <;> simp [ih]

/-- After the AF applies `syncOps`, the AS holds exactly the desired representation, provided the
resource was never destroyed, the representation is acceptable and nothing else cites it. -/
@[req "REQ-26512-4.5.1-001" "REQ-26512-4.5.3.1-001" "REQ-26512-4.5.4.1-001"
  "REQ-26512-4.5.5.1-001"]
theorem sync_correct (rx : M3.Regex) (s : M3.State) (k : M3.Key) (desired : Option M3.Rep)
    (hg : k ∉ s.gone) (hacc : ∀ r, desired = some r → s.acceptable k.1 r = true)
    (href : s.live.any (fun e => e.key != k && e.rep.refs.contains k) = false) :
    ((M3.run rx s (syncOps desired s k)).find k).map (·.rep) = desired := by
  cases hd : desired with
  | some r =>
    have ha := hacc r hd
    cases hf : s.find k with
    | none =>
      have hn : s.has k = false := by rw [find_has, hf]; rfl
      simp [syncOps, hf, M3.run, M3.step, hn, hg, ha]
      simp [M3.State.find]
    | some e =>
      by_cases he : e.rep = r
      · simp [syncOps, hf, M3.run, M3.step, he]
      · have htm : (k.1 == M3.Kind.template && !true) = false := by simp
        have hcomp : (fun y : M3.Entry => y.key == k) ∘
            (fun x => if x.key == k then { x with rep := r } else x) = fun y => y.key == k := by
          funext y
          simp only [Function.comp]
          split <;> rfl
        have hfound := hf
        simp only [M3.State.find] at hfound
        have hek := List.find?_some hfound
        simp only [syncOps, hf, M3.run, List.foldl, M3.step, he, htm, ha]
        simp only [ite_false, Bool.not_true, Bool.false_eq_true, M3.State.find]
        rw [List.find?_map, hcomp, hfound]
        simp only [Option.map, hek, ite_true]
  | none =>
    cases hf : s.find k with
    | none => simp [syncOps, hf, M3.run]
    | some e =>
      have hn : s.has k = true := by rw [find_has, hf]; rfl
      have : (M3.run rx s (syncOps none s k)) =
          { s with live := s.live.filter (fun e => e.key != k), gone := k :: s.gone } := by
        simp only [syncOps, hf, M3.run, List.foldl, M3.step, hn, href]
        rfl
      rw [this]
      simp [M3.State.find]

/-- A media configuration as sent to the AS at M3, with the values chosen by the AF. -/
structure AsMediaConfig where
  base : MediaConfig
  canonicalDomainName : String
  baseURL : String
  deriving Repr

/-- The AS representation of a content hosting or publishing configuration: the M1 document plus
the external service identifier and the chosen names. -/
structure AsContentConfig where
  base : ContentConfig
  externalServiceId : String
  media : List AsMediaConfig
  deriving Repr

/-- How the AF derives the AS representation from the Provisioning Session. -/
@[req "REQ-26512-9.4.3-001" "REQ-26512-9.5.3-001" "REQ-26512-4.5.4.1-002"
  "REQ-26512-4.5.5.1-002"]
def asConfig (x : Session) (c : ContentConfig) : AsContentConfig where
  base := c
  externalServiceId := x.externalId
  media := c.media.map (fun m =>
    let d := canonicalDomain m.configId x.externalId
    ⟨m, d, nominateBaseURL d x.id none⟩)

@[req "REQ-26512-9.4.3-002" "REQ-26512-9.5.3-002"]
theorem asConfig_externalId (x : Session) (c : ContentConfig) :
    (asConfig x c).externalServiceId = x.externalId := rfl

@[req "REQ-26512-9.4.3-003" "REQ-26512-9.5.3-003" "REQ-26512-4.5.4.1-003"
  "REQ-26512-4.5.5.1-003"]
theorem asConfig_names (x : Session) (c : ContentConfig) (a : AsMediaConfig)
    (ha : a ∈ (asConfig x c).media) :
    a.canonicalDomainName = canonicalDomain a.base.configId x.externalId ∧
      a.baseURL = nominateBaseURL a.canonicalDomainName x.id none := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 ha
  exact ⟨rfl, rfl⟩

/-! ## Metrics schemes (clause 7.8.1 and Annex E) -/

/-- The four classes of CMCD information. -/
inductive CmcdClass where
  | session | object | request | status
  deriving DecidableEq, Repr

def CmcdClass.term : CmcdClass → String
  | .session => "session" | .object => "object" | .request => "request" | .status => "status"

/-- Metrics scheme identifier of table 7.8.1-1. -/
def CmcdClass.schemeId (c : CmcdClass) : String :=
  "urn:3gpp:5gms:metrics:common-media-client-data:" ++ c.term

/-- The reserved keys of CTA-5004 for each class (from knowledge of CTA-5004). -/
def CmcdClass.keys : CmcdClass → List String
  | .session => ["cid", "pr", "sf", "sid", "st", "v"]
  | .object => ["br", "d", "ot", "tb"]
  | .request => ["bl", "dl", "mtp", "nor", "nrr", "su"]
  | .status => ["bs", "rtp"]

/-- The metrics scheme of a Metrics Reporting Configuration. -/
inductive Scheme where
  /-- `urn:3GPP:ns:PSS:DASH:QM10`. -/
  | qm10
  /-- The virtual reality scheme of TS 26.118 clause 9.3. -/
  | vr
  | cmcd (c : CmcdClass)
  | other (uri : String)
  deriving DecidableEq, Repr

/-- A metrics reporting configuration. -/
structure MetricsConfig where
  scheme : Scheme
  metrics : List String := []
  deriving DecidableEq, Repr

/-- The controlled vocabularies of TS 26.247 and TS 26.118 (Annex E.2.1 and E.2.2) are inputs. -/
structure Vocabularies where
  dash : String → Bool
  vr : String → Bool

/-- Whether a term identifier belongs to the vocabulary of its scheme. -/
def Vocabularies.term (v : Vocabularies) : Scheme → String → Bool
  | .qm10, t => v.dash t
  | .vr, t => v.vr t
  | .cmcd c, t => c.keys.any (fun k => t == c.term ++ "/" ++ k)
  | .other _, _ => false

/-- A metrics configuration that may be provisioned for downlink streaming: a standard scheme whose
listed metrics all come from that scheme's vocabulary; CMCD requires DASH. -/
@[req "REQ-26512-7.8.1-001" "REQ-26512-7.8.1-002"]
def validDownlinkMetrics (v : Vocabularies) (dash : Bool) (m : MetricsConfig) : Bool :=
  (match m.scheme with
    | .qm10 | .vr => true
    | .cmcd _ => dash
    | .other _ => false) && m.metrics.all (v.term m.scheme)

@[req "REQ-26512-7.8.1-003"]
theorem cmcd_metrics_in_vocabulary (v : Vocabularies) (c : CmcdClass) (m : MetricsConfig)
    (hm : m.scheme = .cmcd c) (h : validDownlinkMetrics v true m = true) (t : String)
    (ht : t ∈ m.metrics) : ∃ k ∈ c.keys, t = c.term ++ "/" ++ k := by
  simp [validDownlinkMetrics, hm, Vocabularies.term] at h
  obtain ⟨k, hk, he⟩ := h t ht
  exact ⟨k, hk, he⟩

@[req "REQ-26512-7.8.1-004" "REQ-26512-7.8.1-005"]
theorem vr_metrics_in_vocabulary (v : Vocabularies) (d : Bool) (m : MetricsConfig)
    (hm : m.scheme = .vr) (h : validDownlinkMetrics v d m = true) (t : String)
    (ht : t ∈ m.metrics) : v.vr t = true := by
  simp [validDownlinkMetrics, hm, Vocabularies.term] at h
  exact h t ht

/-- No metrics scheme is standardised for uplink streaming, so none is validated. -/
def standardisedUplinkSchemes : List Scheme := []

/-! ## Service Access Information (clauses 4.5.6 and 4.7.2) -/

/-- What a Provisioning Session holds that the Service Access Information is derived from. -/
structure SessionConfig where
  session : Session
  hosting : Option ContentConfig := none
  publishing : Option ContentConfig := none
  entryPoints : List String := []
  metrics : List MetricsConfig := []

/-- A Service Access Information resource. -/
structure Sai where
  provisioningSessionId : String
  sessionType : Direction
  locationReporting : Bool
  streamingAccess : Option (List String)
  clientMetrics : Option (List MetricsConfig)
  /-- Properties defined by TS 26.510 other than the above. -/
  others : List String
  deriving Repr

/-- Whether a scheme is one of table 7.8.1-1. -/
def Scheme.isCmcd : Scheme → Bool
  | .cmcd _ => true
  | _ => false

/-- The Service Access Information served at M3d to the AS. -/
@[req "REQ-26512-4.5.6-002"]
def saiM3 (c : SessionConfig) : Sai where
  provisioningSessionId := c.session.id
  sessionType := c.session.direction
  locationReporting := false
  streamingAccess := if c.hosting.isSome || c.publishing.isSome then some c.entryPoints else none
  clientMetrics :=
    let l := c.metrics.filter (fun m => m.scheme.isCmcd)
    if l.isEmpty then none else some l
  others := []

@[req "REQ-26512-4.5.6-003"]
theorem saiM3_ids (c : SessionConfig) :
    (saiM3 c).provisioningSessionId = c.session.id ∧ (saiM3 c).sessionType = c.session.direction :=
  ⟨rfl, rfl⟩

@[req "REQ-26512-4.5.6-004"]
theorem saiM3_location (c : SessionConfig) : (saiM3 c).locationReporting = false := rfl

@[req "REQ-26512-4.5.6-005"]
theorem saiM3_streamingAccess (c : SessionConfig) :
    (saiM3 c).streamingAccess.isSome = (c.hosting.isSome || c.publishing.isSome) := by
  simp only [saiM3]
  split <;> simp [*]

@[req "REQ-26512-4.5.6-006" "REQ-26512-4.5.6-007"]
theorem saiM3_metrics (c : SessionConfig) (l : List MetricsConfig)
    (h : (saiM3 c).clientMetrics = some l) :
    l = c.metrics.filter (fun m => m.scheme.isCmcd) := by
  simp only [saiM3] at h
  split at h
  · simp at h
  · exact (Option.some.inj h).symm

@[req "REQ-26512-4.5.6-008"]
theorem saiM3_others (c : SessionConfig) : (saiM3 c).others = [] := rfl

/-- The AS obtains the information for an external service identifier: derived from the session
provisioned with that identifier (TS 26.510 clause 5.3.2). -/
@[req "REQ-26512-4.5.6-001"]
def saiForAs (cs : List SessionConfig) (externalId : String) : Option Sai :=
  (cs.find? (fun c => c.session.externalId == externalId)).map saiM3

/-- Client metrics reporting configurations that the Media Session Handler receives at M5d: the
standard schemes provisioned for the session. -/
def clientConfigsM5 (c : SessionConfig) : List MetricsConfig :=
  c.metrics.filter (fun m => match m.scheme with
    | .qm10 | .vr | .cmcd _ => true
    | .other _ => false)

@[req "REQ-26512-4.7.2.1-005"]
theorem qm10_in_sai (c : SessionConfig) (m : MetricsConfig) (hm : m ∈ c.metrics)
    (hs : m.scheme = .qm10) : m ∈ clientConfigsM5 c := by
  simp [clientConfigsM5, hm, hs]

@[req "REQ-26512-4.7.2.1-006"]
theorem vr_in_sai (c : SessionConfig) (m : MetricsConfig) (hm : m ∈ c.metrics)
    (hs : m.scheme = .vr) : m ∈ clientConfigsM5 c := by
  simp [clientConfigsM5, hm, hs]

@[req "REQ-26512-4.7.2.1-007"]
theorem cmcd_in_sai (c : SessionConfig) (m : MetricsConfig) (hm : m ∈ c.metrics)
    (cl : CmcdClass) (hs : m.scheme = .cmcd cl) : m ∈ clientConfigsM5 c := by
  simp [clientConfigsM5, hm, hs]

/-- The Media Session Handler takes the information given by the application at M6, else asks the
AF at M5. -/
@[req "REQ-26512-4.7.2.1-001"]
def acquireSai (fromApplication fromAf : Option Sai) : Option Sai :=
  fromApplication.orElse (fun _ => fromAf)

/-- Retrieval at M5 cites the external service identifier of the Provisioning Session. -/
@[req "REQ-26512-4.7.2.1-002"]
def saiFromAf (cs : List SessionConfig) (externalId : String) : Option Sai :=
  (cs.find? (fun c => c.session.externalId == externalId)).map (fun c =>
    let l := clientConfigsM5 c
    { saiM3 c with clientMetrics := if l.isEmpty then none else some l })

/-! ## Metrics reporting by the AS (clause 4.5.9) -/

/-- The AS learns the reporting configuration with the TS 26.510 clause 5.3.5 operations. -/
@[req "REQ-26512-4.5.9-001"]
def asReportingClause : String := "5.3.5"

/-- CMCD classes the AS has to report to the AF at M3d. -/
def asCmcdClasses (sai : Sai) : List CmcdClass :=
  (sai.clientMetrics.getD []).filterMap (fun m => match m.scheme with
    | .cmcd c => some c
    | _ => none)

@[req "REQ-26512-4.5.9-002"]
theorem as_reports_provisioned_cmcd (c : SessionConfig) (m : MetricsConfig) (hm : m ∈ c.metrics)
    (cl : CmcdClass) (hs : m.scheme = .cmcd cl) : cl ∈ asCmcdClasses (saiM3 c) := by
  have hf : m ∈ c.metrics.filter (fun m => m.scheme.isCmcd) := by
    simp [hm, hs, Scheme.isCmcd]
  have hne : (c.metrics.filter (fun m => m.scheme.isCmcd)).isEmpty = false := by
    cases h : c.metrics.filter (fun m => m.scheme.isCmcd) with
    | nil => rw [h] at hf; simp at hf
    | cons a b => rfl
  simp only [asCmcdClasses, saiM3, hne]
  rw [List.mem_filterMap]
  exact ⟨m, by simpa using hf, by simp [hs]⟩

/-! ## Protocols and policy templates (clauses 7.5.1 and 7.9.1) -/

/-- The Content Protocols resource of the 5GMS System. -/
structure ContentProtocols where
  ingest : List String
  egest : List String
  geoLocatorTypes : List String
  deriving Repr

/-- The ISO 3166 administrative area locator type, which every system supports (identifier of
TS 26.510 V19.2.0 table B.1-1). -/
def iso3166 : String := "urn:3gpp:media-delivery:locator-type:iso3166"

/-- The resource as built by the AF: it always lists the ISO 3166 locator type. -/
@[req "REQ-26512-7.5.1-003" "REQ-26512-7.5.1-004"]
def contentProtocols (ingest egest extraLocators : List String) : ContentProtocols :=
  ⟨ingest, egest, iso3166 :: extraLocators⟩

theorem iso3166_supported (i e x : List String) :
    iso3166 ∈ (contentProtocols i e x).geoLocatorTypes := List.mem_cons_self

/-- A content hosting configuration may only use a supported ingest protocol. -/
@[req "REQ-26512-7.5.1-001"]
def validHostingProtocol (p : ContentProtocols) (c : ContentConfig) : Bool :=
  p.ingest.contains c.protocol

/-- A content publishing configuration may only use a supported egest protocol. -/
@[req "REQ-26512-7.5.1-002"]
def validPublishingProtocol (p : ContentProtocols) (c : ContentConfig) : Bool :=
  p.egest.contains c.protocol

/-- A policy template provisioned for a session, applied to a media streaming session through the
Dynamic Policies API of clause 11.5. -/
@[req "REQ-26512-7.9.1-001"]
def applyPolicyTemplate (provisioned : List (String × String)) (provider template : String) :
    Bool :=
  provisioned.contains (provider, template)

end FiveGLean.TS26512
