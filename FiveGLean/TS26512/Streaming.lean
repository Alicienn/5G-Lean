/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.ServiceUrl

/-!
# TS 26.512 clauses 4.6, 4.9, 4.10, 5 and 10: media streaming sessions

Downlink and uplink sessions, the desired content delivery configuration, DASH distribution with
low latency, the use of several service locations, and CMCD based client data reporting.
-/

namespace FiveGLean.TS26512

/-! ## Retrieving the Media Entry resource (clauses 4.6.1, 4.6.2 and 5.6.1) -/

/-- The presentation formats of an entry resource. -/
inductive EntryKind where
  | mpd | progressiveFile | streamerEntry
  deriving DecidableEq, Repr

/-- An AS hosting entry resources by URL. -/
abbrev Hosted := List (String × EntryKind)

/-- The AS hosts the MPD (DASH) or the 3GP/MP4 file (progressive download) whose URL the client
knows. -/
@[req "REQ-26512-4.6.1-001" "REQ-26512-4.6.2-001"]
def hosts (h : Hosted) (url : String) (k : EntryKind) : Prop := h.lookup url = some k

/-- An HTTP message exchange: the method, and the status and entry of the response. -/
def httpGet (h : Hosted) (url : String) : String × Nat × Option EntryKind :=
  match h.lookup url with
  | some k => ("GET", 200, some k)
  | none => ("GET", 404, none)

/-- The player sends a GET for the entry resource (the URL of the MPD, file or streamer entry). -/
@[req "REQ-26512-4.6.1-002" "REQ-26512-4.6.2-002" "REQ-26512-5.6.1-001"]
theorem entry_requested_with_get (h : Hosted) (url : String) : (httpGet h url).1 = "GET" := by
  unfold httpGet
  split <;> rfl

/-- On success the AS answers 200 with the requested entry resource. -/
@[req "REQ-26512-4.6.1-003" "REQ-26512-4.6.2-003" "REQ-26512-5.6.1-002"]
theorem entry_returned (h : Hosted) (url : String) (k : EntryKind) (hh : hosts h url k) :
    (httpGet h url).2 = (200, some k) := by
  unfold hosts at hh
  simp [httpGet, hh]

/-- A player supports HTTP/1.1, and may support HTTP/2 and HTTP/3. -/
@[req "REQ-26512-4.6.1-004" "REQ-26512-4.6.2-004"]
def validPlayerVersions (v : List HttpVersion) : Bool := v.contains .http11

/-! ## Multipath transport (clauses 4.6.1, 4.6.2 and 5.6.1) -/

/-- Why subflows of a multipath connection are used. -/
inductive MultipathUse where
  | resilience | throughput
  deriving DecidableEq, Repr

/-- A multipath transport connection over the access networks of the UE. -/
structure MultipathConnection where
  subflows : List String
  use : MultipathUse
  deriving Repr

/-- A multipath connection uses a protocol the UE supports to reach a service location; its
subflows may span several access networks. -/
@[req "REQ-26512-4.6.1-005" "REQ-26512-4.6.2-005" "REQ-26512-5.6.1-003"]
def openMultipath (ueSupports : Bool) (accessNetworks : List String) (u : MultipathUse) :
    Option MultipathConnection :=
  if ueSupports && !accessNetworks.isEmpty then some ⟨accessNetworks, u⟩ else none

@[req "REQ-26512-4.6.1-006" "REQ-26512-4.6.2-006" "REQ-26512-5.6.1-004"]
theorem subflows_span_networks (a b : String) (u : MultipathUse) :
    openMultipath true [a, b] u = some ⟨[a, b], u⟩ := rfl

/-- The subflows serve resilience to packet loss or a higher throughput. -/
@[req "REQ-26512-4.6.1-007" "REQ-26512-4.6.2-007" "REQ-26512-5.6.1-005"]
theorem multipath_purpose (c : MultipathConnection) :
    c.use = .resilience ∨ c.use = .throughput := by
  cases h : c.use <;> simp

/-! ## Several service locations (clauses 4.6.3 and 10.3A) -/

/-- A service location, identified by its base URL. -/
structure ServiceLocation where
  id : String
  baseURL : String
  deriving DecidableEq, Repr

/-- Where the information about service locations is found. -/
structure EntryDocuments where
  /-- XML elements or attributes of the MPD. -/
  inManifest : List ServiceLocation := []
  /-- The entry document's pointer to an MPD or 3GP/MP4 file. -/
  pointed : List ServiceLocation := []
  /-- A document pointed to by the entry. -/
  linkedDocument : List ServiceLocation := []
  /-- Provided by a content steering service. -/
  steering : List ServiceLocation := []

/-- The locations a client can learn from the MPD, the entry document or a pointed document. -/
@[req "REQ-26512-4.6.3-001" "REQ-26512-4.6.3-002" "REQ-26512-4.6.3-003"
  "REQ-26512-4.6.3-004"]
def serviceLocations (d : EntryDocuments) : List ServiceLocation :=
  d.inManifest ++ d.pointed ++ d.linkedDocument ++ d.steering

@[req "REQ-26512-4.6.3-005" "REQ-26512-10.3A.1-002"]
theorem linked_and_steering_included (d : EntryDocuments) (l : ServiceLocation)
    (h : l ∈ d.linkedDocument ∨ l ∈ d.steering) : l ∈ serviceLocations d := by
  unfold serviceLocations
  rcases h with h | h <;> simp [h]

/-- Uses of the information: switching, content steering, concurrent access. -/
@[req "REQ-26512-4.6.3-006" "REQ-26512-4.6.3-007" "REQ-26512-4.6.3-008"
  "REQ-26512-4.6.3-009"]
inductive LocationUse where
  | switching | steeringSignalling | concurrentAccess
  deriving DecidableEq, Repr

/-- The clause that specifies each use. -/
def LocationUse.clause : LocationUse → String
  | .switching => "10.3A.2"
  | .steeringSignalling => "10.3A.4"
  | .concurrentAccess => "10.3A.3"

/-- The capabilities of clause 10.3A may be used alone or together. -/
@[req "REQ-26512-10.3A.1-001" "REQ-26512-10.3A.1-004"]
structure LocationCapabilities where
  switching : Bool := false
  concurrent : Bool := false
  steering : Bool := false

/-- Whether the client supports content from several service locations. -/
def supportsSeveral (c : LocationCapabilities) : Bool := c.switching || c.concurrent || c.steering

theorem each_alone : supportsSeveral { switching := true } = true ∧
    supportsSeveral { concurrent := true } = true ∧ supportsSeveral { steering := true } = true :=
  ⟨rfl, rfl, rfl⟩

/-- Base URLs distinguish the locations. -/
@[req "REQ-26512-10.3A.1-003" "REQ-26512-10.4.3-002"]
def distinguishable (ls : List ServiceLocation) : Prop := (ls.map (·.baseURL)).Nodup

/-- The absolute URL of a transport resource at a location. -/
@[req "REQ-26512-10.3A.1-005"]
def absoluteUrl (l : ServiceLocation) (path : String) : String := l.baseURL ++ path

/-- Acquisition of the parts of a media resource from several locations, round robin. -/
@[req "REQ-26512-10.3A.1-006" "REQ-26512-10.3A.3-001" "REQ-26512-10.3A.3-003"
  "REQ-26512-10.3A.3-005"]
def scheduleParts (ls : List ServiceLocation) (parts : List String) :
    List (Option ServiceLocation × String) :=
  parts.zipIdx.map (fun p => (ls[p.2 % ls.length]?, p.1))

theorem scheduleParts_all_parts (ls : List ServiceLocation) (parts : List String) :
    (scheduleParts ls parts).map (·.2) = parts := by
  simp only [scheduleParts, List.map_map]
  have : ((fun x : Option ServiceLocation × String => x.2) ∘
      fun p : String × Nat => (ls[p.2 % ls.length]?, p.1)) = fun p => p.1 := by
    funext p
    rfl
  rw [this]
  exact List.zipIdx_map_fst 0 parts

/-- With at least one location every part has a location. -/
theorem scheduleParts_located (ls : List ServiceLocation) (parts : List String) (h : ls ≠ []) :
    ∀ x ∈ scheduleParts ls parts, x.1.isSome := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  have : 0 < ls.length := List.length_pos_iff.2 h
  simp [Nat.mod_lt _ this]

/-- Audio and video may come from different locations, both used at once. -/
@[req "REQ-26512-10.3A.3-004" "REQ-26512-10.3A.3-006"]
theorem two_locations_in_parallel (a b : ServiceLocation) (v au : String) :
    scheduleParts [a, b] [v, au] = [(some a, v), (some b, au)] := rfl

/-- The media resource is rebuilt from the parts once all of them were received. -/
@[req "REQ-26512-10.3A.1-007"]
def reassemble (received : List (Nat × List UInt8)) (parts : Nat) : Option (List UInt8) :=
  (List.range parts).foldlM (fun acc i => (received.lookup i).map (acc ++ ·)) []

#guard reassemble [(1, [2]), (0, [1])] 2 == some [1, 2]
#guard reassemble [(0, [1])] 2 == none

/-- Throughput is estimated per location: a measurement only updates its own location. -/
@[req "REQ-26512-10.3A.1-008"]
def recordThroughput (est : String → Nat) (loc : String) (v : Nat) : String → Nat :=
  fun l => if l = loc then v else est l

theorem throughput_local (est : String → Nat) (a b : String) (v : Nat) (h : b ≠ a) :
    recordThroughput est a v b = est b := by
  simp [recordThroughput, h]

/-- Switching: a location that has not failed is selected. -/
@[req "REQ-26512-10.3A.2-001" "REQ-26512-10.3A.2-002" "REQ-26512-10.3A.2-003"]
def switchLocation (ls : List ServiceLocation) (failed : List ServiceLocation) :
    Option ServiceLocation :=
  ls.find? (fun l => !failed.contains l)

theorem switch_avoids_failed (ls f : List ServiceLocation) (l : ServiceLocation)
    (h : switchLocation ls f = some l) : l ∉ f ∧ l ∈ ls := by
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp at h1
  exact ⟨h1, h2⟩

/-- The content steering service gives the preferred locations over its own protocol. -/
@[req "REQ-26512-10.3A.4-001" "REQ-26512-10.3A.4-003"]
def steer (preferred : List String) (ls : List ServiceLocation) : List ServiceLocation :=
  preferred.filterMap (fun i => ls.find? (fun l => l.id == i))

/-- Steering information comes from the Media Player Entry or a document it points to. -/
@[req "REQ-26512-10.3A.4-002"]
def steeringInfo (inEntry pointed : Option (List String)) : Option (List String) :=
  inEntry.or pointed

theorem steer_only_known (p : List String) (ls : List ServiceLocation) (l : ServiceLocation)
    (h : l ∈ steer p ls) : l ∈ ls := by
  obtain ⟨_, _, hf⟩ := List.mem_filterMap.1 h
  exact List.mem_of_find?_eq_some hf

/-! ## The desired content delivery configuration (clauses 4.9.1A, 5.9.2) -/

/-- The desired content delivery configuration of the client API. -/
structure DeliveryConfig where
  /-- In order of preference. -/
  protocols : List DeliveryProtocol := []
  multipath : Bool := false
  deriving Repr

/-- The handler attempts the desired configuration within its capabilities; without one it picks
any protocol that meets the requirements of the Media Entry. -/
@[req "REQ-26512-4.9.1A-001" "REQ-26512-4.9.1A-002" "REQ-26512-4.9.1A-004"
  "REQ-26512-4.9.1A-005"]
def negotiate (desired : Option DeliveryConfig) (capable required : List DeliveryProtocol) :
    Option DeliveryProtocol :=
  let usable := capable.filter required.contains
  match desired with
  | some d => (d.protocols.find? usable.contains).or usable.head?
  | none => usable.head?

theorem negotiate_meets_requirement (d : Option DeliveryConfig) (c r : List DeliveryProtocol)
    (p : DeliveryProtocol) (h : negotiate d c r = some p) : p ∈ c ∧ p ∈ r := by
  have key : p ∈ c.filter r.contains → p ∈ c ∧ p ∈ r := by
    intro hp
    simp at hp
    exact hp
  apply key
  unfold negotiate at h
  cases d with
  | none => exact List.mem_of_head? h
  | some d =>
    simp only at h
    rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
    · have := List.find?_some h
      simpa using this
    · exact List.mem_of_head? h

/-- A multipath preference can be expressed; the player then may use multipath. -/
@[req "REQ-26512-4.9.1A-003" "REQ-26512-5.9.2-001"]
def wantsMultipath (desired : Option DeliveryConfig) (playerChoice : Bool) : Bool :=
  match desired with
  | some d => d.multipath
  | none => playerChoice

/-- Changes of the M4 transport connections are notified to the application and to the Media
Session Handler. -/
@[req "REQ-26512-4.9.1A-006" "REQ-26512-5.9.2-002"]
def notifyTransportChange (change : String) : List (String × String) :=
  [("application", change), ("media-session-handler", change)]

/-- A player that can consume QoS monitoring results subscribes to them at M11. -/
@[req "REQ-26512-4.9.3-001"]
def qosSubscriptions (c : PlayerCapabilities) : List String :=
  if c.consumesQosMonitoring then ["qosMonitoringResults"] else []

/-! ## Entry points and M10d protocols (clauses 4.10, 4.10A and 5.10) -/

/-- Several alternative entry points of one service may be provided. -/
@[req "REQ-26512-4.10-001" "REQ-26512-5.10-001"]
def chooseEntry (works : String → Bool) (entries : List String) : Option String :=
  entries.find? works

theorem alternative_used (works : String → Bool) (a b : String) (ha : works a = false)
    (hb : works b = true) : chooseEntry works [a, b] = some b := by
  simp [chooseEntry, ha, hb]

/-- The service chaining protocols at M10d: pull, DASH-IF push and low-latency pull. -/
@[req "REQ-26512-4.10A-001" "REQ-26512-4.10A-002" "REQ-26512-4.10A-003"
  "REQ-26512-4.10A-004"]
def m10dProtocols : List (Transfer × String) :=
  [(.httpPull, "8.2"), (.dashIfPush, "8.3"), (.httpLowLatencyPull, "8.4")]

/-! ## Uplink media streaming (clause 5.1) -/

/-- Uplink media goes to the Application Provider by HTTP GET it initiates, or by HTTP PUT from
the AS. -/
@[req "REQ-26512-5.1-001"]
def uplinkTransfer : Mode → String × String
  | .pull => ("Application Provider", "GET")
  | .push => ("5GMSu AS", "PUT")

/-- Once provisioned the AF holds the resources at M5u, retrieved with the external application
identifier; an application that already has them supplies them at M6u. -/
@[req "REQ-26512-5.1-002" "REQ-26512-5.1-003" "REQ-26512-5.1-004"]
def uplinkSai (viaApplication : Option Sai) (af : List SessionConfig) (externalId : String) :
    Option Sai :=
  acquireSai viaApplication (saiFromAf af externalId)

theorem uplink_app_first (s : Sai) (af : List SessionConfig) (e : String) :
    uplinkSai (some s) af e = some s := rfl

/-! ## DASH distribution (clauses 10.1 and 10.2) -/

/-- A transport resource of a media resource: its URL. -/
structure TransportResources where
  urls : List String
  deriving Repr

/-- Any CMAF media profile integrated with the APIs may be used; each media resource is one or
more uniquely addressable transport resources. -/
@[req "REQ-26512-10.1-001" "REQ-26512-10.1-002" "REQ-26512-H.2.2.1.2-004"]
def validResources (r : TransportResources) : Prop := r.urls ≠ [] ∧ r.urls.Nodup

/-- A Media Presentation Description. -/
structure Mpd where
  profiles : List String
  serviceDescriptions : List String := []
  /-- Alternative configurations: codecs, protection, resolutions. -/
  configurations : List String := []
  otherResources : List String := []
  /-- Segments are CMAF addressable resources. -/
  cmaf : Bool := true
  deriving Repr

/-- The URN of the 5G Media Streaming DASH interoperability point (TS 26.247 V19.1.0
clause 7.3.11). -/
def fiveGmsIop : String := "urn:3GPP:5GMS:iop:DASH"

/-- A 5GMSd client supports the interoperability point, possibly further profiles. -/
@[req "REQ-26512-10.2-006" "REQ-26512-10.2-007"]
def clientProfiles (extra : List String) : List String := fiveGmsIop :: extra

theorem client_supports_iop (e : List String) : fiveGmsIop ∈ clientProfiles e :=
  List.mem_cons_self

/-- A presentation that should conform to the interoperability point and whose segments are CMAF
resources. -/
@[req "REQ-26512-10.2-003" "REQ-26512-10.2-004" "REQ-26512-10.2-005"]
def conformingPresentation (m : Mpd) : Bool := m.profiles.contains fiveGmsIop && m.cmaf

/-- The MPD may carry several service descriptions, configurations and other resources. -/
@[req "REQ-26512-10.2-002" "REQ-26512-10.2-008" "REQ-26512-10.2-009"]
def mpdExtensions (m : Mpd) : List String :=
  m.serviceDescriptions ++ m.configurations ++ m.otherResources

/-- A client may parse segments, for example for in-band events. -/
@[req "REQ-26512-10.2-001"]
def parsesSegments (wantsInBandEvents wantsProducerTimes : Bool) : Bool :=
  wantsInBandEvents || wantsProducerTimes

/-- CMAF content may be offered to DASH and HLS; common deployment follows CTA-5005-A. -/
@[req "REQ-26512-10.2-010" "REQ-26512-10.2-011"]
def usableFor (m : Mpd) : List String := if m.cmaf then ["DASH", "HLS"] else ["DASH"]

/-! ## Low-latency distribution (clause 10.3) -/

/-- When low latency is provisioned the AS serves partial segments as they arrive. -/
@[req "REQ-26512-10.3-001" "REQ-26512-10.3-002" "REQ-26512-10.3-003"]
def distributedChunks (lowLatencyProvisioned : Bool) (s : Segment) : List (List UInt8) :=
  availableChunks lowLatencyProvisioned s

/-- A client accepts chunked responses; segments are split into CMAF chunks, at most one per HTTP
chunk. -/
@[req "REQ-26512-10.3-004" "REQ-26512-10.3-005" "REQ-26512-10.3-006"]
def clientAcceptsSegment (s : Segment) (httpChunks : List (List Nat)) : Bool :=
  validCmafSegment s && oneCmafChunkPerHttpChunk httpChunks

/-- The byte range of a player request for a partially available segment. -/
@[req "REQ-26512-10.3-007" "REQ-26512-10.3-008" "REQ-26512-10.3-009"]
def playerByteRange (firstPos : Nat) (aggregating : Bool) (lastPos : Nat) : Nat × Nat :=
  byteRange firstPos aggregating lastPos

/-- The response to a range request for a partial segment: status and `Content-Length`. -/
@[req "REQ-26512-10.3-010"]
def partialResponse (complete aggregating : Bool) (length : Nat) : Nat × Option Nat :=
  if !complete && aggregating then (206, none) else (200, some length)

theorem partial_no_length (n : Nat) : partialResponse false true n = (206, none) := rfl

/-! ## Uplink contribution (clause 10.4) -/

/-- A DASH-IF interface-1 contribution streams media as DASH-IF Live Media Ingest defines it, and
the content conforms to one of the listed profiles, if any. -/
@[req "REQ-26512-10.4.2-001" "REQ-26512-10.4.2-002"]
def validContribution (protocol : String) (listed : List String) (contentProfiles : List String) :
    Bool :=
  protocol != "http://dashif.org/ingest/v1.2/interface-1" ||
    listed.isEmpty || listed.any contentProfiles.contains

/-- The Media Streamer Entry identifies the locations and configures concurrent contribution. -/
@[req "REQ-26512-10.4.3-001" "REQ-26512-10.4.3-003"]
structure StreamerEntry where
  locations : List ServiceLocation
  method : String
  deriving Repr

/-- The absolute URL of a transport resource at every selected location. -/
@[req "REQ-26512-10.4.3-004" "REQ-26512-10.4.3-005"]
def contributionURLs (e : StreamerEntry) (resource : String) : List String :=
  e.locations.map (fun l => absoluteUrl l resource)

theorem contribution_each_location (e : StreamerEntry) (r : String) :
    (contributionURLs e r).length = e.locations.length := by
  simp [contributionURLs]

/-! ## CMCD based client data reporting (clause 10.5.1) -/

/-- What determines the content of CMCD reports. -/
structure CmcdState where
  /-- The classes of the client metrics reporting configurations. -/
  classes : List CmcdClass := []
  /-- Keys restricted by the Media Player Entry to some service locations. -/
  restrictedLocations : Option (List String) := none
  entrySessionId : Option String := none
  entryContentId : Option String := none
  /-- The current media delivery session identifier. -/
  sessionId : String
  /-- From the configuration and settings API or the Service URL. -/
  contentId : Option String := none
  /-- Keys requested by the Media Player Entry. -/
  entryKeys : List String := []
  /-- Keys of `metricsConfiguration[]`. -/
  metricsKeys : List String := []
  /-- Keys of `cmcdReporting`. -/
  reportingKeys : List String := []

/-- The CMCD classes are collected for the configured schemes. -/
@[req "REQ-26512-10.5.1-001"]
def collectedClasses (s : CmcdState) : List CmcdClass := s.classes

/-- The Media Player Entry may restrict the reporting to some service locations. -/
@[req "REQ-26512-10.5.1-002"]
def reportsAt (s : CmcdState) (location : String) : Bool :=
  match s.restrictedLocations with
  | none => true
  | some l => l.contains location

/-- A CMCD report. -/
structure CmcdReport where
  /-- `sessionId` of the `MetricsSession`. -/
  sessionId : String
  contentId : Option String
  sid : String
  cid : Option String
  keys : List String
  deriving Repr

/-- The keys reported: `sid` always, the union of both configurations, and the entry's keys. -/
@[req "REQ-26512-10.5.1-008" "REQ-26512-10.5.1-009" "REQ-26512-10.5.1-010"]
def reportKeys (s : CmcdState) : List String :=
  ("sid" :: s.metricsKeys ++ s.reportingKeys ++ s.entryKeys).eraseDups

theorem sid_always (s : CmcdState) : "sid" ∈ reportKeys s := by
  simp [reportKeys, List.eraseDups_cons]

/-- Every report carries the session identifier; `sid` takes the entry's own identifier if it
declares one, and `cid` likewise. -/
@[req "REQ-26512-10.5.1-003" "REQ-26512-10.5.1-004" "REQ-26512-10.5.1-005"
  "REQ-26512-10.5.1-006"]
def cmcdReport (s : CmcdState) : CmcdReport where
  sessionId := s.sessionId
  contentId := s.contentId
  sid := s.entrySessionId.getD s.sessionId
  cid := s.entryContentId.or s.contentId
  keys := reportKeys s

theorem report_sid_default (s : CmcdState) (h : s.entrySessionId = none) :
    (cmcdReport s).sid = (cmcdReport s).sessionId := by
  simp [cmcdReport, h]

/-- The entry's keys are reported in addition to the configured ones. -/
@[req "REQ-26512-10.5.1-007"]
theorem entry_keys_added (s : CmcdState) (k : String) (h : k ∈ s.entryKeys) :
    k ∈ reportKeys s := by
  simp [reportKeys, List.mem_eraseDups, h]

/-- The configured transmission mode takes precedence over that of the Media Player Entry. -/
@[req "REQ-26512-10.5.1-011"]
def transmissionMode (configured entry : Option String) : Option String := configured.or entry

theorem configured_wins (c : String) (e : Option String) :
    transmissionMode (some c) e = some c := rfl

end FiveGLean.TS26512
