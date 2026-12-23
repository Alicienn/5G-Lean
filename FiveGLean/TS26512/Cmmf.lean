/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Broadcast

/-!
# TS 26.512 annexes G and H: multiple service locations and CMMF

Annex G describes how DASH content is prepared so that it is offered from several service
locations, with content protection, byte range access, client data reporting, content steering and
SAND4M. Annex H describes downlink streaming with the Coded Multisource Media Format (CMMF):
media resources are encoded into transport resources, hosted at several service locations and
recovered by a CMMF Media Access Client.

The CMMF code itself (ETSI TS 103 973) is not modelled. A decoder is represented by the number of
distinct transport resources it needs.
-/

namespace FiveGLean.TS26512

/-! ## DASH content at several service locations (annex G) -/

/-- A `BaseURL` element of an MPD. -/
structure BaseUrl where
  url : String
  serviceLocation : Option String := none
  availabilityTimeOffset : Option Nat := none
  availabilityComplete : Option Bool := none
  timeShiftBufferDepth : Option Nat := none
  rangeAccess : Option Bool := none
  deriving DecidableEq, Repr

/-- A Representation of an MPD with the base URLs that apply to it. -/
structure Representation where
  id : String
  baseUrls : List BaseUrl
  deriving Repr

/-- A provisioned distribution: its identifier and base URL. -/
structure Distribution where
  distributionId : String
  baseURL : String
  deriving Repr

/-- The inputs of content preparation for DASH: the Content Preparation Template provisioned at
M1d with its procedures, and configured in the AS at M3d with theirs. -/
@[req "REQ-26512-G.4.2.1-001" "REQ-26512-G.4.2.1-002"]
def dashPreparationClauses : List (String × String × String) :=
  [("M1", "7.4", "4.3.5"), ("M3", "9.3", "4.5.3")]

/-- Hosting of DASH content is provisioned at M1d and configured at M3d; several locations are
given as `BaseURL` elements. -/
@[req "REQ-26512-G.4.1-001" "REQ-26512-G.4.1-002" "REQ-26512-G.4.1-003"]
def dashHostingClauses : List (String × String × String) :=
  [("M1", "7.6", "4.3.3"), ("M3", "9.4", "4.5.4")]

/-- A base URL exposed at M4d is associated with the Distribution Configuration whose
`distributionId` equals its `@serviceLocation`. -/
@[req "REQ-26512-G.4.2.2-002" "REQ-26512-G.4.2.2-003" "REQ-26512-G.4.2.3-003"]
def distributionFor (ds : List Distribution) (b : BaseUrl) : Option Distribution :=
  b.serviceLocation.bind (fun s => ds.find? (fun d => d.distributionId == s))

/-- First variant: the ingested MPD has its own base URLs; each service location is mapped to the
provisioned one and the modified MPD is offered at M4d. -/
@[req "REQ-26512-G.4.2.1-003" "REQ-26512-G.4.2.2-001"]
def rewriteBaseUrl (ds : List Distribution) (b : BaseUrl) : BaseUrl :=
  match distributionFor ds b with
  | some d => { b with url := d.baseURL }
  | none => b

theorem rewrite_keeps_location (ds : List Distribution) (b : BaseUrl) :
    (rewriteBaseUrl ds b).serviceLocation = b.serviceLocation := by
  unfold rewriteBaseUrl
  split <;> rfl

theorem rewrite_provisioned (ds : List Distribution) (b : BaseUrl) (d : Distribution)
    (h : distributionFor ds b = some d) : (rewriteBaseUrl ds b).url = d.baseURL ∧
      d ∈ ds ∧ b.serviceLocation = some d.distributionId := by
  refine ⟨by simp [rewriteBaseUrl, h], ?_⟩
  unfold distributionFor at h
  cases hs : b.serviceLocation with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, Option.bind_some] at h
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp at h1
    exact ⟨h2, by rw [h1]⟩

/-- Second variant: the AS creates an MPD from CMAF content. The content preparation information
maps each CMAF track to service locations; every base URL of a track's Representation is the one
of a provisioned distribution. -/
@[req "REQ-26512-G.4.2.3-001" "REQ-26512-G.4.2.3-002" "REQ-26512-G.4.3.2-001"
  "REQ-26512-G.4.3.2-002"]
def createRepresentations (ds : List Distribution) (tracks : List (String × List String)) :
    List Representation :=
  tracks.map (fun (track, locations) =>
    ⟨track, ds.filterMap (fun d =>
      if locations.contains d.distributionId then
        some { url := d.baseURL, serviceLocation := some d.distributionId }
      else none)⟩)

/-- Every base URL of a created MPD belongs to a provisioned distribution. -/
theorem created_provisioned (ds : List Distribution) (tracks : List (String × List String))
    (r : Representation) (hr : r ∈ createRepresentations ds tracks) (b : BaseUrl)
    (hb : b ∈ r.baseUrls) :
    ∃ d ∈ ds, b.url = d.baseURL ∧ b.serviceLocation = some d.distributionId := by
  obtain ⟨⟨t, ls⟩, _, rfl⟩ := List.mem_map.1 hr
  obtain ⟨d, hd, hf⟩ := List.mem_filterMap.1 hb
  split at hf
  · obtain rfl := Option.some.inj hf
    exact ⟨d, hd, rfl, rfl⟩
  · simp at hf

/-- The optional parameters may be set on a base URL, and the resources are offered at M4d as
each base URL configures them. -/
@[req "REQ-26512-G.4.2.2-004" "REQ-26512-G.4.2.2-005" "REQ-26512-G.4.3.2-003"
  "REQ-26512-G.4.3.2-004"]
def withParameters (b : BaseUrl) (offset : Option Nat) (complete : Option Bool)
    (depth : Option Nat) (range : Option Bool) : BaseUrl :=
  { b with
    availabilityTimeOffset := offset
    availabilityComplete := complete
    timeShiftBufferDepth := depth
    rangeAccess := range }

/-- How a request for a partially available segment is answered. -/
inductive SegmentAnswer where
  /-- 206 with an aggregating response. -/
  | partialAggregating
  /-- 200 with a `Content-Length` once the whole segment is available. -/
  | completeSegment
  /-- A response that need not match the requested range. -/
  | unspecified
  deriving DecidableEq, Repr

/-- With range access a request with a non-zero first byte and the special last byte position gets
an aggregating 206 response; without it the player cannot expect the requested range. -/
@[req "REQ-26512-G.4.2.2-006" "REQ-26512-G.4.2.2-007" "REQ-26512-G.4.2.2-008"
  "REQ-26512-G.4.2.2-009"]
def partialAnswer (b : BaseUrl) (firstPos lastPos : Nat) : SegmentAnswer :=
  if b.rangeAccess = some true then
    if firstPos ≠ 0 ∧ lastPos = aggregatingLastPos then .partialAggregating
    else .completeSegment
  else .unspecified

/-- The request built by the player of clause 8.7 gets the aggregating answer. -/
theorem aggregate_request_answered (b : BaseUrl) (f l : Nat) (h : b.rangeAccess = some true)
    (hf : f ≠ 0) :
    partialAnswer b (byteRange f true l).1 (byteRange f true l).2 = .partialAggregating := by
  rw [byteRange_aggregate f l hf]
  simp [partialAnswer, h, hf, aggregatingLastPos]

/-- DASH segments may be CMAF-addressable resources; encrypted presentations follow DASH-IF IOP
part 6, for segments, for the MPD and in the player. -/
@[req "REQ-26512-G.2-001" "REQ-26512-G.3.2-001" "REQ-26512-G.3.2-002" "REQ-26512-G.3.2-003"]
def protectionClauses (encrypted : Bool) : List String :=
  if encrypted then ["DASH-IF IOP Part 6 clause 6 (segments)",
    "DASH-IF IOP Part 6 clause 7 (MPD)"] else []

/-- A player that supports DRM implements the client clauses of the same document. -/
@[req "REQ-26512-G.3.3-001"]
def playerProtectionClauses (drm : Bool) : List String :=
  if drm then ["DASH-IF IOP Part 6 clause 6", "DASH-IF IOP Part 6 clause 7"] else []

/-! ## Client-side switching, content steering and SAND4M (annex G) -/

/-- The capabilities of a player that switches between locations, and concurrent use when
different Representations are played together from different locations. -/
@[req "REQ-26512-G.4.3.3-001" "REQ-26512-G.4.3.3-002"]
def switchingPlayer (splitAcrossLocations : Bool) : LocationCapabilities :=
  { switching := true, concurrent := splitAcrossLocations }

/-- A steering-capable player adds content steering to the switching capabilities. -/
@[req "REQ-26512-G.4.4.3-001" "REQ-26512-G.4.4.3-002" "REQ-26512-G.4.4.3-003"
  "REQ-26512-G.4.4.3-004"]
def steeringPlayer (split : Bool) : LocationCapabilities :=
  { switchingPlayer split with steering := true }

/-- A SAND4M player is a steering player whose steering server is the DANE. -/
@[req "REQ-26512-G.4.5.3-001" "REQ-26512-G.4.5.3-002" "REQ-26512-G.4.5.3-003"
  "REQ-26512-G.4.5.3-004"]
def sand4mPlayer (split : Bool) : LocationCapabilities × String :=
  (steeringPlayer split, "DANE, TS 26.247 clause 13.10.3")

theorem sand4m_supports_switching (split : Bool) :
    (sand4mPlayer split).1.switching = true ∧ (sand4mPlayer split).1.steering = true :=
  ⟨rfl, rfl⟩

/-- What a server of a multiple location presentation must support for steering or SAND4M. -/
inductive LocationControl where
  | contentSteering | sand4m
  deriving DecidableEq, Repr

@[req "REQ-26512-G.4.4.2-001" "REQ-26512-G.4.4.2-002" "REQ-26512-G.4.4.2-003"
  "REQ-26512-G.4.4.2-004"]
def steeringServerDuties : LocationControl → List String
  | .contentSteering =>
    ["presentation per clause G.4.3.2", "steering signalling in the MPD, ETSI TS 103 998 clause 5",
      "DASH steering server, ETSI TS 103 998 clause 6"]
  | .sand4m => ["presentation per clause G.4.3.2", "DANE, TS 26.247 clause 13.10.2"]

@[req "REQ-26512-G.4.5.2-001" "REQ-26512-G.4.5.2-002"]
theorem both_offer_presentation (c : LocationControl) :
    "presentation per clause G.4.3.2" ∈ steeringServerDuties c := by
  cases c <;> simp [steeringServerDuties]

/-- The availability of a service location changes over time and the DANE may prefer one; the
information comes in band or out of band. -/
@[req "REQ-26512-G.4.5.1-004" "REQ-26512-G.4.5.1-005"]
def usableLocations (ls : List ServiceLocation) (available : String → Bool)
    (preferred : List String) : List ServiceLocation :=
  let up := ls.filter (fun l => available l.id)
  steer preferred up ++ up.filter (fun l => !preferred.contains l.id)

theorem usable_only_available (ls : List ServiceLocation) (a : String → Bool) (p : List String)
    (l : ServiceLocation) (h : l ∈ usableLocations ls a p) : l ∈ ls ∧ a l.id = true := by
  have : l ∈ ls.filter (fun l => a l.id) := by
    rcases List.mem_append.1 h with h | h
    · exact steer_only_known _ _ _ h
    · exact (List.mem_filter.1 h).1
  exact List.mem_filter.1 this

/-! ## CMCD-based client data reporting (clause G.5.2) -/

/-- The client data reporting configuration of the MPD: which locations, Adaptation Sets and object
types carry CMCD, the content identifier and the keys. -/
structure CmcdConfig where
  serviceLocations : Option (List String) := none
  adaptationSets : Option (List String) := none
  objectTypes : Option (List String) := none
  contentId : Option String := none
  keys : Option (List String) := none
  deriving Repr

/-- Whether a request carries CMCD information. -/
@[req "REQ-26512-G.5.2.2-001" "REQ-26512-G.5.2.2-002" "REQ-26512-G.5.2.2-003"
  "REQ-26512-G.5.2.2-004"]
def CmcdConfig.applies (c : CmcdConfig) (location adaptationSet objectType : String) : Bool :=
  c.serviceLocations.all (·.contains location) && c.adaptationSets.all (·.contains adaptationSet)
    && c.objectTypes.all (·.contains objectType)

/-- The keys of a request: the configured ones among those derived, with `cid` set to the declared
content identifier. -/
@[req "REQ-26512-G.5.2.2-005" "REQ-26512-G.5.2.2-006" "REQ-26512-G.5.2.3-003"]
def CmcdConfig.report (c : CmcdConfig) (derived : List (String × String)) :
    List (String × String) :=
  let all := match c.contentId with
    | some i => ("cid", i) :: derived.filter (·.1 != "cid")
    | none => derived
  match c.keys with
  | some ks => all.filter (fun p => ks.contains p.1)
  | none => all

theorem report_only_configured (c : CmcdConfig) (ks : List String) (h : c.keys = some ks)
    (d : List (String × String)) (p : String × String) (hp : p ∈ c.report d) : p.1 ∈ ks := by
  simp only [CmcdConfig.report, h] at hp
  simpa using (List.mem_filter.1 hp).2

/-- A CMCD player supports the clause 10.5.1 requirements and responds to the offering; values
configured at M7d or M11d take precedence over the MPD. -/
@[req "REQ-26512-G.5.2.3-001" "REQ-26512-G.5.2.3-002" "REQ-26512-G.5.2.3-004"
  "REQ-26512-G.5.2.3-005"]
def playerCmcdConfig (api mpd : CmcdConfig) : CmcdConfig :=
  { serviceLocations := api.serviceLocations.or mpd.serviceLocations
    adaptationSets := api.adaptationSets.or mpd.adaptationSets
    objectTypes := api.objectTypes.or mpd.objectTypes
    contentId := api.contentId.or mpd.contentId
    keys := api.keys.or mpd.keys }

theorem api_keys_win (api mpd : CmcdConfig) (ks : List String) (h : api.keys = some ks) :
    (playerCmcdConfig api mpd).keys = some ks := by
  simp [playerCmcdConfig, h]

/-! ## CMMF (annex H) -/

/-- Provisioning and configuration of CMMF hosting and content preparation reuse the APIs of
clauses 7 and 9. -/
@[req "REQ-26512-H.2.2.1.2-001" "REQ-26512-H.2.2.1.2-002" "REQ-26512-H.2.2.1.3-001"
  "REQ-26512-H.2.2.1.3-002"]
def cmmfProvisioningClauses : List (String × String × String) :=
  [("M1 content hosting", "7.6", "4.3.3"), ("M3 content hosting", "9.4", "4.5.4"),
    ("M1 content preparation", "7.4", "4.3.5"), ("M3 content preparation", "9.3", "4.5.3")]

/-- The other APIs and procedures of CMMF streaming: M4d, M5, M7d and M11d. -/
@[req "REQ-26512-H.2.2.2-001" "REQ-26512-H.2.2.3-001" "REQ-26512-H.2.2.4-001"]
def cmmfClientClauses : List (String × String × String) :=
  [("M4", "10.3A.3", "4.6.3"), ("M5", "11", "4.7"), ("M7/M11", "13", "4.9")]

/-- A CMMF transport resource: a representation of a media resource at a service location. -/
structure CmmfResource where
  url : List Char
  location : String
  variant : Nat
  deriving Repr, DecidableEq

/-- The CMMF Encoder encodes a media resource ingested at M2d or M10d into transport resources,
one per service location (single input, one or several outputs), with URLs under the location's
prefix so that they can be mapped back. -/
@[req "REQ-26512-H.2.1-002" "REQ-26512-H.2.2.1.3-003" "REQ-26512-H.2.2.1.3-004"
  "REQ-26512-H.2.2.1.3-005"]
def cmmfEncode (ingest : List Char) (locations : List (String × List Char))
    (media : List Char) : List CmmfResource :=
  locations.zipIdx.filterMap (fun ((loc, prefix_), i) =>
    (replacePrefix ingest prefix_ media).map (fun u => ⟨u, loc, i⟩))

/-- Every transport resource URL maps back to the media resource URL with the path rewrite rule
of its location. -/
@[req "REQ-26512-H.2.2.1.3-006" "REQ-26512-H.2.2.1.3-007" "REQ-26512-H.2.3.3.1-005"]
theorem cmmf_url_maps_back (ingest : List Char) (locations : List (String × List Char))
    (media : List Char) (r : CmmfResource) (hr : r ∈ cmmfEncode ingest locations media) :
    ∃ p ∈ locations, p.1 = r.location ∧ replacePrefix p.2 ingest r.url = some media := by
  obtain ⟨⟨⟨loc, pre⟩, i⟩, hm, hf⟩ := List.mem_filterMap.1 hr
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hf
  exact ⟨(loc, pre), List.fst_mem_of_mem_zipIdx hm, rfl, replacePrefix_inverse _ _ _ _ hu⟩

/-- A service location hosts transport resources, each a unique representation or variant. -/
@[req "REQ-26512-H.2.1-001" "REQ-26512-H.2.1-003" "REQ-26512-H.2.2.1.2-003"]
def uniqueVariants (rs : List CmmfResource) : Prop := (rs.map (·.variant)).Nodup

theorem cmmfEncode_unique (ingest : List Char) (locations : List (String × List Char))
    (media : List Char) : uniqueVariants (cmmfEncode ingest locations media) := by
  unfold uniqueVariants cmmfEncode
  have h : ((locations.zipIdx).map (·.2)).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  generalize locations.zipIdx = l at h
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨⟨loc, pre⟩, i⟩ := x
    simp only [List.filterMap_cons]
    cases hu : replacePrefix ingest pre media with
    | none => simpa using ih h.2
    | some u =>
      simp only [Option.map_some, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => h.1 ?_, ih h.2⟩
      obtain ⟨r, hr, hv⟩ := List.mem_map.1 hmem
      obtain ⟨⟨⟨l2, p2⟩, j⟩, hj, hf⟩ := List.mem_filterMap.1 hr
      obtain ⟨u2, _, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact List.mem_map.2 ⟨((l2, p2), j), hj, hv⟩

/-- The CMMF Media Access Client downloads resources from the locations in parallel and recovers
the media resource once it has enough distinct ones; `decode` stands for the CMMF decoder. -/
@[req "REQ-26512-H.2.1-004" "REQ-26512-H.2.2.2-002" "REQ-26512-H.2.2.5-005"
  "REQ-26512-H.2.2.5-006"]
def recover {α : Type} (needed : Nat) (decode : List CmmfResource → α)
    (downloaded : List CmmfResource) : Option α :=
  if needed ≤ (downloaded.map (·.variant)).eraseDups.length then some (decode downloaded)
  else none

/-- If recovery fails, the client may fetch the original media resource from one location. -/
@[req "REQ-26512-H.2.2.2-003"]
def acquire {α : Type} (needed : Nat) (decode : List CmmfResource → α)
    (downloaded : List CmmfResource) (original : Option α) : Option α :=
  (recover needed decode downloaded).or original

theorem acquire_fallback {α : Type} (n : Nat) (d : List CmmfResource → α) (x : α) :
    (acquire (n + 1) d [] (some x)) = some x := by
  simp [acquire, recover]

/-! ### Media Player Entry and configuration (clauses H.2.2.5 and H.2.3) -/

/-- The two forms of a CMMF Media Player Entry. -/
inductive CmmfEntryKind where
  | efdt | configurationInformation
  deriving DecidableEq, Repr

@[req "REQ-26512-H.2.3.3.1-001"]
def CmmfEntryKind.mime : CmmfEntryKind → String
  | .efdt => "application/vnd.cmmf-efd+xml"
  | .configurationInformation => "application/vnd.cmmf-configuration-information+json"

/-- A CMMF Media Player Entry: the presentation and the mapping of media resource URLs to
transport resource URLs. -/
structure CmmfEntry where
  kind : CmmfEntryKind
  presentation : String
  mapping : List (String × List String)
  availability : List (String × Nat) := []
  deriving Repr

/-- The entry comprises a presentation and the information to download and decode. -/
@[req "REQ-26512-H.2.3.3.1-002" "REQ-26512-H.2.3.3.1-003" "REQ-26512-H.2.3.3.1-004"
  "REQ-26512-H.2.2.5-004"]
def CmmfEntry.complete (e : CmmfEntry) : Bool :=
  !e.presentation.isEmpty && e.mapping.all (fun p => !p.2.isEmpty)

/-- The EFDT lists the presentation as TOI 0 and maps each of its URLs with TOI values above 0.
In a Configuration Information document the presentation is under
`applicationResourceLocators.locator` and the mapping in `serviceLocations.requestPathMaps`. -/
@[req "REQ-26512-H.2.3.3.2-001" "REQ-26512-H.2.3.3.2-002" "REQ-26512-H.2.3.3.3-001"
  "REQ-26512-H.2.3.3.3-002"]
def CmmfEntry.items (e : CmmfEntry) : List (Nat × String) :=
  (0, e.presentation) :: (e.mapping.flatMap (·.2)).zipIdx.map (fun (u, i) => (i + 1, u))

theorem presentation_is_toi_zero (e : CmmfEntry) (i : Nat × String) (h : i ∈ e.items)
    (h0 : i.1 = 0) : i.2 = e.presentation := by
  rcases List.mem_cons.1 h with rfl | h
  · rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
    simp at h0

/-- The EFDT may announce availability that the client uses to time its downloads. -/
@[req "REQ-26512-H.2.3.3.2-003" "REQ-26512-H.2.3.3.2-004"]
def availableNow (e : CmmfEntry) (now : Nat) : List String :=
  (e.availability.filter (fun p => p.2 ≤ now)).map (·.1)

/-- The translation between media resource URLs and transport resource URLs. -/
@[req "REQ-26512-H.2.2.5-003"]
def transportUrls (e : CmmfEntry) (media : String) : List String :=
  (e.mapping.lookup media).getD []

/-- The CMMF profile identifier of bitstream profile A. -/
def cmmfProfileA : String := "org.etsi.cmmf.a"

/-- A client that supports CMMF has a receiver for profile A with at least one code type, and
should support code type 1; transport resources conform to ETSI TS 103 973. -/
@[req "REQ-26512-H.2.3.1-001" "REQ-26512-H.2.3.1-002" "REQ-26512-H.2.3.1-003"]
def conformingReceiver (profiles : List String) (codeTypes : List Nat) : Bool × Bool :=
  (profiles.contains cmmfProfileA && !codeTypes.isEmpty, codeTypes.contains 1)

/-- The Media Player uses a CMMF Media Access Client when it receives a CMMF Media Entry Point,
and at least one Media Player Entry is one when entries are given. -/
@[req "REQ-26512-H.2.2.5-001" "REQ-26512-H.2.2.5-002" "REQ-26512-H.2.2.3-002"]
def usesCmmfClient (entryMimes : List String) : Bool :=
  entryMimes.any (fun m =>
    m == CmmfEntryKind.mime .efdt || m == CmmfEntryKind.mime .configurationInformation)

/-- The encoder configuration document should be used as the Content Preparation Template. -/
@[req "REQ-26512-H.2.3.2-001"]
def encoderTemplateType : String := "application/vnd.cmmf-encoder-configuration+json"

end FiveGLean.TS26512
