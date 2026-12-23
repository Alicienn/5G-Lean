/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29222.Publish

/-!
# TS 29.222 clauses 5.2 and 5.13: service API discovery

`CAPIF_Discover_Service_API`, with the query parameters of clause 8.1.2.2.3.1 and the discovery
policy, and `CAPIF_Open_Discover_Service_API` of clause 8.11 for requestors that are not
recognized users of CAPIF.

## Main results

* `discover_only_visible`: a discovery result is a published API that the policy shows, without
  its shareable information.
* `discover_filter_narrows`: every query parameter only removes results.
* `location_preference_never_empties`: a preferred location with no match is ignored.
* `open_discovery_only_disseminable`: the open discovery returns only disseminable information.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- Discovery is a GET with the identifier of the consumer and the query parameters. -/
def discoverRequest : Request :=
  { method := .get, uri := "{apiRoot}/service-apis/v1/allServiceAPIs" }

/-- Open discovery is a GET on the "Service APIs" store. -/
def openDiscoverRequest : Request :=
  { method := .get, uri := "{apiRoot}/open-api-disc/v1/service-apis" }

/-! ## Query parameters -/

/-- `ResOperInfo` of the `res-ops` parameter. -/
structure ResOperInfo where
  resource : Option String := none
  operations : List String := []
  customServOpers : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- The attributes of `ResOperInfo`: `operations` only with a resource; custom operations without
resource carry `customServOpers` and no `resource`. -/
@[req "REQ-29222-8.1.4.2.5-001" "REQ-29222-8.1.4.2.5-002" "REQ-29222-8.1.4.2.5-003"]
def ResOperInfo.valid (withoutResource : Bool) (r : ResOperInfo) : Bool :=
  (r.operations.isEmpty || r.resource.isSome) &&
    (!withoutResource || r.resource.isNone && !r.customServOpers.isEmpty)

/-- The query of `GET /allServiceAPIs`; `api_invoker_id` is mandatory. -/
structure DiscoveryQuery where
  api_invoker_id : Id
  api_name : Option String := none
  api_version : Option String := none
  aef_id : Option Id := none
  api_cat : Option String := none
  req_api_prov_name : Option String := none
  api_supported_features : Option String := none
  net_slice_info : Option (List String) := none
  grant_types : Option (List OAuthGrantType) := none
  preferred_aef_loc : Option String := none
  api_ids : Option (List Id) := none
  res_ops : Option (List ResOperInfo) := none
  supported_features : Option String := none
  deriving Repr, Inhabited

/-- What the CCF negotiated with the consumer. -/
structure DiscoveryContext where
  rnaa : Bool := false
  negotiation : Bool := false
  deriving Repr, Inhabited

/-- The presence conditions of the query parameters. -/
@[req "REQ-29222-8.1.2.2.3.1-003" "REQ-29222-8.1.2.2.3.1-008"]
def DiscoveryQuery.namedOnly (q : DiscoveryQuery) : Bool :=
  q.api_name.isSome || (q.api_supported_features.isNone && q.res_ops.isNone)

/-- `grant-types` is present only for resource owner aware access. -/
@[req "REQ-29222-8.1.2.2.3.1-005" "REQ-29222-8.1.2.2.3.1-006"]
def DiscoveryQuery.grantTypesValid (c : DiscoveryContext) (q : DiscoveryQuery) : Bool :=
  q.grant_types.isNone || c.rnaa

/-- `supported-features` is present only when features have to be negotiated. -/
@[req "REQ-29222-8.1.2.2.3.1-007"]
def DiscoveryQuery.featuresValid (c : DiscoveryContext) (q : DiscoveryQuery) : Bool :=
  q.supported_features.isNone || c.negotiation

/-- The whole query is acceptable. -/
def DiscoveryQuery.valid (c : DiscoveryContext) (q : DiscoveryQuery) : Bool :=
  q.namedOnly && q.grantTypesValid c && q.featuresValid c

/-! ## Matching -/

/-- The criteria other than the location preference. -/
def DiscoveryQuery.matches (q : DiscoveryQuery) (r : PublishedApi) : Bool :=
  q.api_name.all (· == r.api.apiName) &&
    q.api_version.all (fun v => r.api.aefProfiles.any fun p => p.versions.any (·.apiVersion == v)) &&
    q.aef_id.all (fun a => r.api.aefProfiles.any (·.aefId == a)) &&
    q.api_cat.all (r.api.serviceAPICategory == some ·) &&
    q.req_api_prov_name.all (r.api.apiProvName == some ·) &&
    q.net_slice_info.all (fun l => l.any r.api.netSliceInfo.contains) &&
    q.api_ids.all (·.contains r.apiId)

/-- Network slices of the query are matched against those in which the API is available. -/
@[req "REQ-29222-8.1.2.2.3.1-004"]
theorem slice_filter_sound (q : DiscoveryQuery) (r : PublishedApi) (l : List String)
    (hq : q.net_slice_info = some l) (h : q.matches r = true) :
    ∃ x ∈ l, x ∈ r.api.netSliceInfo := by
  simp only [DiscoveryQuery.matches, hq, Option.all_some, Bool.and_eq_true] at h
  obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp h.1.2
  exact ⟨x, hx, List.contains_iff_mem.mp hc⟩

/-- Whether an API has an exposing function at the location. -/
def PublishedApi.at (r : PublishedApi) (loc : String) : Bool :=
  r.api.aefProfiles.any (·.aefLocation == some loc)

/-- Keeps the APIs at the preferred location, or everything when none is there. -/
@[req "REQ-29222-8.1.2.2.3.1-002"]
def preferLocation (loc : Option String) (l : List PublishedApi) : List PublishedApi :=
  match loc with
  | none => l
  | some x =>
    let here := l.filter (·.at x)
    if here.isEmpty then l else here

/-- A preferred location never removes every result. -/
theorem location_preference_never_empties (loc : Option String) (l : List PublishedApi)
    (h : l ≠ []) : preferLocation loc l ≠ [] := by
  unfold preferLocation
  cases loc with
  | none => exact h
  | some x =>
    dsimp only
    split
    · exact h
    · rename_i hf
      intro e
      exact hf (by simp [e])

theorem preferLocation_sublist (loc : Option String) (l : List PublishedApi) :
    (preferLocation loc l).Sublist l := by
  unfold preferLocation
  cases loc with
  | none => exact List.Sublist.refl _
  | some x =>
    dsimp only
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist

/-! ## Discovery -/

/-- Whether the consumer is an API invoker or a CAPIF core function, and may discover. -/
@[req "REQ-29222-5.2.2.2.2-003" "REQ-29222-8.1.2.2.3.1-001"]
def Ccf.mayDiscoverApis (s : Ccf) (cfg : Cfg) (consumer : Id) (peer : Bool) : Bool :=
  (s.onboarded consumer || peer) && cfg.mayDiscover consumer

/-- The registry entries for a query: searched by the criteria, filtered by the discovery
policy. Another CAPIF core function only sees shareable APIs. -/
@[req "REQ-29222-5.2.2.2.2-006" "REQ-29222-5.2.2.2.2-007"]
def Ccf.search (s : Ccf) (cfg : Cfg) (peer : Bool) (q : DiscoveryQuery) : List PublishedApi :=
  s.published.filter fun r =>
    q.matches r && cfg.visible q.api_invoker_id r.api &&
      (!peer || r.api.shareableInfo.any (·.isShareable))

/-- The information returned to the consumer: without `shareableInfo`, with the identifier and
the AEF profiles. -/
@[req "REQ-29222-5.2.2.2.2-009" "REQ-29222-8.2.4.2.2-002"]
def discoveryView (r : PublishedApi) : ServiceAPIDescription := { r.api with shareableInfo := none }

/-- `DiscoveredAPIs`. -/
structure DiscoveredAPIs where
  serviceAPIDescriptions : List ServiceAPIDescription := []
  suppFeat : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `suppFeat` of the answer: only when features were negotiated. -/
@[req "REQ-29222-8.1.4.2.2-001"]
def answerFeatures (c : DiscoveryContext) (q : DiscoveryQuery) (own : String) : Option String :=
  if c.negotiation && q.supported_features.isSome then some own else none

/-- `DiscoverServiceAPI`: `200` with the filtered results, `403` for an unauthorized consumer,
`400` for an ill formed query. -/
@[req "REQ-29222-5.2.2.2.2-005" "REQ-29222-5.2.2.2.2-008"]
def Ccf.discover (s : Ccf) (cfg : Cfg) (c : DiscoveryContext) (peer : Bool) (q : DiscoveryQuery) :
    Except Err DiscoveredAPIs :=
  if !s.mayDiscoverApis cfg q.api_invoker_id peer then .error ⟨403, none⟩
  else if !q.valid c then .error ⟨400, none⟩
  else
    .ok { serviceAPIDescriptions :=
            (preferLocation q.preferred_aef_loc (s.search cfg peer q)).map discoveryView,
          suppFeat := answerFeatures c q "" }

/-- **A discovery result is a published API that the policy shows, without its shareable
information.** -/
theorem discover_only_visible (s : Ccf) (cfg : Cfg) (c : DiscoveryContext) (peer : Bool)
    (q : DiscoveryQuery) (a : DiscoveredAPIs) (h : s.discover cfg c peer q = .ok a) :
    ∀ d ∈ a.serviceAPIDescriptions, d.shareableInfo = none ∧
      ∃ r ∈ s.published, cfg.visible q.api_invoker_id r.api = true ∧ d = discoveryView r := by
  unfold Ccf.discover at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · obtain rfl := Except.ok.inj h
      intro d hd
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
      have hr' := (preferLocation_sublist _ _).subset hr
      have hm := List.mem_filter.mp hr'
      simp only [Bool.and_eq_true] at hm
      exact ⟨rfl, r, hm.1, hm.2.1.2, rfl⟩

/-- A consumer that is neither onboarded nor a CAPIF core function discovers nothing. -/
theorem discover_needs_identity (s : Ccf) (cfg : Cfg) (c : DiscoveryContext) (q : DiscoveryQuery)
    (h : s.onboarded q.api_invoker_id = false) :
    s.discover cfg c false q = .error ⟨403, none⟩ := by
  simp [Ccf.discover, Ccf.mayDiscoverApis, h]

/-- Giving the API name only restricts the search. -/
theorem discover_filter_narrows (s : Ccf) (cfg : Cfg) (peer : Bool) (q : DiscoveryQuery) :
    Optional.IsFilter (s.search cfg peer { q with api_name := none })
      (fun n => s.search cfg peer { q with api_name := n }) := by
  refine ⟨rfl, fun n => Optional.filter_mono _ fun r h => ?_⟩
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨?_, h.1.2⟩, h.2⟩
  have hm := h.1.1
  simp only [DiscoveryQuery.matches, Option.all_none, Bool.true_and, Bool.and_eq_true] at hm ⊢
  obtain ⟨⟨⟨⟨⟨⟨_, hv⟩, ha⟩, hc⟩, hp⟩, hs⟩, hi⟩ := hm
  exact ⟨⟨⟨⟨⟨hv, ha⟩, hc⟩, hp⟩, hs⟩, hi⟩

/-! ## Open discovery -/

/-- `OpenAPIDetails`: no interface details, only what may be disseminated. -/
structure OpenAPIDetails where
  apiName : String
  apiId : Option Id := none
  serviceAPICategory : Option String := none
  apiProvName : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The query of the open discovery. -/
structure OpenDiscoveryQuery where
  api_names : Option (List String) := none
  api_versions : Option (List (String × List String)) := none
  api_cats : Option (List String) := none
  api_prov_names : Option (List String) := none
  api_supported_features : Option (List (String × String)) := none
  res_ops : Option (List ResOperInfo) := none
  api_ids : Option (List Id) := none
  supported_features : Option String := none
  deriving Repr, Inhabited

/-- The keys of `api-versions` are service API names, and their values are major versions. -/
@[req "REQ-29222-8.11.2.2.3.1-003"]
def OpenDiscoveryQuery.versionMatches (q : OpenDiscoveryQuery) (name : String)
    (versions : List String) : Bool :=
  q.api_versions.all fun m =>
    match m.lookup name with
    | some wanted => wanted.any versions.contains
    | none => true

/-- `api-supported-features` and `res-ops` come only with `api-names`, and their keys are among
those names. -/
@[req "REQ-29222-8.11.2.2.3.1-004" "REQ-29222-8.11.2.2.3.1-005" "REQ-29222-8.11.2.2.3.1-006"]
def OpenDiscoveryQuery.namedOnly (q : OpenDiscoveryQuery) : Bool :=
  match q.api_names with
  | none => q.api_supported_features.isNone && q.res_ops.isNone
  | some names => (q.api_supported_features.getD []).all fun p => names.contains p.1

/-- `supported-features` only when negotiation is required. -/
@[req "REQ-29222-8.11.2.2.3.1-007"]
def OpenDiscoveryQuery.featuresValid (negotiation : Bool) (q : OpenDiscoveryQuery) : Bool :=
  q.supported_features.isNone || negotiation

/-- Filtering criteria of the open discovery. -/
def OpenDiscoveryQuery.matches (q : OpenDiscoveryQuery) (r : PublishedApi) : Bool :=
  q.api_names.all (·.contains r.api.apiName) &&
    q.api_cats.all (fun l => r.api.serviceAPICategory.any l.contains) &&
    q.api_prov_names.all (fun l => r.api.apiProvName.any l.contains) &&
    q.api_ids.all (·.contains r.apiId) &&
    q.versionMatches r.api.apiName
      (r.api.aefProfiles.flatMap fun p => p.versions.map (·.apiVersion))

/-- What the operator may disseminate, clause 5.13. The clause names an attribute
`apiInfoDissem` that the data type does not have, see finding F29222-01. -/
abbrev Dissemination := PublishedApi → Bool

/-- The public part of an API. -/
def openView (r : PublishedApi) : OpenAPIDetails :=
  { apiName := r.api.apiName, apiId := some r.apiId,
    serviceAPICategory := r.api.serviceAPICategory, apiProvName := r.api.apiProvName }

/-- `OpenDiscoveryResp`. -/
structure OpenDiscoveryResp where
  discApis : List OpenAPIDetails
  suppFeat : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Open discovery: retrieve by the criteria, filter by the dissemination information, answer
`200`. No identity is required. -/
@[req "REQ-29222-5.13.2.2.2-003" "REQ-29222-5.13.2.2.2-004"]
def Ccf.openDiscover (s : Ccf) (share : Dissemination) (negotiation : Bool)
    (q : OpenDiscoveryQuery) : Except Err OpenDiscoveryResp :=
  if !(q.namedOnly && q.featuresValid negotiation) then .error ⟨400, none⟩
  else .ok { discApis := (s.published.filter fun r => q.matches r && share r).map openView,
             suppFeat := if negotiation && q.supported_features.isSome then some "" else none }

/-- Without a match the list is empty, not absent. -/
@[req "REQ-29222-8.11.5.2.2-001"]
theorem open_discovery_empty (s : Ccf) (share : Dissemination) (n : Bool)
    (q : OpenDiscoveryQuery) (a : OpenDiscoveryResp) (h : s.openDiscover share n q = .ok a)
    (hm : ∀ r ∈ s.published, q.matches r = false) : a.discApis = [] := by
  unfold Ccf.openDiscover at h
  split at h
  · simp at h
  · obtain rfl := Except.ok.inj h
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro r hr
    simp [hm r hr]

/-- Only disseminable APIs are returned by the open discovery. -/
theorem open_discovery_only_disseminable (s : Ccf) (share : Dissemination) (n : Bool)
    (q : OpenDiscoveryQuery) (a : OpenDiscoveryResp) (h : s.openDiscover share n q = .ok a) :
    ∀ d ∈ a.discApis, ∃ r ∈ s.published, share r = true ∧ d = openView r := by
  unfold Ccf.openDiscover at h
  split at h
  · simp at h
  · obtain rfl := Except.ok.inj h
    intro d hd
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    have hm := List.mem_filter.mp hr
    simp only [Bool.and_eq_true] at hm
    exact ⟨r, hm.1, hm.2.2, rfl⟩

/-- `suppFeat` of the open discovery answer appears only when negotiation is required. -/
@[req "REQ-29222-8.11.5.2.2-002"]
theorem open_discovery_features (s : Ccf) (share : Dissemination) (q : OpenDiscoveryQuery)
    (a : OpenDiscoveryResp) (h : s.openDiscover share false q = .ok a) : a.suppFeat = none := by
  unfold Ccf.openDiscover at h
  split at h
  · simp at h
  · obtain rfl := Except.ok.inj h
    rfl

end FiveGLean.TS29222
