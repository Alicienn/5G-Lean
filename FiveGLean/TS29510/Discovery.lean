/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.Management
import FiveGLean.TS29571.Subscription

/-!
# TS 29.510: NRF NF discovery (clause 5.3)

Executable model of the `Nnrf_NFDiscovery` service operations of clause 5.3:

* `DiscoveryQuery` and `NrfState.discover`: query parameters and computable
  filtering over the NRF state defined in `FiveGLean/TS29510/Management.lean`,
  with soundness and completeness proofs;
* `BsfInfo` and `filterBsfInfoByScenario`: filtering of `serviceScenarioInd`
  entries for BSF profiles;
* `considerCache`, `scpCheckCachedAuth`: cache reuse rules of clause 5.3.2.2.1;
* `InterPlmnConfig`, `sanitizeForInterPlmn`, `adjustQueryForCache`,
  `buildInterPlmnResult`, `routeToPartnerPlmn`: inter-PLMN discovery, IP-address
  stripping, indirect communication options, and subscription-based routing;
* `doIntermediateRedirect`, `doIntermediateForward`, `doTargetPlmnResolution`:
  intermediate NRF redirection/forwarding and target PLMN resolution;
* `doScpRoutingGet`, `doScpRoutingSubscribe`, `buildScpRoutingNotify`,
  `handleScpRoutingNotifyResponse`, `doScpRoutingUnsubscribe`: SCP Domain Routing
  Information operations (clauses 5.3.2.3 to 5.3.2.6);
* `discStep`: unified dispatch covering redirection, internal errors, and every
  discovery operation.

All functions are computable and reuse `NrfState`, `NfProfile`, `NfStatus`, and
association-list helpers from `FiveGLean/TS29510/Management.lean`.
-/

namespace FiveGLean.TS29510

open FiveGLean.Spec

/-! ## PLMN identities and NRF set context -/

/-- A PLMN identifier: the common type of TS 29.571 clause 5.4.4.3. -/
abbrev PlmnId := FiveGLean.TS29571.PlmnId

/-- Whether two PLMN identifiers represent the same PLMN (symmetric across any pair,
not restricted to a UE's serving PLMN). -/
@[req "REQ-29510-5.3.2.1-001"]
def isSamePlmn (source target : PlmnId) : Bool :=
  source == target

/-- Whether discovery crosses between two distinct PLMNs (applicable to any pair). -/
@[req "REQ-29510-5.3.2.1-002"]
def isInterPlmn (source target : PlmnId) : Bool :=
  source != target

/-- Context sharing configuration for an NRF that belongs to an NRF set. -/
@[req "REQ-29510-5.3.2.1-003"]
structure NrfSetConfig where
  /-- Identifier of the NRF set, if this NRF belongs to one. -/
  nrfSetId : Option String := none
  /-- Whether context data is shared across all NRF instances of the set. -/
  sharedContext : Bool := false
  deriving DecidableEq, Repr

/-! ## Discovery query and profile matching -/

/-- Supported query parameters for an `NFDiscover` request. -/
@[req "REQ-29510-5.3.2.2.2-002" "REQ-29510-5.3.2.2.2-003"
  "REQ-29510-5.3.2.2.2-006" "REQ-29510-5.3.2.2.3-002"]
structure DiscoveryQuery where
  /-- Required target NF type (`target-nf-type`). -/
  targetNfType : Option String := none
  /-- Required target NF instance identifier (`target-nf-instance-id`). -/
  targetNfInstanceId : Option String := none
  /-- Allowed list of target NF instance identifiers (`target-nf-instance-id-list`). -/
  targetNfInstanceIdList : Option (List String) := none
  /-- Required target NF set identifier (`target-nf-set-id`). -/
  targetNfSetId : Option String := none
  /-- Required offered service name (`service-names`). -/
  serviceName : Option String := none
  /-- Target PLMN list for inter-PLMN discovery (`target-plmn-list`). -/
  targetPlmnList : List PlmnId := []
  /-- Requester NF type (`requester-nf-type`). -/
  requesterNfType : Option String := none
  /-- Feature bits supported by the requester (`requester-features`). -/
  requesterFeatures : List String := []
  /-- Discovery API URI of the NRF holding the target profile (`nrf-disc-uri`). -/
  nrfDiscUri : Option String := none
  /-- Target UE GPSI for target PLMN resolution (`gpsi`). -/
  gpsi : Option String := none
  /-- Request target PLMN resolution (`target-nw-resolution`). -/
  targetNwResolution : Bool := false
  /-- Target UE SUPI for subscription-based routing (`supi`). -/
  supi : Option String := none
  /-- Routing indicator for AUSF/UDM routing (`routing-indicator`). -/
  routingIndicator : Option String := none
  /-- DNN, optionally carrying an Operator Identifier (`dnn`). -/
  dnn : Option String := none
  /-- Whether an SCP requests complete NF profiles including authorization data. -/
  requestCompleteProfile : Bool := false
  /-- Indirect communication with delegated discovery indicator (`ind-com-with-del-disc`). -/
  indComWithDelDisc : Bool := false
  /-- Indirect communication without delegated discovery indicator (`ind-com-wo-del-disc`). -/
  indComWoDelDisc : Bool := false
  /-- Maximum number of candidate NF profiles (`limit`). -/
  limit : Option Nat := none
  /-- Maximum response payload size (`max-payload-size`). -/
  maxPayloadSize : Option Nat := none
  /-- Extended maximum response payload size (`max-payload-size-ext`). -/
  maxPayloadSizeExt : Option Nat := none
  /-- Query parameter names present in the request that the NRF does not support. -/
  unsupportedParams : List String := []
  /-- Query parameter names that are critical to the consumer's service logic. -/
  keyParams : List String := []
  deriving DecidableEq, Repr

/-- Query to discover the NRF instances belonging to an NRF set. -/
@[req "REQ-29510-5.3.2.1-005"]
def nrfSetQuery (setId : String) : DiscoveryQuery :=
  { targetNfType := some "NRF", targetNfSetId := some setId }

/-- Follow-up query to retrieve NF profiles identified in `NFInstanceInfo` objects,
including `nrf-disc-uri` when addressed to a different NRF. -/
@[req "REQ-29510-5.3.2.2.2-022"]
def followUpQuery (targetIds : List String) (nrfDiscApiUri : Option String)
    (differentNrf : Bool) : DiscoveryQuery :=
  let uri := if differentNrf then nrfDiscApiUri else none
  match targetIds with
  | [single] => { targetNfInstanceId := some single, nrfDiscUri := uri }
  | ids => { targetNfInstanceIdList := some ids, nrfDiscUri := uri }

/-- A follow-up query addressed to a different NRF preserves `nrfDiscApiUri`. -/
theorem followUpQuery_preserves_nrf_uri (ids : List String) (uri : String) :
    (followUpQuery ids (some uri) true).nrfDiscUri = some uri := by
  unfold followUpQuery
  cases ids with
  | nil => rfl
  | cons a t => cases t <;> rfl

/-- Whether one profile satisfies every supported filter in a discovery query.
Unsupported query parameters listed in `unsupportedParams` are ignored. -/
@[req "REQ-29510-5.3.2.2.2-006" "REQ-29510-5.3.2.2.2-008"
  "REQ-29510-5.3.2.2.2-018"]
def DiscoveryQuery.matches (q : DiscoveryQuery) (p : NfProfile) : Bool :=
  q.targetNfType.all (· == p.nfType) &&
    q.targetNfInstanceId.all (· == p.nfInstanceId) &&
    q.targetNfInstanceIdList.all (fun ids => ids.contains p.nfInstanceId) &&
    q.targetNfSetId.all (fun sid => kvFind p.other "nfSetId" == some sid) &&
    q.serviceName.all p.nfServices.contains

/-- The authorization attributes of an NF profile (clause 6.2.6.2.3). -/
def authorizationAttributes : List String :=
  ["allowedPlmns", "allowedSnpns", "allowedNfTypes", "allowedNfDomains", "allowedNssais",
    "allowedRuleSet"]

/-- Project an NF profile for a discovery response. Generic fields, `customInfo`
(when present), and vendor-specific/other attributes are preserved. When
`includeComplete` is false, authorization attributes are stripped. -/
@[req "REQ-29510-5.3.2.2.2-018" "REQ-29510-5.3.2.2.2-019"
  "REQ-29510-5.3.2.2.2-020" "REQ-29510-5.3.2.2.2-021"]
def projectProfile (p : NfProfile) (includeComplete : Bool := true) : NfProfile :=
  if includeComplete then p
  else { p with other := p.other.filter (fun kv => !authorizationAttributes.contains kv.1) }

/-- Projection always preserves `customInfo` when available. -/
@[req "REQ-29510-5.3.2.2.2-020"]
theorem projectProfile_keeps_customInfo (p : NfProfile) (inc : Bool) :
    (projectProfile p inc).customInfo = p.customInfo := by
  unfold projectProfile
  split <;> rfl

/-- Full projection preserves every vendor-specific and other attribute unchanged. -/
@[req "REQ-29510-5.3.2.2.2-021"]
theorem projectProfile_keeps_other (p : NfProfile) :
    (projectProfile p true).other = p.other := rfl

/-- Registered NF profiles in NRF database order that satisfy a discovery query,
truncated by `q.limit` when supplied. -/
@[req "REQ-29510-5.3.2.2.2-008"]
def NrfState.discover (s : NrfState) (q : DiscoveryQuery) : List NfProfile :=
  let candidates :=
    (s.nfs.filter fun row =>
      row.2.profile.nfStatus == .registered && q.matches row.2.profile).map (·.2.profile)
  match q.limit with
  | none => candidates
  | some n => candidates.take n

/-- Every profile returned by an unlimited discovery query belongs to the NRF
state, is `REGISTERED`, and matches the query. -/
@[req "REQ-29510-5.3.2.2.2-008"]
theorem discover_sound (s : NrfState) (q : DiscoveryQuery) (p : NfProfile)
    (h : p ∈ s.discover { q with limit := none }) :
    p ∈ s.nfs.map (·.2.profile) ∧ p.nfStatus = .registered ∧ q.matches p = true := by
  simp only [NrfState.discover, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨row, ⟨hmem, hst, hm⟩, rfl⟩ := h
  exact ⟨List.mem_map.mpr ⟨row, hmem, rfl⟩, hst, hm⟩

/-- Every profile returned by a discovery query (with or without `limit`) belongs
to the NRF state, is `REGISTERED`, and matches the query. -/
theorem discover_limit_sound (s : NrfState) (q : DiscoveryQuery) (p : NfProfile)
    (h : p ∈ s.discover q) :
    p ∈ s.nfs.map (·.2.profile) ∧ p.nfStatus = .registered ∧ q.matches p = true := by
  have h' : p ∈ (s.nfs.filter fun row =>
      row.2.profile.nfStatus == .registered && q.matches row.2.profile).map (·.2.profile) := by
    unfold NrfState.discover at h
    cases hl : q.limit with
    | none => simpa [hl] using h
    | some n => exact List.mem_of_mem_take (by simpa [hl] using h)
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨row, ⟨hmem, hst, hm⟩, rfl⟩ := h'
  exact ⟨List.mem_map.mpr ⟨row, hmem, rfl⟩, hst, hm⟩

/-- Every `REGISTERED` matching profile in the NRF state is returned by an
unlimited discovery query. -/
@[req "REQ-29510-5.3.2.2.2-008"]
theorem discover_complete (s : NrfState) (q : DiscoveryQuery) (p : NfProfile)
    (h : p ∈ s.nfs.map (·.2.profile))
    (hs : p.nfStatus = .registered) (hm : q.matches p = true) :
    p ∈ s.discover { q with limit := none } := by
  simp only [List.mem_map] at h
  obtain ⟨row, hmem, rfl⟩ := h
  simp only [NrfState.discover, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq]
  exact ⟨row, ⟨hmem, hs, hm⟩, rfl⟩

/-- When `limit` is set, the number of returned profiles does not exceed it. -/
theorem discover_limit_length (s : NrfState) (q : DiscoveryQuery) (n : Nat)
    (h : q.limit = some n) :
    (s.discover q).length ≤ n := by
  simp [NrfState.discover, h]
  exact Nat.min_le_left _ _

/-- Discovering an NRF set returns only registered NRF instances carrying that
`nfSetId` in their profile. -/
@[req "REQ-29510-5.3.2.1-005"]
theorem discover_nrf_set (s : NrfState) (setId : String) (p : NfProfile)
    (h : p ∈ s.discover (nrfSetQuery setId)) :
    p.nfStatus = .registered ∧ p.nfType = "NRF" ∧
      kvFind p.other "nfSetId" = some setId := by
  have ⟨_, hst, hm⟩ := discover_limit_sound s (nrfSetQuery setId) p h
  simp only [DiscoveryQuery.matches, nrfSetQuery, Option.all_some, Option.all_none,
    Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hm
  exact ⟨hst, hm.1.symm, hm.2⟩

/-! ## BSF `serviceScenarioInd` filtering -/

/-- Minimal representation of a `BsfInfo` map entry. -/
structure BsfInfo where
  /-- Key in the `bsfInfoList` map. -/
  key : String
  /-- Optional `serviceScenarioInd` value. -/
  serviceScenarioInd : Option String := none
  deriving DecidableEq, Repr

/-- Filter a BSF profile's `BsfInfo` map entries so that, when the matched entry
carries a `serviceScenarioInd`, only entries with the same value are retained. -/
@[req "REQ-29510-5.3.2.2.2-028"]
def filterBsfInfoByScenario (entries : List BsfInfo) (matched : BsfInfo) : List BsfInfo :=
  match matched.serviceScenarioInd with
  | none => entries
  | some ind => entries.filter (fun b => b.serviceScenarioInd == some ind)

/-- When the matched `BsfInfo` carries a `serviceScenarioInd`, every retained entry
has that exact same `serviceScenarioInd`. -/
theorem filterBsfInfo_sound (entries : List BsfInfo) (matched b : BsfInfo) (ind : String)
    (hm : matched.serviceScenarioInd = some ind)
    (hb : b ∈ filterBsfInfoByScenario entries matched) :
    b.serviceScenarioInd = some ind := by
  simp only [filterBsfInfoByScenario, hm, List.mem_filter, beq_iff_eq] at hb
  exact hb.2

/-! ## Discovery result, caching, and reuse rules (clause 5.3.2.2.1) -/

/-- Summary entry returned in `nfInstanceList` when `Enh-NF-Discovery` is enabled. -/
structure NfInstanceInfo where
  /-- Target NF instance identifier. -/
  nfInstanceId : String
  /-- Target NF type. -/
  nfType : String
  /-- Discovery API URI of the NRF holding the full profile, when different. -/
  nrfDiscApiUri : Option String := none
  deriving DecidableEq, Repr

/-- Indirect communication mode selected by a home NRF in cross-PLMN discovery. -/
@[req "REQ-29510-5.3.2.2.3-016" "REQ-29510-5.3.2.2.3-019"
  "REQ-29510-5.3.2.2.3-021"]
inductive IndirectCommMode where
  /-- Return matching candidates with no indirect-communication request IE. -/
  | direct
  /-- Request indirect communication with delegated discovery (no profiles returned). -/
  | withDelegatedDisc
  /-- Request indirect communication without delegated discovery (profiles returned). -/
  | withoutDelegatedDisc
  deriving DecidableEq, Repr

/-- Body of a successful `200 OK` `NFDiscover` response (`SearchResult`). -/
@[req "REQ-29510-5.3.2.2.2-008" "REQ-29510-5.3.2.2.2-009"
  "REQ-29510-5.3.2.2.2-010" "REQ-29510-5.3.2.2.3-022"]
structure SearchResult where
  /-- Validity period, in seconds, during which the result may be cached. -/
  validityPeriod : Nat
  /-- Matching NF profiles returned in `nfInstances`, without authorization attributes. -/
  nfInstances : List NfProfile
  /-- Complete profiles, with the authorization attributes. Present only with the
  `Complete-Profile-Discovery` feature, `complete-profile=true` and an authorized requester;
  the empty list means absent. -/
  completeNfInstances : List NfProfile := []
  /-- Summary map returned in `nfInstanceList` when `Enh-NF-Discovery` is negotiated. -/
  nfInstanceList : List (String × NfInstanceInfo) := []
  /-- Reason supplied when no profile matched the filter criteria. -/
  noProfileMatchInfo : Option String := none
  /-- Unsupported query parameters ignored by the NRF. -/
  ignoredQueryParams : List String := []
  /-- Whether `indComWithDelDiscReq` is set to true. -/
  indComWithDelDiscReq : Bool := false
  /-- Whether `indComWoDelDiscReq` is set to true. -/
  indComWoDelDiscReq : Bool := false
  /-- Whether the indirect communication info applies to all NF types (`allNfTypesInd`). -/
  allNfTypesInd : Bool := false
  /-- Optional `scpApiRoot` of an SCP in the home PLMN. -/
  scpApiRoot : Option String := none
  deriving DecidableEq, Repr

/-- Whether all key query parameters required for the consumer's service logic
were supported (none appear in `ignoredQueryParams`). -/
@[req "REQ-29510-5.3.2.2.2-011"]
def SearchResult.keyParamsSupported (r : SearchResult) (q : DiscoveryQuery) : Bool :=
  q.keyParams.all (fun k => !r.ignoredQueryParams.contains k)

/-- A cached discovery result stored by an NF service consumer or SCP. -/
structure CachedResult where
  /-- Original query parameters used to populate this entry. -/
  query : DiscoveryQuery
  /-- Cached search result. -/
  result : SearchResult
  /-- Whether this entry expires strictly after the given timestamp (`now`). -/
  expiresAt : Nat
  /-- Whether the cached profiles are complete profiles with authorization data. -/
  isComplete : Bool := false
  deriving DecidableEq, Repr

/-- Operator policy controlling non-identical discovery cache reuse. -/
@[req "REQ-29510-5.3.2.2.1-005"]
structure CachePolicy where
  /-- Whether to allow reusing a cached entry when `newQ` extends `oldQ`. -/
  allowSupersetReuse : Bool := true
  /-- Whether to allow reusing a cached entry for unrelated queries. -/
  allowUnrelatedReuse : Bool := false
  deriving DecidableEq, Repr

/-- Outcome of evaluating the cache before issuing `NFDiscover`. -/
inductive CacheDecision where
  /-- Reuse the cached result directly (exact match and unexpired). -/
  | reuseExact
  /-- Reuse the cached profiles after applying the additional local filters. -/
  | reuseAndFilter
  /-- Do not reuse; send a fresh `NFDiscover` request to the NRF. -/
  | queryNrf
  deriving DecidableEq, Repr

/-- A later query keeps a parameter of an earlier one: the same value, if there was one. -/
def keeps {α : Type} [BEq α] (old new : Option α) : Bool := old.all fun v => new == some v

theorem keeps_some {α : Type} [BEq α] [LawfulBEq α] {old new : Option α} {v : α}
    (h : keeps old new = true) (ho : old = some v) : new = some v := by
  subst ho
  simpa [keeps] using h

/-- Whether `newQ` retains every query attribute of `oldQ` (possibly adding more). Every attribute
that can change the answer counts: one that `newQ` omits may have narrowed the cached result. -/
@[req "REQ-29510-5.3.2.2.1-003"]
def DiscoveryQuery.extends (newQ oldQ : DiscoveryQuery) : Bool :=
  keeps oldQ.targetNfType newQ.targetNfType &&
    keeps oldQ.targetNfInstanceId newQ.targetNfInstanceId &&
    keeps oldQ.targetNfInstanceIdList newQ.targetNfInstanceIdList &&
    keeps oldQ.targetNfSetId newQ.targetNfSetId &&
    keeps oldQ.serviceName newQ.serviceName &&
    (oldQ.targetPlmnList.isEmpty || newQ.targetPlmnList == oldQ.targetPlmnList) &&
    keeps oldQ.requesterNfType newQ.requesterNfType &&
    (oldQ.requesterFeatures.isEmpty || newQ.requesterFeatures == oldQ.requesterFeatures) &&
    keeps oldQ.nrfDiscUri newQ.nrfDiscUri &&
    keeps oldQ.gpsi newQ.gpsi &&
    (!oldQ.targetNwResolution || newQ.targetNwResolution) &&
    keeps oldQ.supi newQ.supi &&
    keeps oldQ.routingIndicator newQ.routingIndicator &&
    keeps oldQ.dnn newQ.dnn &&
    (!oldQ.requestCompleteProfile || newQ.requestCompleteProfile) &&
    (!oldQ.indComWithDelDisc || newQ.indComWithDelDisc) &&
    (!oldQ.indComWoDelDisc || newQ.indComWoDelDisc) &&
    keeps oldQ.limit newQ.limit &&
    keeps oldQ.maxPayloadSize newQ.maxPayloadSize &&
    keeps oldQ.maxPayloadSizeExt newQ.maxPayloadSizeExt

/-- A query that omits the DNN of the cached one does not extend it. -/
theorem extends_dnn (newQ oldQ : DiscoveryQuery) (d : String) (h : newQ.extends oldQ = true)
    (hd : oldQ.dnn = some d) : newQ.dnn = some d := by
  simp only [DiscoveryQuery.extends, Bool.and_eq_true] at h
  exact keeps_some h.1.1.1.1.1.1.2 hd

/-- Every profile that an extending query matches was matched by the query it extends, so filtering
the cached result loses no profile. -/
theorem matches_of_extends (newQ oldQ : DiscoveryQuery) (p : NfProfile)
    (h : newQ.extends oldQ = true) (hm : newQ.matches p = true) : oldQ.matches p = true := by
  simp only [DiscoveryQuery.extends, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩ := h
  simp only [DiscoveryQuery.matches, Bool.and_eq_true] at hm ⊢
  obtain ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩ := hm
  have carry : ∀ {α : Type} [BEq α] [LawfulBEq α] (old new : Option α) (f : α → Bool),
      keeps old new = true → new.all f = true → old.all f = true := by
    intro α _ _ old new f hk hn
    cases old with
    | none => rfl
    | some v =>
      rw [keeps_some hk rfl] at hn
      simpa using hn
  exact ⟨⟨⟨⟨carry _ _ _ h1 m1, carry _ _ _ h2 m2⟩, carry _ _ _ h3 m3⟩, carry _ _ _ h4 m4⟩,
    carry _ _ _ h5 m5⟩

/-- Without parameters every profile matches. -/
theorem matches_omitted (p : NfProfile) : ({} : DiscoveryQuery).matches p = true := rfl

/-- Decide whether a cached result may be reused before invoking `NFDiscover`. -/
@[req "REQ-29510-5.3.2.2.1-001" "REQ-29510-5.3.2.2.1-002"
  "REQ-29510-5.3.2.2.1-003" "REQ-29510-5.3.2.2.1-004"]
def considerCache (policy : CachePolicy) (cached : CachedResult) (newQ : DiscoveryQuery)
    (now : Nat) : CacheDecision :=
  if now > cached.expiresAt then .queryNrf
  else if newQ == cached.query then .reuseExact
  else if newQ.extends cached.query then
    if policy.allowSupersetReuse then .reuseAndFilter else .queryNrf
  else if policy.allowUnrelatedReuse then .reuseAndFilter
  else .queryNrf

/-- An unexpired cache entry with identical query parameters is reused directly. -/
@[req "REQ-29510-5.3.2.2.1-002"]
theorem considerCache_exact (policy : CachePolicy) (cached : CachedResult) (now : Nat)
    (h : now ≤ cached.expiresAt) :
    considerCache policy cached cached.query now = .reuseExact := by
  have hgt : ¬ (now > cached.expiresAt) := Nat.not_lt.mpr h
  simp [considerCache, hgt]

/-- An SCP reusing complete cached profiles for a different requester must confirm
that the requester is authorized by the profile's authorization predicate. -/
@[req "REQ-29510-5.3.2.2.1-006"]
def scpCheckCachedAuth (cached : CachedResult) (authorized : NfProfile → Bool) :
    List NfProfile :=
  if cached.isComplete then cached.result.completeNfInstances.filter authorized
  else cached.result.nfInstances

/-- Every profile served by an SCP from a complete cached discovery result satisfies
the authorization check. -/
theorem scp_cached_auth_required (cached : CachedResult) (authorized : NfProfile → Bool)
    (p : NfProfile) (hc : cached.isComplete = true)
    (hp : p ∈ scpCheckCachedAuth cached authorized) :
    authorized p = true := by
  simp only [scpCheckCachedAuth, hc, ↓reduceIte, List.mem_filter] at hp
  exact hp.2

/-! ## Subscription-based routing and inter-PLMN configuration -/

/-- Configuration for subscription-based routing toward partner PLMNs. -/
@[req "REQ-29510-5.3.2.2.2-023" "REQ-29510-5.3.2.2.2-024"
  "REQ-29510-5.3.2.2.3-010" "REQ-29510-5.3.2.2.3-011"]
structure PartnerRouteConfig where
  /-- Local PLMN identifier of this NRF. -/
  localPlmn : PlmnId
  /-- Routing indicators mapped to partner PLMN identifiers (for AUSF/UDM). -/
  routingIndicatorRoutes : List (String × PlmnId) := []
  /-- SUPI prefixes mapped to partner PLMN identifiers (for AUSF/UDM). -/
  supiPrefixRoutes : List (String × PlmnId) := []
  deriving DecidableEq, Repr

/-- Extract the Operator Identifier embedded at the end of a DNN formatted as
`<name>.mnc<MNC>.mcc<MCC>.gprs`. -/
@[req "REQ-29510-5.3.2.2.2-027"]
def dnnOperatorId (dnn : String) : Option PlmnId :=
  match dnn.splitOn "." |>.reverse with
  | "gprs" :: mcc :: mnc :: _ =>
    if mcc.startsWith "mcc" && mnc.startsWith "mnc" then
      some { mcc := (mcc.drop 3).toString, mnc := (mnc.drop 3).toString }
    else none
  | _ => none

/-- Determine whether a discovery query should be routed to a partner PLMN NRF for
AUSF/UDM or SMF subscription-based routing. -/
@[req "REQ-29510-5.3.2.2.2-025" "REQ-29510-5.3.2.2.2-027"
  "REQ-29510-5.3.2.2.3-012" "REQ-29510-5.3.2.2.3-014"]
def routeToPartnerPlmn (cfg : PartnerRouteConfig) (q : DiscoveryQuery) : Option PlmnId :=
  match q.targetNfType with
  | some "AUSF" | some "UDM" =>
    match q.routingIndicator.bind (kvFind cfg.routingIndicatorRoutes) with
    | some plmn => some plmn
    | none =>
      q.supi.bind fun supi =>
        (cfg.supiPrefixRoutes.find? (fun r => supi.startsWith r.1)).map (·.2)
  | some "SMF" =>
    match q.dnn.bind dnnOperatorId with
    | some oi => if oi != cfg.localPlmn then some oi else none
    | none => none
  | _ => none

/-- Inter-PLMN routing configuration of a serving NRF. -/
@[req "REQ-29510-5.3.2.2.3-004" "REQ-29510-5.3.2.2.3-005"]
structure InterPlmnConfig where
  /-- Whether TLS protection relies on a telescopic FQDN for the home NRF. -/
  useTelescopicFqdn : Bool := false
  /-- Telescopic FQDN of the home NRF when `useTelescopicFqdn` is true. -/
  telescopicFqdn : Option String := none
  /-- SEPP (or SCP) FQDN used with `3gpp-Sbi-Target-apiRoot` otherwise. -/
  seppOrScpFqdn : Option String := none
  /-- Whether OAuth2 access tokens are required toward the home NRF. -/
  oauth2Required : Bool := false
  /-- Whether this NRF supports forwarding ignored unsupported query parameters. -/
  supportsIgnoredParams : Bool := true
  /-- Whether this NRF supports indirect communication with delegated discovery. -/
  supportsIndComWithDel : Bool := false
  /-- Whether this NRF supports indirect communication without delegated discovery. -/
  supportsIndComWoDel : Bool := false
  /-- Maximum `limit` this NRF can cache/process. -/
  maxLimit : Option Nat := none
  /-- Maximum payload size this NRF can cache/process. -/
  maxPayloadSize : Option Nat := none
  /-- Extended maximum payload size this NRF can cache/process. -/
  maxPayloadSizeExt : Option Nat := none
  /-- Result-format features supported by this NRF. -/
  supportedResultFeatures : List String := []
  deriving DecidableEq, Repr

/-- Whether the serving NRF has the required FQDN configured for its TLS mode. -/
@[req "REQ-29510-5.3.2.2.3-004" "REQ-29510-5.3.2.2.3-005"]
def InterPlmnConfig.configured (c : InterPlmnConfig) : Bool :=
  if c.useTelescopicFqdn then c.telescopicFqdn.isSome else c.seppOrScpFqdn.isSome

/-- Attribute keys considered IP addresses in `NfProfile.other`. -/
def isIpAddrKey (k : String) : Bool :=
  k == "ipv4Addresses" || k == "ipv6Prefixes" || k == "ipAddress"

/-- Remove IP-address attributes from an NF profile before returning it across PLMNs. -/
@[req "REQ-29510-5.3.2.2.3-007"]
def stripIpAddresses (p : NfProfile) : NfProfile :=
  { p with other := p.other.filter (fun kv => !isIpAddrKey kv.1) }

/-- Simplify and sanitize an NF profile returned by a home NRF to a serving PLMN.
Always strips IP addresses; optionally drops non-essential attributes such as
`supiRanges` and `taiList`. -/
@[req "REQ-29510-5.3.2.2.3-006" "REQ-29510-5.3.2.2.3-007"]
def sanitizeForInterPlmn (p : NfProfile) (simplify : Bool := false) : NfProfile :=
  let noIp := stripIpAddresses p
  if simplify then
    { noIp with
      other := noIp.other.filter (fun kv => kv.1 != "supiRanges" && kv.1 != "taiList") }
  else noIp

/-- No IP-address attribute remains in a profile sanitized for another PLMN. -/
@[req "REQ-29510-5.3.2.2.3-007"]
theorem interPlmn_no_ip_addresses (p : NfProfile) (simplify : Bool) (k v : String)
    (h : (k, v) ∈ (sanitizeForInterPlmn p simplify).other) :
    isIpAddrKey k = false := by
  unfold sanitizeForInterPlmn stripIpAddresses at h
  cases simplify with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, Bool.not_eq_true'] at h
    exact h.2
  | true =>
    simp only [↓reduceIte, List.mem_filter, Bool.not_eq_true'] at h
    exact h.1.2

/-- Forward ignored unsupported query parameters only when supported by the serving NRF. -/
@[req "REQ-29510-5.3.2.2.3-009"]
def forwardIgnoredParams (cfg : InterPlmnConfig) (params : List String) : List String :=
  if cfg.supportsIgnoredParams then params else []

/-- Forward indirect communication indicators from an SCP query according to the
serving NRF's supported capabilities. -/
@[req "REQ-29510-5.3.2.2.3-015"]
def forwardInterPlmnQuery (cfg : InterPlmnConfig) (q : DiscoveryQuery) : DiscoveryQuery :=
  { q with
    indComWithDelDisc := q.indComWithDelDisc && cfg.supportsIndComWithDel
    indComWoDelDisc := q.indComWoDelDisc && cfg.supportsIndComWoDel }

/-- Lower an optional cap by the serving NRF's own limit. -/
def capOpt (req cap : Option Nat) : Option Nat :=
  match req, cap with
  | some r, some c => some (Nat.min r c)
  | some r, none => some r
  | none, some c => some c
  | none, none => none

/-- Adjust query parameters before forwarding to the home NRF when the serving NRF
supports caching of inter-PLMN indirect-communication responses. -/
@[req "REQ-29510-5.3.2.2.3-024" "REQ-29510-5.3.2.2.3-025"
  "REQ-29510-5.3.2.2.3-026"]
def adjustQueryForCache (cfg : InterPlmnConfig) (q : DiscoveryQuery) : DiscoveryQuery :=
  { q with
    limit := capOpt q.limit cfg.maxLimit
    maxPayloadSize := capOpt q.maxPayloadSize cfg.maxPayloadSize
    maxPayloadSizeExt := capOpt q.maxPayloadSizeExt cfg.maxPayloadSizeExt
    requesterFeatures := q.requesterFeatures.filter cfg.supportedResultFeatures.contains }

/-- Adjusted `limit`, `maxPayloadSize`, and `maxPayloadSizeExt` never exceed the
serving NRF's configured caps. -/
theorem adjustQueryForCache_limits_le (cfg : InterPlmnConfig) (q : DiscoveryQuery)
    (l m e : Nat)
    (hl : cfg.maxLimit = some l) (hm : cfg.maxPayloadSize = some m)
    (he : cfg.maxPayloadSizeExt = some e) :
    (∀ v, (adjustQueryForCache cfg q).limit = some v → v ≤ l) ∧
    (∀ v, (adjustQueryForCache cfg q).maxPayloadSize = some v → v ≤ m) ∧
    (∀ v, (adjustQueryForCache cfg q).maxPayloadSizeExt = some v → v ≤ e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [adjustQueryForCache, capOpt, hl] at hv
    cases hq : q.limit with
    | none => rw [hq] at hv; simp at hv; omega
    | some r => rw [hq] at hv; simp at hv; rw [← hv]; exact Nat.min_le_right _ _
  · intro v hv
    simp only [adjustQueryForCache, capOpt, hm] at hv
    cases hq : q.maxPayloadSize with
    | none => rw [hq] at hv; simp at hv; omega
    | some r => rw [hq] at hv; simp at hv; rw [← hv]; exact Nat.min_le_right _ _
  · intro v hv
    simp only [adjustQueryForCache, capOpt, he] at hv
    cases hq : q.maxPayloadSizeExt with
    | none => rw [hq] at hv; simp at hv; omega
    | some r => rw [hq] at hv; simp at hv; rw [← hv]; exact Nat.min_le_right _ _

/-- Any feature bit kept by `adjustQueryForCache` is supported by the serving NRF. -/
theorem adjustQueryForCache_clears_unsupported (cfg : InterPlmnConfig) (q : DiscoveryQuery)
    (f : String) (h : f ∈ (adjustQueryForCache cfg q).requesterFeatures) :
    f ∈ cfg.supportedResultFeatures := by
  simp only [adjustQueryForCache, List.mem_filter, List.contains_eq_mem,
    decide_eq_true_eq] at h
  exact h.2

/-- Build the inter-PLMN `SearchResult` according to the selected indirect
communication mode, stripping IP addresses and authorization attributes from every returned
profile. -/
@[req "REQ-29510-5.3.2.2.3-008" "REQ-29510-5.3.2.2.3-016"
  "REQ-29510-5.3.2.2.3-022"]
def buildInterPlmnResult (validityPeriod : Nat) (profiles : List NfProfile)
    (mode : IndirectCommMode) (ignoredParams : List String := [])
    (simplify : Bool := false) (allNfTypes : Bool := false)
    (scpApiRoot : Option String := none) : SearchResult :=
  let sanitized := profiles.map (fun p => sanitizeForInterPlmn (projectProfile p false) simplify)
  match mode with
  | .direct =>
    { validityPeriod, nfInstances := sanitized, ignoredQueryParams := ignoredParams }
  | .withDelegatedDisc =>
    { validityPeriod, nfInstances := [], nfInstanceList := [],
      ignoredQueryParams := ignoredParams,
      indComWithDelDiscReq := true, allNfTypesInd := allNfTypes,
      scpApiRoot }
  | .withoutDelegatedDisc =>
    { validityPeriod, nfInstances := sanitized,
      ignoredQueryParams := ignoredParams,
      indComWoDelDiscReq := true, allNfTypesInd := allNfTypes,
      scpApiRoot }

/-! ## Intermediate NRF routing (clauses 5.3.2.2.4 and 5.3.2.2.5) -/

/-- Provenance of a next-hop NRF entry stored at an intermediate NRF. -/
@[req "REQ-29510-5.3.2.2.4-003" "REQ-29510-5.3.2.2.4-004"
  "REQ-29510-5.3.2.2.4-005"]
inductive NextHopSource where
  /-- Locally preconfigured at the intermediate NRF. -/
  | preconfigured
  /-- Dynamically registered by another NRF. -/
  | registered
  deriving DecidableEq, Repr

/-- Routing entry mapping a SUPI prefix to a next-hop NRF URI. -/
structure NextHopEntry where
  /-- SUPI prefix matched against `DiscoveryQuery.supi`. -/
  supiPrefix : String
  /-- Target NRF base URI (e.g. `"https://nrf3.example"`). -/
  targetNrfUri : String
  /-- Source of this routing entry. -/
  source : NextHopSource := .preconfigured
  deriving DecidableEq, Repr

/-- Resolve the next-hop NRF URI for a query based on locally stored entries. -/
def findNextHop (table : List NextHopEntry) (q : DiscoveryQuery) : Option String :=
  q.supi.bind fun supi =>
    (table.find? (fun e => supi.startsWith e.supiPrefix)).map (·.targetNrfUri)

/-! ## SCP Domain Routing Information (clauses 5.3.2.3 to 5.3.2.6) -/

/-- SCP domain routing table: each SCP domain maps to its interconnected domains. -/
abbrev ScpRoutingInfo := List (String × List String)

/-- Aggregate local SCP domain routing information received from multiple NRFs. -/
@[req "REQ-29510-5.3.2.3-004"]
def aggregateScpRoutingInfo (tables : List ScpRoutingInfo) : ScpRoutingInfo :=
  tables.foldl (fun acc tbl =>
    tbl.foldl (fun m (dom, peers) =>
      match kvFind m dom with
      | none => kvSet m dom peers
      | some existing =>
        let merged := existing ++ peers.filter (fun p => !existing.contains p)
        kvSet m dom merged) acc) []

/-- Request payload for `SCPDomainRoutingInfoSubscribe`. -/
@[req "REQ-29510-5.3.2.4-002" "REQ-29510-5.3.2.4-003"]
structure ScpRoutingSubRequest where
  /-- Callback URI on the consumer where notifications are sent. -/
  callbackUri : String
  /-- Whether to subscribe only to changes of local SCP domain routing information. -/
  localInd : Bool := false
  deriving DecidableEq, Repr

/-- Stored subscription for SCP domain routing information changes. -/
@[req "REQ-29510-5.3.2.4-005"]
structure ScpRoutingSubscription where
  /-- Unique subscription identifier. -/
  subId : String
  /-- Callback URI on the consumer. -/
  callbackUri : String
  /-- Whether this subscription tracks local changes only. -/
  localInd : Bool := false
  /-- Validity time determined by the NRF after which the subscription expires. -/
  validityTime : Nat
  deriving DecidableEq, Repr

/-- Notification body sent via `SCPDomainRoutingInfoNotify`. -/
@[req "REQ-29510-5.3.2.5-002" "REQ-29510-5.3.2.5-003"]
structure ScpRoutingNotification where
  /-- Callback URI of the subscribed consumer. -/
  callbackUri : String
  /-- Updated SCP domain routing information (empty when no SCP domain is registered). -/
  routingInfo : ScpRoutingInfo
  /-- Set to true when notifying about local SCP domain routing information changes. -/
  localInd : Bool := false
  deriving DecidableEq, Repr

/-- Request payload for `SCPDomainRoutingInfoUnsubscribe`. -/
@[req "REQ-29510-5.3.2.6-002"]
structure ScpRoutingUnsubRequest where
  /-- Target subscription identifier from the `Location` header. -/
  subId : String
  /-- Whether the DELETE request body is empty. -/
  bodyEmpty : Bool := true
  deriving DecidableEq, Repr

/-- Build the `SCPDomainRoutingInfoNotify` POST message for a subscription. -/
@[req "REQ-29510-5.3.2.5-001" "REQ-29510-5.3.2.5-002"
  "REQ-29510-5.3.2.5-003"]
def buildScpRoutingNotify (sub : ScpRoutingSubscription)
    (info : ScpRoutingInfo) : ScpRoutingNotification :=
  { callbackUri := sub.callbackUri, routingInfo := info, localInd := sub.localInd }

/-- Extended discovery state reusing `NrfState` from `Management.lean`. -/
structure DiscState where
  /-- Base NRF management state holding registered NF profiles and config. -/
  nrf : NrfState := {}
  /-- Default validity period (seconds) returned in `SearchResult`. -/
  validityPeriod : Nat := 300
  /-- Whether unauthorized complete-profile requests are rejected (`403`) rather than
  served without complete-profile attributes. -/
  rejectUnauthorizedComplete : Bool := false
  /-- Whether this NRF supports the `Complete-Profile-Discovery` feature. -/
  completeProfileDiscovery : Bool := true
  /-- Allowed target NF types for discovery; `none` permits all types. -/
  allowedNfTypes : Option (List String) := none
  /-- Next-hop routing entries for intermediate redirecting/forwarding NRFs. -/
  nextHops : List NextHopEntry := []
  /-- Inter-PLMN configuration when acting as a serving NRF. -/
  interPlmn : InterPlmnConfig := {}
  /-- Local SCP domain routing information managed by this NRF. -/
  localScpRouting : ScpRoutingInfo := []
  /-- Peer NRFs' local SCP domain routing information used for aggregation. -/
  peerScpRoutings : List ScpRoutingInfo := []
  /-- Active SCP domain routing info subscriptions. -/
  scpSubs : List (String × ScpRoutingSubscription) := []
  /-- Monotonic counter for allocating subscription identifiers. -/
  nextSubId : Nat := 1
  /-- Validity duration (seconds) granted to new SCP routing subscriptions. -/
  subValidity : Nat := 3600
  /-- Map from GPSI to resolved target PLMN identifier (TS 23.540 abstraction). -/
  gpsiPlmnMap : List (String × PlmnId) := []
  deriving DecidableEq, Repr

/-- Response body variants for `Nnrf_NFDiscovery` operations. -/
inductive DiscBody where
  | empty
  | searchResult (r : SearchResult)
  | scpRouting (info : ScpRoutingInfo)
  | scpSub (sub : ScpRoutingSubscription)
  | problem (cause : Option String) (detail : String := "")
  deriving DecidableEq, Repr

/-- HTTP-level response for `Nnrf_NFDiscovery` operations. -/
structure DiscResponse where
  code : Nat
  body : DiscBody := .empty
  location : Option String := none
  deriving DecidableEq, Repr

/-- Build a discovery ProblemDetails response. -/
def discProblem (code : Nat) (cause : Option String) (detail : String := "") : DiscResponse :=
  { code, body := .problem cause detail }

/-- Discovery service requests covering clauses 5.3.2.2 to 5.3.2.6. -/
inductive DiscRequest where
  /-- `GET /nnrf-disc/v1/nf-instances` in the same PLMN. -/
  | nfDiscover (query : DiscoveryQuery)
      (invalidQuery : Bool := false)
      (tlsClientValid : Bool := true)
      (authorizedComplete : Bool := true)
  /-- `GET /nnrf-disc/v1/nf-instances` across PLMNs. -/
  | interPlmnDiscover (query : DiscoveryQuery)
      (hasAccessToken : Bool := true)
      (mode : IndirectCommMode := .direct)
      (simplify : Bool := false)
  /-- Intermediate redirecting NRF handling (`307 Temporary Redirect`). -/
  | intermediateRedirect (query : DiscoveryQuery)
  /-- Intermediate forwarding NRF handling. -/
  | intermediateForward (query : DiscoveryQuery)
  /-- Discovery with resolution of the target PLMN from GPSI. -/
  | targetPlmnResolution (query : DiscoveryQuery)
  /-- `GET /nnrf-disc/v1/scp-domain-routing-info` (global or `local=true`). -/
  | scpRoutingGet (localOnly : Bool := false)
  /-- `POST /nnrf-disc/v1/scp-domain-routing-info-subs`. -/
  | scpRoutingSubscribe (req : ScpRoutingSubRequest) (now : Nat := 0)
  /-- `DELETE /nnrf-disc/v1/scp-domain-routing-info-subs/{subId}`. -/
  | scpRoutingUnsubscribe (req : ScpRoutingUnsubRequest)
  deriving DecidableEq, Repr

/-! ## Service operation handlers -/

/-- Execute same-PLMN `NFDiscover` (`GET nf-instances`). -/
@[req "REQ-29510-5.3.2.2.2-004" "REQ-29510-5.3.2.2.2-007"
  "REQ-29510-5.3.2.2.2-009" "REQ-29510-5.3.2.2.2-010"]
def doNfDiscover (st : DiscState) (q : DiscoveryQuery)
    (invalidQuery : Bool := false) (tlsClientValid : Bool := true)
    (authorizedComplete : Bool := true) : DiscResponse :=
  if !tlsClientValid then
    discProblem 400 (some "INVALID_CLIENT")
  else if invalidQuery then
    discProblem 400 (some "INVALID_QUERY_PARAM")
  else
    let typeAllowed := match st.allowedNfTypes, q.targetNfType with
      | some allowed, some t => allowed.contains t
      | _, _ => true
    if !typeAllowed then
      discProblem 403 none
    else if q.requestCompleteProfile && !authorizedComplete && st.rejectUnauthorizedComplete then
      discProblem 403 none
    else
      let found := st.nrf.discover q
      let profiles := found.map (fun p => projectProfile p false)
      let complete :=
        if st.completeProfileDiscovery && q.requestCompleteProfile && authorizedComplete then
          found.map (fun p => projectProfile p true)
        else []
      let infos :=
        if q.requesterFeatures.contains "Enh-NF-Discovery" then
          profiles.map (fun p => (p.nfInstanceId, { nfInstanceId := p.nfInstanceId, nfType := p.nfType }))
        else []
      let noMatch := if profiles.isEmpty then some "QUERY_PARAMS_COMBINATION_NO_MATCH" else none
      { code := 200
        body := .searchResult
          { validityPeriod := st.validityPeriod
            nfInstances := profiles
            completeNfInstances := complete
            nfInstanceList := infos
            noProfileMatchInfo := noMatch
            ignoredQueryParams := q.unsupportedParams } }

/-- Failed TLS client-certificate verification always produces `400 INVALID_CLIENT`. -/
@[req "REQ-29510-5.3.2.2.2-015"]
theorem discover_invalid_client (st : DiscState) (q : DiscoveryQuery)
    (inv auth : Bool) :
    doNfDiscover st q inv false auth = discProblem 400 (some "INVALID_CLIENT") := by
  simp [doNfDiscover]

/-- A profile projected without authorization data carries no authorization attribute. -/
theorem projectProfile_no_authorization (p : NfProfile) (k v : String)
    (h : (k, v) ∈ (projectProfile p false).other) : k ∉ authorizationAttributes := by
  simp only [projectProfile, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
    Bool.not_eq_true'] at h
  intro hk
  have := List.contains_iff_mem.mpr hk
  simp_all

/-- The profiles of `nfInstances` never carry authorization attributes, whoever asks. -/
@[req "REQ-29510-6.2.6.2.2-004" "REQ-29510-5.3.2.2.2-005"]
theorem discover_nfInstances_no_authorization (st : DiscState) (q : DiscoveryQuery)
    (inv tls auth : Bool) (r : SearchResult)
    (h : (doNfDiscover st q inv tls auth).body = .searchResult r) :
    ∀ p ∈ r.nfInstances, ∀ k v, (k, v) ∈ p.other → k ∉ authorizationAttributes := by
  unfold doNfDiscover at h
  dsimp only at h
  repeat' split at h
  all_goals simp only [discProblem, DiscBody.searchResult.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals
    intro p hp k v hkv
    obtain ⟨p', _, rfl⟩ := List.mem_map.mp hp
    exact projectProfile_no_authorization p' k v hkv

/-- Complete profiles are returned only with the feature, on request and to an authorized
requester. -/
@[req "REQ-29510-6.2.6.2.2-005" "REQ-29510-6.2.6.2.2-006" "REQ-29510-5.3.2.2.2-004"]
theorem discover_complete_profiles_gated (st : DiscState) (q : DiscoveryQuery)
    (inv tls auth : Bool) (r : SearchResult)
    (h : (doNfDiscover st q inv tls auth).body = .searchResult r)
    (hc : r.completeNfInstances ≠ []) :
    st.completeProfileDiscovery = true ∧ q.requestCompleteProfile = true ∧ auth = true := by
  unfold doNfDiscover at h
  dsimp only at h
  repeat' split at h
  all_goals simp only [discProblem, DiscBody.searchResult.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals dsimp only at hc ⊢
  all_goals first
    | exact absurd rfl hc
    | simp_all

/-- Execute inter-PLMN `NFDiscover` with `target-plmn-list`, OAuth2 check, and
IP-address stripping. -/
@[req "REQ-29510-5.3.2.2.3-001" "REQ-29510-5.3.2.2.3-003"
  "REQ-29510-5.3.2.2.3-007" "REQ-29510-5.3.2.2.3-009"]
def doInterPlmnDiscover (st : DiscState) (q : DiscoveryQuery)
    (hasAccessToken : Bool := true) (mode : IndirectCommMode := .direct)
    (simplify : Bool := false) : DiscResponse :=
  if q.targetPlmnList.isEmpty then
    discProblem 400 (some "MANDATORY_QUERY_PARAM_MISSING")
  else if st.interPlmn.oauth2Required && !hasAccessToken then
    discProblem 401 none
  else
    let fwdQ := adjustQueryForCache st.interPlmn (forwardInterPlmnQuery st.interPlmn q)
    let matched := st.nrf.discover fwdQ
    let ignored := forwardIgnoredParams st.interPlmn q.unsupportedParams
    { code := 200
      body := .searchResult (buildInterPlmnResult st.validityPeriod matched mode ignored simplify) }

/-- Handle discovery at an intermediate redirecting NRF: `307 Temporary Redirect`
with a `Location` header pointing to the next-hop NRF, or `404` when unknown. -/
@[req "REQ-29510-5.3.2.2.4-001" "REQ-29510-5.3.2.2.4-002"
  "REQ-29510-5.3.2.2.4-006"]
def doIntermediateRedirect (st : DiscState) (q : DiscoveryQuery) : DiscResponse :=
  match findNextHop st.nextHops q with
  | some uri => { code := 307, location := some uri }
  | none => discProblem 404 none

/-- When a next-hop NRF exists, redirection returns `307` with that URI in `Location`. -/
@[req "REQ-29510-5.3.2.2.4-002" "REQ-29510-5.3.2.2.4-006"]
theorem intermediate_redirect_307 (st : DiscState) (q : DiscoveryQuery) (uri : String)
    (h : findNextHop st.nextHops q = some uri) :
    doIntermediateRedirect st q = { code := 307, location := some uri } := by
  simp [doIntermediateRedirect, h]

/-- Handle discovery at an intermediate forwarding NRF: identifies the next-hop NRF
and returns the URI to forward to (or `404` if no route exists). -/
@[req "REQ-29510-5.3.2.2.5-001" "REQ-29510-5.3.2.2.5-002"
  "REQ-29510-5.3.2.2.5-003"]
def doIntermediateForward (st : DiscState) (q : DiscoveryQuery) :
    Option String × DiscResponse :=
  match findNextHop st.nextHops q with
  | some uri => (some uri, doNfDiscover st q)
  | none => (none, discProblem 404 none)

/-- A forwarding NRF selects the matching next-hop NRF URI when present. -/
theorem intermediate_forward_route (st : DiscState) (q : DiscoveryQuery) (uri : String)
    (h : findNextHop st.nextHops q = some uri) :
    (doIntermediateForward st q).1 = some uri := by
  simp [doIntermediateForward, h]

/-- Whether a query requires target PLMN resolution via GPSI. -/
@[req "REQ-29510-5.3.2.2.6-001"]
def needsTargetPlmnResolution (q : DiscoveryQuery) : Bool :=
  q.targetNwResolution && q.gpsi.isSome

/-- Resolve the target PLMN from `gpsi` when `target-nw-resolution` is true and
execute inter-PLMN discovery toward the resolved PLMN. -/
@[req "REQ-29510-5.3.2.2.6-001"]
def doTargetPlmnResolution (st : DiscState) (q : DiscoveryQuery) : DiscResponse :=
  if !q.targetNwResolution then
    discProblem 400 (some "MANDATORY_QUERY_PARAM_MISSING")
  else match q.gpsi.bind (kvFind st.gpsiPlmnMap) with
  | none => discProblem 404 none
  | some targetPlmn =>
    doInterPlmnDiscover st { q with targetPlmnList := [targetPlmn] }

/-- Execute `SCPDomainRoutingInfoGet` (`GET scp-domain-routing-info`). -/
@[req "REQ-29510-5.3.2.3-002" "REQ-29510-5.3.2.3-006"]
def doScpRoutingGet (st : DiscState) (localOnly : Bool := false) : DiscResponse :=
  let info :=
    if localOnly then st.localScpRouting
    else aggregateScpRoutingInfo (st.localScpRouting :: st.peerScpRoutings)
  { code := 200, body := .scpRouting info }

/-- The `Location` URI of an SCP domain routing information subscription. -/
def scpSubLocation (subId : String) : String :=
  "/nnrf-disc/v1/scp-domain-routing-info-subs/" ++ subId

/-- Whether an SCP routing subscription is still valid at timestamp `now`. -/
def isSubscriptionValid (sub : ScpRoutingSubscription) (now : Nat) : Bool :=
  now ≤ sub.validityTime

/-- Execute `SCPDomainRoutingInfoSubscribe`. -/
@[req "REQ-29510-5.3.2.4-004" "REQ-29510-5.3.2.4-005"]
def doScpRoutingSubscribe (st : DiscState) (req : ScpRoutingSubRequest)
    (now : Nat := 0) : DiscState × DiscResponse :=
  if req.callbackUri.isEmpty then
    (st, discProblem 400 (some "MANDATORY_IE_INCORRECT"))
  else
    let subId := "sub-" ++ toString st.nextSubId
    let sub : ScpRoutingSubscription :=
      { subId, callbackUri := req.callbackUri, localInd := req.localInd,
        validityTime := now + st.subValidity }
    let st' := { st with
      scpSubs := kvSet st.scpSubs subId sub
      nextSubId := st.nextSubId + 1 }
    (st', { code := 201, body := .scpSub sub, location := some (scpSubLocation subId) })

/-- Handle the consumer response to an `SCPDomainRoutingInfoNotify` POST. -/
@[req "REQ-29510-5.3.2.5-004" "REQ-29510-5.3.2.5-005"]
def handleScpRoutingNotifyResponse (code : Nat) : Bool :=
  code == 204

/-- Execute `SCPDomainRoutingInfoUnsubscribe`. -/
@[req "REQ-29510-5.3.2.6-003" "REQ-29510-5.3.2.6-004"]
def doScpRoutingUnsubscribe (st : DiscState) (req : ScpRoutingUnsubRequest) :
    DiscState × DiscResponse :=
  if !req.bodyEmpty then
    (st, discProblem 400 (some "INVALID_MSG_FORMAT"))
  else match kvFind st.scpSubs req.subId with
  | none => (st, discProblem 404 (some "SUBSCRIPTION_NOT_FOUND"))
  | some _ =>
    ({ st with scpSubs := kvErase st.scpSubs req.subId },
     { code := 204, body := .empty })

/-- Unified step function for `Nnrf_NFDiscovery`. Redirection (`307`) and internal
errors (`500`) from `st.nrf.cfg` apply uniformly to every operation. -/
@[req "REQ-29510-5.3.2.2.2-016" "REQ-29510-5.3.2.2.2-017"]
def discStep (st : DiscState) (r : DiscRequest) : DiscState × DiscResponse :=
  match st.nrf.cfg.redirectTo with
  | some uri => (st, { code := 307, location := some uri })
  | none =>
    if st.nrf.cfg.internalError then (st, discProblem 500 (some "SYSTEM_FAILURE"))
    else match r with
    | .nfDiscover q inv tls auth => (st, doNfDiscover st q inv tls auth)
    | .interPlmnDiscover q tok mode simp => (st, doInterPlmnDiscover st q tok mode simp)
    | .intermediateRedirect q => (st, doIntermediateRedirect st q)
    | .intermediateForward q => (st, (doIntermediateForward st q).2)
    | .targetPlmnResolution q => (st, doTargetPlmnResolution st q)
    | .scpRoutingGet loc => (st, doScpRoutingGet st loc)
    | .scpRoutingSubscribe req now => doScpRoutingSubscribe st req now
    | .scpRoutingUnsubscribe req => doScpRoutingUnsubscribe st req

/-- Redirection leaves state unchanged and returns `307` with a `Location` header. -/
theorem discStep_redirect (st : DiscState) (r : DiscRequest) (uri : String)
    (h : st.nrf.cfg.redirectTo = some uri) :
    discStep st r = (st, { code := 307, location := some uri }) := by
  simp [discStep, h]

/-- Internal errors leave state unchanged and return `500` with ProblemDetails. -/
theorem discStep_internal_error (st : DiscState) (r : DiscRequest)
    (h1 : st.nrf.cfg.redirectTo = none) (h2 : st.nrf.cfg.internalError = true) :
    discStep st r = (st, discProblem 500 (some "SYSTEM_FAILURE")) := by
  simp [discStep, h1, h2]

/-- Subscribing and immediately unsubscribing removes the subscription. -/
theorem scpRouting_subscribe_unsubscribe (st : DiscState) (req : ScpRoutingSubRequest)
    (now : Nat) (h : req.callbackUri.isEmpty = false) :
    let (st1, resp) := doScpRoutingSubscribe st req now
    match resp.body with
    | .scpSub sub =>
      let (st2, resp2) := doScpRoutingUnsubscribe st1 { subId := sub.subId }
      resp2 = { code := 204, body := .empty } ∧ kvFind st2.scpSubs sub.subId = none
    | _ => True := by
  simp only [doScpRoutingSubscribe, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    doScpRoutingUnsubscribe, kvFind_set, kvFind_erase, and_self]

/-! ## Request metadata and per-sub-clause theorems -/

/-- HTTP method corresponding to a discovery service request. -/
@[req "REQ-29510-5.3.2.2.2-001" "REQ-29510-5.3.2.3-001"
  "REQ-29510-5.3.2.4-001" "REQ-29510-5.3.2.6-001"]
def discRequestMethod : DiscRequest → String
  | .nfDiscover _ _ _ _ | .interPlmnDiscover _ _ _ _
  | .intermediateRedirect _ | .intermediateForward _
  | .targetPlmnResolution _ | .scpRoutingGet _ => "GET"
  | .scpRoutingSubscribe _ _ => "POST"
  | .scpRoutingUnsubscribe _ => "DELETE"

/-- Target resource URI path for a discovery service request. -/
@[req "REQ-29510-5.3.2.3-005" "REQ-29510-5.3.2.6-002"]
def discRequestUri : DiscRequest → String
  | .nfDiscover _ _ _ _ | .interPlmnDiscover _ _ _ _
  | .intermediateRedirect _ | .intermediateForward _
  | .targetPlmnResolution _ => "/nnrf-disc/v1/nf-instances"
  | .scpRoutingGet true => "/nnrf-disc/v1/scp-domain-routing-info?local=true"
  | .scpRoutingGet false => "/nnrf-disc/v1/scp-domain-routing-info"
  | .scpRoutingSubscribe _ _ => "/nnrf-disc/v1/scp-domain-routing-info-subs"
  | .scpRoutingUnsubscribe req => scpSubLocation req.subId

/-- Provenance of routing entries used by an intermediate forwarding NRF (clause 5.3.2.2.5). -/
@[req "REQ-29510-5.3.2.2.5-004" "REQ-29510-5.3.2.2.5-005" "REQ-29510-5.3.2.2.5-006"]
def isForwardNextHopValid (e : NextHopEntry) : Bool :=
  match e.source with
  | .preconfigured | .registered => !e.targetNrfUri.isEmpty

/-- Partner route configuration supports SMF discovery in addition to AUSF/UDM. -/
@[req "REQ-29510-5.3.2.2.2-026" "REQ-29510-5.3.2.2.3-013"]
theorem routeToPartnerPlmn_smf_foreign_oi (cfg : PartnerRouteConfig) (dnn : String)
    (oi : PlmnId) (hdoi : dnnOperatorId dnn = some oi) (hne : oi ≠ cfg.localPlmn) :
    routeToPartnerPlmn cfg { targetNfType := some "SMF", dnn := some dnn } = some oi := by
  simp [routeToPartnerPlmn, hdoi, hne]

/-- Operator policy controls reuse of cached results when queries are not identical. -/
@[req "REQ-29510-5.3.2.2.1-005"]
theorem considerCache_superset_denied_by_policy (policy : CachePolicy) (cached : CachedResult)
    (newQ : DiscoveryQuery) (now : Nat)
    (hunexp : now ≤ cached.expiresAt) (hne : newQ ≠ cached.query)
    (hext : newQ.extends cached.query = true) (hpol : policy.allowSupersetReuse = false) :
    considerCache policy cached newQ now = .queryNrf := by
  have hgt : ¬ (now > cached.expiresAt) := Nat.not_lt.mpr hunexp
  simp [considerCache, hgt, hne, hext, hpol]

/-- Invalid query parameters on `NFDiscover` return 400 Bad Request. -/
@[req "REQ-29510-5.3.2.2.2-013"]
theorem discover_invalid_query_400 (st : DiscState) (q : DiscoveryQuery) (auth : Bool) :
    doNfDiscover st q true true auth = discProblem 400 (some "INVALID_QUERY_PARAM") := by
  simp [doNfDiscover]

/-- Disallowed target NF type on `NFDiscover` returns 403 Forbidden. -/
@[req "REQ-29510-5.3.2.2.2-012"]
theorem discover_forbidden_403 (st : DiscState) (q : DiscoveryQuery)
    (allowed : List String) (t : String)
    (ha : st.allowedNfTypes = some allowed) (ht : q.targetNfType = some t)
    (hn : allowed.contains t = false) :
    doNfDiscover st q false true true = discProblem 403 none := by
  simp only [doNfDiscover, ha, ht, hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- Delegated indirect communication mode returns empty profile lists with the flag set. -/
@[req "REQ-29510-5.3.2.2.3-018" "REQ-29510-5.3.2.2.3-019"]
theorem buildInterPlmnResult_delegated_empty (vp : Nat) (ps : List NfProfile)
    (ign : List String) (simpFlag allNf : Bool) (scp : Option String) :
    let r := buildInterPlmnResult vp ps .withDelegatedDisc ign simpFlag allNf scp
    r.nfInstances = [] ∧ r.nfInstanceList = [] ∧ r.indComWithDelDiscReq = true := by
  simp [buildInterPlmnResult]

/-- Direct mode and non-delegated indirect communication mode return sanitized profiles. -/
@[req "REQ-29510-5.3.2.2.3-017" "REQ-29510-5.3.2.2.3-020" "REQ-29510-5.3.2.2.3-021"]
theorem buildInterPlmnResult_wo_delegated_flag (vp : Nat) (ps : List NfProfile)
    (ign : List String) (simpFlag allNf : Bool) (scp : Option String) :
    let r := buildInterPlmnResult vp ps .withoutDelegatedDisc ign simpFlag allNf scp
    r.nfInstances = ps.map (fun p => sanitizeForInterPlmn (projectProfile p false) simpFlag) ∧
    r.indComWoDelDiscReq = true := by
  simp [buildInterPlmnResult]

/-- Intermediate redirecting NRF error and redirection responses. -/
@[req "REQ-29510-5.3.2.2.4-007" "REQ-29510-5.3.2.2.4-008"
  "REQ-29510-5.3.2.2.4-009" "REQ-29510-5.3.2.2.4-010"]
theorem discStep_intermediateRedirect_error_and_redirect (st : DiscState) (q : DiscoveryQuery)
    (uri : String) :
    (st.nrf.cfg.redirectTo = some uri →
      discStep st (.intermediateRedirect q) = (st, { code := 307, location := some uri })) ∧
    (st.nrf.cfg.redirectTo = none → st.nrf.cfg.internalError = true →
      discStep st (.intermediateRedirect q) = (st, discProblem 500 (some "SYSTEM_FAILURE"))) :=
  ⟨discStep_redirect st _ uri, discStep_internal_error st _⟩

/-- Intermediate forwarding NRF error responses. -/
@[req "REQ-29510-5.3.2.2.5-007" "REQ-29510-5.3.2.2.5-008" "REQ-29510-5.3.2.2.5-009"]
theorem discStep_intermediateForward_internal_error (st : DiscState) (q : DiscoveryQuery)
    (h1 : st.nrf.cfg.redirectTo = none) (h2 : st.nrf.cfg.internalError = true) :
    discStep st (.intermediateForward q) = (st, discProblem 500 (some "SYSTEM_FAILURE")) :=
  discStep_internal_error st _ h1 h2

/-- Intermediate forwarding NRF redirection responses (duplicate spec sentences). -/
@[req "REQ-29510-5.3.2.2.5-010" "REQ-29510-5.3.2.2.5-011"]
theorem discStep_intermediateForward_redirect (st : DiscState) (q : DiscoveryQuery)
    (uri : String) (h : st.nrf.cfg.redirectTo = some uri) :
    discStep st (.intermediateForward q) = (st, { code := 307, location := some uri }) :=
  discStep_redirect st _ uri h

/-- Target PLMN resolution rejects queries without `target-nw-resolution = true`. -/
@[req "REQ-29510-5.3.2.2.6-001"]
theorem targetPlmnResolution_requires_flag (st : DiscState) (q : DiscoveryQuery)
    (h : q.targetNwResolution = false) :
    doTargetPlmnResolution st q = discProblem 400 (some "MANDATORY_QUERY_PARAM_MISSING") := by
  simp [doTargetPlmnResolution, h]

/-- `SCPDomainRoutingInfoGet` returns 200 with local or aggregated routing info. -/
@[req "REQ-29510-5.3.2.3-002" "REQ-29510-5.3.2.3-006"]
theorem scpRoutingGet_local_and_global (st : DiscState) :
    doScpRoutingGet st true = { code := 200, body := .scpRouting st.localScpRouting } ∧
    doScpRoutingGet st false =
      { code := 200, body := .scpRouting (aggregateScpRoutingInfo (st.localScpRouting :: st.peerScpRoutings)) } := by
  simp [doScpRoutingGet]

/-- Internal error on `SCPDomainRoutingInfoGet` returns 500. -/
@[req "REQ-29510-5.3.2.3-003" "REQ-29510-5.3.2.3-007"]
theorem discStep_scpRoutingGet_error (st : DiscState) (loc : Bool)
    (h1 : st.nrf.cfg.redirectTo = none) (h2 : st.nrf.cfg.internalError = true) :
    discStep st (.scpRoutingGet loc) = (st, discProblem 500 (some "SYSTEM_FAILURE")) :=
  discStep_internal_error st _ h1 h2

/-- `SCPDomainRoutingInfoSubscribe` rejects an empty callback URI with 400. -/
@[req "REQ-29510-5.3.2.4-007"]
theorem scpRoutingSubscribe_empty_cb_400 (st : DiscState) (req : ScpRoutingSubRequest)
    (now : Nat) (h : req.callbackUri.isEmpty = true) :
    doScpRoutingSubscribe st req now = (st, discProblem 400 (some "MANDATORY_IE_INCORRECT")) := by
  simp [doScpRoutingSubscribe, h]

/-- `buildScpRoutingNotify` preserves callback URI, routing info, and `localInd`. -/
@[req "REQ-29510-5.3.2.5-001" "REQ-29510-5.3.2.5-002" "REQ-29510-5.3.2.5-003"]
theorem buildScpRoutingNotify_preserves_fields (sub : ScpRoutingSubscription)
    (info : ScpRoutingInfo) :
    let n := buildScpRoutingNotify sub info
    n.callbackUri = sub.callbackUri ∧ n.routingInfo = info ∧ n.localInd = sub.localInd := by
  simp [buildScpRoutingNotify]

/-- `SCPDomainRoutingInfoNotify` response handler accepts 204 and rejects errors. -/
@[req "REQ-29510-5.3.2.5-004" "REQ-29510-5.3.2.5-005"]
theorem handleScpRoutingNotifyResponse_spec (code : Nat) :
    handleScpRoutingNotifyResponse code = true ↔ code = 204 := by
  simp [handleScpRoutingNotifyResponse]

/-- `SCPDomainRoutingInfoUnsubscribe` rejects an unknown subscription with 404. -/
@[req "REQ-29510-5.3.2.6-005"]
theorem scpRoutingUnsubscribe_unknown_404 (st : DiscState) (subId : String)
    (h : kvFind st.scpSubs subId = none) :
    doScpRoutingUnsubscribe st { subId } = (st, discProblem 404 (some "SUBSCRIPTION_NOT_FOUND")) := by
  simp [doScpRoutingUnsubscribe, h]

end FiveGLean.TS29510
