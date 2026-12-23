/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http

/-!
# TS 29.222 clause 5.3: publishing, updating and removing service APIs

`publish`, `publishFromPeer`, `unpublish`, `update` and `patch` are the operations of
`CAPIF_Publish_Service_API`. The checks on the API information are those that clause 8.2.4 states
for the attributes.

## Main results

* `publish_needs_role`: a function that is not registered as an API publishing function publishes
  nothing.
* `publishFromPeer_no_loop`: the published API path never holds a CAPIF core function twice, so a
  service API cannot circulate between CAPIF core functions.
* `unpublish_removes`: a removed API is no longer in the registry.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- Publishing is a POST of the API information to the collection of the publishing function. -/
@[req "REQ-29222-5.3.2.2.2-001" "REQ-29222-5.3.2.2.2-002"]
def publishRequest : Request :=
  { method := .post, uri := "{apiRoot}/published-apis/v1/{apfId}/service-apis",
    body := some "ServiceAPIDescription" }

/-- Publishing on another CAPIF core function uses the same message towards the peer. -/
@[req "REQ-29222-5.3.2.2.3-001" "REQ-29222-5.3.2.2.3-002"]
def peerPublishRequest : Request := publishRequest

/-- Removing an API is a DELETE of its resource URI. -/
@[req "REQ-29222-5.3.2.3.2-001"]
def unpublishRequest : Request :=
  { method := .delete, uri := "{apiRoot}/published-apis/v1/{apfId}/service-apis/{serviceApiId}" }

/-- The entire list of published APIs is read from the collection resource. -/
@[req "REQ-29222-5.3.2.4.2-001" "REQ-29222-5.3.2.4.2-002"]
def listRequest : Request :=
  { method := .get, uri := "{apiRoot}/published-apis/v1/{apfId}/service-apis" }

/-- One published API is read from its own resource. -/
@[req "REQ-29222-5.3.2.4.2-003"]
def retrieveRequest : Request :=
  { method := .get, uri := "{apiRoot}/published-apis/v1/{apfId}/service-apis/{serviceApiId}" }

/-- A published API is replaced by a PUT on its resource; a PATCH carries modifications when the
`PatchUpdate` feature is supported. -/
@[req "REQ-29222-5.3.2.5.2-001" "REQ-29222-5.3.2.5.2-002" "REQ-29222-5.3.2.5.2-003"]
def updateRequests (patchUpdate : Bool) : List Request :=
  { method := .put, uri := "{apiRoot}/published-apis/v1/{apfId}/service-apis/{serviceApiId}",
    body := some "ServiceAPIDescription" } ::
  if patchUpdate then
    [{ method := .patch, uri := "{apiRoot}/published-apis/v1/{apfId}/service-apis/{serviceApiId}",
       body := some "ServiceAPIDescriptionPatch" }]
  else []

/-! ## Checks on the API information -/

/-- Exactly one of the three addresses of an interface. -/
def InterfaceDescription.oneAddress (i : InterfaceDescription) : Bool :=
  [i.ipv4Addr.isSome, i.ipv6Addr.isSome, i.fqdn.isSome].count true == 1

/-- Grant types are allowed only for resource owner aware access, and only when `OAUTH` is one of
the security methods. -/
def grantTypesAllowed (rnaa : Bool) (methods : List SecurityMethod)
    (grants : List OAuthGrantType) : Bool :=
  grants.isEmpty || rnaa && methods.contains .oauth

/-- Grant types of an interface description. -/
@[req "REQ-29222-8.2.4.2.3-001" "REQ-29222-8.2.4.2.3-002" "REQ-29222-8.2.4.2.3-003"]
def InterfaceDescription.valid (rnaa : Bool) (i : InterfaceDescription) : Bool :=
  i.oneAddress && grantTypesAllowed rnaa i.securityMethods i.grantTypes

/-- An AEF profile: its interfaces or its domain name, its grant types only for RNAA with OAuth;
the interfaces may support different security methods. -/
@[req "REQ-29222-8.2.4.2.4-002" "REQ-29222-8.2.4.2.4-003" "REQ-29222-8.2.4.2.4-004"]
def AefProfile.valid (rnaa : Bool) (p : AefProfile) : Bool :=
  (p.domainName.isSome != !p.interfaceDescriptions.isEmpty) &&
    !p.versions.isEmpty && grantTypesAllowed rnaa p.securityMethods p.grantTypes &&
    p.interfaceDescriptions.all (·.valid rnaa)

/-- API information in a publication by an API publishing function: a name, AEF profiles, no
identifier yet. -/
@[req "REQ-29222-8.2.4.2.2-001" "REQ-29222-8.2.4.2.2-005"]
def ServiceAPIDescription.validPublication (rnaa : Bool) (d : ServiceAPIDescription) : Bool :=
  !d.apiName.isEmpty && d.apiId.isNone && !d.aefProfiles.isEmpty &&
    d.aefProfiles.all (·.valid rnaa)

/-- An accepted publication never carries grant types outside resource owner aware access. -/
theorem no_grantTypes_without_rnaa (d : ServiceAPIDescription)
    (h : d.validPublication false = true) : ∀ p ∈ d.aefProfiles, p.grantTypes = [] := by
  intro p hp
  have hall : d.aefProfiles.all (·.valid false) = true := by
    simp only [ServiceAPIDescription.validPublication, Bool.and_eq_true] at h
    exact h.2
  have hv := List.all_eq_true.mp hall p hp
  simp only [AefProfile.valid, grantTypesAllowed, Bool.false_and, Bool.or_false,
    Bool.and_eq_true] at hv
  exact List.isEmpty_iff.mp hv.1.2

/-! ## Topology hiding -/

/-- The topology hiding information of an API: its identification and the AEF information. -/
@[req "REQ-29222-5.3.2.2.2-011"]
def hidingInfo (apiId : Id) (d : ServiceAPIDescription) : TopologyHiding :=
  { apiId, routingRules := d.aefProfiles.map fun p => { aefProfile := p } }

/-- The API information with the hidden AEFs replaced by the one that hides them. -/
@[req "REQ-29222-5.3.2.2.2-010" "REQ-29222-5.3.2.2.2-012"]
def concealAefs (cfg : Cfg) (d : ServiceAPIDescription) : ServiceAPIDescription :=
  { d with aefProfiles := d.aefProfiles.map fun p => { p with aefId := cfg.hidingAef } }

/-- Whether the policy asks for the topology of the API to be hidden. -/
@[req "REQ-29222-5.3.2.2.2-009"]
def requiresHiding (cfg : Cfg) (d : ServiceAPIDescription) : Bool := cfg.hides d

/-- Stores the hiding information and sends it to the AEF that hides the API, if it subscribed. -/
@[req "REQ-29222-5.3.2.2.2-013" "REQ-29222-5.3.2.2.2-014" "REQ-29222-5.3.2.5.2-011"]
def Ccf.hide (s : Ccf) (cfg : Cfg) (apiId : Id) (d : ServiceAPIDescription) : Ccf :=
  let info := hidingInfo apiId d
  ({ s with hidden := info :: s.hidden.filter (·.apiId != apiId) }).emitTo cfg.hidingAef
    .apiTopologyHidingCreated
    { apiIds := [apiId], aefIds := [cfg.hidingAef], apiTopoHide := some info }

/-- The API as it is stored in the registry, together with the state after topology hiding. -/
def Ccf.conceal (s : Ccf) (cfg : Cfg) (apiId : Id) (d : ServiceAPIDescription) :
    Ccf × ServiceAPIDescription :=
  if requiresHiding cfg d then (s.hide cfg apiId d, concealAefs cfg d) else (s, d)

/-! ## Publication -/

/-- The API invokers that subscribed to service API updates are told of a change. -/
@[req "REQ-29222-5.3.2.2.2-016" "REQ-29222-5.3.2.2.3-013" "REQ-29222-5.3.2.5.2-014"]
def Ccf.announceUpdate (s : Ccf) (apiId : Id) (ds : List ServiceAPIDescription) : Ccf :=
  s.emit .serviceApiUpdate { apiIds := [apiId], serviceAPIDescriptions := ds }

/-- Identity and authorization of the publishing function. -/
@[req "REQ-29222-5.3.2.2.2-004"]
def Ccf.mayPublishApi (s : Ccf) (cfg : Cfg) (apfId : Id) (d : ServiceAPIDescription) : Bool :=
  s.hasRole apfId .apf && cfg.mayPublish apfId d

/-- Creates the resource for an API under a new identifier, hides it if the policy asks for it,
and announces it. -/
@[req "REQ-29222-5.3.2.2.2-015" "REQ-29222-5.3.2.2.3-012"]
def Ccf.register (s : Ccf) (cfg : Cfg) (apfId : Id) (d : ServiceAPIDescription) :
    Ccf × PublishedApi :=
  let apiId := s.next
  let c := { s with next := s.next + 1 }.conceal cfg apiId d
  let r : PublishedApi := { apfId, apiId, api := { c.2 with apiId := some apiId } }
  ((({ c.1 with published := r :: c.1.published }).emit .serviceApiAvailable
      { apiIds := [apiId], serviceAPIDescriptions := [r.api] }).announceUpdate apiId [r.api], r)

/-- `PublishServiceAPI` from an API publishing function: `201` with the resource, `403` when not
authorized, `400` for invalid API information. An error leaves the state unchanged. -/
@[req "REQ-29222-5.3.2.2.2-007" "REQ-29222-8.2.4.2.2-006" "REQ-29222-5.3.2.2.2-008"]
def Ccf.publish (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId : Id) (d : ServiceAPIDescription) :
    Ccf × Except Err PublishedApi :=
  if s.mayPublishApi cfg apfId d then
    if d.validPublication rnaa then
      let x := s.register cfg apfId d
      (x.1, .ok x.2)
    else (s, .error ⟨400, none⟩)
  else (s, .error ⟨403, none⟩)

theorem publish_error_unchanged (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId : Id)
    (d : ServiceAPIDescription) (e : Err) (h : (s.publish cfg rnaa apfId d).2 = .error e) :
    (s.publish cfg rnaa apfId d).1 = s := by
  revert h
  unfold Ccf.publish
  split
  · split
    · intro h; simp at h
    · intro _; rfl
  · intro _; rfl

/-- A function that is not registered as an API publishing function publishes nothing. -/
theorem publish_needs_role (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId : Id)
    (d : ServiceAPIDescription) (h : s.hasRole apfId .apf = false) :
    s.publish cfg rnaa apfId d = (s, .error ⟨403, none⟩) := by
  simp [Ccf.publish, Ccf.mayPublishApi, h]

/-- A successful publication puts exactly the returned resource at the head of the registry. -/
theorem publish_registers (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId : Id)
    (d : ServiceAPIDescription) (r : PublishedApi)
    (h : (s.publish cfg rnaa apfId d).2 = .ok r) :
    r ∈ (s.publish cfg rnaa apfId d).1.published ∧ r.api.apiId = some r.apiId ∧
      r.apiId = s.next := by
  revert h
  unfold Ccf.publish
  split
  · split
    · intro h
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., rfl, rfl⟩
    · intro h; simp at h
  · intro h; simp at h

/-- With topology hiding the registry only names the hiding AEF. -/
theorem hidden_api_conceals_aefs (cfg : Cfg) (d : ServiceAPIDescription) :
    ∀ p ∈ (concealAefs cfg d).aefProfiles, p.aefId = cfg.hidingAef := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  rfl

/-- The hiding information keeps every original AEF profile, so calls can still be routed. -/
theorem hidingInfo_keeps_profiles (apiId : Id) (d : ServiceAPIDescription) :
    (hidingInfo apiId d).routingRules.map (·.aefProfile) = d.aefProfiles := by
  simp [hidingInfo, Function.comp_def]

/-! ## Publication on another CAPIF core function -/

/-- The path of CAPIF core functions that published the API, empty when absent. -/
def ServiceAPIDescription.path (d : ServiceAPIDescription) : List Id :=
  (d.pubApiPath.map (·.ccfIds)).getD []

/-- The requesting CAPIF core function includes the published API path, and does not send the
request to a peer whose identifier is already in it. -/
@[req "REQ-29222-5.3.2.2.3-003" "REQ-29222-5.3.2.2.3-004" "REQ-29222-8.2.4.2.2-004"]
def forwardToPeer (cfg : Cfg) (peer : Id) (d : ServiceAPIDescription) :
    Option ServiceAPIDescription :=
  let path := if cfg.ccfId ∈ d.path then d.path else d.path ++ [cfg.ccfId]
  if peer ∈ path then none
  else some { d with apiId := none, pubApiPath := some ⟨path⟩ }

/-- The peer adds its own identifier to the path, or rejects a request whose path already holds
it. -/
@[req "REQ-29222-5.3.2.2.3-007" "REQ-29222-5.3.2.2.3-008"]
def extendPath (own : Id) (d : ServiceAPIDescription) : Option ServiceAPIDescription :=
  if own ∈ d.path then none else some { d with pubApiPath := some ⟨d.path ++ [own]⟩ }

/-- `PublishServiceAPI` from another CAPIF core function: identity and authorization of the peer,
the loop check, the verification of the rest of the API information, then the resource. -/
@[req "REQ-29222-5.3.2.2.3-006" "REQ-29222-5.3.2.2.3-014" "REQ-29222-5.3.2.2.3-011"
  "REQ-29222-5.3.2.2.3-010"]
def Ccf.publishFromPeer (s : Ccf) (cfg : Cfg) (rnaa : Bool) (peer : Id)
    (d : ServiceAPIDescription) : Ccf × Except Err PublishedApi :=
  if cfg.mayPublish peer d then
    match extendPath cfg.ccfId d with
    | none => (s, .error ⟨403, none⟩)
    | some d' =>
      if d'.validPublication rnaa then
        let x := s.register cfg peer d'
        (x.1, .ok x.2)
      else (s, .error ⟨400, none⟩)
  else (s, .error ⟨403, none⟩)

/-- A request whose path already holds this CAPIF core function changes nothing. -/
theorem publishFromPeer_loop_rejected (s : Ccf) (cfg : Cfg) (rnaa : Bool) (peer : Id)
    (d : ServiceAPIDescription) (h : cfg.ccfId ∈ d.path) :
    s.publishFromPeer cfg rnaa peer d = (s, .error ⟨403, none⟩) := by
  simp [Ccf.publishFromPeer, extendPath, h]

/-- The published API path stays free of repetitions, so a service API passes through each CAPIF
core function at most once. -/
theorem publishFromPeer_no_loop (own : Id) (d d' : ServiceAPIDescription) (hd : d.path.Nodup)
    (h : extendPath own d = some d') : d'.path.Nodup ∧ d'.path = d.path ++ [own] := by
  unfold extendPath at h
  split at h
  · simp at h
  · rename_i hn
    obtain rfl := Option.some.inj h
    refine ⟨?_, rfl⟩
    change (d.path ++ [own]).Nodup
    refine List.nodup_append.mpr ⟨hd, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun e => hn (e ▸ ha)

/-- A CAPIF core function never forwards a description to a peer that is already in its path. -/
theorem forwardToPeer_avoids_visited (cfg : Cfg) (peer : Id) (d d' : ServiceAPIDescription)
    (h : forwardToPeer cfg peer d = some d') : peer ∉ d'.path ∧ cfg.ccfId ∈ d'.path := by
  have key : ∀ path : List Id, cfg.ccfId ∈ path →
      (if peer ∈ path then none
        else some { d with apiId := none, pubApiPath := some ⟨path⟩ }) = some d' →
      peer ∉ d'.path ∧ cfg.ccfId ∈ d'.path := by
    intro path hc h
    split at h
    · simp at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      exact ⟨hp, hc⟩
  unfold forwardToPeer at h
  by_cases hc : cfg.ccfId ∈ d.path
  · simp only [hc, ite_true] at h
    exact key d.path hc h
  · simp only [hc, ite_false] at h
    exact key _ (by simp) h

/-! ## Removal and retrieval -/

/-- The consumer may act on an API: it published it and is authorized. -/
def Ccf.ownedApi (s : Ccf) (cfg : Cfg) (apfId apiId : Id) : Except Err PublishedApi :=
  match s.findApi apiId with
  | none => .error ⟨404, none⟩
  | some r =>
    if r.apfId = apfId ∧ cfg.mayPublish apfId r.api = true then .ok r
    else .error ⟨403, none⟩

/-- The topology hiding information of a removed API is deleted and sent to the hiding AEF, if it
subscribed. -/
@[req "REQ-29222-5.3.2.3.2-008" "REQ-29222-5.3.2.3.2-009"]
def Ccf.unhide (s : Ccf) (cfg : Cfg) (apiId : Id) : Ccf :=
  match s.hidden.find? (·.apiId == apiId) with
  | some info =>
    ({ s with hidden := s.hidden.filter (·.apiId != apiId) }).emitTo cfg.hidingAef
      .apiTopologyHidingRevoked
      { apiIds := [apiId], aefIds := [cfg.hidingAef], apiTopoHide := some info }
  | none => s

/-- Deletes the resource and the API from the registry, and tells the subscribers. -/
@[req "REQ-29222-5.3.2.3.2-006" "REQ-29222-5.3.2.3.2-007" "REQ-29222-5.3.2.3.2-010"]
def Ccf.remove (s : Ccf) (cfg : Cfg) (apiId : Id) : Ccf :=
  let ds := ((s.findApi apiId).map (·.api)).toList
  ((({ s with published := s.published.filter (·.apiId != apiId) }).unhide cfg apiId).emit
    .serviceApiUnavailable
    { apiIds := [apiId], serviceAPIDescriptions := ds }).announceUpdate apiId ds

/-- `UnpublishServiceAPI`. -/
@[req "REQ-29222-5.3.2.3.2-005"]
def Ccf.unpublish (s : Ccf) (cfg : Cfg) (apfId apiId : Id) : Ccf × Except Err Unit :=
  match s.ownedApi cfg apfId apiId with
  | .error e => (s, .error e)
  | .ok _ => (s.remove cfg apiId, .ok ())

theorem remove_published (s : Ccf) (cfg : Cfg) (apiId : Id) :
    (s.remove cfg apiId).published = s.published.filter (·.apiId != apiId) := by
  unfold Ccf.remove Ccf.announceUpdate Ccf.unhide
  split <;> rfl

/-- A removed API is no longer in the registry. -/
theorem unpublish_removes (s : Ccf) (cfg : Cfg) (apfId apiId : Id)
    (h : (s.unpublish cfg apfId apiId).2 = .ok ()) :
    (s.unpublish cfg apfId apiId).1.findApi apiId = none := by
  revert h
  unfold Ccf.unpublish
  split
  · intro h; simp at h
  · intro _
    simp [Ccf.findApi, remove_published, List.find?_eq_none]

/-- Only the publisher of an API removes it. -/
theorem unpublish_needs_owner (s : Ccf) (cfg : Cfg) (apfId apiId : Id) (r : PublishedApi)
    (hr : s.findApi apiId = some r) (hne : r.apfId ≠ apfId) :
    s.unpublish cfg apfId apiId = (s, .error ⟨403, none⟩) := by
  simp [Ccf.unpublish, Ccf.ownedApi, hr, hne]

/-- `GetServiceAPI` on the collection: the APIs that the publishing function published. -/
@[req "REQ-29222-5.3.2.4.2-005" "REQ-29222-5.3.2.4.2-008"]
def Ccf.listApis (s : Ccf) (apfId : Id) : Except Err (List PublishedApi) :=
  if s.hasRole apfId .apf then .ok (s.published.filter (·.apfId == apfId))
  else .error ⟨403, none⟩

/-- `GetServiceAPI` on one resource. -/
@[req "REQ-29222-5.3.2.4.2-007"]
def Ccf.getApi (s : Ccf) (cfg : Cfg) (apfId apiId : Id) : Except Err PublishedApi :=
  s.ownedApi cfg apfId apiId

/-- A publishing function only sees its own APIs. -/
theorem listApis_own (s : Ccf) (apfId : Id) (l : List PublishedApi)
    (h : s.listApis apfId = .ok l) : ∀ r ∈ l, r.apfId = apfId := by
  unfold Ccf.listApis at h
  split at h
  · obtain rfl := Except.ok.inj h
    intro r hr
    simpa using (List.mem_filter.mp hr).2
  · simp at h

/-! ## Update -/

/-- The patched API information: an attribute that the patch does not carry is kept. -/
def ServiceAPIDescriptionPatch.apply (p : ServiceAPIDescriptionPatch)
    (d : ServiceAPIDescription) : ServiceAPIDescription :=
  { d with
    aefProfiles := p.aefProfiles.getD d.aefProfiles
    shareableInfo := p.shareableInfo <|> d.shareableInfo
    serviceAPICategory := p.serviceAPICategory <|> d.serviceAPICategory
    pubApiPath := p.pubApiPath <|> d.pubApiPath
    ccfId := p.ccfId <|> d.ccfId }

/-- `ccfId` comes with `serviceAPICategory`, on CAPIF-6 only. -/
@[req "REQ-29222-8.2.4.2.11-001"]
def ServiceAPIDescriptionPatch.valid (capif6 : Bool) (p : ServiceAPIDescriptionPatch) : Bool :=
  p.ccfId.isNone || capif6 && p.serviceAPICategory.isSome

/-- An empty patch changes nothing. -/
theorem empty_patch (d : ServiceAPIDescription) :
    ({} : ServiceAPIDescriptionPatch).apply d = d := by
  cases d
  simp [ServiceAPIDescriptionPatch.apply]

/-- Replaces the API information of a resource under the same identifier, with topology hiding
applied again, and tells the subscribers. -/
@[req "REQ-29222-5.3.2.5.2-010" "REQ-29222-5.3.2.5.2-012" "REQ-29222-5.3.2.5.2-013"]
def Ccf.replaceApi (s : Ccf) (cfg : Cfg) (r : PublishedApi) (d : ServiceAPIDescription) :
    Ccf × PublishedApi :=
  let c := s.conceal cfg r.apiId d
  let r' : PublishedApi := { r with api := { c.2 with apiId := some r.apiId } }
  (({ c.1 with published :=
        c.1.published.map fun (x : PublishedApi) => if x.apiId = r.apiId then r' else x }).announceUpdate
      r.apiId [r'.api],
    r')

/-- Whether the replacement API information is acceptable: the identifier, when given, is the one
of the resource. -/
def validReplacement (rnaa : Bool) (apiId : Id) (d : ServiceAPIDescription) : Bool :=
  (d.apiId.getD apiId == apiId) && { d with apiId := none }.validPublication rnaa

/-- `UpdateServiceAPI` with PUT. The notification of the hiding AEF is the one of `conceal`. -/
@[req "REQ-29222-5.3.2.5.2-005" "REQ-29222-5.3.2.5.2-008" "REQ-29222-5.3.2.5.2-009"]
def Ccf.update (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId apiId : Id)
    (d : ServiceAPIDescription) : Ccf × Except Err PublishedApi :=
  match s.ownedApi cfg apfId apiId with
  | .error e => (s, .error e)
  | .ok r =>
    if validReplacement rnaa r.apiId d then
      let x := s.replaceApi cfg r d
      (x.1, .ok x.2)
    else (s, .error ⟨400, none⟩)

/-- `UpdateServiceAPI` with PATCH. -/
@[req "REQ-29222-5.3.2.5.2-011"]
def Ccf.patch (s : Ccf) (cfg : Cfg) (rnaa capif6 : Bool) (apfId apiId : Id)
    (p : ServiceAPIDescriptionPatch) : Ccf × Except Err PublishedApi :=
  match s.ownedApi cfg apfId apiId with
  | .error e => (s, .error e)
  | .ok r =>
    if p.valid capif6 && validReplacement rnaa r.apiId (p.apply r.api) then
      let x := s.replaceApi cfg r (p.apply r.api)
      (x.1, .ok x.2)
    else (s, .error ⟨400, none⟩)

theorem update_keeps_identifier (s : Ccf) (cfg : Cfg) (rnaa : Bool) (apfId apiId : Id)
    (d : ServiceAPIDescription) (r : PublishedApi)
    (h : (s.update cfg rnaa apfId apiId d).2 = .ok r) : r.api.apiId = some r.apiId := by
  unfold Ccf.update at h
  split at h
  · simp at h
  · split at h
    · obtain rfl := Except.ok.inj h
      rfl
    · simp at h

/-! ## Service KPI strings -/

/-- A decimal number: digits, then optionally `.` and more digits. -/
def isDecimal (cs : List Char) : Bool :=
  match List.splitOn '.' cs with
  | [i] => !i.isEmpty && i.all Char.isDigit
  | [i, f] => !i.isEmpty && i.all Char.isDigit && !f.isEmpty && f.all Char.isDigit
  | _ => false

/-- A quantity: a decimal number, one space, and one of the units. -/
def isQuantity (units : List String) (s : String) : Bool :=
  match List.splitOn ' ' s.toList with
  | [n, u] => isDecimal n && units.any (·.toList == u)
  | _ => false

/-- Units of compute resources in FLOPS. -/
def flopsUnits : List String :=
  ["kFLOPS", "MFLOPS", "GFLOPS", "TFLOPS", "PFLOPS", "EFLOPS", "ZFLOPS"]

/-- Units of memory and storage resources. -/
def byteUnits : List String := ["KB", "MB", "GB", "TB", "PB", "EB", "ZB", "YB"]

/-- `avalComp`: a compute resource in FLOPS. -/
@[req "REQ-29222-8.2.4.2.13-001"]
def validAvalComp : String → Bool := isQuantity flopsUnits

/-- `avalGraComp`: a graphical compute resource in FLOPS. -/
@[req "REQ-29222-8.2.4.2.13-002"]
def validAvalGraComp : String → Bool := isQuantity flopsUnits

/-- `avalMem`: a memory resource. -/
@[req "REQ-29222-8.2.4.2.13-003"]
def validAvalMem : String → Bool := isQuantity byteUnits

/-- `avalStor`: a storage resource. -/
@[req "REQ-29222-8.2.4.2.13-004"]
def validAvalStor : String → Bool := isQuantity byteUnits

theorem quantity_examples :
    validAvalComp "0.125 EFLOPS" = true ∧ validAvalMem "128 GB" = true ∧
      validAvalStor "128GB" = false ∧ validAvalGraComp "1. TFLOPS" = false := by
  decide

end FiveGLean.TS29222
