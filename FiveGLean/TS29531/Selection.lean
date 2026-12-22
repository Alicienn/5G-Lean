/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Types

/-!
# TS 29.531 clause 5.2.2: slice selection by the NSSF

An executable NSSF answering `GET /network-slice-information` for the five
procedures: registration (including the slice mapping request), PDU session
establishment, UE configuration update, PDN connection establishment in EPC and
the retrieval of NSI identifiers. The NSSF policy (supported S-NSSAIs, slice
instances, load, AMF sets) is the value `Nssf`. The NSSRG compatibility rule is
that of TS 23.501 clause 5.15.12.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

/-- Configuration and state of an NSSF serving one PLMN. -/
structure Nssf where
  servingPlmn : PlmnId
  plmnSupported : List Snssai := []
  taSupported : List (Tai × List Snssai) := []
  /-- Roaming agreements: serving to home value per home PLMN. -/
  homeMappings : List (PlmnId × MappingOfSnssai) := []
  /-- Slice instances of each S-NSSAI, preferred first. -/
  instances : List (Snssai × NsiInformation) := []
  /-- Slices reported as overloaded by the NWDAF. -/
  overloaded : List Snssai := []
  unauthorized : List NfInstanceId := []
  configuredAmfSet : Option String := none
  /-- AMF set found through the NRF when not configured. -/
  nrfDiscoveredAmfSet : Option String := none
  candidateAmfs : List NfInstanceId := []
  amfServiceSet : Option String := none
  nrfAmfSet : Option Uri := none
  nrfAmfSetNfMgtUri : Option Uri := none
  nrfAmfSetAccessTokenUri : Option Uri := none
  nrfOauth2Required : List (String × Bool) := []
  nsag : List NsagInfo := []
  features : List SelFeature := [.es3xx, .targetNssai, .rsipce, .siop]
  deriving Repr

namespace Nssf

variable (n : Nssf)

def inPlmn (s : Snssai) : Bool := n.plmnSupported.contains s

def inTa (t : Tai) (s : Snssai) : Bool :=
  n.taSupported.any fun e => decide (e.1 = t) && e.2.contains s

def inSomeTa (s : Snssai) : Bool := n.taSupported.any (·.2.contains s)

/-- Usable now in the TA: supported in the PLMN and the TA and not overloaded. -/
def usable (t : Option Tai) (s : Snssai) : Bool :=
  n.inPlmn s && (t.map (n.inTa · s)).getD true && !n.overloaded.contains s

/-- Serving-PLMN value of a subscribed S-NSSAI of a UE from `home`. -/
def toServing (home : Option PlmnId) (s : Snssai) : Option Snssai :=
  match home with
  | none => some s
  | some p =>
    if p = n.servingPlmn then some s
    else (n.homeMappings.find? fun e => decide (e.1 = p) && decide (e.2.homeSnssai = s)).map
      (·.2.servingSnssai)

/-- Home value of a serving S-NSSAI, for a roaming UE. -/
def toHome (home : Option PlmnId) (s : Snssai) : Option Snssai :=
  match home with
  | none => none
  | some p =>
    (n.homeMappings.find? fun e => decide (e.1 = p) && decide (e.2.servingSnssai = s)).map
      (·.2.homeSnssai)

def instancesOf (s : Snssai) : List NsiInformation :=
  (n.instances.filter (decide <| ·.1 = s)).map (·.2)

/-- The AMF set: configured, else discovered through the NRF. -/
@[req "REQ-29531-5.2.2.2.2-023" "REQ-29531-5.2.2.2.2-024"]
def amfSet : Option String := n.configuredAmfSet <|> n.nrfDiscoveredAmfSet

end Nssf

/-! ## Subscribed S-NSSAIs and NSSRG -/

/-- Subscribed S-NSSAIs in serving-PLMN values. -/
def servingSubscribed (n : Nssf) (home : Option PlmnId) (l : List SubscribedSnssai) :
    List SubscribedSnssai :=
  l.filterMap fun s => (n.toServing home s.subscribedSnssai).map
    fun v => { s with subscribedSnssai := v }

def snssais (l : List SubscribedSnssai) : List Snssai := l.map (·.subscribedSnssai)

def defaults (l : List SubscribedSnssai) : List Snssai :=
  snssais (l.filter (·.defaultIndication))

def groupsOf (l : List SubscribedSnssai) (s : Snssai) : List NsSrg :=
  ((l.find? (decide <| ·.subscribedSnssai = s)).map (·.subscribedNsSrgList)).getD []

/-- Keeps S-NSSAIs in order while they share a registration group; an S-NSSAI
without group information is not restricted. -/
def compatible (groups : Snssai → List NsSrg) : List NsSrg → List Snssai → List Snssai
  | _, [] => []
  | common, s :: rest =>
    if (groups s).isEmpty then s :: compatible groups common rest
    else
      let shared := if common.isEmpty then groups s else common.filter (groups s).contains
      if shared.isEmpty then compatible groups common rest
      else s :: compatible groups shared rest

theorem compatible_subset (g : Snssai → List NsSrg) (c : List NsSrg) (l : List Snssai) :
    ∀ s ∈ compatible g c l, s ∈ l := by
  induction l generalizing c with
  | nil => simp [compatible]
  | cons a t ih =>
    intro s hs
    unfold compatible at hs
    dsimp only at hs
    repeat' split at hs
    all_goals
      first
      | (rcases List.mem_cons.mp hs with h | h
         · exact h ▸ List.mem_cons_self
         · exact List.mem_cons_of_mem _ (ih _ s h))
      | exact List.mem_cons_of_mem _ (ih _ s hs)

/-- Every restricted S-NSSAI of the result belongs to a group of `common`, when
`common` is not empty, and there is one group shared by all of them. -/
theorem compatible_common (g : Snssai → List NsSrg) (l : List Snssai) (c : List NsSrg)
    (hc : c ≠ []) :
    ∃ x ∈ c, ∀ s ∈ compatible g c l, g s ≠ [] → x ∈ g s := by
  induction l generalizing c with
  | nil =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c hc
    exact ⟨x, hx, by simp [compatible]⟩
  | cons a t ih =>
    unfold compatible
    have hce : c.isEmpty = false := by simpa using hc
    by_cases ha : g a = []
    · obtain ⟨x, hx, h⟩ := ih c hc
      refine ⟨x, hx, ?_⟩
      simp only [ha, List.isEmpty_nil, ite_true]
      intro s hs hg
      rcases List.mem_cons.mp hs with rfl | hs
      · exact absurd ha hg
      · exact h s hs hg
    · have hae : (g a).isEmpty = false := by simpa using ha
      simp only [hae, hce, Bool.false_eq_true, ite_false]
      by_cases hsh : c.filter (g a).contains = []
      · simp only [hsh, List.isEmpty_nil, ite_true]
        exact ih c hc
      · have hshe : (c.filter (g a).contains).isEmpty = false := by simpa using hsh
        simp only [hshe, Bool.false_eq_true, ite_false]
        obtain ⟨x, hx, h⟩ := ih _ hsh
        rw [List.mem_filter] at hx
        refine ⟨x, hx.1, ?_⟩
        intro s hs hg
        rcases List.mem_cons.mp hs with rfl | hs
        · simpa using hx.2
        · exact h s hs hg

/-! ## The computed attributes -/

/-- Requested S-NSSAIs that are subscribed and usable, else the usable default
subscribed S-NSSAIs. -/
def candidates (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (requested : List Snssai) : List Snssai :=
  let permitted := requested.filter fun s => (snssais sub).contains s && n.usable t s
  if permitted.isEmpty then (defaults sub).filter (n.usable t) else permitted

/-- The Allowed NSSAI: compatible candidates, at most eight. -/
@[req "REQ-29531-5.2.2.2.2-025" "REQ-29531-5.2.2.2.4-016"]
def allowedSnssais (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (requested : List Snssai) : List Snssai :=
  (compatible (groupsOf sub) [] (candidates n t sub requested)).take maxAllowed

/-- Every allowed S-NSSAI is subscribed and usable. -/
theorem allowedSnssais_sound (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (req : List Snssai) :
    ∀ s ∈ allowedSnssais n t sub req, s ∈ snssais sub ∧ n.usable t s = true := by
  intro s hs
  have h := compatible_subset _ _ _ s (List.mem_of_mem_take hs)
  unfold candidates at h
  dsimp only at h
  split at h
  · rw [List.mem_filter] at h
    refine ⟨?_, h.2⟩
    have h1 := h.1
    simp only [defaults, snssais, List.mem_map, List.mem_filter] at h1 ⊢
    obtain ⟨x, hx, rfl⟩ := h1
    exact ⟨x, hx.1, rfl⟩
  · rw [List.mem_filter, Bool.and_eq_true] at h
    exact ⟨by simpa using h.2.1, h.2.2⟩

theorem allowedSnssais_bound (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (req : List Snssai) : (allowedSnssais n t sub req).length ≤ maxAllowed :=
  List.length_take_le _ _

/-- The UE lacks NSSRG support and the UDM asks to provide all subscribed
S-NSSAIs. -/
def ignoreNssrg (ueSup suppress : Option Bool) : Bool :=
  decide (ueSup = some false) && decide (suppress = some true)

/-- The Configured NSSAI: subscribed S-NSSAIs of the PLMN that are not
overloaded. A UE without NSSRG support gets only those that share all the
NSSRG values of the default S-NSSAIs (TS 23.501 clause 5.15.12.2), unless the
UDM asks otherwise. -/
@[req "REQ-29531-5.2.2.2.2-026" "REQ-29531-5.2.2.2.4-017"]
def configuredSnssais (n : Nssf) (sub : List SubscribedSnssai) (ueSup suppress : Option Bool) :
    List Snssai :=
  let all := (snssais sub).filter (n.usable none)
  if ignoreNssrg ueSup suppress || !decide (ueSup = some false) then all
  else
    let required := (defaults sub).flatMap (groupsOf sub)
    all.filter fun s => (groupsOf sub s).isEmpty || required.all (groupsOf sub s).contains

theorem configuredSnssais_ignore (n : Nssf) (sub : List SubscribedSnssai) :
    configuredSnssais n sub (some false) (some true) = (snssais sub).filter (n.usable none) := by
  simp [configuredSnssais, ignoreNssrg]

/-- Requested S-NSSAIs that the PLMN does not offer to this UE. -/
def rejectedInPlmn (n : Nssf) (sub : List SubscribedSnssai) (req : List Snssai) : List Snssai :=
  req.filter fun s => !(n.inPlmn s && (snssais sub).contains s)

/-- Requested S-NSSAIs offered by the PLMN but not usable in the current TA,
overloaded ones included. -/
def rejectedInTa (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai) (req : List Snssai) :
    List Snssai :=
  req.filter fun s => n.inPlmn s && (snssais sub).contains s && !n.usable t s

/-- A rejected S-NSSAI is never allowed, when some requested one is permitted. -/
theorem rejected_not_permitted (n : Nssf) (t : Option Tai) (sub : List SubscribedSnssai)
    (req : List Snssai) (s : Snssai) (h : s ∈ rejectedInTa n t sub req) : n.usable t s = false := by
  simp only [rejectedInTa, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2.2

/-- S-NSSAIs that the UE asked for, not usable in this TA but in another one
(TS 23.501 clause 5.3.4.3.3). -/
def targetCandidates (n : Nssf) (t : Tai) (sub : List SubscribedSnssai) (asked : List Snssai) :
    List Snssai :=
  asked.filter fun s => (snssais sub).contains s && n.inPlmn s && !n.inTa t s && n.inSomeTa s

/-- NSAG information of the given S-NSSAIs, when the UE supports NSAG. -/
@[req "REQ-29531-5.2.2.2.2-027" "REQ-29531-5.2.2.2.4-018"]
def nsagFor (n : Nssf) (supported : Bool) (l : List Snssai) : List NsagInfo :=
  if supported then n.nsag.filter (·.snssaiList.any l.contains) else []

def allowedEntry (n : Nssf) (home : Option PlmnId) (s : Snssai) : AllowedSnssai :=
  allowedOf s (n.instancesOf s) (n.toHome home s)

def accessOf (cur : Option AllowedNssai) : Access := (cur.map (·.accessType)).getD .threeGpp

/-! ## Responses -/

/-- Reply of the NSSF: the slice information, or a problem. -/
inductive Reply where
  | ok (info : AuthorizedNetworkSliceInfo)
  | problem (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- No slice instance can be found for the request. -/
@[req "REQ-29531-6.1.7.3-002"]
def notSupported : Reply := .problem 403 "SNSSAI_NOT_SUPPORTED"

/-- `nrfOauth2Required` may only say `true` when the AccessToken URI is given. -/
def oauth2Consistent (flags : List (String × Bool)) (token : Option Uri) :
    List (String × Bool) :=
  if flags.any (·.2) && token.isNone then [] else flags

/-- Attributes about the target AMFs: a set (and its NRF) or a list of candidate
AMFs, never both, and nothing when a Target NSSAI redirects the UE. -/
def withAmfs (n : Nssf) (i : AuthorizedNetworkSliceInfo) : AuthorizedNetworkSliceInfo :=
  if !i.targetNssai.isEmpty then i
  else match n.amfSet with
    | some s => { i with
        targetAmfSet := some s, targetAmfServiceSet := n.amfServiceSet, nrfAmfSet := n.nrfAmfSet,
        nrfAmfSetNfMgtUri := n.nrfAmfSetNfMgtUri,
        nrfAmfSetAccessTokenUri := n.nrfAmfSetAccessTokenUri,
        nrfOauth2Required := oauth2Consistent n.nrfOauth2Required n.nrfAmfSetAccessTokenUri }
    | none => { i with candidateAmfList := n.candidateAmfs }

/-- Slice mapping information for HPLMN S-NSSAIs. -/
def mappedEntries (n : Nssf) (home : Option PlmnId) (l : List Snssai) : List AllowedSnssai :=
  l.filterMap fun h => (n.toServing home h).bind fun v =>
    if n.inPlmn v then some (allowedOf v [] (some h)) else none

/-- The response to a mapping request (`requestMapping` true). -/
def mappingReply (n : Nssf) (q : SelectionQuery) (r : SliceInfoForRegistration) : Reply :=
  let l := mappedEntries n q.homePlmnId r.sNssaiForMapping
  if l.isEmpty then notSupported
  else .ok { allowedNssaiList := [allowedNssaiOf (accessOf r.allowedNssaiCurrentAccess) l] }

/-- `true` when the NSSF must return a Configured NSSAI. -/
def needsConfigured (n : Nssf) (req : List Snssai) (dflt : Bool) : Bool :=
  req.isEmpty || req.any (fun s => !n.inPlmn s) || dflt

def targetOf (n : Nssf) (q : SelectionQuery) (sub : List SubscribedSnssai) (asked : List Snssai) :
    List Snssai :=
  match q.tai with
  | some t =>
    if (q.supportedFeatures.getD []).contains .targetNssai && n.features.contains .targetNssai
    then compatible (groupsOf sub) [] (targetCandidates n t sub asked) else []
  | none => []

/-- The response to a registration request. -/
def registrationReply (n : Nssf) (q : SelectionQuery) (r : SliceInfoForRegistration) : Reply :=
  if r.requestMapping then mappingReply n q r
  else
    let sub := servingSubscribed n q.homePlmnId r.subscribedNssai
    let allowed := allowedSnssais n q.tai sub r.requestedNssai
    if allowed.isEmpty then notSupported
    else
      let conf := if needsConfigured n r.requestedNssai r.defaultConfiguredSnssaiInd then
          configuredSnssais n sub r.ueSupNssrgInd r.suppressNssrgInd else []
      let base : AuthorizedNetworkSliceInfo :=
        { allowedNssaiList := [allowedNssaiOf (accessOf r.allowedNssaiCurrentAccess)
            (allowed.map (allowedEntry n q.homePlmnId))],
          configuredNssai := conf.map fun s => configuredOf s (n.toHome q.homePlmnId s),
          rejectedNssaiInPlmn := rejectedInPlmn n sub r.requestedNssai,
          rejectedNssaiInTa := rejectedInTa n q.tai sub r.requestedNssai,
          targetNssai := targetOf n q sub r.requestedNssai,
          nsagInfos := nsagFor n r.nsagSupported (allowed ++ conf) }
      .ok (if r.requestedNssai.isEmpty || sub.isEmpty then base else withAmfs n base)

/-- The response during UE configuration update: Allowed and Configured NSSAI,
optionally a Target NSSAI. -/
@[req "REQ-29531-5.2.2.2.4-012" "REQ-29531-5.2.2.2.4-013" "REQ-29531-5.2.2.2.4-014" "REQ-29531-5.2.2.2.4-015"]
def ueCuReply (n : Nssf) (q : SelectionQuery) (r : SliceInfoForUeCu) : Reply :=
  let sub := servingSubscribed n q.homePlmnId r.subscribedNssai
  let allowed := allowedSnssais n q.tai sub r.requestedNssai
  if allowed.isEmpty then notSupported
  else
    let conf := configuredSnssais n sub r.ueSupNssrgInd r.suppressNssrgInd
    .ok { allowedNssaiList := [allowedNssaiOf (accessOf r.allowedNssaiCurrentAccess)
            (allowed.map (allowedEntry n q.homePlmnId))],
          configuredNssai := conf.map fun s => configuredOf s (n.toHome q.homePlmnId s),
          rejectedNssaiInPlmn := rejectedInPlmn n sub r.requestedNssai,
          rejectedNssaiInTa := rejectedInTa n q.tai sub r.requestedNssai,
          targetNssai := targetOf n q sub (r.requestedNssai ++ r.rejectedNssaiRa),
          nsagInfos := nsagFor n r.nsagSupported (allowed ++ conf) }

/-- During PDU session establishment: the slice instance and its NRF. In the
home-routed case the hNSSF is asked for the HPLMN S-NSSAI. -/
@[req "REQ-29531-5.2.2.2.3-009"]
def pduSessionReply (n : Nssf) (r : SliceInfoForPduSession) : Reply :=
  match n.instancesOf r.sNssai with
  | i :: _ =>
    if n.usable none r.sNssai then .ok { nsiInformation := some i } else notSupported
  | [] => notSupported

/-- The vNSSF of a home-routed session forwards the HPLMN S-NSSAI to the hNSSF
and relays the slice information of the reply. -/
@[req "REQ-29531-6.1.6.2.2-022"]
def relayHomeRouted (hnssf : Nssf) (r : SliceInfoForPduSession) : Reply :=
  match r.homeSnssai with
  | some h => pduSessionReply hnssf { r with sNssai := h, homeSnssai := none }
  | none => notSupported

/-- During PDN connection establishment in EPC: the mapping of the subscribed
HPLMN S-NSSAIs to the VPLMN. -/
@[req "REQ-29531-5.2.2.2.5-007" "REQ-29531-5.2.2.2.5-008"]
def pdnReply (n : Nssf) (home : Option PlmnId) (l : List Snssai) : Reply :=
  let m := l.filterMap fun h => (n.toServing home h).bind fun v =>
    if n.inPlmn v then some (mappingOf v h) else none
  if m.isEmpty then notSupported else .ok { mappingOfNssai := m }

/-- NSI identifiers of the requested S-NSSAIs, for an NWDAF. -/
@[req "REQ-29531-5.2.2.2.6-007" "REQ-29531-5.2.2.2.6-008" "REQ-29531-5.2.2.2.6-009"]
def otherPurposeReply (n : Nssf) (l : List Snssai) : Reply :=
  let data := l.filterMap fun s =>
    let ids := (n.instancesOf s).filterMap (·.nsiId)
    if ids.isEmpty then none else some (snssaiInfoOf s ids)
  if data.isEmpty then notSupported else .ok { snssaiInfoRspData := data }

/-- The number of procedure-specific query parameters. -/
def procedureCount (q : SelectionQuery) : Nat :=
  [q.registration.isSome, q.pduSession.isSome, q.ueCu.isSome, !q.pdnConnection.isEmpty,
    !q.otherPurpose.isEmpty].count true

/-- `GET /network-slice-information`. -/
@[req "REQ-29531-5.2.2.2.2-016" "REQ-29531-6.1.6.2.3-001"]
def get (n : Nssf) (q : SelectionQuery) : Reply :=
  if n.unauthorized.contains q.nfId then .problem 403 "NOT_AUTHORIZED"
  else if procedureCount q != 1 then .problem 400 "MANDATORY_IE_INCORRECT"
  else
    let reply := match q.registration, q.pduSession, q.ueCu with
      | some r, _, _ => registrationReply n q r
      | _, some r, _ => pduSessionReply n r
      | _, _, some r => ueCuReply n q r
      | none, none, none =>
        if !q.pdnConnection.isEmpty then
          if n.features.contains .rsipce then pdnReply n q.homePlmnId q.pdnConnection
          else .problem 400 "OPTIONAL_QUERY_PARAM_INCORRECT"
        else if n.features.contains .siop then otherPurposeReply n q.otherPurpose
        else .problem 400 "OPTIONAL_QUERY_PARAM_INCORRECT"
    match reply with
    | .ok i => .ok { i with supportedFeatures := selectionSupported q.supportedFeatures n.features }
    | p => p

/-! ## Properties -/

theorem withAmfs_exclusive (n : Nssf) (i : AuthorizedNetworkSliceInfo)
    (h1 : i.targetAmfSet = none) (h2 : i.candidateAmfList = []) :
    (withAmfs n i).targetAmfSet = none ∨ (withAmfs n i).candidateAmfList = [] := by
  unfold withAmfs
  split
  · exact .inl h1
  · split
    · exact .inr h2
    · exact .inl h1

/-- With a Target NSSAI, the AMF attributes are absent (NOTE 2 of
Table 6.1.6.2.2-1). -/
theorem withAmfs_target (n : Nssf) (i : AuthorizedNetworkSliceInfo)
    (h : i.targetNssai ≠ []) : withAmfs n i = i := by
  have : i.targetNssai.isEmpty = false := by simpa using h
  simp [withAmfs, this]

/-- A mapping response names no AMF and no slice instance. -/
@[req "REQ-29531-6.1.6.2.2-009" "REQ-29531-6.1.6.2.2-012" "REQ-29531-6.1.6.2.2-023"]
theorem mappingReply_plain (n : Nssf) (q : SelectionQuery) (r : SliceInfoForRegistration)
    (i : AuthorizedNetworkSliceInfo) (h : mappingReply n q r = .ok i) :
    i.targetAmfSet = none ∧ i.candidateAmfList = [] ∧ i.nsiInformation = none := by
  unfold mappingReply at h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- A PDN connection response holds only the mapping (NOTE 5). -/
theorem pdnReply_only_mapping (n : Nssf) (home : Option PlmnId) (l : List Snssai)
    (i : AuthorizedNetworkSliceInfo) (h : pdnReply n home l = .ok i) :
    i.allowedNssaiList = [] ∧ i.configuredNssai = [] ∧ i.targetAmfSet = none := by
  unfold pdnReply at h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem notSupported_in_table : selectionCauseOk 403 "SNSSAI_NOT_SUPPORTED" = true :=
  snssaiNotSupported_403

/-- Failures and redirections use the statuses of Table 6.1.3.2.3.1-3. -/
@[req "REQ-29531-5.2.2.2.2-029" "REQ-29531-5.2.2.2.3-011" "REQ-29531-5.2.2.2.4-020" "REQ-29531-5.2.2.2.5-009"]
def getFailureStatusOk (status : Nat) : Bool :=
  [307, 308, 403].contains status || errorOk .get status

@[req "REQ-29531-5.2.2.2.6-010"]
def siopFailureStatusOk : Nat → Bool := getFailureStatusOk

end FiveGLean.TS29531
