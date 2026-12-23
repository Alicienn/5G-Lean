/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core

/-!
# TS 29.558 clause 5.3: UE location and user consent

A consumer fetches the location of a UE once, or subscribes to continuous reports for a set of
UEs. When user consent management applies, the EES only ever processes the UEs whose consent it
holds: it filters the UEs at the creation of a subscription, and drops a UE from the
subscription, from the 5GC subscriptions and from its consent revocation subscriptions as soon
as the consent is revoked.

The consent decision of the UDM is a parameter (`consent`), as are the 5GC functions that give
locations.
-/

namespace FiveGLean.TS29558.Procs.Location

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## Fetching a location once (clause 5.3.2.2) -/

/-- The location of a UE at a granularity. -/
structure UeLocation where
  granularity : String
  value : String
  deriving Repr, DecidableEq

/-- Locations cached by the EES, by UE identifier, with their validity. -/
abbrev LocationCache := Store (Timed UeLocation)

/-- The `Fetch` custom operation. -/
@[req "REQ-29558-5.3.2.2.2-001"]
def fetchRequest : HttpReq :=
  { method := .post, uri := "eees-uelocation/v1/fetch", body := some "LocationRequest" }

/-- A location in the cache that is still valid and of the requested granularity. -/
@[req "REQ-29558-5.3.2.2.2-008" "REQ-29558-5.3.2.2.2-009"]
def cached (cache : LocationCache) (now : Nat) (ue granularity : String) : Option UeLocation :=
  (cache.get ue).bind fun t =>
    if t.live now && t.value.granularity == granularity then some t.value else none

/-- The location of a UE: from the cache if valid, otherwise from the 5GC. -/
@[req "REQ-29558-5.3.2.2.2-005"]
def lookup (cache : LocationCache) (now : Nat) (ue granularity : String)
    (core : String → String → Option UeLocation) : Option UeLocation :=
  (cached cache now ue granularity).orElse fun _ => core ue granularity

/-- With a valid cached location the 5GC is not consulted. -/
theorem lookup_cached (cache : LocationCache) (now : Nat) (ue g : String)
    (core : String → String → Option UeLocation) (l : UeLocation)
    (h : cached cache now ue g = some l) : lookup cache now ue g core = some l := by
  simp [lookup, h]

/-- The reception of a `Fetch`: authorization first; then the location, or an error status. -/
@[req "REQ-29558-5.3.2.2.2-002" "REQ-29558-5.3.2.2.2-003" "REQ-29558-5.3.2.2.2-004"
  "REQ-29558-5.3.2.2.2-006"]
def fetch (i : Incoming) (cache : LocationCache) (now : Nat) (ue g : String)
    (core : String → String → Option UeLocation) : Option UeLocation × Reply :=
  match i.screen with
  | some r => (none, r)
  | none => match lookup cache now ue g core with
    | some l => (some l, ok200)
    | none => (none, notFound)

/-- No location leaves the EES for an unauthorized consumer. -/
theorem fetch_unauthorized (cache : LocationCache) (now : Nat) (ue g : String)
    (core : String → String → Option UeLocation) :
    fetch { authorized := false } cache now ue g core = (none, { status := 403 }) := rfl

/-- The EES may redirect a `Fetch`. -/
@[req "REQ-29558-5.3.2.2.2-007"]
theorem fetch_redirect (rd : Redirect) (cache : LocationCache) (now : Nat) (ue g : String)
    (core : String → String → Option UeLocation) :
    fetch { redirect := some rd } cache now ue g core = (none, rd.reply) := rfl

/-! ## User consent for a fetch (clause 5.3.2.2.3) -/

/-- The EES is the consent enforcement entity when consent management is required by local
regulation or operator policy and it accesses the 5GC itself. -/
@[req "REQ-29558-5.3.2.2.3-001" "REQ-29558-5.3.2.2.3-002" "REQ-29558-5.3.2.3.3-001"
  "REQ-29558-5.3.2.3.3-002"]
def consentEnforcedBy (required accesses5gcDirectly : Bool) : Bool :=
  required && accesses5gcDirectly

/-- A `Fetch` under consent management: the EES asks the UDM for the consent of the UE and
rejects the request with `USER_CONSENT_NOT_GRANTED` when there is none. -/
@[req "REQ-29558-5.3.2.2.3-003" "REQ-29558-5.3.2.2.3-004" "REQ-29558-5.3.2.2.3-005"
  "REQ-29558-5.3.2.2.3-006"]
def consentedFetch (enforced : Bool) (consent : String → Bool) (i : Incoming)
    (cache : LocationCache) (now : Nat) (ue g : String)
    (core : String → String → Option UeLocation) : Option UeLocation × Reply :=
  if enforced && !consent ue then (none, forbidden "USER_CONSENT_NOT_GRANTED")
  else fetch i cache now ue g core

/-- Under consent management a location is only given for a consenting UE. -/
theorem consentedFetch_consent (consent : String → Bool) (i : Incoming)
    (cache : LocationCache) (now : Nat) (ue g : String)
    (core : String → String → Option UeLocation) (l : UeLocation)
    (h : (consentedFetch true consent i cache now ue g core).1 = some l) : consent ue = true := by
  unfold consentedFetch at h
  split at h
  · simp at h
  · rename_i hc
    simpa using hc

/-! ## Subscriptions (clause 5.3.2.3) -/

/-- An "Individual Location Information Subscription". -/
structure LocSub where
  easId : String
  ueIds : List String
  groupId : Option String := none
  notificationDestination : String
  revocationNotifUri : Option String := none
  /-- The consumer indicated support of the `UserConsentRevocation` feature. -/
  revocationFeature : Bool := false
  expiry : Option Nat := none
  deriving Repr, DecidableEq

/-- What the EES keeps for location subscriptions. -/
structure LocState where
  subs : Store LocSub := []
  /-- UE consent revocation subscriptions at the UDM, per subscription. -/
  udm : List (String × String) := []
  /-- Location subscriptions at the 5GC network entities, per subscription and UE. -/
  core : List (String × String) := []
  deriving Repr, DecidableEq

/-- Where the EES can get a location from. -/
inductive Source
  | nef | scef | lcs | nefAnalytics | nwdaf
  deriving Repr, DecidableEq

/-- The location comes from the NEF, the SCEF or LCS. -/
@[req "REQ-29558-5.3.2.3.2-006"]
def locationSources : List Source := [.nef, .scef, .lcs]

/-- Mobility analytics may come from the NEF or the NWDAF. -/
@[req "REQ-29558-5.3.2.3.2-007"]
def analyticsSources : List Source := [.nefAnalytics, .nwdaf]

/-- The `POST` creating a subscription. -/
@[req "REQ-29558-5.3.2.3.2-001"]
def subscribeRequest : HttpReq :=
  { method := .post, uri := "eees-uelocation/v1/subscriptions", body := some "LocationSubscription" }

/-- The new subscription resource is stored and the 5GC subscriptions set up. -/
@[req "REQ-29558-5.3.2.3.2-010"]
def storeSub (st : LocState) (id : String) (sub : LocSub) : LocState :=
  { st with subs := st.subs.put id sub, core := st.core ++ sub.ueIds.map ((id, ·)) }

/-- `201 Created` with the URI of the subscription. -/
@[req "REQ-29558-5.3.2.3.2-011"]
def subscriptionCreated (id : String) : Reply :=
  created (subscribeRequest.uri ++ "/" ++ id)

/-- The reception of a subscription without consent management. -/
@[req "REQ-29558-5.3.2.3.2-002" "REQ-29558-5.3.2.3.2-003" "REQ-29558-5.3.2.3.2-004"
  "REQ-29558-5.3.2.3.2-005"]
def subscribe (i : Incoming) (st : LocState) (id : String) (sub : LocSub) : LocState × Reply :=
  serve i st (fun s => (storeSub s id sub, subscriptionCreated id))

/-- A subscriber with an expiration time sends an update before it passes. -/
@[req "REQ-29558-5.3.2.3.2-008"]
def locSubRefreshBeforeExpiry (sent : Nat) (sub : LocSub) : Bool :=
  refreshInTime sent sub.expiry

/-- Otherwise the EES treats it as unsubscribed and deletes the resource. -/
@[req "REQ-29558-5.3.2.3.2-009"]
def expireLocSubs (now : Nat) (st : LocState) : LocState :=
  { st with subs := st.subs.filter fun e => e.2.expiry.all (now < ·) }

/-- No expired subscription is left. -/
theorem expireLocSubs_live (now : Nat) (st : LocState) :
    ∀ e ∈ (expireLocSubs now st).subs, e.2.expiry.all (now < ·) = true := by
  intro e he
  exact (List.mem_filter.mp he).2

/-! ## User consent for a subscription (clause 5.3.2.3.3) -/

/-- The UEs of a request whose consent is granted. -/
@[req "REQ-29558-5.3.2.3.3-006"]
def consented (consent : String → Bool) (ues : List String) : List String := ues.filter consent

/-- The creation of a subscription under consent management. A consumer without the
`UserConsentRevocation` feature is rejected; otherwise the subscription is accepted only for
the consenting UEs, with revocation subscriptions at the UDM for exactly those UEs. -/
@[req "REQ-29558-5.3.2.3.3-003" "REQ-29558-5.3.2.3.3-004" "REQ-29558-5.3.2.3.3-005"
  "REQ-29558-5.3.2.3.3-008"]
def subscribeConsented (consent : String → Bool) (i : Incoming) (st : LocState) (id : String)
    (sub : LocSub) : LocState × Reply :=
  serve i st fun s =>
    if !sub.revocationFeature then (s, forbidden "CONSENT_REVOCATION_NOT_SUPPORTED")
    else
      let granted := consented consent sub.ueIds
      if granted.isEmpty then (s, forbidden "USER_CONSENT_NOT_GRANTED")
      else
        let s' := storeSub s id { sub with ueIds := granted }
        ({ s' with udm := s'.udm ++ granted.map ((id, ·)) }, subscriptionCreated id)

/-- The revocation subscriptions at the UDM are made only for consenting UEs. -/
@[req "REQ-29558-5.3.2.3.3-007"]
theorem subscribeConsented_udm (consent : String → Bool) (i : Incoming) (st : LocState)
    (id : String) (sub : LocSub) (u : String × String)
    (hu : u ∈ (subscribeConsented consent i st id sub).1.udm) :
    u ∈ st.udm ∨ (u.1 = id ∧ consent u.2 = true) := by
  unfold subscribeConsented serve at hu
  split at hu
  · exact .inl hu
  · dsimp only at hu
    split at hu
    · exact .inl hu
    · split at hu
      · exact .inl hu
      · simp only [storeSub, List.mem_append, List.mem_map] at hu
        rcases hu with hu | ⟨x, hx, rfl⟩
        · exact .inl hu
        · exact .inr ⟨rfl, (List.mem_filter.mp hx).2⟩

/-- A request for UEs without any consent is rejected and creates nothing. -/
@[req "REQ-29558-5.3.2.3.3-009"]
theorem subscribeConsented_none (consent : String → Bool) (st : LocState) (id : String)
    (sub : LocSub) (hf : sub.revocationFeature = true) (hc : ∀ u ∈ sub.ueIds, consent u = false) :
    subscribeConsented consent {} st id sub = (st, forbidden "USER_CONSENT_NOT_GRANTED") := by
  have h : consented consent sub.ueIds = [] := by
    simp only [consented, List.filter_eq_nil_iff]
    intro u hu
    simp [hc u hu]
  simp [subscribeConsented, serve, Incoming.screen, hf, h]

/-- The URI for revocation notifications is given in the creation request. -/
@[req "REQ-29558-5.3.2.3.3-010"]
def hasRevocationUri (sub : LocSub) : Bool := sub.revocationNotifUri.isSome

/-- The consumer may change that URI in a later `PUT` or `PATCH`. -/
@[req "REQ-29558-5.3.2.3.3-011" "REQ-29558-5.3.2.5.3-004" "REQ-29558-8.2.5.2.3-001"]
def withRevocationUri (sub : LocSub) (uri : Option String) : LocSub :=
  { sub with revocationNotifUri := uri.orElse fun _ => sub.revocationNotifUri }

/-! ## Revocation of consent -/

/-- The EES stops processing the data of the UEs whose consent is revoked. -/
@[req "REQ-29558-5.3.2.3.3-013" "REQ-29558-5.3.2.5.3-006"]
def keptUes (revoked ues : List String) : List String := ues.filter (!revoked.contains ·)

/-- The UE leaves the subscription resource and the related 5GC subscriptions. -/
@[req "REQ-29558-5.3.2.3.3-015" "REQ-29558-5.3.2.5.3-008" "REQ-29558-5.3.2.5.3-014"]
def removeUes (st : LocState) (id : String) (revoked : List String) : LocState :=
  { st with
    subs := st.subs.map fun e =>
      if e.1 = id then (e.1, { e.2 with ueIds := keptUes revoked e.2.ueIds }) else e
    core := st.core.filter fun c => !(c.1 == id && revoked.contains c.2) }

/-- The EES unsubscribes from the revocation notifications of these UEs at the UDM. -/
@[req "REQ-29558-5.3.2.3.3-016" "REQ-29558-5.3.2.5.3-007"]
def unsubscribeUdm (st : LocState) (id : String) (revoked : List String) : LocState :=
  { st with udm := st.udm.filter fun c => !(c.1 == id && revoked.contains c.2) }

/-- The consent revocation notification: a `POST` to the revocation notification URI with the
`ConsentRevocNotif` naming the UEs. -/
@[req "REQ-29558-5.3.2.4.3-001" "REQ-29558-5.3.2.3.3-014" "REQ-29558-5.3.2.5.3-010"]
def revocationNotice (sub : LocSub) (_revoked : List String) : Option HttpReq :=
  sub.revocationNotifUri.map (notification · "ConsentRevocNotif")

/-- What the EES does on becoming aware that consent is revoked for some UEs. -/
@[req "REQ-29558-5.3.2.3.3-012"]
def revoke (st : LocState) (id : String) (revoked : List String) : LocState × Option HttpReq :=
  match st.subs.get id with
  | none => (st, none)
  | some sub => (unsubscribeUdm (removeUes st id revoked) id revoked, revocationNotice sub revoked)

/-- After a revocation no 5GC or UDM subscription for a revoked UE remains for this
subscription. -/
theorem revoke_removes (st : LocState) (id : String) (revoked : List String)
    (h : st.subs.get id ≠ none) (u : String) (hu : u ∈ revoked) :
    (id, u) ∉ (revoke st id revoked).1.core ∧ (id, u) ∉ (revoke st id revoked).1.udm := by
  unfold revoke
  split
  · exact absurd ‹_› h
  · constructor <;> simp [unsubscribeUdm, removeUes, hu]

/-- The consumer stops processing the data of the revoked UEs. -/
@[req "REQ-29558-5.3.2.3.3-017" "REQ-29558-5.3.2.5.3-011" "REQ-29558-5.3.2.5.3-012"]
def consumerStops (processing revoked : List String) : List String := keptUes revoked processing

/-- When consent is revoked for all the UEs, the consumer deletes the subscription. -/
@[req "REQ-29558-5.3.2.3.3-018"]
def consumerAfterRevocation (id : String) (sub : LocSub) (revoked : List String) :
    Option HttpReq :=
  if (keptUes revoked sub.ueIds).isEmpty then
    some { method := .delete, uri := subscribeRequest.uri ++ "/" ++ id }
  else none

theorem consumerStops_not_revoked (p revoked : List String) (u : String)
    (h : u ∈ consumerStops p revoked) : u ∉ revoked := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-! ## Notifications (clause 5.3.2.4) -/

/-- A location report: the UE, its location and whether it is predicted. -/
structure Report where
  ue : String
  location : UeLocation
  predicted : Bool := false
  deriving Repr, DecidableEq

/-- The notification of location events goes to the notification destination. -/
@[req "REQ-29558-5.3.2.4.2-001" "REQ-29558-8.2.5.2.2-001"]
def locationNotification (sub : LocSub) : HttpReq :=
  notification sub.notificationDestination "LocationNotification"

/-- Each report is an actual or a predicted location of a subscribed UE. -/
@[req "REQ-29558-5.3.2.4.2-002"]
def reportsFor (sub : LocSub) (events : List Report) : List Report :=
  events.filter (sub.ueIds.contains ·.ue)

/-- The EES may adapt the location to the format that the consumer asked for. -/
@[req "REQ-29558-5.3.2.4.2-003"]
def adaptFormat (format : String → String) (r : Report) : Report :=
  { r with location := { r.location with value := format r.location.value } }

/-- After a revocation the notifications report no revoked UE. -/
theorem reportsFor_after_revocation (sub : LocSub) (revoked : List String) (events : List Report)
    (r : Report) (h : r ∈ reportsFor { sub with ueIds := keptUes revoked sub.ueIds } events) :
    r.ue ∉ revoked := by
  have h2 := (List.mem_filter.mp h).2
  simp only [keptUes, List.contains_eq_mem, List.mem_filter] at h2
  simpa using (of_decide_eq_true h2).2

/-- The consumer acknowledges the notification with `204 No Content`, or answers with an error
status or a redirection. -/
@[req "REQ-29558-5.3.2.4.2-004" "REQ-29558-5.3.2.4.2-005" "REQ-29558-5.3.2.4.2-006"]
def locationAck (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) : Reply :=
  consumerReply failure rd

/-- The same answers to a revocation notification; a successful one also stops processing. -/
@[req "REQ-29558-5.3.2.4.3-002" "REQ-29558-5.3.2.4.3-003" "REQ-29558-5.3.2.4.3-004"]
def revocationAck (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect)
    (processing revoked : List String) : Reply × List String :=
  (consumerReply failure rd,
    if (consumerReply failure rd).ok then consumerStops processing revoked else processing)

/-! ## Updates (clause 5.3.2.5) -/

/-- A `PATCH` with a `LocationSubscriptionPatch`, or a `PUT` with a `LocationSubscription`. -/
@[req "REQ-29558-5.3.2.5.2-001" "REQ-29558-5.3.2.5.2-002" "REQ-29558-5.3.2.5.2-003"]
def updateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := subscribeRequest.uri ++ "/" ++ id
    body := some (if isPatch then "LocationSubscriptionPatch" else "LocationSubscription") }

/-- A `PUT` does not change `easId`, `ueIds` or `groupId`. -/
@[req "REQ-29558-5.3.2.5.2-004"]
def putSub (new old : LocSub) : Option LocSub :=
  if new.easId = old.easId ∧ new.ueIds = old.ueIds ∧ new.groupId = old.groupId then some new
  else none

theorem putSub_keeps (n o r : LocSub) (h : putSub n o = some r) :
    r.easId = o.easId ∧ r.ueIds = o.ueIds ∧ r.groupId = o.groupId := by
  unfold putSub at h
  split at h
  · rename_i hk
    simp only [Option.some.injEq] at h
    subst h
    exact hk
  · simp at h

/-- The EES updates the targeted resource and answers `200 OK` with it or `204 No Content`. -/
@[req "REQ-29558-5.3.2.5.2-012" "REQ-29558-5.3.2.5.2-013" "REQ-29558-5.3.2.5.2-014"]
def changeSub (st : LocState) (id : String) (change : LocSub → Option LocSub)
    (returnBody : Bool) : LocState × Reply :=
  let r := updateIn st.subs id change refused (okOrNoContent returnBody)
  ({ st with subs := r.1 }, r.2)

/-- The reception of an update. -/
@[req "REQ-29558-5.3.2.5.2-005" "REQ-29558-5.3.2.5.2-006" "REQ-29558-5.3.2.5.2-007"
  "REQ-29558-5.3.2.5.2-008"]
def updateSub (i : Incoming) (st : LocState) (id : String) (change : LocSub → Option LocSub)
    (returnBody : Bool) : LocState × Reply :=
  serve i st (changeSub · id change returnBody)

/-- The EES may redirect an update. -/
@[req "REQ-29558-5.3.2.5.2-009"]
theorem updateSub_redirect (rd : Redirect) (st : LocState) (id : String)
    (f : LocSub → Option LocSub) (b : Bool) :
    updateSub { redirect := some rd } st id f b = (st, rd.reply) := rfl

/-- A new or changed expiration time is refreshed before it passes. -/
@[req "REQ-29558-5.3.2.5.2-010"]
def refreshAfterUpdate (sent : Nat) (sub : LocSub) : Bool := refreshInTime sent sub.expiry

/-- Without the update in time the subscription is deleted. -/
@[req "REQ-29558-5.3.2.5.2-011"]
theorem expired_after_update (now T : Nat) (st : LocState) (id : String) (sub : LocSub)
    (hT : sub.expiry = some T) (h : T ≤ now) : (id, sub) ∉ (expireLocSubs now st).subs := by
  intro he
  have := expireLocSubs_live now st (id, sub) he
  simp [hT] at this
  omega

/-! ## User consent for an update (clause 5.3.2.5.3) -/

/-- Consent enforcement also applies to updates. -/
@[req "REQ-29558-5.3.2.5.3-001" "REQ-29558-5.3.2.5.3-002"]
def consentEnforcedOnUpdate (required accesses5gcDirectly : Bool) : Bool :=
  consentEnforcedBy required accesses5gcDirectly

/-- An update under consent management, on a subscription some of whose UEs revoked their
consent: the revoked UEs are removed and the request is processed for the others only. When
none is left the request is rejected. -/
@[req "REQ-29558-5.3.2.5.3-003" "REQ-29558-5.3.2.5.3-005" "REQ-29558-5.3.2.5.3-009"
  "REQ-29558-5.3.2.5.3-013"]
def updateConsented (revoked : List String) (st : LocState) (id : String)
    (change : LocSub → Option LocSub) (returnBody : Bool) : LocState × Reply :=
  match st.subs.get id with
  | none => (st, notFound)
  | some sub =>
    if (keptUes revoked sub.ueIds).isEmpty then
      (st, forbidden "USER_CONSENT_NOT_GRANTED")
    else changeSub (revoke st id revoked).1 id change returnBody

/-- When every UE of the subscription revoked, the update changes nothing. -/
theorem updateConsented_all_revoked (revoked : List String) (st : LocState) (id : String)
    (f : LocSub → Option LocSub) (b : Bool) (sub : LocSub) (hg : st.subs.get id = some sub)
    (h : ∀ u ∈ sub.ueIds, u ∈ revoked) :
    updateConsented revoked st id f b = (st, forbidden "USER_CONSENT_NOT_GRANTED") := by
  have hk : keptUes revoked sub.ueIds = [] := by
    simp only [keptUes, List.filter_eq_nil_iff]
    intro u hu
    simp [h u hu]
  simp [updateConsented, hg, hk]

/-! ## Unsubscription (clause 5.3.2.6) -/

/-- A `DELETE` on the individual subscription. -/
@[req "REQ-29558-5.3.2.6.2-001"]
def unsubscribeRequest (id : String) : HttpReq :=
  { method := .delete, uri := subscribeRequest.uri ++ "/" ++ id }

/-- The EES deletes the resource, answers `204 No Content` and may drop the 5GC
subscriptions. -/
@[req "REQ-29558-5.3.2.6.2-004" "REQ-29558-5.3.2.6.2-005"]
def deleteSub (dropCore : Bool) (st : LocState) (id : String) : LocState × Reply :=
  let r := deleteIn st.subs id
  ({ st with
     subs := r.1
     core := if dropCore && r.2.ok then st.core.filter (·.1 != id) else st.core }, r.2)

/-- The reception of an unsubscription. -/
@[req "REQ-29558-5.3.2.6.2-002" "REQ-29558-5.3.2.6.2-003" "REQ-29558-5.3.2.6.2-006"]
def unsubscribe (i : Incoming) (dropCore : Bool) (st : LocState) (id : String) :
    LocState × Reply :=
  serve i st (deleteSub dropCore · id)

/-- The EES may redirect an unsubscription. -/
@[req "REQ-29558-5.3.2.6.2-007"]
theorem unsubscribe_redirect (rd : Redirect) (b : Bool) (st : LocState) (id : String) :
    unsubscribe { redirect := some rd } b st id = (st, rd.reply) := rfl

/-- After a successful unsubscription the subscription is gone. -/
theorem unsubscribe_gone (b : Bool) (st : LocState) (id : String) :
    (unsubscribe {} b st id).1.subs.get id = none := by
  have h : unsubscribe {} b st id = deleteSub b st id := rfl
  rw [h]
  exact deleteIn_get st.subs id

end FiveGLean.TS29558.Procs.Location
