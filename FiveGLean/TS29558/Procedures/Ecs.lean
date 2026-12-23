/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Operations

/-!
# TS 29.558 clauses 6.3 to 6.6: services of the Edge Configuration Server

Discovery of the target EES, the common EAS bindings (at most one per application group), the
ECS service provisioning (a custom operation and subscriptions) and the discovery of partner
ECSs.
-/

namespace FiveGLean.TS29558.Procs.Ecs

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## Target EES discovery (clause 6.3) -/

/-- A `GET` on the `EES Profiles` collection with the discovery filters as query parameters. -/
@[req "REQ-29558-6.3.2.2.2-001"]
def targetEesRequest : HttpReq := { method := .get, uri := "eecs-targeteesdiscovery/v1/ees-profiles" }

/-- An EES that the ECS knows: its endpoint and whether it serves an AC at a location. -/
structure EesInfo where
  endpoint : String
  serves : String → String → Bool

/-- The UE location: the one in the request, else the one the ECS knows, else the one it may
fetch from the 3GPP core network. -/
@[req "REQ-29558-6.3.2.2.2-006"]
def ueLocation (inRequest known : Option String) (fetched : Unit → Option String) :
    Option String :=
  (inRequest.orElse fun _ => known).orElse fun _ => fetched ()

/-- With a location in the request the 3GPP core network is not asked. -/
theorem ueLocation_request (l : String) (k : Option String) (f : Unit → Option String) :
    ueLocation (some l) k f = some l := rfl

/-- The target EESs: those that serve the AC at the UE location, with their endpoints. -/
@[req "REQ-29558-6.3.2.2.2-008" "REQ-29558-6.3.2.2.2-010"]
def targetEes (ac location : String) (known : List EesInfo) : List String :=
  (known.filter fun e => e.serves ac location).map (·.endpoint)

/-- Every endpoint returned is one of a known EES that serves the request. -/
theorem targetEes_serves (ac loc e : String) (k : List EesInfo) (h : e ∈ targetEes ac loc k) :
    ∃ x ∈ k, x.endpoint = e ∧ x.serves ac loc = true := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x, (List.mem_filter.mp hx).1, rfl, (List.mem_filter.mp hx).2⟩

/-- The reception of the discovery: identity and authorization, then `200 OK` with the list. -/
@[req "REQ-29558-6.3.2.2.2-002" "REQ-29558-6.3.2.2.2-003" "REQ-29558-6.3.2.2.2-004"
  "REQ-29558-6.3.2.2.2-005"]
def discoverTargetEes (i : Incoming) (ac location : String) (known : List EesInfo) :
    List String × Reply :=
  match i.screen with
  | some r => ([], r)
  | none => (targetEes ac location known, ok200)

/-- A successful discovery answers `200 OK`; a refused one returns no list. -/
@[req "REQ-29558-6.3.2.2.2-007" "REQ-29558-6.3.2.2.2-009"]
theorem discoverTargetEes_reply (i : Incoming) (ac loc : String) (k : List EesInfo) :
    ((discoverTargetEes i ac loc k).2 = ok200 ∧ i.screen = none) ∨
      (discoverTargetEes i ac loc k).1 = [] := by
  unfold discoverTargetEes
  split
  · exact .inr rfl
  · exact .inl ⟨rfl, ‹_›⟩

/-! ## Common EAS bindings (clause 6.4) -/

/-- The common EAS bound to an application group. -/
structure Binding where
  group : String
  easId : String
  endpoint : String
  deriving Repr, DecidableEq

/-- Bindings by binding identifier. -/
abbrev Bindings := Store Binding

def bindingsUri : String := "eecs-eim/v1/bindings"

/-- The binding of a group, if any. -/
def bindingOf (s : Bindings) (group : String) : Option Binding :=
  (s.find? fun e => e.2.group == group).map Prod.snd

/-- A `GET` on the collection with query parameters. -/
@[req "REQ-29558-6.4.2.2.2-001"]
def bindingGetRequest : HttpReq := { method := .get, uri := bindingsUri }

/-- The answer: `200 OK` with the binding, or `204 No Content` when there is none. -/
@[req "REQ-29558-6.4.2.2.2-004" "REQ-29558-6.4.2.2.2-005"]
def bindingReply (found : Option Binding) : Option Binding × Reply :=
  (found, okOrNoContent found.isSome)

/-- The reception of the retrieval: identity and authorization first. -/
@[req "REQ-29558-6.4.2.2.2-002" "REQ-29558-6.4.2.2.2-003" "REQ-29558-6.4.2.2.2-006"]
def getBinding (i : Incoming) (s : Bindings) (group : String) : Option Binding × Reply :=
  match i.screen with
  | some r => (none, r)
  | none => bindingReply (bindingOf s group)

/-- A `POST` of a `CommonEASBindReq` on the collection. -/
@[req "REQ-29558-6.4.2.3.2-001"]
def bindingStoreRequest : HttpReq :=
  { method := .post, uri := bindingsUri, body := some "CommonEASBindReq" }

/-- The extended problem details: the cause and the existing binding of the group. -/
structure ExistingCommonEas where
  reply : Reply
  existing : Binding
  deriving Repr, DecidableEq

/-- A group that already has a binding is refused with `403`, `EXISTING_COMMON_EAS` and the
existing binding. -/
@[req "REQ-29558-6.4.2.3.2-005" "REQ-29558-6.4.2.3.2-006" "REQ-29558-6.4.2.3.2-007"]
def refuseExisting (b : Binding) : ExistingCommonEas :=
  { reply := forbidden "EXISTING_COMMON_EAS", existing := b }

/-- The storage of a binding, refused when the group already has one. -/
def storeChecked (s : Bindings) (id : String) (b : Binding) :
    Bindings × Reply × Option Binding :=
  match bindingOf s b.group with
  | some old => (s, (refuseExisting old).reply, some (refuseExisting old).existing)
  | none => (s.put id b, created (bindingsUri ++ "/" ++ id), none)

/-- The reception of a storage: identity and authorization, then the storage. -/
@[req "REQ-29558-6.4.2.3.2-002" "REQ-29558-6.4.2.3.2-003" "REQ-29558-6.4.2.3.2-004"]
def storeBinding (i : Incoming) (s : Bindings) (id : String) (b : Binding) :
    Bindings × Reply × Option Binding :=
  match i.screen with
  | some r => (s, r, none)
  | none => storeChecked s id b

/-- A second storage for a group is refused and changes nothing. -/
theorem storeBinding_existing (s : Bindings) (id : String) (b old : Binding)
    (h : bindingOf s b.group = some old) :
    storeBinding {} s id b = (s, forbidden "EXISTING_COMMON_EAS", some old) := by
  simp [storeBinding, Incoming.screen, storeChecked, h, refuseExisting]

/-- An accepted storage gives the group its binding. -/
theorem storeBinding_bound (s : Bindings) (id : String) (b : Binding)
    (h : bindingOf s b.group = none) : bindingOf (storeBinding {} s id b).1 b.group = some b := by
  have e : (storeBinding {} s id b).1 = s.put id b := by
    simp [storeBinding, Incoming.screen, storeChecked, h]
  rw [e]
  simp [bindingOf, Store.put]

/-- A `PUT` replaces the binding, a `PATCH` changes parts of it. -/
@[req "REQ-29558-6.4.2.4.2-001" "REQ-29558-6.4.2.4.2-002" "REQ-29558-6.4.2.4.2-003"]
def bindingUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := bindingsUri ++ "/" ++ id
    body := some (if isPatch then "CommonEASBindPatch" else "CommonEASBind") }

/-- The answer: `200 OK` with the updated representation, or `204 No Content`. -/
@[req "REQ-29558-6.4.2.4.2-006" "REQ-29558-6.4.2.4.2-007"]
def changeBinding (s : Bindings) (id : String) (f : Binding → Option Binding)
    (returnBody : Bool) : Bindings × Reply :=
  updateIn s id f refused (okOrNoContent returnBody)

@[req "REQ-29558-6.4.2.4.2-004" "REQ-29558-6.4.2.4.2-005" "REQ-29558-6.4.2.4.2-008"]
def updateBinding (i : Incoming) (s : Bindings) (id : String) (f : Binding → Option Binding)
    (returnBody : Bool) : Bindings × Reply :=
  serve i s (changeBinding · id f returnBody)

@[req "REQ-29558-6.4.2.4.2-009"]
theorem updateBinding_redirect (rd : Redirect) (s : Bindings) (id : String)
    (f : Binding → Option Binding) (b : Bool) :
    updateBinding { redirect := some rd } s id f b = (s, rd.reply) := rfl

/-- A `DELETE` on the individual binding. -/
@[req "REQ-29558-6.4.2.5.2-001"]
def bindingDeleteRequest (id : String) : HttpReq :=
  { method := .delete, uri := bindingsUri ++ "/" ++ id }

/-- The reception of a deletion: identity and authorization, then removal. -/
@[req "REQ-29558-6.4.2.5.2-002" "REQ-29558-6.4.2.5.2-003" "REQ-29558-6.4.2.5.2-004"]
def deleteBinding (i : Incoming) (s : Bindings) (id : String) : Bindings × Reply :=
  serve i s (deleteIn · id)

@[req "REQ-29558-6.4.2.5.2-005"]
theorem deleteBinding_redirect (rd : Redirect) (s : Bindings) (id : String) :
    deleteBinding { redirect := some rd } s id = (s, rd.reply) := rfl

/-! ## Service provisioning (clause 6.5) -/

/-- Where an ECS is: in the home PLMN, or reached through roaming or federation. -/
inductive Scenario
  | home | roaming | federation
  deriving Repr, DecidableEq

/-- The API is exposed by an ECS (for example a partner ECS) only in roaming or federation
scenarios. -/
@[req "REQ-29558-6.5.1-001"]
def serviceProvisioningExposed : Scenario → Bool
  | .home => false
  | .roaming => true
  | .federation => true

/-- The `Request` custom operation. -/
@[req "REQ-29558-6.5.2.2.2-001"]
def provisioningRequest : HttpReq :=
  { method := .post, uri := "eecs-esp/v1/request", body := some "ServProvReq" }

/-- The requested provisioning information, `200 OK`; on failure the error status. -/
@[req "REQ-29558-6.5.2.2.2-002" "REQ-29558-6.5.2.2.2-003"]
def provisioning (i : Incoming) (info : String) : Option String × Reply :=
  match i.screen with
  | some r => (none, r)
  | none => (some info, ok200)

/-- A service provisioning subscription. -/
structure ProvSub where
  notifUri : String
  events : List String := []
  deriving Repr, DecidableEq

def provSubsUri : String := "eecs-esp/v1/subscriptions"

@[req "REQ-29558-6.5.2.3.2-001"]
def provSubscribeRequest : HttpReq :=
  { method := .post, uri := provSubsUri, body := some "ServProvSubsc" }

/-- `201 Created` with the representation and the `Location`; on failure the error status. -/
@[req "REQ-29558-6.5.2.3.2-002" "REQ-29558-6.5.2.3.2-003"]
def provSubscribe (i : Incoming) (s : Store ProvSub) (id : String) (x : ProvSub) :
    Store ProvSub × Reply :=
  serve i s (createIn · provSubsUri id x)

@[req "REQ-29558-6.5.2.4.2-001" "REQ-29558-6.5.2.4.2-002" "REQ-29558-6.5.2.4.2-003"]
def provUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := provSubsUri ++ "/" ++ id
    body := some (if isPatch then "ServProvSubscPatch" else "ServProvSubsc") }

/-- The ECS updates the resource and answers `200 OK` with it or `204 No Content`. -/
@[req "REQ-29558-6.5.2.4.2-004" "REQ-29558-6.5.2.4.2-005" "REQ-29558-6.5.2.4.2-006"]
def changeProvSub (s : Store ProvSub) (id : String) (f : ProvSub → Option ProvSub)
    (returnBody : Bool) : Store ProvSub × Reply :=
  updateIn s id f refused (okOrNoContent returnBody)

@[req "REQ-29558-6.5.2.4.2-007"]
def updateProvSub (i : Incoming) (s : Store ProvSub) (id : String)
    (f : ProvSub → Option ProvSub) (returnBody : Bool) : Store ProvSub × Reply :=
  serve i s (changeProvSub · id f returnBody)

@[req "REQ-29558-6.5.2.5.2-001"]
def provDeleteRequest (id : String) : HttpReq :=
  { method := .delete, uri := provSubsUri ++ "/" ++ id }

/-- `204 No Content` on success, an error status otherwise. -/
@[req "REQ-29558-6.5.2.5.2-002" "REQ-29558-6.5.2.5.2-003"]
def provUnsubscribe (i : Incoming) (s : Store ProvSub) (id : String) : Store ProvSub × Reply :=
  serve i s (deleteIn · id)

/-- Provisioning events are notified to the `notifUri` given at creation or update. -/
@[req "REQ-29558-6.5.2.6.2-001" "REQ-29558-9.4.6.2.4-001"]
def provNotification (x : ProvSub) : HttpReq := notification x.notifUri "ServProvNotif"

/-- A `PATCH` may replace the notification URI. -/
@[req "REQ-29558-9.4.6.2.5-001"]
def patchNotifUri (uri : Option String) (x : ProvSub) : ProvSub :=
  { x with notifUri := uri.getD x.notifUri }

@[req "REQ-29558-6.5.2.6.2-002" "REQ-29558-6.5.2.6.2-003"]
def provAck (failure : Option { n : Nat // 400 ≤ n }) : Reply := consumerReply failure none

/-! ## Discovery of partner ECSs (clause 6.6) -/

/-- A partner ECS: its endpoint, the federation it belongs to and whether the ECSP policies
allow sharing it with a consumer. -/
structure PartnerEcs where
  endpoint : String
  federation : String
  sharedWith : String → Bool

/-- The `Discover` custom operation on the `ECS Information` collection. -/
@[req "REQ-29558-6.6.2.2.2-001"]
def ecsDiscoveryRequest : HttpReq :=
  { method := .post, uri := "eecs-ecsdiscovery/v1/ecs-info/discover"
    body := some "ECSInfoDiscoveryReq" }

/-- The ECS information that may be shared: partners of the federation whose policy allows the
consumer. -/
@[req "REQ-29558-6.6.2.2.2-005"]
def shareable (federation consumer : String) (known : List PartnerEcs) : List String :=
  (known.filter fun e => e.federation == federation && e.sharedWith consumer).map (·.endpoint)

theorem shareable_policy (f c e : String) (k : List PartnerEcs) (h : e ∈ shareable f c k) :
    ∃ x ∈ k, x.endpoint = e ∧ x.sharedWith c = true ∧ x.federation = f := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have h2 := (List.mem_filter.mp hx).2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨x, (List.mem_filter.mp hx).1, rfl, h2.2, h2.1⟩

/-- The reception of the discovery: identity and authorization, then `200 OK` with the
information. -/
@[req "REQ-29558-6.6.2.2.2-002" "REQ-29558-6.6.2.2.2-003" "REQ-29558-6.6.2.2.2-004"
  "REQ-29558-6.6.2.2.2-007"]
def discoverEcs (i : Incoming) (federation consumer : String) (known : List PartnerEcs) :
    List String × Reply :=
  match i.screen with
  | some r => ([], r)
  | none => (shareable federation consumer known, ok200)

@[req "REQ-29558-6.6.2.2.2-006"]
theorem discoverEcs_failure (f c : String) (k : List PartnerEcs) (e : { n : Nat // 400 ≤ n }) :
    discoverEcs { failure := some e } f c k = ([], { status := e.val }) := rfl

/-- Updated ECS information is notified to the URI of the discovery request. -/
@[req "REQ-29558-6.6.2.3.2-001"]
def ecsNotification (notificationUri : String) : HttpReq :=
  notification notificationUri "EcsInfoDiscNotif"

@[req "REQ-29558-6.6.2.3.2-002" "REQ-29558-6.6.2.3.2-003"]
def ecsNotificationAck (failure : Option { n : Nat // 400 ≤ n }) : Reply :=
  consumerReply failure none

end FiveGLean.TS29558.Procs.Ecs
