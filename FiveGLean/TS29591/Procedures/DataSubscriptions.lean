/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29591.Procedures.Core

/-!
# TS 29.591 clauses 4.3 to 4.6: subscriptions that the NEF serves from the UDR

EAS Deployment information, Traffic Influence Data, ECS Address Configuration Information and
DNAI mapping information share one pattern: the NEF asks the UDR when a consumer subscribes (or
changes a subscription), creates the resource only if the UDR answers successfully, and notifies
the consumer when the data changes. The pattern is modelled once; the four services instantiate
it with their attributes.
-/

namespace FiveGLean.TS29591.Procs.Data

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.TS29591.Procs

/-- A subscription held by the NEF: where to notify and the body of the request. -/
structure Sub where
  notifUri : String
  corrId : String
  body : Body := []
  deriving Repr, DecidableEq

/-- The subscriptions of one of the four services, with the identifiers that the NEF has
subscribed at the UDR. -/
structure State where
  subs : Store Sub := []
  udr : List String := []
  deriving Repr

/-- The name of one of the four services and the data type of its subscriptions. -/
structure Service where
  api : String
  subscriptionType : String
  notificationType : String
  deriving Repr, DecidableEq

/-- `Nnef_EASDeployment`. -/
def easDeployment : Service :=
  ⟨"nnef-eas-deployment", "EasDeploySubData", "EasDeployInfoNotif"⟩

/-- `Nnef_TrafficInfluenceData`. -/
def trafficInfluence : Service :=
  ⟨"nnef-traffic-influence-data", "TrafficInfluDataSub", "TrafficInfluDataNotify"⟩

/-- `Nnef_ECSAddress`. -/
def ecsAddress : Service :=
  ⟨"nnef-ecs-addr-cfg-info", "EcsAddrCfgInfoSub", "EcsAddrCfgInfoNotification"⟩

/-- `Nnef_DNAIMapping`. -/
def dnaiMapping : Service := ⟨"nnef-dnai-mapping", "DnaiMapSub", "DnaiMapUpdateNotif"⟩

/-- The collection of subscriptions of a service. -/
def Service.collection (v : Service) : String := v.api ++ "/v1/subscriptions"

/-! ## The generic operations -/

/-- What the UDR returns: the data that matches the subscription, possibly none. -/
abbrev UdrData := List String

/-- Create: the NEF subscribes at the UDR first; it creates its resource only when the UDR
answers successfully, and otherwise relays the error. -/
def create (v : Service) (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (immediate : Bool) : State × Answer (Sub × UdrData) :=
  match udr with
  | .refused st c => (s, { reply := relay st.val c })
  | .accepted data =>
    ({ subs := s.subs.put id sub, udr := id :: s.udr.erase id },
     { reply := created (v.collection ++ "/" ++ id),
       body := some (sub, if immediate then data else []) })

/-- Change a subscription: again the UDR first. -/
def update (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (immediate withBody : Bool) : State × Answer (Sub × UdrData) :=
  match s.subs.get id with
  | none => (s, { reply := notFound })
  | some _ => match udr with
    | .refused st c => (s, { reply := relay st.val c })
    | .accepted data =>
      ({ s with subs := s.subs.put id sub },
       updated withBody (sub, if immediate then data else []))

/-- Delete: the individual resource and the subscription at the UDR. -/
def delete (s : State) (id : String) : State × Reply :=
  match s.subs.get id with
  | none => (s, notFound)
  | some _ => ({ subs := s.subs.del id, udr := s.udr.filter (· != id) }, noContent)

/-- The NEF's resources and its subscriptions at the UDR agree. -/
def Synced (s : State) : Prop := ∀ id, (s.subs.get id).isSome = true ↔ id ∈ s.udr

theorem synced_empty : Synced {} := by
  intro id
  simp [Store.get]

theorem get_put_of_ne {α : Type} (s : Store α) (id k : String) (a : α) (h : k ≠ id) :
    (s.put id a).get k = s.get k := by
  simp only [Store.put, Store.get, Store.del, List.find?_cons]
  have h1 : (id == k) = false := by simpa using fun e => h e.symm
  rw [h1]
  dsimp only
  congr 1
  induction s with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filter_cons, bne_iff_ne, ne_eq]
    by_cases hx : x.1 = id
    · have : (x.1 == k) = false := by rw [hx]; simpa using fun e => h e.symm
      simp [hx, h1, ih]
    · by_cases hk : x.1 = k
      · simp [hk, h]
      · have : (x.1 == k) = false := by simpa using hk
        simp [hx, this, ih]

theorem get_del_of_ne {α : Type} (s : Store α) (id k : String) (h : k ≠ id) :
    (s.del id).get k = s.get k := by
  unfold Store.get Store.del
  congr 1
  induction s with
  | nil => rfl
  | cons x t ih =>
    simp only [List.filter_cons, bne_iff_ne, ne_eq]
    by_cases hx : x.1 = id
    · have : (x.1 == k) = false := by rw [hx]; simpa using fun e => h e.symm
      simp [hx, ih, show (id == k) = false by simpa using fun e => h e.symm]
    · by_cases hk : x.1 = k
      · simp [hk, h]
      · have : (x.1 == k) = false := by simpa using hk
        simp [hx, this, ih]

theorem synced_create (v : Service) (udr : Upstream UdrData) (s : State) (id : String)
    (sub : Sub) (imm : Bool) (h : Synced s) : Synced (create v udr s id sub imm).1 := by
  unfold create
  cases udr with
  | refused st c => exact h
  | accepted data =>
    intro k
    by_cases hk : k = id
    · subst hk
      simp [Store.get_put]
    · rw [get_put_of_ne _ _ _ _ hk]
      simp only [List.mem_cons, hk, false_or]
      rw [h k, List.mem_erase_of_ne hk]

theorem synced_update (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (imm b : Bool) (h : Synced s) : Synced (update udr s id sub imm b).1 := by
  unfold update
  split
  · exact h
  · rename_i old hg
    cases udr with
    | refused st c => exact h
    | accepted data =>
      intro k
      by_cases hk : k = id
      · subst hk
        have : (s.subs.get k).isSome = true := by rw [hg]; rfl
        simp [Store.get_put, (h k).mp this]
      · simp only
        rw [get_put_of_ne _ _ _ _ hk]
        exact h k

theorem synced_delete (s : State) (id : String) (h : Synced s) : Synced (delete s id).1 := by
  unfold delete
  split
  · exact h
  · intro k
    by_cases hk : k = id
    · subst hk
      simp [Store.get_del]
    · simp only
      rw [get_del_of_ne _ _ _ hk, h k]
      simp [List.mem_filter, hk]

/-- A refused UDR request creates nothing and the error is not a success. -/
theorem create_refused (v : Service) (s : State) (id : String) (sub : Sub) (imm : Bool)
    (st : { n : Nat // 400 ≤ n }) (c : Option String) :
    (create v (.refused st c) s id sub imm).1 = s ∧
      (create v (.refused st c) s id sub imm).2.reply.ok = false :=
  ⟨rfl, relay_refused_not_ok st c⟩

/-- A successful create answers `201 Created` with the URI of the new resource. -/
theorem create_accepted (v : Service) (s : State) (id : String) (sub : Sub) (imm : Bool)
    (data : UdrData) :
    (create v (.accepted data) s id sub imm).2.reply =
      created (v.collection ++ "/" ++ id) := rfl

/-- One notification for each subscription whose attributes match the changed data. -/
def notifications (v : Service) (matches_ : Sub → Bool) (s : State) :
    List (HttpReq × String) :=
  (s.subs.filter fun e => matches_ e.2).map fun e =>
    (notification e.2.notifUri v.notificationType, e.2.corrId)

/-- A notification only goes to a current subscriber that the data concerns. -/
theorem mem_notifications (v : Service) (m : Sub → Bool) (s : State) (n : HttpReq × String)
    (h : n ∈ notifications v m s) :
    ∃ e ∈ s.subs, m e.2 = true ∧ n.1.uri = e.2.notifUri ∧ n.2 = e.2.corrId := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨he1, he2⟩ := List.mem_filter.mp he
  exact ⟨e, he1, he2, rfl, rfl⟩

/-! ## EAS Deployment (clause 4.3) -/

/-- To subscribe to EAS deployment changes, the consumer sends a `POST` with an
`EasDeploySubData`. -/
@[req "REQ-29591-4.3.2.2.2-001" "REQ-29591-4.3.2.2.2-002"]
def easSubscribeRequest : HttpReq :=
  apiRequest .post easDeployment.api "subscriptions" (some easDeployment.subscriptionType)

/-- Mandatory attributes of an `EasDeploySubData`. -/
@[req "REQ-29591-4.3.2.2.2-003" "REQ-29591-4.3.2.2.2-004" "REQ-29591-4.3.2.2.2-005"
  "REQ-29591-4.3.2.2.2-006"]
def easMandatory : List String := ["eventId", "notifId", "notifUri"]

/-- Optional attributes of an `EasDeploySubData`. -/
@[req "REQ-29591-4.3.2.2.2-007" "REQ-29591-4.3.2.2.2-008" "REQ-29591-4.3.2.2.2-009"
  "REQ-29591-4.3.2.2.2-010"]
def easOptional : List String := ["immRep", "dnnSnssaiInfos", "appId"]

/-- The internal group identifier is the last optional attribute. -/
@[req "REQ-29591-4.3.2.2.2-011"]
def easOptionalGroup : List String := easOptional ++ ["interGroupId"]

/-- The NEF validates the consumer, fetches the information from the UDR and creates the
subscription; an error of the UDR creates nothing. -/
@[req "REQ-29591-4.3.2.2.2-012" "REQ-29591-4.3.2.2.2-013" "REQ-29591-4.3.2.2.2-014"
  "REQ-29591-4.3.2.2.2-016"]
def easCreate (validated : Bool) (udr : Upstream UdrData) (s : State) (id : String)
    (sub : Sub) (immRep : Bool) : State × Answer (Sub × UdrData) :=
  if validated then create easDeployment udr s id sub immRep
  else (s, { reply := { status := 403 } })

theorem easCreate_not_validated (udr : Upstream UdrData) (s : State) (id : String)
    (sub : Sub) (imm : Bool) : (easCreate false udr s id sub imm).1 = s := rfl

/-- With the immediate report indicator the response carries the currently available
information. -/
@[req "REQ-29591-4.3.2.2.2-015"]
def easImmediate (immRep : Bool) (available : UdrData) : UdrData :=
  if immRep then available else []

/-- To delete a subscription the consumer sends a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.3.2.3.2-001"]
def easUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete easDeployment.api ("subscriptions/" ++ id)

/-- The NEF deletes the resource with `204 No Content`; if it cannot, it answers with an
error. -/
@[req "REQ-29591-4.3.2.3.2-002" "REQ-29591-4.3.2.3.2-003"]
def easDelete (s : State) (id : String) : State × Reply := delete s id

/-- A change of the EAS deployment information is notified to the subscribers. -/
@[req "REQ-29591-4.3.2.4.2-001"]
def easNotifications (concerns : Sub → Bool) (s : State) : List (HttpReq × String) :=
  notifications easDeployment concerns s

/-- The notification carries the subscribed event id and the information. -/
@[req "REQ-29591-4.3.2.4.2-002"]
def easNotificationBody (sub : Sub) (info : UdrData) : Option String × UdrData :=
  (sub.body.lookup "eventId", info)

/-- The consumer confirms a received notification with `204 No Content`. -/
@[req "REQ-29591-4.3.2.4.2-003"]
def easAck : Reply := ackReply

/-! ## Traffic Influence Data (clause 4.4) -/

/-- To subscribe to Traffic Influence Data the consumer, for example an SMF, sends a `POST`
with a `TrafficInfluDataSub`. -/
@[req "REQ-29591-4.4.2.2.2-001" "REQ-29591-4.4.2.2.2-002"]
def tiSubscribeRequest : HttpReq :=
  apiRequest .post trafficInfluence.api "subscriptions"
    (some trafficInfluence.subscriptionType)

/-- A `TrafficInfluDataSub` names the notification URI and correlation id, and a DNN and/or a
slice. -/
@[req "REQ-29591-4.4.2.2.2-003" "REQ-29591-4.4.2.2.2-004" "REQ-29591-4.4.2.2.2-005"
  "REQ-29591-4.4.2.2.2-006"]
def tiValid (b : Body) : Bool :=
  carriesAll b ["notifUri", "notifCorrId"] && carriesAny b ["dnns", "snssais"]

/-- A body naming only a DNN is valid. -/
theorem tiValid_dnn :
    tiValid [("notifUri", "u"), ("notifCorrId", "c"), ("dnns", "internet")] = true := by decide

/-- A body naming neither a DNN nor a slice is not. -/
theorem tiValid_neither (b : Body) (h : carriesAny b ["dnns", "snssais"] = false) :
    tiValid b = false := by
  simp [tiValid, h]

/-- Optional attributes: the target UEs. -/
@[req "REQ-29591-4.4.2.2.2-007" "REQ-29591-4.4.2.2.2-008" "REQ-29591-4.4.2.2.2-009"
  "REQ-29591-4.4.2.2.2-010"]
def tiOptionalTarget : List String := ["supis", "anyUe", "hplmnId"]

/-- Optional attributes: UE addresses and reporting requirements. -/
@[req "REQ-29591-4.4.2.2.2-011" "REQ-29591-4.4.2.2.2-012"]
def tiOptionalRest : List String := ["ipv4Addrs", "ipv6Addrs", "rptInfo"]

/-- Create: retrieve and subscribe at the UDR, then create the resource; errors are relayed. -/
@[req "REQ-29591-4.4.2.2.2-013" "REQ-29591-4.4.2.2.2-014" "REQ-29591-4.4.2.2.2-015"
  "REQ-29591-4.4.2.2.2-017"]
def tiCreate (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (immReport : Bool) : State × Answer (Sub × UdrData) :=
  create trafficInfluence udr s id sub immReport

/-- With the immediate report indication the response carries the available data. -/
@[req "REQ-29591-4.4.2.2.2-016" "REQ-29591-4.4.2.2.3-006"]
def tiImmediate (immReport : Bool) (available : UdrData) : UdrData :=
  if immReport then available else []

/-- A modification is a `PUT` on the individual resource. -/
@[req "REQ-29591-4.4.2.2.3-001"]
def tiModifyRequest (id : String) : HttpReq :=
  apiRequest .put trafficInfluence.api ("subscriptions/" ++ id)
    (some trafficInfluence.subscriptionType)

/-- Modify: the UDR first, then `200 OK` with the representation or `204 No Content`. -/
@[req "REQ-29591-4.4.2.2.3-002" "REQ-29591-4.4.2.2.3-003" "REQ-29591-4.4.2.2.3-004"
  "REQ-29591-4.4.2.2.3-005"]
def tiModify (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (immReport withBody : Bool) : State × Answer (Sub × UdrData) :=
  update udr s id sub immReport withBody

/-- A redirected or failed modification changes nothing. -/
@[req "REQ-29591-4.4.2.2.3-007" "REQ-29591-4.4.2.2.3-008"]
def tiReceiveModify (i : Incoming) (udr : Upstream UdrData) (s : State) (id : String)
    (sub : Sub) (imm withBody : Bool) : State × Answer (Sub × UdrData) :=
  match i.screen with
  | some r => (s, { reply := r })
  | none => tiModify udr s id sub imm withBody

/-- The consumer deletes a subscription with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.4.2.3.2-001"]
def tiUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete trafficInfluence.api ("subscriptions/" ++ id)

/-- The NEF deletes the resource with `204 No Content`; redirection and errors change
nothing. -/
@[req "REQ-29591-4.4.2.3.2-002" "REQ-29591-4.4.2.3.2-003" "REQ-29591-4.4.2.3.2-004"]
def tiReceiveDelete (i : Incoming) (s : State) (id : String) : State × Reply :=
  serve i s (delete · id)

/-- Traffic Influence Data that the consumer subscribed to is notified to its URI. -/
@[req "REQ-29591-4.4.2.4.2-001"]
def tiNotifications (concerns : Sub → Bool) (s : State) : List (HttpReq × String) :=
  notifications trafficInfluence concerns s

/-- A `TrafficInfluDataNotify`: correlation id and data. -/
structure TiNotify where
  notifCorrId : String
  eventNotifications : UdrData
  upPathChgNotifUri : Option String := none
  upPathChgNotifCorreId : Option String := none
  deriving Repr, DecidableEq

/-- The notification of an HR-SBO PDU session's UP path change events carries the URI and
correlation id of the AF. -/
@[req "REQ-29591-4.4.2.4.2-002" "REQ-29591-4.4.2.4.2-003" "REQ-29591-4.4.2.4.2-004"
  "REQ-29591-4.4.2.4.2-005"]
def tiNotify (sub : Sub) (data : UdrData) (upPath : Option (String × String)) (hrSbo : Bool) :
    TiNotify :=
  let p := if hrSbo then upPath else none
  { notifCorrId := sub.corrId, eventNotifications := data,
    upPathChgNotifUri := p.map Prod.fst, upPathChgNotifCorreId := p.map Prod.snd }

theorem tiNotify_not_hrSbo (sub : Sub) (d : UdrData) (u : Option (String × String)) :
    (tiNotify sub d u false).upPathChgNotifUri = none := rfl

/-- The consumer acknowledges the notification with `204 No Content`, or redirects it. -/
@[req "REQ-29591-4.4.2.4.2-006" "REQ-29591-4.4.2.4.2-007"]
def tiConsumerAnswer (rd : Option Redirect) : Reply := consumerReply none rd

/-! ## ECS Address Configuration Information (clause 4.5) -/

/-- Subscribe with a `POST` of an `EcsAddrCfgInfoSub`. -/
@[req "REQ-29591-4.5.2.2.2-001" "REQ-29591-4.5.2.2.2-002"]
def ecsSubscribeRequest : HttpReq :=
  apiRequest .post ecsAddress.api "subscriptions" (some ecsAddress.subscriptionType)

/-- The mandatory attributes of an `EcsAddrCfgInfoSub`. -/
@[req "REQ-29591-4.5.2.2.2-003" "REQ-29591-4.5.2.2.2-004" "REQ-29591-4.5.2.2.2-005"]
def ecsValid (b : Body) : Bool := carriesAll b ["notifUri", "notifCorrId"]

/-- The optional attributes. -/
@[req "REQ-29591-4.5.2.2.2-006" "REQ-29591-4.5.2.2.2-007" "REQ-29591-4.5.2.2.2-008"
  "REQ-29591-4.5.2.2.2-009"]
def ecsOptional : List String := ["dnns", "snssais", "immRepInd"]

/-- Create: retrieve and subscribe at the UDR, then create the resource; errors are relayed. -/
@[req "REQ-29591-4.5.2.2.2-010" "REQ-29591-4.5.2.2.2-011" "REQ-29591-4.5.2.2.2-012"
  "REQ-29591-4.5.2.2.2-014"]
def ecsCreate (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (immRepInd : Bool) : State × Answer (Sub × UdrData) :=
  create ecsAddress udr s id sub immRepInd

/-- With the immediate report indication the response carries `immReports`. -/
@[req "REQ-29591-4.5.2.2.2-013" "REQ-29591-4.5.2.2.3-006"]
def ecsImmediate (immRepInd : Bool) (available : UdrData) : UdrData :=
  if immRepInd then available else []

/-- A modification is a `PUT`, or a `PATCH` of an `EcsAddrCfgInfoSubPatch`. -/
@[req "REQ-29591-4.5.2.2.3-001"]
def ecsModifyRequest (id : String) (patch : Bool) : HttpReq :=
  apiRequest (if patch then .patch else .put) ecsAddress.api ("subscriptions/" ++ id)
    (some (if patch then "EcsAddrCfgInfoSubPatch" else ecsAddress.subscriptionType))

/-- Modify: the UDR first, then `200 OK` with the representation or `204 No Content`. -/
@[req "REQ-29591-4.5.2.2.3-002" "REQ-29591-4.5.2.2.3-003" "REQ-29591-4.5.2.2.3-004"
  "REQ-29591-4.5.2.2.3-005"]
def ecsModify (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub)
    (immRepInd withBody : Bool) : State × Answer (Sub × UdrData) :=
  update udr s id sub immRepInd withBody

/-- A redirected or failed modification changes nothing. -/
@[req "REQ-29591-4.5.2.2.3-007" "REQ-29591-4.5.2.2.3-008"]
def ecsReceiveModify (i : Incoming) (udr : Upstream UdrData) (s : State) (id : String)
    (sub : Sub) (imm withBody : Bool) : State × Answer (Sub × UdrData) :=
  match i.screen with
  | some r => (s, { reply := r })
  | none => ecsModify udr s id sub imm withBody

/-- Delete with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.5.2.3.2-001"]
def ecsUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete ecsAddress.api ("subscriptions/" ++ id)

/-- The NEF deletes the resource with `204 No Content`; redirection and errors change
nothing. -/
@[req "REQ-29591-4.5.2.3.2-002" "REQ-29591-4.5.2.3.2-003" "REQ-29591-4.5.2.3.2-004"]
def ecsReceiveDelete (i : Incoming) (s : State) (id : String) : State × Reply :=
  serve i s (delete · id)

/-- Changes of the configuration information are notified to the subscribers. -/
@[req "REQ-29591-4.5.2.4.2-001"]
def ecsNotifications (concerns : Sub → Bool) (s : State) : List (HttpReq × String) :=
  notifications ecsAddress concerns s

/-- An `EcsAddrCfgInfoNotification`: correlation id and `ecsAddrCfgInfo`. -/
@[req "REQ-29591-4.5.2.4.2-002" "REQ-29591-4.5.2.4.2-003" "REQ-29591-4.5.2.4.2-004"]
def ecsNotificationBody (sub : Sub) (info : UdrData) : String × UdrData := (sub.corrId, info)

/-- The consumer acknowledges the notification with `204 No Content`, or redirects it. -/
@[req "REQ-29591-4.5.2.4.2-005" "REQ-29591-4.5.2.4.2-006"]
def ecsConsumerAnswer (rd : Option Redirect) : Reply := consumerReply none rd

/-! ## DNAI mapping (clause 4.6) -/

/-- Subscribe with a `POST` of a `DnaiMapSub`. -/
@[req "REQ-29591-4.6.2.2.2-001" "REQ-29591-4.6.2.2.2-002"]
def dnaiSubscribeRequest : HttpReq :=
  apiRequest .post dnaiMapping.api "subscriptions" (some dnaiMapping.subscriptionType)

/-- Create: on an error of the UDR no resource is created, and its application error is
relayed to the consumer. -/
@[req "REQ-29591-4.6.2.2.2-003" "REQ-29591-4.6.2.2.2-004" "REQ-29591-4.6.2.2.2-005"
  "REQ-29591-4.6.2.2.2-006"]
def dnaiCreate (udr : Upstream UdrData) (s : State) (id : String) (sub : Sub) :
    State × Answer (Sub × UdrData) :=
  create dnaiMapping udr s id sub false

/-- The application error of the UDR reaches the consumer. -/
theorem dnaiCreate_relays (s : State) (id : String) (sub : Sub)
    (st : { n : Nat // 400 ≤ n }) (c : String) :
    (dnaiCreate (.refused st (some c)) s id sub).2.reply.cause = some c := rfl

/-- Delete with a `DELETE` on the individual resource. -/
@[req "REQ-29591-4.6.2.3.2-001"]
def dnaiUnsubscribeRequest (id : String) : HttpReq :=
  apiRequest .delete dnaiMapping.api ("subscriptions/" ++ id)

/-- The NEF deletes the resource with `204 No Content`; redirection and errors change
nothing. -/
@[req "REQ-29591-4.6.2.3.2-002" "REQ-29591-4.6.2.3.2-003" "REQ-29591-4.6.2.3.2-004"]
def dnaiReceiveDelete (i : Incoming) (s : State) (id : String) : State × Reply :=
  serve i s (delete · id)

/-- Changes of the mapping information are notified to the subscribers. -/
@[req "REQ-29591-4.6.2.4.2-001"]
def dnaiNotifications (concerns : Sub → Bool) (s : State) : List (HttpReq × String) :=
  notifications dnaiMapping concerns s

/-- The consumer acknowledges the notification with `204 No Content`; on failure it answers
with an error status. -/
@[req "REQ-29591-4.6.2.4.2-002" "REQ-29591-4.6.2.4.2-003"]
def dnaiConsumerAnswer (failure : Option { n : Nat // 400 ≤ n }) : Reply :=
  consumerReply failure none

end FiveGLean.TS29591.Procs.Data
