/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Sessions

/-!
# TS 29.558 clauses 5.8 and 6.7: ACR management and ACR events subscriptions

The EES reports application context relocation (ACR) management events to subscribers, and the
ECS reports ACR events. Both are subscription resources with notifications. At the end, the
`Declare` custom operation with which a consumer tells the CAS the selected EES.
-/

namespace FiveGLean.TS29558.Procs.AcrEvents

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.TS29558.Procs.Sessions (PfdOutcome pfdRefusal pfdRefusal_not_ok)
open FiveGLean.Spec

/-! ## ACR management events at the EES (clause 5.8) -/

/-- An "Individual ACR Management Events Subscription". -/
structure MgmtSub where
  easId : String
  notificationDestination : String
  events : List String := []
  expiry : Option Nat := none
  deriving Repr, DecidableEq

abbrev MgmtSubs := Store MgmtSub

/-- The collection of ACR management event subscriptions. -/
def mgmtUri : String := "eees-acrmgntevent/v1/subscriptions"

/-- A `POST` with an `AcrMgntEventsSubscription`. -/
@[req "REQ-29558-5.8.2.2.2-001" "REQ-29558-5.8.2.2.2-002"]
def mgmtSubscribeRequest : HttpReq :=
  { method := .post, uri := mgmtUri, body := some "AcrMgntEventsSubscription" }

/-- The EES creates the subscription and answers `201 Created` with its representation and its
URI in the `Location` header. -/
@[req "REQ-29558-5.8.2.2.2-004" "REQ-29558-5.8.2.2.2-005"]
def createMgmtSub (s : MgmtSubs) (id : String) (x : MgmtSub) : MgmtSubs × Reply :=
  createIn s mgmtUri id x

/-- With the `EdgeApp_2` feature, a failing PFD provisioning of a 5GC without the service
refuses the request. -/
@[req "REQ-29558-5.8.2.2.2-007"]
def mgmtPfdRefusal (edgeApp2 : Bool) (o : PfdOutcome) : Option Reply := pfdRefusal edgeApp2 o

/-- The reception of a subscription: authorization, the PFD procedures when `EdgeApp_2` is
supported, then creation; a failure creates nothing. -/
@[req "REQ-29558-5.8.2.2.2-003" "REQ-29558-5.8.2.2.2-006"]
def subscribeMgmt (i : Incoming) (s : MgmtSubs) (id : String) (x : MgmtSub) (edgeApp2 : Bool)
    (o : PfdOutcome) : MgmtSubs × Reply :=
  serve i s fun s => match mgmtPfdRefusal edgeApp2 o with
    | some r => (s, r)
    | none => createMgmtSub s id x

/-- A refused PFD provisioning stores no subscription. -/
theorem subscribeMgmt_pfd_refused (s : MgmtSubs) (id : String) (x : MgmtSub) (o : PfdOutcome)
    (r : Reply) (h : pfdRefusal true o = some r) : subscribeMgmt {} s id x true o = (s, r) := by
  simp [subscribeMgmt, serve, Incoming.screen, mgmtPfdRefusal, h]

/-- A `PATCH` for a partial modification, a `PUT` for a full replacement. -/
@[req "REQ-29558-5.8.2.3.2-001"]
def mgmtUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := mgmtUri ++ "/" ++ id
    body := some (if isPatch then "AcrMgntEventsSubscriptionPatch"
      else "AcrMgntEventsSubscription") }

/-- Neither update changes the `easId`. -/
@[req "REQ-29558-5.8.2.3.2-002"]
def putMgmtSub (new old : MgmtSub) : Option MgmtSub :=
  if new.easId = old.easId then some new else none

theorem putMgmtSub_easId (n o r : MgmtSub) (h : putMgmtSub n o = some r) : r.easId = o.easId := by
  unfold putMgmtSub at h
  split at h
  · rename_i he
    simp only [Option.some.injEq] at h
    subst h
    exact he
  · simp at h

/-- The EES updates the resource and answers `204 No Content` or `200 OK` with it. -/
@[req "REQ-29558-5.8.2.3.2-004"]
def changeMgmtSub (s : MgmtSubs) (id : String) (f : MgmtSub → Option MgmtSub)
    (returnBody : Bool) : MgmtSubs × Reply :=
  updateIn s id f refused (okOrNoContent returnBody)

/-- The reception of an update: authorization, then the change; a failure changes nothing. -/
@[req "REQ-29558-5.8.2.3.2-003" "REQ-29558-5.8.2.3.2-005"]
def updateMgmt (i : Incoming) (s : MgmtSubs) (id : String) (f : MgmtSub → Option MgmtSub)
    (returnBody : Bool) : MgmtSubs × Reply :=
  serve i s (changeMgmtSub · id f returnBody)

@[req "REQ-29558-5.8.2.3.2-006"]
theorem updateMgmt_redirect (rd : Redirect) (s : MgmtSubs) (id : String)
    (f : MgmtSub → Option MgmtSub) (b : Bool) :
    updateMgmt { redirect := some rd } s id f b = (s, rd.reply) := rfl

/-- A `DELETE` on the individual subscription. -/
@[req "REQ-29558-5.8.2.4.2-001"]
def mgmtDeleteRequest (id : String) : HttpReq := { method := .delete, uri := mgmtUri ++ "/" ++ id }

/-- The EES deletes the subscription and answers `204 No Content`. -/
@[req "REQ-29558-5.8.2.4.2-003"]
def deleteMgmtSub (s : MgmtSubs) (id : String) : MgmtSubs × Reply := deleteIn s id

/-- The reception of a deletion. -/
@[req "REQ-29558-5.8.2.4.2-002" "REQ-29558-5.8.2.4.2-004"]
def unsubscribeMgmt (i : Incoming) (s : MgmtSubs) (id : String) : MgmtSubs × Reply :=
  serve i s (deleteMgmtSub · id)

@[req "REQ-29558-5.8.2.4.2-005"]
theorem unsubscribeMgmt_redirect (rd : Redirect) (s : MgmtSubs) (id : String) :
    unsubscribeMgmt { redirect := some rd } s id = (s, rd.reply) := rfl

/-! ## ACR management notifications (clauses 5.8.2.5.2 and 5.8.2.5.3) -/

/-- The notification of ACR management events goes to the destination that the subscriber gave
at the creation or the last update. -/
@[req "REQ-29558-5.8.2.5.2-001" "REQ-29558-5.8.2.5.2-002" "REQ-29558-8.6.5.2.2-001"
  "REQ-29558-8.6.5.2.4-001"]
def mgmtNotification (x : MgmtSub) : HttpReq :=
  notification x.notificationDestination "AcrMgntEventsNotification"

/-- The consumer processes the report and answers `204 No Content`, or `200 OK` with an
`EasAckInformation`. -/
@[req "REQ-29558-5.8.2.5.2-003" "REQ-29558-5.8.2.5.2-004" "REQ-29558-5.8.2.5.2-005"]
def mgmtAck (ackInformation : Option String) : Reply × Option String :=
  (okOrNoContent ackInformation.isSome, ackInformation)

theorem mgmtAck_status (a : Option String) :
    ((mgmtAck a).1.status = 200 ↔ a.isSome) ∧ ((mgmtAck a).1.status = 204 ↔ a = none) := by
  cases a <;> simp [mgmtAck, okOrNoContent, ok200, noContent]

/-- A consumer that fails to process the report answers with an error or redirects. -/
@[req "REQ-29558-5.8.2.5.2-006" "REQ-29558-5.8.2.5.2-007"]
def mgmtNotificationRefusal (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) :
    Reply := consumerReply failure rd

/-- The availability of user path management event monitoring is notified to
`{notificationDestination}/report-availability`. -/
@[req "REQ-29558-5.8.2.5.3-001" "REQ-29558-5.8.2.5.3-002"]
def availabilityNotification (x : MgmtSub) : HttpReq :=
  notification (x.notificationDestination ++ "/report-availability") "AvailabilityNotif"

/-- The consumer acknowledges it with `204`, or answers an error or a redirection. -/
@[req "REQ-29558-5.8.2.5.3-003" "REQ-29558-5.8.2.5.3-004" "REQ-29558-5.8.2.5.3-005"]
def availabilityAck (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) : Reply :=
  consumerReply failure rd

/-! ## ACR events at the ECS (clause 6.7) -/

/-- An "Individual ACR Events Subscription". -/
structure EventsSub where
  consumer : String
  notifUri : String
  events : List String := []
  deriving Repr, DecidableEq

abbrev EventsSubs := Store EventsSub

/-- The collection of ACR events subscriptions. -/
def eventsUri : String := "eecs-ae/v1/subscriptions"

/-- A `POST` with an `AcrEventsSubsc`. -/
@[req "REQ-29558-6.7.2.2.2-001"]
def eventsSubscribeRequest : HttpReq :=
  { method := .post, uri := eventsUri, body := some "AcrEventsSubsc" }

/-- The ECS answers `201 Created` with the representation and the `Location` of the resource. -/
@[req "REQ-29558-6.7.2.2.2-003"]
def createEventsSub (s : EventsSubs) (id : String) (x : EventsSub) : EventsSubs × Reply :=
  createIn s eventsUri id x

/-- The reception of a subscription: identity and authorization are checked first. -/
@[req "REQ-29558-6.7.2.2.2-002" "REQ-29558-6.7.2.2.2-004"]
def subscribeEvents (i : Incoming) (s : EventsSubs) (id : String) (x : EventsSub) :
    EventsSubs × Reply :=
  serve i s (createEventsSub · id x)

/-- A `PUT` with the new representation, or a `PATCH` with the requested modification. -/
@[req "REQ-29558-6.7.2.3.2-001" "REQ-29558-6.7.2.3.2-002" "REQ-29558-6.7.2.3.2-003"]
def eventsUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := eventsUri ++ "/" ++ id
    body := some (if isPatch then "AcrEventsSubscPatch" else "AcrEventsSubsc") }

/-- The ECS updates the resource and answers `200 OK` with it or `204 No Content`. -/
@[req "REQ-29558-6.7.2.3.2-005" "REQ-29558-6.7.2.3.2-006" "REQ-29558-6.7.2.3.2-007"]
def changeEventsSub (s : EventsSubs) (id : String) (f : EventsSub → Option EventsSub)
    (returnBody : Bool) : EventsSubs × Reply :=
  updateIn s id f refused (okOrNoContent returnBody)

/-- The reception of an update. -/
@[req "REQ-29558-6.7.2.3.2-004" "REQ-29558-6.7.2.3.2-008"]
def updateEvents (i : Incoming) (s : EventsSubs) (id : String)
    (f : EventsSub → Option EventsSub) (returnBody : Bool) : EventsSubs × Reply :=
  serve i s (changeEventsSub · id f returnBody)

/-- A `DELETE` on the individual subscription. -/
@[req "REQ-29558-6.7.2.4.2-001"]
def eventsDeleteRequest (id : String) : HttpReq :=
  { method := .delete, uri := eventsUri ++ "/" ++ id }

/-- The ECS answers `204 No Content` once the subscription is deleted. -/
@[req "REQ-29558-6.7.2.4.2-003"]
def deleteEventsSub (s : EventsSubs) (id : String) : EventsSubs × Reply := deleteIn s id

/-- The reception of a deletion. -/
@[req "REQ-29558-6.7.2.4.2-002" "REQ-29558-6.7.2.4.2-004"]
def unsubscribeEvents (i : Incoming) (s : EventsSubs) (id : String) : EventsSubs × Reply :=
  serve i s (deleteEventsSub · id)

/-- The notification of ACR events goes to the `notifUri` of the subscription. -/
@[req "REQ-29558-6.7.2.5.2-001"]
def eventsNotification (x : EventsSub) : HttpReq := notification x.notifUri "AcrEventsNotif"

/-- The consumer acknowledges with `204`, or answers with an error status. -/
@[req "REQ-29558-6.7.2.5.2-002" "REQ-29558-6.7.2.5.2-003"]
def eventsAck (failure : Option { n : Nat // 400 ≤ n }) : Reply := consumerReply failure none

/-! ## Declaring the selected EES to the CAS (clause 6.7.2.5.2) -/

/-- The `Declare` custom operation with a `SelEESDecInfo`. -/
@[req "REQ-29558-6.7.2.5.2-004"]
def declareSelectedEesRequest : HttpReq :=
  { method := .post, uri := "ecas-selected-ees/v1/declare", body := some "SelEESDecInfo" }

/-- The CAS checks the authorization before it records the selected EES; a failure records
nothing. -/
@[req "REQ-29558-6.7.2.5.2-005" "REQ-29558-6.7.2.5.2-006" "REQ-29558-6.7.2.5.2-007"]
def declareSelectedEes (i : Incoming) (selected : Store String) (ue eesId : String) :
    Store String × Reply :=
  serve i selected fun s => (s.put ue eesId, noContent)

theorem declareSelectedEes_records (s : Store String) (ue ees : String) :
    (declareSelectedEes {} s ue ees).1.get ue = some ees := by
  have h : declareSelectedEes {} s ue ees = (s.put ue ees, noContent) := rfl
  rw [h]
  exact Store.get_put s ue ees

/-- The EES APIs that a CES may expose as its own (Table 6B.1-3); the CES then takes the role of
the EES. -/
@[req "REQ-29558-6.7.2.5.2-008"]
def cesReusedApis : List String :=
  ["eees-easregistration", "eees-uelocation", "eees-ueidentifier", "eees-appclientinformation",
    "eees-session-with-qos", "eees-acrmgntevent", "eees-eeccontextreloc", "eees-eel-acr",
    "eees-acrstatus-update", "eees-acr-param", "eees-ceas", "eees-tie", "eees-easdiscovery",
    "eees-appctxtreloc"]

end FiveGLean.TS29558.Procs.AcrEvents
