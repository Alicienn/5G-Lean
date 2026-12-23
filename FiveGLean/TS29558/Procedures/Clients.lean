/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Registration

/-!
# TS 29.558 clauses 5.4 and 5.5: UE identifiers and application client information

The EES obtains a UE identifier from the NEF (`Nnef_UEId`) on behalf of an authorized consumer.
AC information reporting is a subscription of an entity that has to be registered at the EES: a
consumer that is not gets `403` with `REGISTRATION_REQUIRED` on every operation.
-/

namespace FiveGLean.TS29558.Procs.Clients

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## UE identifiers (clause 5.4) -/

/-- What the EES answers: the UE identifier and the DNN and S-NSSAI derived from the verified
identity of the consumer. -/
structure UeIdAnswer where
  ueId : String
  dnn : Option String := none
  snssai : Option String := none
  deriving Repr, DecidableEq

/-- The `Get` custom operation, the one to use. -/
@[req "REQ-29558-5.4.2.2.1A-001" "REQ-29558-5.4.2.2.2-001"]
def getRequest : HttpReq :=
  { method := .post, uri := "eees-ueidentifier/v1/get", body := some "UserInfo" }

/-- The older `Fetch` custom operation. -/
@[req "REQ-29558-5.4.2.2.2-002"]
def fetchRequest : HttpReq :=
  { method := .post, uri := "eees-ueidentifier/v1/fetch", body := some "UserInformation" }

/-- `Nnef_UEId`: the EES asks the NEF for the identifier of the user, and derives the DNN and
S-NSSAI from the identity of the consumer when it can. -/
@[req "REQ-29558-5.4.2.2.1A-005" "REQ-29558-5.4.2.2.2-007"]
def invokeNef (nef : String → Option String) (network : String → Option (String × String))
    (user consumer : String) : Option UeIdAnswer :=
  (nef user).map fun id =>
    { ueId := id, dnn := (network consumer).map (·.1), snssai := (network consumer).map (·.2) }

/-- Obtaining the identifier once the request passed the screening: `200 OK` with it, or an
error status when the NEF does not give one. -/
@[req "REQ-29558-5.4.2.2.1A-006" "REQ-29558-5.4.2.2.2-008"]
def ueIdReply (answer : Option UeIdAnswer) : Option UeIdAnswer × Reply :=
  match answer with
  | some a => (some a, ok200)
  | none => (none, notFound)

/-- The reception of `Get`: identity and authorization first. -/
@[req "REQ-29558-5.4.2.2.1A-002" "REQ-29558-5.4.2.2.1A-003" "REQ-29558-5.4.2.2.1A-004"]
def getUeId (i : Incoming) (nef : String → Option String)
    (network : String → Option (String × String)) (user consumer : String) :
    Option UeIdAnswer × Reply :=
  match i.screen with
  | some r => (none, r)
  | none => ueIdReply (invokeNef nef network user consumer)

/-- The reception of `Fetch`, processed like `Get`. -/
@[req "REQ-29558-5.4.2.2.2-003" "REQ-29558-5.4.2.2.2-004" "REQ-29558-5.4.2.2.2-005"
  "REQ-29558-5.4.2.2.2-006"]
def fetchUeId (i : Incoming) (nef : String → Option String)
    (network : String → Option (String × String)) (user consumer : String) :
    Option UeIdAnswer × Reply :=
  getUeId i nef network user consumer

/-- The EES may redirect either request. -/
@[req "REQ-29558-5.4.2.2.1A-007" "REQ-29558-5.4.2.2.2-009"]
theorem getUeId_redirect (rd : Redirect) (nef : String → Option String)
    (net : String → Option (String × String)) (u c : String) :
    getUeId { redirect := some rd } nef net u c = (none, rd.reply) := rfl

/-- An identifier only comes from a request that was authorized and from the NEF. -/
theorem getUeId_authorized (i : Incoming) (nef : String → Option String)
    (net : String → Option (String × String)) (u c : String) (a : UeIdAnswer)
    (h : (getUeId i nef net u c).1 = some a) : i.authorized = true ∧ nef u = some a.ueId := by
  unfold getUeId at h
  split at h
  · simp at h
  · rename_i hs
    refine ⟨i.screen_none hs, ?_⟩
    unfold ueIdReply at h
    split at h
    · rename_i x hx
      simp only [Option.some.injEq] at h
      subst h
      unfold invokeNef at hx
      cases hn : nef u with
      | none => simp [hn] at hx
      | some id =>
        simp only [hn, Option.map_some, Option.some.injEq] at hx
        subst hx
        rfl
    · simp at h

/-! ## Application client information (clause 5.5) -/

/-- An AC information subscription. -/
structure AcSub where
  easId : String
  notificationDestination : String
  expiry : Option Nat := none
  deriving Repr, DecidableEq

abbrev AcSubs := Store AcSub

/-- The collection of AC information subscriptions. -/
def acSubsUri : String := "eees-appclientinformation/v1/subscriptions"

/-- Whether the entity is registered at the EES. -/
def isRegistered (regs : Registrations) (entity : String) : Bool :=
  regs.any fun r => r.2.value.ident == entity

/-- The refusal of an unregistered consumer. -/
def registrationRequired : Reply := forbidden "REGISTRATION_REQUIRED"

/-- Screen a request and require the consumer to be registered. -/
def requireRegistration (i : Incoming) (regs : Registrations) (consumer : String)
    (s : AcSubs) (act : AcSubs → AcSubs × Reply) : AcSubs × Reply :=
  serve i s fun s => if isRegistered regs consumer then act s else (s, registrationRequired)

/-- A `POST` subscribing to AC information reporting. -/
@[req "REQ-29558-5.5.2.2.2-001"]
def acSubscribeRequest : HttpReq :=
  { method := .post, uri := acSubsUri, body := some "ACInfoSubscription" }

/-- The EES creates the resource and answers `201 Created` with its URI. -/
@[req "REQ-29558-5.5.2.2.2-009" "REQ-29558-5.5.2.2.2-010"]
def createAcSub (s : AcSubs) (id : String) (sub : AcSub) : AcSubs × Reply :=
  createIn s acSubsUri id sub

/-- The reception of the subscription: authorization and registration, then creation; a
failure creates nothing. -/
@[req "REQ-29558-5.5.2.2.2-002" "REQ-29558-5.5.2.2.2-003" "REQ-29558-5.5.2.2.2-004"
  "REQ-29558-5.5.2.2.2-005"]
def acSubscribe (i : Incoming) (regs : Registrations) (s : AcSubs) (id : String) (sub : AcSub) :
    AcSubs × Reply :=
  requireRegistration i regs sub.easId s (createAcSub · id sub)

/-- An unregistered consumer gets `403` with `REGISTRATION_REQUIRED` and nothing is created. -/
@[req "REQ-29558-5.5.2.2.2-006"]
theorem acSubscribe_unregistered (regs : Registrations) (s : AcSubs) (id : String)
    (sub : AcSub) (h : isRegistered regs sub.easId = false) :
    acSubscribe {} regs s id sub = (s, registrationRequired) := by
  simp [acSubscribe, requireRegistration, serve, Incoming.screen, h]

/-- A subscription with an expiration time is refreshed before it passes. -/
@[req "REQ-29558-5.5.2.2.2-007"]
def acRefreshBeforeExpiry (sent : Nat) (sub : AcSub) : Bool := refreshInTime sent sub.expiry

/-- Otherwise the EES treats it as unsubscribed and deletes it. -/
@[req "REQ-29558-5.5.2.2.2-008"]
def expireAcSubs (now : Nat) (s : AcSubs) : AcSubs := s.filter fun e => e.2.expiry.all (now < ·)

/-- The notification of AC information. -/
@[req "REQ-29558-5.5.2.3.2-001" "REQ-29558-8.4.5.2.2-001"]
def acNotification (sub : AcSub) : HttpReq :=
  notification sub.notificationDestination "ACInfoNotification"

/-- The consumer acknowledges with `204`, answers an error or redirects. -/
@[req "REQ-29558-5.5.2.3.2-002" "REQ-29558-5.5.2.3.2-003" "REQ-29558-5.5.2.3.2-004"]
def acNotificationAck (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) : Reply :=
  consumerReply failure rd

/-- A `PATCH` with an `ACInfoSubscriptionPatch`, or a `PUT` with an `ACInfoSubscription`. -/
@[req "REQ-29558-5.5.2.4.2-001" "REQ-29558-5.5.2.4.2-002" "REQ-29558-5.5.2.4.2-003"]
def acUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := acSubsUri ++ "/" ++ id
    body := some (if isPatch then "ACInfoSubscriptionPatch" else "ACInfoSubscription") }

/-- A `PUT` does not change the `easId`. -/
@[req "REQ-29558-5.5.2.4.2-004"]
def putAcSub (new old : AcSub) : Option AcSub :=
  if new.easId = old.easId then some new else none

/-- A `PATCH` may replace the notification destination. -/
@[req "REQ-29558-8.4.5.2.3-001"]
def patchAcSub (destination : Option String) (old : AcSub) : Option AcSub :=
  some { old with notificationDestination := destination.getD old.notificationDestination }

/-- The update succeeds with `200 OK` and the resource, or `204 No Content`. -/
@[req "REQ-29558-5.5.2.4.2-013" "REQ-29558-5.5.2.4.2-014" "REQ-29558-5.5.2.4.2-015"]
def changeAcSub (s : AcSubs) (id : String) (change : AcSub → Option AcSub)
    (returnBody : Bool) : AcSubs × Reply :=
  updateIn s id change refused (okOrNoContent returnBody)

/-- The reception of an update. -/
@[req "REQ-29558-5.5.2.4.2-005" "REQ-29558-5.5.2.4.2-006" "REQ-29558-5.5.2.4.2-007"
  "REQ-29558-5.5.2.4.2-008"]
def updateAcSub (i : Incoming) (regs : Registrations) (consumer : String) (s : AcSubs)
    (id : String) (change : AcSub → Option AcSub) (returnBody : Bool) : AcSubs × Reply :=
  requireRegistration i regs consumer s (changeAcSub · id change returnBody)

@[req "REQ-29558-5.5.2.4.2-009"]
theorem updateAcSub_unregistered (regs : Registrations) (c : String) (s : AcSubs) (id : String)
    (f : AcSub → Option AcSub) (b : Bool) (h : isRegistered regs c = false) :
    updateAcSub {} regs c s id f b = (s, registrationRequired) := by
  simp [updateAcSub, requireRegistration, serve, Incoming.screen, h]

/-- The EES may redirect an update. -/
@[req "REQ-29558-5.5.2.4.2-010"]
theorem updateAcSub_redirect (rd : Redirect) (regs : Registrations) (c : String) (s : AcSubs)
    (id : String) (f : AcSub → Option AcSub) (b : Bool) :
    updateAcSub { redirect := some rd } regs c s id f b = (s, rd.reply) := rfl

/-- An expiration time given for the first time or changed is refreshed in time, or the EES
deletes the subscription. -/
@[req "REQ-29558-5.5.2.4.2-011" "REQ-29558-5.5.2.4.2-012"]
theorem expireAcSubs_live (now : Nat) (s : AcSubs) :
    ∀ e ∈ expireAcSubs now s, acRefreshBeforeExpiry now e.2 = true := by
  intro e he
  exact (List.mem_filter.mp he).2

/-- A `DELETE` on the individual subscription. -/
@[req "REQ-29558-5.5.2.5.2-001"]
def acUnsubscribeRequest (id : String) : HttpReq :=
  { method := .delete, uri := acSubsUri ++ "/" ++ id }

/-- The EES deletes the subscription and answers `204 No Content`. -/
@[req "REQ-29558-5.5.2.5.2-005" "REQ-29558-5.5.2.5.2-006"]
def deleteAcSub (s : AcSubs) (id : String) : AcSubs × Reply := deleteIn s id

/-- The reception of an unsubscription. -/
@[req "REQ-29558-5.5.2.5.2-002" "REQ-29558-5.5.2.5.2-003" "REQ-29558-5.5.2.5.2-004"
  "REQ-29558-5.5.2.5.2-007"]
def acUnsubscribe (i : Incoming) (regs : Registrations) (consumer : String) (s : AcSubs)
    (id : String) : AcSubs × Reply :=
  requireRegistration i regs consumer s (deleteAcSub · id)

@[req "REQ-29558-5.5.2.5.2-008"]
theorem acUnsubscribe_unregistered (regs : Registrations) (c : String) (s : AcSubs)
    (id : String) (h : isRegistered regs c = false) :
    acUnsubscribe {} regs c s id = (s, registrationRequired) := by
  simp [acUnsubscribe, requireRegistration, serve, Incoming.screen, h]

@[req "REQ-29558-5.5.2.5.2-009"]
theorem acUnsubscribe_redirect (rd : Redirect) (regs : Registrations) (c : String) (s : AcSubs)
    (id : String) : acUnsubscribe { redirect := some rd } regs c s id = (s, rd.reply) := rfl

/-- A consumer that registered at the EES can subscribe to AC information. -/
theorem acSubscribe_after_registration (s : AcSubs) (regs : Registrations) (rid id : String)
    (r : Timed Registration) (sub : AcSub) (h : r.value.ident = sub.easId) :
    (acSubscribe {} (registerEas {} regs rid r).1 s id sub).2.status = 201 := by
  have hr : isRegistered (registerEas {} regs rid r).1 sub.easId = true := by
    have e : registerEas {} regs rid r = createEasRegistration regs rid r := rfl
    simp [isRegistered, e, createEasRegistration, createIn, Store.put, h]
  have e : acSubscribe {} (registerEas {} regs rid r).1 s id sub =
      createAcSub s id sub := by
    simp [acSubscribe, requireRegistration, serve, Incoming.screen, hr]
  rw [e]
  rfl

end FiveGLean.TS29558.Procs.Clients
