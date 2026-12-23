/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clause 5.2: SDD_Transmission

Application data transmission requests and connection status subscriptions.
-/

namespace FiveGLean.TS29548.Procs.Transmission

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs
open FiveGLean.TS29548.Procs
open FiveGLean.TS29122.Procs (Store)

/-- The application data transmission types of the `RequestTrans` operation. -/
inductive TransType where
  | regular
  | urllc
  | multiModal
  | satellite
  deriving Repr, DecidableEq

/-- The `{transType}` path segment of the type: regular, URLLC, multi-modal or store and forward satellite transmission. -/
@[req "REQ-29548-5.2.2.2.2-002" "REQ-29548-5.2.2.2.2-003"
  "REQ-29548-5.2.2.2.2-004" "REQ-29548-5.2.2.2.2-005"]
def TransType.segment : TransType → String
  | .regular => "regular"
  | .urllc => "urllc"
  | .multiModal => "mm"
  | .satellite => "satellite"

/-- The S&F satellite transmission segment. -/
@[req "REQ-29548-5.2.2.2.2-006"]
def satelliteSegment : String := TransType.satellite.segment

/-- Each type has its own path segment. -/
theorem TransType.segment_injective (a b : TransType) (h : a.segment = b.segment) : a = b := by
  cases a <;> cases b <;> simp_all [TransType.segment]

/-- Request an application data transmission with a `POST` of a `TransReq` to the custom operation. -/
@[req "REQ-29548-5.2.2.2.2-001"]
def transRequest (t : TransType) : HttpReq :=
  apiRequest .post "sdd-trans" (t.segment ++ "/request-trans") (some "TransReq")

/-- A processed request is answered `200 OK` with the `TransResp`. -/
@[req "REQ-29548-5.2.2.2.2-007"]
def transAnswer {β : Type} (resp : β) : Answer β := { reply := ok200, body := some resp }

/-- A failed request returns the error status and its details. -/
@[req "REQ-29548-5.2.2.2.2-008"]
def transFailure := failure

/-- The connection status subscriptions of `SDD_Transmission`. -/
def connStatus : Collection :=
  ⟨"sdd-trans", "subscriptions", "ConnStatusSubsc", "ConnStatusSubscPatch"⟩

/-- Create a connection status subscription: the `POST` to the collection. -/
@[req "REQ-29548-5.2.2.3.2-001"]
def connStatusCreateRequest : HttpReq := createRequest connStatus

/-- The connection status subscription is created and answered with `201 Created`, its representation and its URI. -/
@[req "REQ-29548-5.2.2.3.2-002"]
def connStatusCreate {α : Type} (s : Store α) (id : String) (a : α) : Store α × Answer α :=
  create connStatus s id a

/-- A failed creation returns the error status and its details. -/
@[req "REQ-29548-5.2.2.3.2-003"]
def connStatusCreateFailure := failure

/-- Update a connection status subscription: a `PUT` of the representation or a `PATCH` of the changes. -/
@[req "REQ-29548-5.2.2.3.3-001" "REQ-29548-5.2.2.3.3-002" "REQ-29548-5.2.2.3.3-003"]
def connStatusUpdateRequest (id : String) (patch : Bool) : HttpReq :=
  updateRequest connStatus id patch

/-- The connection status subscription is updated and answered with `200 OK` or `204 No Content`. -/
@[req "REQ-29548-5.2.2.3.3-004" "REQ-29548-5.2.2.3.3-005" "REQ-29548-5.2.2.3.3-006"]
def connStatusUpdate {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  update s id change withBody

/-- A failed update returns the error status and its details. -/
@[req "REQ-29548-5.2.2.3.3-007"]
def connStatusUpdateFailure := failure

/-- Delete a connection status subscription: the `DELETE` of the individual resource. -/
@[req "REQ-29548-5.2.2.3.4-001"]
def connStatusDeleteRequest (id : String) : HttpReq := deleteRequest connStatus id

/-- The connection status subscription is removed and answered with `204 No Content`. -/
@[req "REQ-29548-5.2.2.3.4-002"]
def connStatusDelete {α : Type} (s : Store α) (id : String) : Store α × Reply := delete s id

/-- A failed deletion returns the error status and its details. -/
@[req "REQ-29548-5.2.2.3.4-003"]
def connStatusDeleteFailure := failure

/-- Notify the consumer at the URI given with the connection status subscription. -/
@[req "REQ-29548-5.2.2.4.2-001"]
def connStatusNotify (notifUri : String) : HttpReq := notify notifUri "ConnStatusNotif"

/-- The consumer acknowledges the notification with `204 No Content`. -/
@[req "REQ-29548-5.2.2.4.2-002"]
def connStatusNotifyAck : Reply := acknowledge

/-- A consumer that cannot process it returns the error status and its details. -/
@[req "REQ-29548-5.2.2.4.2-003"]
def connStatusNotifyFailure := failure

end FiveGLean.TS29548.Procs.Transmission
