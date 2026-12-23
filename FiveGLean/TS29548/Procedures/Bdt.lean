/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clause 5.7: SDD_BDT

Background data transfer subscriptions and their notifications.
-/

namespace FiveGLean.TS29548.Procs.Bdt

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs
open FiveGLean.TS29548.Procs
open FiveGLean.TS29122.Procs (Store)

/-- The background data transfer subscriptions. -/
def bdtSubscriptions : Collection :=
  ⟨"sdd-bdt", "subscriptions", "BdtSubscription", "BdtSubscriptionPatch"⟩

/-- Create a BDT subscription: the `POST` to the collection. -/
@[req "REQ-29548-5.7.2.2.2-001"]
def bdtCreateRequest : HttpReq := createRequest bdtSubscriptions

/-- The BDT subscription is created and answered with `201 Created`, its representation and its URI. -/
@[req "REQ-29548-5.7.2.2.2-002"]
def bdtCreate {α : Type} (s : Store α) (id : String) (a : α) : Store α × Answer α :=
  create bdtSubscriptions s id a

/-- A failed creation returns the error status and its details. -/
@[req "REQ-29548-5.7.2.2.2-003"]
def bdtCreateFailure := failure

/-- Update a BDT subscription: a `PUT` of the representation or a `PATCH` of the changes. -/
@[req "REQ-29548-5.7.2.3.2-001" "REQ-29548-5.7.2.3.2-002" "REQ-29548-5.7.2.3.2-003"]
def bdtUpdateRequest (id : String) (patch : Bool) : HttpReq :=
  updateRequest bdtSubscriptions id patch

/-- The BDT subscription is updated and answered with `200 OK` or `204 No Content`. -/
@[req "REQ-29548-5.7.2.3.2-004" "REQ-29548-5.7.2.3.2-005" "REQ-29548-5.7.2.3.2-006"]
def bdtUpdate {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  update s id change withBody

/-- A failed update returns the error status and its details. -/
@[req "REQ-29548-5.7.2.3.2-007"]
def bdtUpdateFailure := failure

/-- Delete a BDT subscription: the `DELETE` of the individual resource. -/
@[req "REQ-29548-5.7.2.4.2-001"]
def bdtDeleteRequest (id : String) : HttpReq := deleteRequest bdtSubscriptions id

/-- The BDT subscription is removed and answered with `204 No Content`. -/
@[req "REQ-29548-5.7.2.4.2-002"]
def bdtDelete {α : Type} (s : Store α) (id : String) : Store α × Reply := delete s id

/-- A failed deletion returns the error status and its details. -/
@[req "REQ-29548-5.7.2.4.2-003"]
def bdtDeleteFailure := failure

/-- Notify the consumer at the URI given with the BDT subscription. -/
@[req "REQ-29548-5.7.2.5.2-001"]
def bdtNotify (notifUri : String) : HttpReq := notify notifUri "BdtNotif"

/-- The consumer acknowledges the notification with `204 No Content`. -/
@[req "REQ-29548-5.7.2.5.2-002"]
def bdtNotifyAck : Reply := acknowledge

/-- A consumer that cannot process it returns the error status and its details. -/
@[req "REQ-29548-5.7.2.5.2-003"]
def bdtNotifyFailure := failure

end FiveGLean.TS29548.Procs.Bdt
