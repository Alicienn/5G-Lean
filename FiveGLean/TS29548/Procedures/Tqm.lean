/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clause 5.5: SDD_TransmissionQualityMeasurement

Measurement subscriptions, their notifications and the historical reports.
-/

namespace FiveGLean.TS29548.Procs.Tqm

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs
open FiveGLean.TS29548.Procs
open FiveGLean.TS29122.Procs (Store)

/-- The transmission quality measurement subscriptions. -/
def measurementSubscriptions : Collection :=
  ⟨"sdd-tqm", "subscriptions", "TransQualMeasSubsc", "TransQualMeasSubscPatch"⟩

/-- Create a transmission quality measurement subscription: the `POST` to the collection. -/
@[req "REQ-29548-5.5.2.2.2-001"]
def measurementCreateRequest : HttpReq := createRequest measurementSubscriptions

/-- The transmission quality measurement subscription is created and answered with `201 Created`, its representation and its URI. -/
@[req "REQ-29548-5.5.2.2.2-002"]
def measurementCreate {α : Type} (s : Store α) (id : String) (a : α) : Store α × Answer α :=
  create measurementSubscriptions s id a

/-- A failed creation returns the error status and its details. -/
@[req "REQ-29548-5.5.2.2.2-003"]
def measurementCreateFailure := failure

/-- Update a transmission quality measurement subscription: a `PUT` of the representation or a `PATCH` of the changes. -/
@[req "REQ-29548-5.5.2.3.2-001" "REQ-29548-5.5.2.3.2-002" "REQ-29548-5.5.2.3.2-003"]
def measurementUpdateRequest (id : String) (patch : Bool) : HttpReq :=
  updateRequest measurementSubscriptions id patch

/-- The transmission quality measurement subscription is updated and answered with `200 OK` or `204 No Content`. -/
@[req "REQ-29548-5.5.2.3.2-004" "REQ-29548-5.5.2.3.2-005" "REQ-29548-5.5.2.3.2-006"]
def measurementUpdate {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  update s id change withBody

/-- A failed update returns the error status and its details. -/
@[req "REQ-29548-5.5.2.3.2-007"]
def measurementUpdateFailure := failure

/-- Delete a transmission quality measurement subscription: the `DELETE` of the individual resource. -/
@[req "REQ-29548-5.5.2.4.2-001"]
def measurementDeleteRequest (id : String) : HttpReq := deleteRequest measurementSubscriptions id

/-- The transmission quality measurement subscription is removed and answered with `204 No Content`. -/
@[req "REQ-29548-5.5.2.4.2-002"]
def measurementDelete {α : Type} (s : Store α) (id : String) : Store α × Reply := delete s id

/-- A failed deletion returns the error status and its details. -/
@[req "REQ-29548-5.5.2.4.2-003"]
def measurementDeleteFailure := failure

/-- Notify the consumer at the URI given with the transmission quality measurement subscription. -/
@[req "REQ-29548-5.5.2.5.2-001"]
def measurementNotify (notifUri : String) : HttpReq := notify notifUri "TransQualMeasNotif"

/-- The consumer acknowledges the notification with `204 No Content`. -/
@[req "REQ-29548-5.5.2.5.2-002"]
def measurementNotifyAck : Reply := acknowledge

/-- A consumer that cannot process it returns the error status and its details. -/
@[req "REQ-29548-5.5.2.5.2-003"]
def measurementNotifyFailure := failure

/-- Retrieve historical reports with a `GET` of their collection, filtered by query parameters. -/
@[req "REQ-29548-5.5.2.6.2-001"]
def historyRequest (filters : List (String × String)) : HttpReq :=
  apiRequest .get "sdd-tqm" (withQuery "reports" filters)

/-- `200 OK` with the `HistTransQualMeasReports` that match the filter. -/
@[req "REQ-29548-5.5.2.6.2-002"]
def history {β : Type} (reports : List β) (matches_ : β → Bool) : Reply × List β :=
  (ok200, reports.filter matches_)

/-- A failed retrieval returns the error status and its details. -/
@[req "REQ-29548-5.5.2.6.2-003"]
def historyFailure := failure

end FiveGLean.TS29548.Procs.Tqm
