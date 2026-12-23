/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Procedures.Core

/-!
# TS 29.548 clause 5.3: SDD_DataStorage

Data storages (creation and reservation), their retrieval, delivery and delivery subscriptions.
-/

namespace FiveGLean.TS29548.Procs.DataStorage

open FiveGLean.Spec
open FiveGLean.TS29558
open FiveGLean.TS29591.Procs
open FiveGLean.TS29548.Procs
open FiveGLean.TS29122.Procs (Store)

/-- The collection of data storages. -/
def dataStorages : Collection :=
  ⟨"sdd-ds", "storages", "DataStorageReq", "DataStoragePatch"⟩

/-- A `DataStorageReq`: create a storage with its data, or reserve one. -/
inductive StorageRequest where
  | create (data : String)
  | reserve (size : Nat)
  deriving Repr, DecidableEq

/-- What a successful request is answered with. -/
inductive StorageAnswer where
  | created (location data : String)
  | reserved (size : Nat)
  deriving Repr, DecidableEq

/-- The `POST` carries a `DataStorage` to create or a `ReservReqData` to reserve. -/
@[req "REQ-29548-5.3.2.2.2-001" "REQ-29548-5.3.2.2.2-002" "REQ-29548-5.3.2.2.2-003"]
def storageRequest (r : StorageRequest) : HttpReq × String :=
  (createRequest dataStorages, match r with
    | .create _ => "DataStorage"
    | .reserve _ => "ReservReqData")

/-- A creation is stored and answered `201 Created` with the representation and URI; a reservation `200 OK` with the reservation information. -/
@[req "REQ-29548-5.3.2.2.2-004" "REQ-29548-5.3.2.2.2-005" "REQ-29548-5.3.2.2.2-006"]
def storageCreate (s : Store String) (id : String) :
    StorageRequest → Store String × Reply × StorageAnswer
  | .create d => (s.put id d, created (dataStorages.itemUri id), .created (dataStorages.itemUri id) d)
  | .reserve n => (s, ok200, .reserved n)

/-- A reservation creates no data storage resource. -/
theorem storageCreate_reserve (s : Store String) (id : String) (n : Nat) :
    (storageCreate s id (.reserve n)).1 = s ∧ (storageCreate s id (.reserve n)).2.1 = ok200 :=
  ⟨rfl, rfl⟩

/-- A failed request returns the error status and its details. -/
@[req "REQ-29548-5.3.2.2.2-007"]
def storageFailure := failure

/-- Notify the consumer at the URI given with the data management notification of a storage. -/
@[req "REQ-29548-5.3.2.2.3-001"]
def dataMngtNotify (notifUri : String) : HttpReq := notify notifUri "DataMngtNotif"

/-- The consumer acknowledges the notification with `204 No Content`. -/
@[req "REQ-29548-5.3.2.2.3-002"]
def dataMngtNotifyAck : Reply := acknowledge

/-- A consumer that cannot process it returns the error status and its details. -/
@[req "REQ-29548-5.3.2.2.3-003"]
def dataMngtNotifyFailure := failure

/-- Update a data storage: a `PUT` of the representation or a `PATCH` of the changes. -/
@[req "REQ-29548-5.3.2.3.2-001" "REQ-29548-5.3.2.3.2-002" "REQ-29548-5.3.2.3.2-003"]
def dataStorageUpdateRequest (id : String) (patch : Bool) : HttpReq :=
  updateRequest dataStorages id patch

/-- The data storage is updated and answered with `200 OK` or `204 No Content`. -/
@[req "REQ-29548-5.3.2.3.2-004" "REQ-29548-5.3.2.3.2-005" "REQ-29548-5.3.2.3.2-006"]
def dataStorageUpdate {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  update s id change withBody

/-- A failed update returns the error status and its details. -/
@[req "REQ-29548-5.3.2.3.2-007"]
def dataStorageUpdateFailure := failure

/-- Delete a data storage: the `DELETE` of the individual resource. -/
@[req "REQ-29548-5.3.2.3.3-001"]
def dataStorageDeleteRequest (id : String) : HttpReq := deleteRequest dataStorages id

/-- The data storage is removed and answered with `204 No Content`. -/
@[req "REQ-29548-5.3.2.3.3-002"]
def dataStorageDelete {α : Type} (s : Store α) (id : String) : Store α × Reply := delete s id

/-- A failed deletion returns the error status and its details. -/
@[req "REQ-29548-5.3.2.3.3-003"]
def dataStorageDeleteFailure := failure

/-- Retrieve data storages with a `GET` of the collection, filtered, or of one individual storage. -/
@[req "REQ-29548-5.3.2.4.2-001" "REQ-29548-5.3.2.4.2-002" "REQ-29548-5.3.2.4.2-003"]
def storageQuery (one : Option String) (filters : List (String × String)) : HttpReq :=
  match one with
  | none => apiRequest .get "sdd-ds" (withQuery "storages" filters)
  | some id => apiRequest .get "sdd-ds" ("storages/" ++ id)

/-- `200 OK` with the storages that match the query, or with the one requested. -/
@[req "REQ-29548-5.3.2.4.2-004" "REQ-29548-5.3.2.4.2-005" "REQ-29548-5.3.2.4.2-006"]
def storageRetrieve (s : Store String) (one : Option String) (matches_ : String → Bool) :
    Reply × List (String × String) :=
  match one with
  | none => (ok200, s.filter fun e => matches_ e.2)
  | some id => match s.get id with
    | some d => (ok200, [(id, d)])
    | none => (notFound, [])

/-- A query of the collection that matches nothing returns an empty list. -/
theorem storageRetrieve_none (s : Store String) (m : String → Bool)
    (h : ∀ e ∈ s, m e.2 = false) : storageRetrieve s none m = (ok200, []) := by
  simp only [storageRetrieve, Prod.mk.injEq, true_and]
  exact List.filter_eq_nil_iff.mpr fun e he => by simp [h e he]

/-- A failed retrieval returns the error status and its details. -/
@[req "REQ-29548-5.3.2.4.2-007"]
def storageQueryFailure := failure

/-- Request a data storage delivery with a `POST` of a `DataDelReq` to the custom operation. -/
@[req "REQ-29548-5.3.2.5.2-001"]
def deliveryRequest : HttpReq :=
  apiRequest .post "sdd-ds" "request-del" (some "DataDelReq")

/-- The delivery request is answered `204 No Content`. -/
@[req "REQ-29548-5.3.2.5.2-002"]
def deliveryAnswer : Reply := noContent

/-- A failed delivery request returns the error status and its details. -/
@[req "REQ-29548-5.3.2.5.2-003"]
def deliveryFailure := failure

/-- Establish a delivery connection with a `POST` of a `DelConnEstabReq`. -/
@[req "REQ-29548-5.3.2.6.2-001"]
def connectionRequest : HttpReq :=
  apiRequest .post "sdd-ds" "establish-del-conn" (some "DelConnEstabReq")

/-- `200 OK` with the connection information, or `204 No Content` without any. -/
@[req "REQ-29548-5.3.2.6.2-002" "REQ-29548-5.3.2.6.2-003" "REQ-29548-5.3.2.6.2-004"]
def connectionAnswer {β : Type} (info : Option β) : Answer β :=
  match info with
  | some i => { reply := ok200, body := some i }
  | none => { reply := noContent }

/-- A failed connection request returns the error status and its details. -/
@[req "REQ-29548-5.3.2.6.2-005"]
def connectionFailure := failure

/-- The data storage delivery subscriptions. -/
def deliverySubscriptions : Collection :=
  ⟨"sdd-ds", "subscriptions", "DataDelSubsc", "DataDelSubscPatch"⟩

/-- Create a delivery subscription: the `POST` to the collection. -/
@[req "REQ-29548-5.3.2.7.2-001"]
def delSubCreateRequest : HttpReq := createRequest deliverySubscriptions

/-- The delivery subscription is created and answered with `201 Created`, its representation and its URI. -/
@[req "REQ-29548-5.3.2.7.2-002"]
def delSubCreate {α : Type} (s : Store α) (id : String) (a : α) : Store α × Answer α :=
  create deliverySubscriptions s id a

/-- A failed creation returns the error status and its details. -/
@[req "REQ-29548-5.3.2.7.2-003"]
def delSubCreateFailure := failure

/-- Update a delivery subscription: a `PUT` of the representation or a `PATCH` of the changes. -/
@[req "REQ-29548-5.3.2.7.3-001" "REQ-29548-5.3.2.7.3-002" "REQ-29548-5.3.2.7.3-003"]
def delSubUpdateRequest (id : String) (patch : Bool) : HttpReq :=
  updateRequest deliverySubscriptions id patch

/-- The delivery subscription is updated and answered with `200 OK` or `204 No Content`. -/
@[req "REQ-29548-5.3.2.7.3-004" "REQ-29548-5.3.2.7.3-005" "REQ-29548-5.3.2.7.3-006"]
def delSubUpdate {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  update s id change withBody

/-- A failed update returns the error status and its details. -/
@[req "REQ-29548-5.3.2.7.3-007"]
def delSubUpdateFailure := failure

/-- Delete a delivery subscription: the `DELETE` of the individual resource. -/
@[req "REQ-29548-5.3.2.7.4-001"]
def delSubDeleteRequest (id : String) : HttpReq := deleteRequest deliverySubscriptions id

/-- The delivery subscription is removed and answered with `204 No Content`. -/
@[req "REQ-29548-5.3.2.7.4-002"]
def delSubDelete {α : Type} (s : Store α) (id : String) : Store α × Reply := delete s id

/-- A failed deletion returns the error status and its details. -/
@[req "REQ-29548-5.3.2.7.4-003"]
def delSubDeleteFailure := failure

/-- Notify the consumer at the URI given with the delivery subscription. -/
@[req "REQ-29548-5.3.2.8.2-001"]
def delSubNotify (notifUri : String) : HttpReq := notify notifUri "DataDelNotif"

/-- The consumer acknowledges the notification with `204 No Content`. -/
@[req "REQ-29548-5.3.2.8.2-002"]
def delSubNotifyAck : Reply := acknowledge

/-- A consumer that cannot process it returns the error status and its details. -/
@[req "REQ-29548-5.3.2.8.2-003"]
def delSubNotifyFailure := failure

end FiveGLean.TS29548.Procs.DataStorage
