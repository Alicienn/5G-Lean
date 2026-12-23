/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29591.Sbi
import FiveGLean.TS29591.Procedures.Core

/-!
# TS 29.548 clause 5: what the SEALDD server operations have in common

The services of the SEALDD server share the life cycle of an individual resource: a `POST`
creates it (`201 Created` with its URI), a `PUT` or `PATCH` changes it, a `DELETE` removes it, a
failure returns a status with its details, and the consumer is notified at the URI it gave.
-/

namespace FiveGLean.TS29548.Procs

open FiveGLean.TS29558
open FiveGLean.TS29591
open FiveGLean.TS29591.Procs
open FiveGLean.TS29122.Procs (Store)

/-- A collection of individual resources of one SEALDD API. -/
structure Collection where
  api : String
  path : String
  dataType : String
  patchType : String := ""
  deriving Repr, DecidableEq

/-- A request path followed by its query parameters, when there are any. -/
def withQuery (path : String) (query : List (String × String)) : String :=
  if query.isEmpty then path
  else path ++ "?" ++ "&".intercalate (query.map fun p => p.1 ++ "=" ++ p.2)

/-- The URI of an individual resource, after `{apiRoot}/`. -/
def Collection.itemUri (c : Collection) (id : String) : String :=
  c.api ++ "/v1/" ++ c.path ++ "/" ++ id

/-- The `POST` that creates a resource of the collection. -/
def createRequest (c : Collection) : HttpReq :=
  apiRequest .post c.api c.path (some c.dataType)

/-- `201 Created` with the representation and the URI of the resource. -/
def create {α : Type} (c : Collection) (s : Store α) (id : String) (a : α) :
    Store α × Answer α :=
  (s.put id a, { reply := created (c.itemUri id), body := some a })

theorem create_get {α : Type} (c : Collection) (s : Store α) (id : String) (a : α) :
    (create c s id a).1.get id = some a := Store.get_put s id a

/-- A `PUT` of the whole representation or a `PATCH` of the changes. -/
def updateRequest (c : Collection) (id : String) (patch : Bool) : HttpReq :=
  apiRequest (if patch then .patch else .put) c.api (c.path ++ "/" ++ id)
    (some (if patch then c.patchType else c.dataType))

/-- `200 OK` with the updated representation, or `204 No Content`; `404` when there is no such
resource. -/
def update {α : Type} (s : Store α) (id : String) (change : α → α) (withBody : Bool) :
    Store α × Answer α :=
  match s.get id with
  | none => (s, { reply := notFound })
  | some a => (s.put id (change a), updated withBody (change a))

theorem update_get {α : Type} (s : Store α) (id : String) (f : α → α) (b : Bool) (a : α)
    (h : s.get id = some a) : (update s id f b).1.get id = some (f a) := by
  simp [update, h, Store.get_put]

/-- The `DELETE` of an individual resource. -/
def deleteRequest (c : Collection) (id : String) : HttpReq :=
  apiRequest .delete c.api (c.path ++ "/" ++ id)

/-- `204 No Content` once the resource is removed. -/
def delete {α : Type} (s : Store α) (id : String) : Store α × Reply := deleteIn s id

theorem delete_gone {α : Type} (s : Store α) (id : String) : (delete s id).1.get id = none :=
  deleteIn_get s id

/-- A failure is an error status with its details. -/
def failure (status : { n : Nat // 400 ≤ n }) (cause : Option String) : Sbi.ErrorReply :=
  Sbi.errorReply status.val cause

theorem failure_status (s : { n : Nat // 400 ≤ n }) (c : Option String) :
    400 ≤ (failure s c).status := s.property

/-- The `POST` of a notification to the URI of the consumer. -/
def notify (notifUri type : String) : HttpReq := notification notifUri type

/-- The consumer acknowledges a notification with `204 No Content`. -/
def acknowledge : Reply := noContent

end FiveGLean.TS29548.Procs
