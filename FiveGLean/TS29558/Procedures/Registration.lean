/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core

/-!
# TS 29.558 clauses 5.2 and 6.2: registration of EASs at the EES and of EESs at the ECS

Both services share the life cycle of a registration: `POST` creates it (`201` with `Location`),
`PUT` or `PATCH` updates it without ever changing the identifier of the registered entity, and
`DELETE` removes it. A registration with an expiration time is deleted when the time passes
without an update.
-/

namespace FiveGLean.TS29558.Procs

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store Doc applyPatch)
open FiveGLean.Spec

/-- A registration: the identifier of the registered entity (`easId` or `eesId`) and the rest of
its profile. -/
structure Registration where
  ident : String
  profile : Doc := []
  deriving Repr, DecidableEq

/-- The registrations held by an EES or an ECS, by registration identifier. -/
abbrev Registrations := Store (Timed Registration)

/-- A `PUT` replaces the registration, but not the identifier of the registered entity. -/
def replaceRegistration (new : Registration) (expiry : Option Nat) (old : Timed Registration) :
    Option (Timed Registration) :=
  if new.ident = old.value.ident then some { value := new, expiry } else none

/-- A `PATCH` overwrites the attributes that it carries, removes those it sets to `null` and keeps
the identifier. `expTime` is nullable: an absent one is kept, `null` removes the expiration. -/
def patchRegistration (patch : FiveGLean.Optional.MergePatch String String)
    (expiry : Option (Option Nat)) (old : Timed Registration) : Option (Timed Registration) :=
  some { value := { old.value with profile := applyPatch old.value.profile patch },
         expiry := expiry.getD old.expiry }

/-- Neither update changes the identifier of the registered entity. -/
theorem replaceRegistration_ident (n : Registration) (e : Option Nat) (o r : Timed Registration)
    (h : replaceRegistration n e o = some r) : r.value.ident = o.value.ident := by
  unfold replaceRegistration at h
  split at h
  · rename_i hn
    simp only [Option.some.injEq] at h
    subst h
    exact hn
  · simp at h

theorem patchRegistration_ident (p : FiveGLean.Optional.MergePatch String String)
    (e : Option (Option Nat)) (o r : Timed Registration)
    (h : patchRegistration p e o = some r) : r.value.ident = o.value.ident := by
  simp only [patchRegistration, Option.some.injEq] at h
  subst h
  rfl

theorem patchRegistration_expiry (p : FiveGLean.Optional.MergePatch String String)
    (o : Timed Registration) :
    (∀ r ∈ patchRegistration p none o, r.expiry = o.expiry) ∧
      (∀ r ∈ patchRegistration p (some none) o, r.expiry = none) := by
  constructor <;> simp [patchRegistration]

/-! ## EAS registration at the EES (clause 5.2) -/

/-- The collection resource of EAS registrations. -/
def easRegistrationsUri : String := "eees-easregistration/v1/registrations"

/-- To register itself the EAS sends a `POST` with an `EASRegistration`. -/
@[req "REQ-29558-5.2.2.2.2-001"]
def easRegisterRequest : HttpReq :=
  { method := .post, uri := easRegistrationsUri, body := some "EASRegistration" }

/-- The EES creates the individual resource and answers `201 Created` with its URI. -/
@[req "REQ-29558-5.2.2.2.2-008" "REQ-29558-5.2.2.2.2-009"]
def createEasRegistration (s : Registrations) (id : String) (r : Timed Registration) :
    Registrations × Reply :=
  createIn s easRegistrationsUri id r

/-- Reception of the registration: authorization is checked first, and on failure the EES answers
with an error status and creates nothing. -/
@[req "REQ-29558-5.2.2.2.2-002" "REQ-29558-5.2.2.2.2-003" "REQ-29558-5.2.2.2.2-004"
  "REQ-29558-5.2.2.2.2-005"]
def registerEas (i : Incoming) (s : Registrations) (id : String) (r : Timed Registration) :
    Registrations × Reply :=
  serve i s (createEasRegistration · id r)

/-- The registered EAS has to update a registration with an expiration time before it passes. -/
@[req "REQ-29558-5.2.2.2.2-006"]
def easRefreshBeforeExpiry (sent : Nat) (r : Timed Registration) : Bool :=
  refreshInTime sent r.expiry

/-- Otherwise the EES deletes the registration. -/
@[req "REQ-29558-5.2.2.2.2-007"]
def expireEasRegistrations (now : Nat) (s : Registrations) : Registrations := purge now s

/-- The update is a `PUT` of an `EASRegistration` or a `PATCH` with an `EASRegistrationPatch`. -/
@[req "REQ-29558-5.2.2.3.2-001" "REQ-29558-5.2.2.3.2-002" "REQ-29558-5.2.2.3.2-003"]
def easUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := easRegistrationsUri ++ "/" ++ id
    body := some (if isPatch then "EASRegistrationPatch" else "EASRegistration") }

/-- A successful update answers `204 No Content`, or `200 OK` with the updated resource. -/
@[req "REQ-29558-5.2.2.3.2-013" "REQ-29558-5.2.2.3.2-014"]
def easUpdatedReply (returnBody : Bool) : Reply := okOrNoContent returnBody

/-- The EES updates the resource, keeping its `easId`. -/
@[req "REQ-29558-5.2.2.3.2-004" "REQ-29558-5.2.2.3.2-012"]
def changeEasRegistration (s : Registrations) (id : String)
    (change : Timed Registration → Option (Timed Registration)) (returnBody : Bool) :
    Registrations × Reply :=
  updateIn s id change refused (easUpdatedReply returnBody)

/-- Reception of the update: authorization, then the change; a failure changes nothing. -/
@[req "REQ-29558-5.2.2.3.2-005" "REQ-29558-5.2.2.3.2-006" "REQ-29558-5.2.2.3.2-007"
  "REQ-29558-5.2.2.3.2-008"]
def updateEas (i : Incoming) (s : Registrations) (id : String)
    (change : Timed Registration → Option (Timed Registration)) (returnBody : Bool) :
    Registrations × Reply :=
  serve i s (changeEasRegistration · id change returnBody)

/-- The EES may redirect an update with `307` or `308` and the alternative URI. -/
@[req "REQ-29558-5.2.2.3.2-009"]
theorem updateEas_redirect (rd : Redirect) (s : Registrations) (id : String)
    (f : Timed Registration → Option (Timed Registration)) (b : Bool) :
    updateEas { redirect := some rd } s id f b = (s, rd.reply) := rfl

/-- A new or updated expiration time again obliges the EAS to update in time, and the EES deletes
the registration if it does not. -/
@[req "REQ-29558-5.2.2.3.2-010" "REQ-29558-5.2.2.3.2-011"]
theorem expireEas_after_update (now T : Nat) (s : Registrations) (id : String)
    (r : Timed Registration) (hT : r.expiry = some T) (h : T ≤ now) :
    (id, r) ∉ expireEasRegistrations now s :=
  purge_expired now T s (id, r) hT h

/-- A successful update keeps the `easId` of the resource. -/
theorem updateEas_replace_ident (s : Registrations) (id : String) (n : Registration)
    (e : Option Nat) (b : Bool) (o : Timed Registration) (hg : s.get id = some o)
    (hn : n.ident = o.value.ident) :
    ((updateEas {} s id (replaceRegistration n e) b).1.get id).map (·.value.ident) =
      some o.value.ident := by
  have h : replaceRegistration n e o = some { value := n, expiry := e } := by
    simp [replaceRegistration, hn]
  have hs : updateEas {} s id (replaceRegistration n e) b =
      updateIn s id (replaceRegistration n e) refused (easUpdatedReply b) := rfl
  rw [hs, updateIn_applied s id _ _ _ o _ hg h]
  simp [hn]

/-- To deregister, the EAS sends a `DELETE` on the individual resource. -/
@[req "REQ-29558-5.2.2.4.2-001"]
def easDeregisterRequest (id : String) : HttpReq :=
  { method := .delete, uri := easRegistrationsUri ++ "/" ++ id }

/-- The EES deletes the resource and answers `204 No Content`. -/
@[req "REQ-29558-5.2.2.4.2-005"]
def deleteEasRegistration (s : Registrations) (id : String) : Registrations × Reply :=
  deleteIn s id

/-- Reception of the deregistration: authorization, then deletion; a failure deletes nothing. -/
@[req "REQ-29558-5.2.2.4.2-002" "REQ-29558-5.2.2.4.2-003" "REQ-29558-5.2.2.4.2-004"
  "REQ-29558-5.2.2.4.2-006"]
def deregisterEas (i : Incoming) (s : Registrations) (id : String) : Registrations × Reply :=
  serve i s (deleteEasRegistration · id)

/-- The EES may redirect a deregistration. -/
@[req "REQ-29558-5.2.2.4.2-007"]
theorem deregisterEas_redirect (rd : Redirect) (s : Registrations) (id : String) :
    deregisterEas { redirect := some rd } s id = (s, rd.reply) := rfl

/-- After a successful deregistration the registration is gone. -/
theorem deregisterEas_gone (s : Registrations) (id : String) :
    (deregisterEas {} s id).1.get id = none := by
  have h : deregisterEas {} s id = deleteIn s id := rfl
  rw [h]
  exact deleteIn_get s id

/-! ## EES registration at the ECS (clause 6.2) -/

/-- The collection resource of EES registrations. -/
def eesRegistrationsUri : String := "eecs-eesregistration/v1/registrations"

/-- The EES registers with a `POST` to the collection. -/
@[req "REQ-29558-6.2.2.2.2-001"]
def eesRegisterRequest : HttpReq :=
  { method := .post, uri := eesRegistrationsUri, body := some "EESRegistration" }

/-- The body carries the EES profile and may propose an expiration time. -/
@[req "REQ-29558-6.2.2.2.2-002"]
def eesRegistrationBody (eesId : String) (profile : Doc) (proposedExpiry : Option Nat) :
    Timed Registration :=
  { value := { ident := eesId, profile }, expiry := proposedExpiry }

/-- The ECS may set the expiration time of the response; by default it accepts the proposed
one. -/
@[req "REQ-29558-6.2.2.2.2-009"]
def grantExpiry (r : Timed Registration) (granted : Option Nat) : Timed Registration :=
  { r with expiry := granted.orElse fun _ => r.expiry }

/-- The URI of a created EES registration, the `Location` header of the response. -/
@[req "REQ-29558-6.2.2.2.2-007" "REQ-29558-6.2.2.2.2-008"]
def eesRegistrationLocation (apiRoot registrationId : String) : String :=
  apiRoot ++ "/" ++ eesRegistrationsUri ++ "/" ++ registrationId

/-- The ECS stores the profile in a new resource and answers `201 Created` with the registration
information and its URI. -/
@[req "REQ-29558-6.2.2.2.2-013" "REQ-29558-6.2.2.2.2-014"]
def createEesRegistration (s : Registrations) (apiRoot id : String) (r : Timed Registration) :
    Registrations × Reply :=
  (s.put id r, created (eesRegistrationLocation apiRoot id))

/-- Reception of the EES registration: authorization is checked before anything is stored, and on
failure the ECS answers with an error status. -/
@[req "REQ-29558-6.2.2.2.2-003" "REQ-29558-6.2.2.2.2-004" "REQ-29558-6.2.2.2.2-005"
  "REQ-29558-6.2.2.2.2-006"]
def registerEes (i : Incoming) (s : Registrations) (apiRoot id : String)
    (r : Timed Registration) : Registrations × Reply :=
  serve i s (createEesRegistration · apiRoot id r)

/-- A refused EES registration stores nothing and is not a success. -/
@[req "REQ-29558-6.2.2.2.2-010"]
theorem registerEes_failure (i : Incoming) (s : Registrations) (apiRoot id : String)
    (r : Timed Registration) (a : Reply) (h : i.screen = some a) :
    (registerEes i s apiRoot id r).1 = s ∧ (registerEes i s apiRoot id r).2.ok = false := by
  unfold registerEes
  rw [serve_screened i s _ a h]
  exact ⟨rfl, i.screen_not_ok a h⟩

/-- The EES updates a registration with an expiration time before it passes. -/
@[req "REQ-29558-6.2.2.2.2-011"]
def eesRefreshBeforeExpiry (sent : Nat) (r : Timed Registration) : Bool :=
  refreshInTime sent r.expiry

/-- Otherwise the ECS treats the EES as deregistered and removes the registration. -/
@[req "REQ-29558-6.2.2.2.2-012"]
def expireEesRegistrations (now : Nat) (s : Registrations) : Registrations := purge now s

/-- A `PUT` or `PATCH` on the individual EES registration. -/
@[req "REQ-29558-6.2.2.3.2-001"]
def eesUpdateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := eesRegistrationsUri ++ "/" ++ id
    body := some (if isPatch then "EESRegistrationPatch" else "EESRegistration") }

/-- A `PUT` replaces all properties of the registration with those of the request, which carries
the EES profile and possibly a proposed expiration time, but it does not replace the `eesId`. -/
@[req "REQ-29558-6.2.2.3.2-002" "REQ-29558-6.2.2.3.2-003" "REQ-29558-6.2.2.3.2-004"
  "REQ-29558-6.2.2.3.2-005"]
def putEesRegistration (new : Registration) (proposedExpiry : Option Nat) :
    Timed Registration → Option (Timed Registration) :=
  replaceRegistration new proposedExpiry

/-- The ECS applies the change and answers `200 OK` with the updated information, or `204 No
Content`. -/
@[req "REQ-29558-6.2.2.3.2-013" "REQ-29558-6.2.2.3.2-014"]
def changeEesRegistration (s : Registrations) (id : String)
    (change : Timed Registration → Option (Timed Registration)) (returnBody : Bool) :
    Registrations × Reply :=
  updateIn s id change refused (okOrNoContent returnBody)

/-- Reception of the update: the ECS checks that the EES may modify the resource. -/
@[req "REQ-29558-6.2.2.3.2-006" "REQ-29558-6.2.2.3.2-007" "REQ-29558-6.2.2.3.2-009"]
def updateEes (i : Incoming) (s : Registrations) (id : String)
    (change : Timed Registration → Option (Timed Registration)) (returnBody : Bool) :
    Registrations × Reply :=
  serve i s (changeEesRegistration · id change returnBody)

/-- The ECS may provide an updated expiration time in the answer. -/
@[req "REQ-29558-6.2.2.3.2-008"]
def updatedExpiry (r : Timed Registration) (granted : Option Nat) : Option Nat :=
  (grantExpiry r granted).expiry

/-- The ECS may redirect an update. -/
@[req "REQ-29558-6.2.2.3.2-010"]
theorem updateEes_redirect (rd : Redirect) (s : Registrations) (id : String)
    (f : Timed Registration → Option (Timed Registration)) (b : Bool) :
    updateEes { redirect := some rd } s id f b = (s, rd.reply) := rfl

/-- After an update the EES still has to refresh before the expiration time, and the ECS removes
the registration if it does not. -/
@[req "REQ-29558-6.2.2.3.2-011" "REQ-29558-6.2.2.3.2-012"]
theorem expireEes_after_update (now T : Nat) (s : Registrations) (id : String)
    (r : Timed Registration) (hT : r.expiry = some T) (h : T ≤ now) :
    (id, r) ∉ expireEesRegistrations now s :=
  purge_expired now T s (id, r) hT h

/-- To deregister, the EES sends a `DELETE` on the individual resource. -/
@[req "REQ-29558-6.2.2.4.2-001"]
def eesDeregisterRequest (id : String) : HttpReq :=
  { method := .delete, uri := eesRegistrationsUri ++ "/" ++ id }

/-- The ECS deregisters the EES profile and answers `204 No Content`. -/
@[req "REQ-29558-6.2.2.4.2-004" "REQ-29558-6.2.2.4.2-005"]
def deleteEesRegistration (s : Registrations) (id : String) : Registrations × Reply :=
  deleteIn s id

/-- Reception of the deregistration: authorization is checked first. -/
@[req "REQ-29558-6.2.2.4.2-002" "REQ-29558-6.2.2.4.2-003" "REQ-29558-6.2.2.4.2-006"]
def deregisterEes (i : Incoming) (s : Registrations) (id : String) : Registrations × Reply :=
  serve i s (deleteEesRegistration · id)

/-- The ECS may redirect a deregistration. -/
@[req "REQ-29558-6.2.2.4.2-007"]
theorem deregisterEes_redirect (rd : Redirect) (s : Registrations) (id : String) :
    deregisterEes { redirect := some rd } s id = (s, rd.reply) := rfl

/-- An accepted registration is stored and stays until it expires or is deleted. -/
theorem registerEes_stored (s : Registrations) (apiRoot id : String) (r : Timed Registration)
    (now : Nat) (h : r.live now = true) :
    (id, r) ∈ expireEesRegistrations now (registerEes {} s apiRoot id r).1 := by
  have e : registerEes {} s apiRoot id r = createEesRegistration s apiRoot id r := rfl
  rw [e]
  exact purge_keeps now _ (id, r) (by simp [createEesRegistration, Store.put]) h

end FiveGLean.TS29558.Procs
