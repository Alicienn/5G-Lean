/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Procedures.Core
import FiveGLean.TS29549.Framework

/-!
# TS 29.558 clauses 5 and 6: what the service operations have in common

Each service operation of the Edge Enabler Server (EES) and the Edge Configuration Server (ECS)
is one HTTP exchange. The server screens the request (authorization, redirection, processing
errors) before it touches any resource; an operation that survives the screening acts on the
resources of the server. This module gives that shared shape an executable form.

* `Incoming` and `serve`: the screening. A screened-out request never changes the state.
* `Timed` and `purge`: resources with an expiration time, deleted when it passes.
* `HttpReq` and `notification`: what a consumer or a server sends.
-/

namespace FiveGLean.TS29558

open FiveGLean.TS29549 (Method)
open FiveGLean.TS29122.Procs (Store)

/-! ## Requests and answers -/

/-- A request that one entity sends to another: the method, the URI after `{apiRoot}/` and the
data type of the body, if any. -/
structure HttpReq where
  method : Method
  uri : String
  body : Option String := none
  deriving Repr, DecidableEq

/-- The answer of the receiver: status code, `Location` header and application error cause. -/
structure Reply where
  status : Nat
  location : Option String := none
  cause : Option String := none
  deriving Repr, DecidableEq

/-- A success answer. -/
def Reply.ok (r : Reply) : Bool := r.status < 300

/-- `200 OK`. -/
def ok200 : Reply := { status := 200 }

/-- `204 No Content`. -/
def noContent : Reply := { status := 204 }

/-- `201 Created` with the URI of the created resource. -/
def created (location : String) : Reply := { status := 201, location := some location }

/-- `403 Forbidden` with an application error. -/
def forbidden (cause : String) : Reply := { status := 403, cause := some cause }

/-- The answer to an update that would change an attribute that may not be changed. TS 29.558
names no status code for it; `403` is chosen (AMB-2955801). -/
def refused : Reply := { status := 403 }

/-- `404 Not Found`. -/
def notFound : Reply := { status := 404 }

/-- `200 OK` when there is something to return, `204 No Content` otherwise. -/
def okOrNoContent (hasContent : Bool) : Reply := if hasContent then ok200 else noContent

theorem okOrNoContent_ok (b : Bool) : (okOrNoContent b).ok = true := by
  cases b <;> rfl

/-! ## Redirection -/

/-- A redirection to an alternative server. -/
structure Redirect where
  permanent : Bool
  alternative : String
  deriving Repr, DecidableEq

/-- `307 Temporary Redirect` or `308 Permanent Redirect` with the alternative URI. -/
def Redirect.reply (r : Redirect) : Reply :=
  { status := if r.permanent then 308 else 307, location := some r.alternative }

/-- A redirect answer is 307 or 308 and names the alternative URI. -/
theorem Redirect.reply_spec (r : Redirect) :
    (r.reply.status = 307 ∨ r.reply.status = 308) ∧ r.reply.location = some r.alternative := by
  cases h : r.permanent <;> simp [Redirect.reply, h]

/-- A redirect is not a success. -/
theorem Redirect.reply_not_ok (r : Redirect) : r.reply.ok = false := by
  cases h : r.permanent <;> simp [Redirect.reply, Reply.ok, h]

/-! ## Screening of a request -/

/-- What the server has established about a request before it processes it. -/
structure Incoming where
  /-- The identity of the consumer was verified and it may perform the operation. -/
  authorized : Bool := true
  /-- The server decided to redirect the request. -/
  redirect : Option Redirect := none
  /-- Error status of a processing failure. -/
  failure : Option { n : Nat // 400 ≤ n } := none

/-- The answer that ends the processing early, if any: authorization first, then redirection,
then a processing failure. -/
def Incoming.screen (i : Incoming) : Option Reply :=
  if !i.authorized then some { status := 403 }
  else match i.redirect with
    | some r => some r.reply
    | none => i.failure.map fun e => { status := e.val }

/-- A screened-out request is never a success. -/
theorem Incoming.screen_not_ok (i : Incoming) (r : Reply) (h : i.screen = some r) :
    r.ok = false := by
  unfold Incoming.screen at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; exact Redirect.reply_not_ok _
    · cases hf : i.failure with
      | none => simp [hf] at h
      | some e =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        cases h
        have := e.property
        simp only [Reply.ok, decide_eq_false_iff_not, Nat.not_lt]
        omega

/-- A request that passes the screening was authorized. -/
theorem Incoming.screen_none (i : Incoming) (h : i.screen = none) : i.authorized = true := by
  unfold Incoming.screen at h
  split at h
  · simp at h
  · rename_i ha
    simpa using ha

/-- Screen the request, then act on the state. -/
def serve {σ : Type} (i : Incoming) (s : σ) (act : σ → σ × Reply) : σ × Reply :=
  match i.screen with
  | some r => (s, r)
  | none => act s

/-- A screened-out request changes nothing and is answered with the screening answer. -/
theorem serve_screened {σ : Type} (i : Incoming) (s : σ) (act : σ → σ × Reply) (r : Reply)
    (h : i.screen = some r) : serve i s act = (s, r) := by
  simp [serve, h]

/-- An unauthorized request changes nothing and is answered `403`. -/
theorem serve_unauthorized {σ : Type} (i : Incoming) (s : σ) (act : σ → σ × Reply)
    (h : i.authorized = false) : serve i s act = (s, { status := 403 }) := by
  simp [serve, Incoming.screen, h]

/-- A success answer means that the request was authorized, neither redirected nor failed, and
that the answer and the new state are those of the action. -/
theorem serve_ok {σ : Type} (i : Incoming) (s : σ) (act : σ → σ × Reply)
    (h : (serve i s act).2.ok = true) : i.authorized = true ∧ serve i s act = act s := by
  unfold serve at h ⊢
  split
  · rename_i r hr
    rw [hr] at h
    simp [i.screen_not_ok r hr] at h
  · rename_i hn
    exact ⟨i.screen_none hn, rfl⟩

/-! ## Operations on a collection -/

variable {α : Type}

/-- `201 Created` of an individual resource `id` under the collection `uri`. -/
def createIn (s : Store α) (uri id : String) (a : α) : Store α × Reply :=
  (s.put id a, created (uri ++ "/" ++ id))

/-- Read an individual resource: `200 OK`, or `404` when it does not exist. -/
def readIn (s : Store α) (id : String) : Reply :=
  match s.get id with
  | some _ => ok200
  | none => notFound

/-- Change an individual resource. `change` returns `none` when the request is refused. -/
def updateIn (s : Store α) (id : String) (change : α → Option α) (refusal ok : Reply) :
    Store α × Reply :=
  match s.get id with
  | none => (s, notFound)
  | some a => match change a with
    | some b => (s.put id b, ok)
    | none => (s, refusal)

/-- Delete an individual resource: `204 No Content`, or `404` when it does not exist. -/
def deleteIn (s : Store α) (id : String) : Store α × Reply :=
  match s.get id with
  | none => (s, notFound)
  | some _ => (s.del id, noContent)

theorem createIn_get (s : Store α) (uri id : String) (a : α) :
    (createIn s uri id a).1.get id = some a := Store.get_put s id a

theorem createIn_location (s : Store α) (uri id : String) (a : α) :
    (createIn s uri id a).2 = created (uri ++ "/" ++ id) := rfl

theorem updateIn_refused (s : Store α) (id : String) (f : α → Option α) (refusal ok : Reply)
    (a : α) (hg : s.get id = some a) (hf : f a = none) :
    updateIn s id f refusal ok = (s, refusal) := by
  simp [updateIn, hg, hf]

theorem updateIn_applied (s : Store α) (id : String) (f : α → Option α) (refusal ok : Reply)
    (a b : α) (hg : s.get id = some a) (hf : f a = some b) :
    (updateIn s id f refusal ok).1.get id = some b := by
  simp [updateIn, hg, hf, Store.get_put]

theorem deleteIn_get (s : Store α) (id : String) : (deleteIn s id).1.get id = none := by
  unfold deleteIn
  split
  · assumption
  · exact Store.get_del s id

/-! ## Expiration times -/

/-- A resource with an optional expiration time. -/
structure Timed (α : Type) where
  value : α
  expiry : Option Nat := none
  deriving Repr, DecidableEq

/-- The expiration time, if any, has not passed. -/
def Timed.live (now : Nat) (t : Timed α) : Bool := t.expiry.all (now < ·)

/-- The server deletes the resources whose expiration time has passed. -/
def purge (now : Nat) (s : Store (Timed α)) : Store (Timed α) := s.filter (fun e => e.2.live now)

/-- Every resource left by `purge` is still live. -/
theorem purge_live (now : Nat) (s : Store (Timed α)) :
    ∀ e ∈ purge now s, e.2.live now = true := by
  intro e he
  exact (List.mem_filter.mp he).2

/-- A resource whose expiration time has passed is gone after the purge. -/
theorem purge_expired (now T : Nat) (s : Store (Timed α)) (e : String × Timed α)
    (hT : e.2.expiry = some T) (h : T ≤ now) : e ∉ purge now s := by
  intro he
  have := purge_live now s e he
  simp [Timed.live, hT] at this
  omega

/-- A resource whose expiration time lies ahead survives the purge. -/
theorem purge_keeps (now : Nat) (s : Store (Timed α)) (e : String × Timed α)
    (he : e ∈ s) (h : e.2.live now = true) : e ∈ purge now s :=
  List.mem_filter.mpr ⟨he, h⟩

/-- The consumer's duty: an update request sent at `sent` keeps the resource only when it is
sent before the expiration time (and no resource without one needs refreshing). -/
def refreshInTime (sent : Nat) (expiry : Option Nat) : Bool := expiry.all (sent < ·)

/-- A refresh sent in time finds the resource still alive. -/
theorem refreshInTime_live (sent : Nat) (t : Timed α) (h : refreshInTime sent t.expiry = true) :
    t.live sent = true := h

/-! ## Notifications -/

/-- A notification: a `POST` to the URI that the consumer gave. -/
def notification (uri type : String) : HttpReq := { method := .post, uri, body := some type }

/-- The consumer acknowledges a notification with `204 No Content`. -/
def ackReply : Reply := noContent

/-- A consumer that cannot process a notification answers with an error status, or redirects. -/
def consumerReply (failure : Option { n : Nat // 400 ≤ n }) (redirect : Option Redirect) :
    Reply :=
  match redirect with
  | some r => r.reply
  | none => match failure with
    | some e => { status := e.val }
    | none => ackReply

/-- Only a processed notification is acknowledged. -/
theorem consumerReply_ok (f : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect)
    (h : (consumerReply f rd).ok = true) : f = none ∧ rd = none := by
  unfold consumerReply at h
  split at h
  · rw [Redirect.reply_not_ok] at h
    simp at h
  · cases f with
    | none => exact ⟨rfl, rfl⟩
    | some e =>
      have := e.property
      simp only [Reply.ok, decide_eq_true_eq] at h
      omega

end FiveGLean.TS29558
