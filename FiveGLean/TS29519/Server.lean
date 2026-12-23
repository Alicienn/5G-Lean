/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29504.Subscriptions
import FiveGLean.TS29519.Operation

/-!
# A UDR that serves the resource tables of TS 29.519 and TS 29.505

The method clauses of both documents are tables (`Operation`). This module runs them: a request is
routed to an operation by its URI, the success status is chosen among the ones that the table
lists, and the store of TS 29.504 keeps the data. It is generic in the list of operations, so the
policy, application and exposure data of TS 29.519 and the subscription data of TS 29.505 share
the proofs:

* a failed request changes nothing and notifies nobody;
* after a successful PUT the data is read back, after a successful DELETE it is gone;
* an entity tag that was overwritten never matches again (no lost update);
* a successful write notifies every live subscription that monitors the resource.

The NF authorization of TS 29.504 is `TS29504.step`; it is not repeated here.
-/

namespace FiveGLean.TS29519.Server

open FiveGLean.TS29501 (Method)
open FiveGLean.TS29504 (Store Subs Entry Record ResourceId Request Notification
  applyPatch notifications covers)

/-- The response of a data operation (TS 29.504), not the table row `TS29519.Response`. -/
abbrev Reply := FiveGLean.TS29504.Response

/-- An error response with its cause. -/
def Reply.error (status : Nat) (cause : String) : Reply := { status, cause := some cause }

/-! ## Routing -/

/-- The segments of a path written with `/`. -/
def splitPath : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitPath cs with
    | [] => [[c]]
    | h :: t => if c == '/' then [] :: h :: t else (c :: h) :: t

/-- The non empty segments of a URI template. -/
def templateOf (uri : String) : List (List Char) :=
  (splitPath uri.toList).filter (!·.isEmpty)

/-- A URI variable, written `{name}`. -/
def isVar (s : List Char) : Bool := s.head? == some '{'

/-- A path matches a template: same length, literal segments equal, variables match anything. -/
def matchesTemplate : List (List Char) → List (List Char) → Bool
  | [], [] => true
  | t :: ts, p :: ps => (isVar t || t == p) && matchesTemplate ts ps
  | _, _ => false

/-- The number of literal segments: the more, the more specific the template. -/
def literals (t : List (List Char)) : Nat := (t.filter (!isVar ·)).length

/-- The more specific of two operations. -/
def moreSpecific (best : Option Operation) (o : Operation) : Option Operation :=
  match best with
  | none => some o
  | some b =>
    if literals (templateOf b.resource.uri) < literals (templateOf o.resource.uri) then some o
    else some b

/-- The operations of the method whose URI template matches the path. -/
def candidates (ops : List Operation) (m : Method) (path : List String) : List Operation :=
  ops.filter fun o =>
    o.method == m && matchesTemplate (templateOf o.resource.uri) (path.map String.toList)

/-- The operation that serves a method on a path: the most specific template that matches. -/
def route (ops : List Operation) (m : Method) (path : List String) : Option Operation :=
  (candidates ops m path).foldl moreSpecific none

private theorem foldl_moreSpecific (l : List Operation) (init : Option Operation) (o : Operation)
    (h : l.foldl moreSpecific init = some o) : init = some o ∨ o ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl h
  | cons a t ih =>
    rcases ih (moreSpecific init a) h with h | h
    · cases init with
      | none =>
        right
        simp only [moreSpecific, Option.some.injEq] at h
        simp [h]
      | some b =>
        simp only [moreSpecific] at h
        split at h
        · right
          obtain rfl := Option.some.inj h
          exact List.mem_cons_self ..
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A routed operation is one of the list, of the method asked, and its template matches. -/
theorem route_spec (ops : List Operation) (m : Method) (path : List String) (o : Operation)
    (h : route ops m path = some o) :
    o ∈ ops ∧ o.method = m ∧
      matchesTemplate (templateOf o.resource.uri) (path.map String.toList) = true := by
  rcases foldl_moreSpecific _ _ _ h with h | h
  · simp at h
  · simp only [candidates, List.mem_filter, Bool.and_eq_true] at h
    exact ⟨h.1, by simpa using h.2.1, h.2.2⟩

/-- Whether some path of the pattern could match the template; `none` stands for any segment. -/
def couldMatch : List (List Char) → List (Option (List Char)) → Bool
  | [], [] => true
  | t :: ts, p :: ps => (isVar t || p.all (t == ·)) && couldMatch ts ps
  | _, _ => false

/-- The pattern is the path with some segments forgotten. -/
def Masks : List (List Char) → List (Option (List Char)) → Prop
  | [], [] => True
  | a :: as, p :: ps => (p = none ∨ p = some a) ∧ Masks as ps
  | _, _ => False

theorem couldMatch_of_matches (t path : List (List Char)) (pattern : List (Option (List Char)))
    (h : matchesTemplate t path = true) (hp : Masks path pattern) :
    couldMatch t pattern = true := by
  induction path generalizing t pattern with
  | nil =>
    cases pattern with
    | nil => cases t <;> simp_all [matchesTemplate, couldMatch]
    | cons _ _ => simp [Masks] at hp
  | cons a as ih =>
    cases pattern with
    | nil => simp [Masks] at hp
    | cons p ps =>
      cases t with
      | nil => simp [matchesTemplate] at h
      | cons x xs =>
        simp only [matchesTemplate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        simp only [couldMatch, Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨?_, ih xs ps h.2 hp.2⟩
        rcases hp.1 with rfl | rfl
        · exact Or.inr rfl
        · exact h.1.imp_right fun e => by simp [e]

/-! ## The operations -/

/-- The table of the operation lists the status code. -/
def lists (o : Operation) (code : Nat) : Bool := o.responses.any (·.status == code)

/-- The answer of an operation: the new store, the response and the resource that changed. -/
structure Outcome where
  store : Store
  response : Reply
  changed : Option ResourceId := none

/-- A refusal: nothing changes. -/
def refuse (s : Store) (status : Nat) (cause : String) : Outcome :=
  { store := s, response := Reply.error status cause }

/-- `GET`: the stored data, `304` when the consumer already holds it, `404` when absent. -/
def serveGet (s : Store) (q : Request) : Outcome :=
  match s.find q.target with
  | none => refuse s 404 "DATA_NOT_FOUND"
  | some e =>
    if q.ifNoneMatch == some e.tag then
      { store := s, response := { status := 304, etag := some e.tag } }
    else { store := s, response := { status := 200, content := some e.data, etag := some e.tag } }

/-- A write of the whole record, answered with `status`. -/
def writeAs (s : Store) (r : ResourceId) (d : Record) (status : Nat) : Outcome :=
  { store := s.write r d
    response := { status, etag := some s.nextTag }
    changed := some r }

/-- `PUT`. On a new resource the answer is `201` when listed; a table with `404` and no `201`
only updates; a table with `204` alone creates and answers `204`. On an existing resource the
answer is `204` or `200` as listed; a table with neither only creates. -/
def servePut (o : Operation) (s : Store) (r : ResourceId) (d : Record) : Outcome :=
  match s.find r with
  | none =>
    if lists o 201 then writeAs s r d 201
    else if lists o 404 then refuse s 404 "DATA_NOT_FOUND"
    else writeAs s r d 204
  | some _ =>
    if lists o 204 then writeAs s r d 204
    else if lists o 200 then writeAs s r d 200
    else refuse s 403 "MODIFICATION_NOT_ALLOWED"

/-- The instructions of a merge patch: an empty value removes the attribute. -/
def patchOps (d : Record) : List (String × Option String) :=
  d.map fun a => (a.1, if a.2 == "" then none else some a.2)

/-- `PATCH`: refused as a whole when one attribute may not be modified. -/
def servePatch (o : Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (r : ResourceId) (d : Record) : Outcome :=
  match s.find r with
  | none => refuse s 404 "DATA_NOT_FOUND"
  | some e =>
    if d.all fun a => allowed r a.1 then
      writeAs s r (applyPatch (patchOps d) e.data) (if lists o 204 then 204 else 200)
    else refuse s 403 "MODIFICATION_NOT_ALLOWED"

/-- `DELETE`. -/
def serveDelete (o : Operation) (s : Store) (r : ResourceId) : Outcome :=
  match s.find r with
  | none => refuse s 404 "DATA_NOT_FOUND"
  | some _ =>
    { store := s.erase r
      response := { status := if lists o 204 then 204 else 200 }
      changed := some r }

/-- `POST` on a collection: a child resource is created. -/
def servePost (s : Store) (r : ResourceId) (d : Record) : Outcome :=
  let child := r.child (toString s.nextTag)
  { store := s.write child d
    response := { status := 201, content := some d, location := some child, etag := some s.nextTag }
    changed := some child }

/-- The operation of a routed request. -/
def perform (o : Operation) (allowed : ResourceId → String → Bool) (s : Store) (q : Request) :
    Outcome :=
  match q.method, q.content with
  | .get, _ => serveGet s q
  | .delete, _ => serveDelete o s q.target
  | .put, some d => servePut o s q.target d
  | .patch, some d => servePatch o allowed s q.target d
  | .post, some d => servePost s q.target d
  | _, none => refuse s 400 "MANDATORY_IE_MISSING"

/-- No operation serves the method on the path: `405` when the path is a resource that other
methods serve, `404` otherwise. -/
def unrouted (ops : List Operation) (s : Store) (path : List String) : Outcome :=
  if ops.any fun o => matchesTemplate (templateOf o.resource.uri) (path.map String.toList) then
    { store := s, response := { status := 405 } }
  else refuse s 404 "RESOURCE_URI_STRUCTURE_NOT_FOUND"

/-- One request: route it, check `If-Match`, perform the operation. -/
def serve (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) : Outcome :=
  match route ops q.method q.target.segments with
  | none => unrouted ops s q.target.segments
  | some o =>
    if FiveGLean.TS29504.ifMatchOk q.ifMatch ((s.find q.target).map (·.tag)) then
      perform o allowed s q
    else refuse s 412 "INCORRECT_CONDITIONAL_REQUEST"

/-- The store after a sequence of requests. -/
def run (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (l : List Request) : Store :=
  l.foldl (fun s q => (serve ops allowed s q).store) s

/-! ## What a request may change -/

/-- The shapes of an outcome: nothing changes, one resource is written, or one is removed. -/
inductive Effect (s : Store) (q : Request) : Outcome → Prop where
  | unchanged (resp : Reply) : Effect s q { store := s, response := resp }
  | written (r : ResourceId) (d : Record) (resp : Reply) (hs : resp.status < 300)
      (hr : (r = q.target ∧ (q.method = .put ∨ q.method = .patch)) ∨
        (q.method = .post ∧ ∃ seg, r = q.target.child seg)) :
      Effect s q { store := s.write r d, response := resp, changed := some r }
  | erased (resp : Reply) (hs : resp.status < 300) (hm : q.method = .delete) :
      Effect s q { store := s.erase q.target, response := resp, changed := some q.target }

theorem perform_effect (o : Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) : Effect s q (perform o allowed s q) := by
  unfold perform
  split
  · rename_i hm
    unfold serveGet
    split
    · exact .unchanged _
    · split <;> exact .unchanged _
  · rename_i hm
    unfold serveDelete
    split
    · exact .unchanged _
    · exact .erased _ (by cases lists o 204 <;> simp) hm
  · rename_i d hm _
    unfold servePut
    split
    · split
      · exact .written _ d _ (by simp) (Or.inl ⟨rfl, Or.inl hm⟩)
      · split
        · exact .unchanged _
        · exact .written _ d _ (by simp) (Or.inl ⟨rfl, Or.inl hm⟩)
    · split
      · exact .written _ d _ (by simp) (Or.inl ⟨rfl, Or.inl hm⟩)
      · split
        · exact .written _ d _ (by simp) (Or.inl ⟨rfl, Or.inl hm⟩)
        · exact .unchanged _
  · rename_i d hm _
    unfold servePatch
    split
    · exact .unchanged _
    · split
      · exact .written _ _ _ (by cases lists o 204 <;> simp) (Or.inl ⟨rfl, Or.inr hm⟩)
      · exact .unchanged _
  · rename_i d hm _
    exact .written _ d _ (by simp) (Or.inr ⟨hm, _, rfl⟩)
  · exact .unchanged _

theorem serve_effect (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) : Effect s q (serve ops allowed s q) := by
  unfold serve
  split
  · unfold unrouted
    split <;> exact .unchanged _
  · split
    · exact perform_effect _ _ _ _
    · exact .unchanged _

/-- A request that fails changes nothing and there is nothing to notify. -/
theorem serve_failed (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) (h : 300 ≤ (serve ops allowed s q).response.status) :
    (serve ops allowed s q).store = s ∧ (serve ops allowed s q).changed = none := by
  revert h
  generalize hg : serve ops allowed s q = out
  have he := serve_effect ops allowed s q
  rw [hg] at he
  cases he with
  | unchanged => intro _; exact ⟨rfl, rfl⟩
  | written r d resp hs => intro h; simp only at h; omega
  | erased resp hs => intro h; simp only at h; omega

/-- `GET` never changes the store. -/
theorem serve_get_unchanged (ops : List Operation) (allowed : ResourceId → String → Bool)
    (s : Store) (q : Request) (h : q.method = .get) : (serve ops allowed s q).store = s := by
  generalize hg : serve ops allowed s q = out
  have he := serve_effect ops allowed s q
  rw [hg] at he
  cases he with
  | unchanged => rfl
  | written r d resp hs hr => simp [h] at hr
  | erased resp hs hm => simp [h] at hm

/-! ## The status codes of the tables -/

/-- The tables of an operation give a success code for every successful case of the server. -/
def answerable (o : Operation) : Bool :=
  match o.method with
  | .get => lists o 200
  | .patch | .delete => lists o 204 || lists o 200
  | .post => lists o 201
  | .put => lists o 201 || lists o 404 || lists o 204

/-- A successful answer of an answerable operation is a status code that its table lists. -/
theorem success_listed (o : Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) (hm : o.method = q.method) (ha : answerable o = true)
    (h : (perform o allowed s q).response.status < 300) :
    lists o (perform o allowed s q).response.status = true := by
  revert h
  unfold answerable at ha
  rw [hm] at ha
  unfold perform
  split
  · rename_i hq
    simp only [hq] at ha
    unfold serveGet
    split
    · simp [refuse, Reply.error]
    · split
      · simp
      · intro _; exact ha
  · rename_i hq
    simp only [hq, Bool.or_eq_true] at ha
    unfold serveDelete
    split
    · simp [refuse, Reply.error]
    · intro _
      by_cases h4 : lists o 204 = true
      · simp [h4]
      · simp only [h4, Bool.false_eq_true, false_or] at ha
        simp [h4, ha]
  · rename_i d hq _
    simp only [hq, Bool.or_eq_true] at ha
    unfold servePut
    split
    · split
      · intro _; assumption
      · split
        · simp [refuse, Reply.error]
        · intro _
          rcases ha with (ha | ha) | ha
          · contradiction
          · contradiction
          · exact ha
    · split
      · intro _; assumption
      · split
        · intro _; assumption
        · simp [refuse, Reply.error]
  · rename_i d hq _
    simp only [hq, Bool.or_eq_true] at ha
    unfold servePatch
    split
    · simp [refuse, Reply.error]
    · split
      · intro _
        by_cases h4 : lists o 204 = true
        · simp [writeAs, h4]
        · simp only [h4, Bool.false_eq_true, false_or] at ha
          simp [writeAs, h4, ha]
      · simp [refuse, Reply.error]
  · rename_i d hq _
    simp only [hq] at ha
    intro _; exact ha
  · simp [refuse, Reply.error]

/-- A successful answer of the server is a status code that the routed operation lists. -/
theorem serve_success_listed (ops : List Operation) (allowed : ResourceId → String → Bool)
    (s : Store) (q : Request) (o : Operation)
    (hr : route ops q.method q.target.segments = some o) (ha : answerable o = true)
    (h : (serve ops allowed s q).response.status < 300) :
    lists o (serve ops allowed s q).response.status = true := by
  have hm := (route_spec _ _ _ _ hr).2.1
  revert h
  unfold serve
  rw [hr]
  simp only
  split
  · exact success_listed o allowed s q hm ha
  · simp [refuse, Reply.error]

/-! ## Read after write -/

/-- A conditionless `GET` of a resource. -/
def readRequest (nf : String) (r : ResourceId) : Request :=
  { nfType := nf, method := .get, target := r }

private theorem serve_read (ops : List Operation) (allowed : ResourceId → String → Bool)
    (s : Store) (nf : String) (r : ResourceId) (o : Operation)
    (hg : route ops .get r.segments = some o) :
    serve ops allowed s (readRequest nf r) = serveGet s (readRequest nf r) := by
  simp [serve, readRequest, hg, FiveGLean.TS29504.ifMatchOk, perform]

/-- After a successful `PUT`, a `GET` of the resource returns the data that was sent. -/
theorem read_after_put (ops : List Operation) (allowed : ResourceId → String → Bool)
    (s : Store) (q : Request) (d : Record) (nf : String) (o : Operation)
    (hm : q.method = .put) (hd : q.content = some d)
    (hg : route ops .get q.target.segments = some o)
    (h : (serve ops allowed s q).response.status < 300) :
    (serve ops allowed (serve ops allowed s q).store (readRequest nf q.target)).response.content =
      some d := by
  have hw : (serve ops allowed s q).store = s.write q.target d := by
    revert h
    unfold serve
    split
    · unfold unrouted
      split <;> simp [refuse, Reply.error]
    · split
      · unfold perform
        simp only [hm, hd]
        unfold servePut
        split
        · split
          · intro _; rfl
          · split
            · simp [refuse, Reply.error]
            · intro _; rfl
        · split
          · intro _; rfl
          · split
            · intro _; rfl
            · simp [refuse, Reply.error]
      · simp [refuse, Reply.error]
  rw [serve_read ops allowed _ nf _ o hg, hw]
  simp [serveGet, readRequest, FiveGLean.TS29504.find_write]

/-- After a successful `DELETE`, a `GET` of the resource answers `404`. -/
theorem read_after_delete (ops : List Operation) (allowed : ResourceId → String → Bool)
    (s : Store) (q : Request) (nf : String) (o : Operation) (hm : q.method = .delete)
    (hg : route ops .get q.target.segments = some o)
    (h : (serve ops allowed s q).response.status < 300) :
    (serve ops allowed (serve ops allowed s q).store (readRequest nf q.target)).response.status =
      404 := by
  have hw : (serve ops allowed s q).store = s.erase q.target := by
    revert h
    unfold serve
    split
    · unfold unrouted
      split <;> simp [refuse, Reply.error]
    · split
      · unfold perform
        simp only [hm]
        unfold serveDelete
        split
        · simp [refuse, Reply.error]
        · intro _; rfl
      · simp [refuse, Reply.error]
  rw [serve_read ops allowed _ nf _ o hg, hw]
  simp [serveGet, readRequest, FiveGLean.TS29504.find_erase, refuse, Reply.error]

/-! ## Conditional requests: no lost update -/

/-- The entity tag of a resource, if it exists. -/
def tagOf (s : Store) (r : ResourceId) : Option Nat := (s.find r).map (·.tag)

private theorem lookup_filter_ne (l : List (ResourceId × Entry)) (r r' : ResourceId)
    (h : r ≠ r') : (l.filter (·.1 != r')).lookup r = l.lookup r := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k, v⟩ := a
    by_cases hk : k = r'
    · have : (r == r') = false := by simpa using h
      simp [hk, List.lookup, this, ih]
    · simp [hk, List.lookup, ih]

/-- Writing one resource leaves the others. -/
theorem find_write_ne (s : Store) (r r' : ResourceId) (d : Record) (h : r ≠ r') :
    (s.write r' d).find r = s.find r := by
  have : (r == r') = false := by simpa using h
  simp only [Store.find, Store.write, List.lookup, this]
  exact lookup_filter_ne _ _ _ h

/-- Removing one resource leaves the others. -/
theorem find_erase_ne (s : Store) (r r' : ResourceId) (h : r ≠ r') :
    (s.erase r').find r = s.find r :=
  lookup_filter_ne _ _ _ h

/-- The tag `t` was used in the past and is not the current one of `r`. -/
def Stale (s : Store) (r : ResourceId) (t : Nat) : Prop :=
  t < s.nextTag ∧ tagOf s r ≠ some t

theorem stale_serve (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) (r : ResourceId) (t : Nat) (h : Stale s r t) :
    Stale (serve ops allowed s q).store r t := by
  generalize hg : serve ops allowed s q = out
  have he := serve_effect ops allowed s q
  rw [hg] at he
  obtain ⟨hlt, hne⟩ := h
  cases he with
  | unchanged => exact ⟨hlt, hne⟩
  | written r' d resp =>
    refine ⟨Nat.lt_succ_of_lt hlt, ?_⟩
    by_cases hr : r = r'
    · subst hr
      simp only [tagOf, FiveGLean.TS29504.find_write, Option.map_some, ne_eq,
        Option.some.injEq]
      omega
    · simpa only [tagOf, find_write_ne s r r' d hr] using hne
  | erased resp =>
    refine ⟨hlt, ?_⟩
    by_cases hr : r = q.target
    · subst hr
      simp [tagOf, FiveGLean.TS29504.find_erase]
    · simpa only [tagOf, find_erase_ne s r _ hr] using hne

/-- A tag that is no longer current never becomes current again, whatever is requested. -/
theorem stale_run (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (l : List Request) (r : ResourceId) (t : Nat) (h : Stale s r t) :
    Stale (run ops allowed s l) r t := by
  induction l generalizing s with
  | nil => exact h
  | cons q l ih => exact ih _ (stale_serve ops allowed s q r t h)

/-- A request conditioned on a stale tag is refused and changes nothing. -/
theorem stale_refused (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (q : Request) (t : Nat) (o : Operation) (hq : q.ifMatch = some t)
    (hr : route ops q.method q.target.segments = some o) (h : tagOf s q.target ≠ some t) :
    (serve ops allowed s q).response.status = 412 ∧ (serve ops allowed s q).store = s := by
  have : FiveGLean.TS29504.ifMatchOk q.ifMatch ((s.find q.target).map (·.tag)) = false := by
    unfold FiveGLean.TS29504.ifMatchOk
    rw [hq]
    simp only [Option.isNone_some, Bool.false_or, beq_eq_false_iff_ne, ne_eq]
    exact fun e => h e.symm
  have he : serve ops allowed s q = refuse s 412 "INCORRECT_CONDITIONAL_REQUEST" := by
    unfold serve
    rw [hr]
    simp only [this, Bool.false_eq_true, ite_false]
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Two consumers read the same entity tag `t`. Once the write of the first one succeeds, the
write of the second one, conditioned on `t`, is refused, even after any other requests: it cannot
overwrite what it has not seen. -/
theorem no_lost_update (ops : List Operation) (allowed : ResourceId → String → Bool) (s : Store)
    (first second : Request) (between : List Request) (t : Nat) (o : Operation)
    (hfresh : t < s.nextTag) (hm : first.method = .put ∨ first.method = .patch)
    (hok : (serve ops allowed s first).response.status < 300)
    (hchanged : (serve ops allowed s first).changed = some first.target)
    (h2 : second.ifMatch = some t) (ht : second.target = first.target)
    (hr : route ops second.method second.target.segments = some o) :
    (serve ops allowed (run ops allowed (serve ops allowed s first).store between)
      second).response.status = 412 := by
  have hstale : Stale (serve ops allowed s first).store first.target t := by
    revert hok hchanged
    generalize hg : serve ops allowed s first = out
    have he := serve_effect ops allowed s first
    rw [hg] at he
    cases he with
    | unchanged => simp
    | written r d resp =>
      intro _ hc
      obtain rfl := Option.some.inj hc
      refine ⟨Nat.lt_succ_of_lt hfresh, ?_⟩
      simp only [tagOf, FiveGLean.TS29504.find_write, Option.map_some, ne_eq,
        Option.some.injEq]
      omega
    | erased resp _ hd => rcases hm with hm | hm <;> simp [hm] at hd
  have := stale_run ops allowed _ between _ _ hstale
  exact (stale_refused ops allowed _ second t o h2 hr (ht ▸ this.2)).1

/-! ## Notifications -/

/-- The data change notifications of an outcome. -/
def notified (subs : Subs) (now : Nat) (out : Outcome) : List Notification :=
  match out.changed with
  | none => []
  | some r => notifications subs now r

/-- A failed request notifies nobody. -/
theorem failed_not_notified (ops : List Operation) (allowed : ResourceId → String → Bool)
    (s : Store) (q : Request) (subs : Subs) (now : Nat)
    (h : 300 ≤ (serve ops allowed s q).response.status) :
    notified subs now (serve ops allowed s q) = [] := by
  simp [notified, (serve_failed ops allowed s q h).2]

/-- Every live subscription that monitors a changed resource is notified on its callback. -/
theorem subscriber_notified (subs : Subs) (now : Nat) (out : Outcome) (r : ResourceId)
    (hc : out.changed = some r) (sub : FiveGLean.TS29504.Subscription) (hs : sub ∈ subs.list)
    (hlive : sub.live now = true) (hset : sub.dataSet = r.dataSet)
    (hcov : covers sub.data.monitored r = true) :
    ∃ n ∈ notified subs now out, n.uri = sub.data.callbackReference ∧ n.changed = [r] := by
  refine ⟨⟨.post, sub.data.callbackReference, sub.data.originalCallbackReference, [r]⟩, ?_,
    rfl, rfl⟩
  simp only [notified, hc, notifications, List.mem_map, List.mem_filter]
  exact ⟨sub, ⟨hs, by simp [hlive, hset, hcov]⟩, rfl⟩

end FiveGLean.TS29519.Server
