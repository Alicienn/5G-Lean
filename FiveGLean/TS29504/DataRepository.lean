/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29501.Methods

/-!
# TS 29.504 clauses 5.2.1 and 5.2.2.1 to 5.2.2.5: the Nudr_DataRepository data operations

The UDR is an executable store: `step policy store request = (store', response)`.
What depends on the implementation or on the data set specifications (TS 29.505, 29.519, 29.506)
is a parameter: the authorization policy, the archetype of each resource and the echo of a replaced
representation.
-/

namespace FiveGLean.TS29504

open FiveGLean.Spec
open FiveGLean.TS29501 (Method)

/-! ## Data sets and resources -/

/-- The data sets of the UDR, one per top-level URI segment. -/
inductive DataSet where
  | subscription | policy | exposure | application | aiot
  deriving DecidableEq, Repr

/-- The top-level URI segment of a data set. -/
def DataSet.segment : DataSet → String
  | .subscription => "subscription-data"
  | .policy => "policy-data"
  | .exposure => "exposure-data"
  | .application => "application-data"
  | .aiot => "aiot-data"

/-- A resource: a data set and the sub-level segments below it. -/
structure ResourceId where
  dataSet : DataSet
  path : List String
  deriving DecidableEq, Repr

/-- The parent resource (one sub-level segment less). -/
def ResourceId.parent (r : ResourceId) : ResourceId := { r with path := r.path.dropLast }

/-- The child resource named `seg`. -/
def ResourceId.child (r : ResourceId) (seg : String) : ResourceId := { r with path := r.path ++ [seg] }

/-- The resource URI below `{apiRoot}/nudr-dr/<apiVersion>`, as segments. -/
def ResourceId.segments (r : ResourceId) : List String := r.dataSet.segment :: r.path

/-- A data record: named attributes with opaque values. -/
abbrev Record := List (String × String)

/-- Resource archetypes of TS 29.501 Annex C that the create operations need. -/
inductive Archetype where
  | document | collection | store
  deriving DecidableEq, Repr

/-! ## Authorization (5.2.1.2) -/

/-- The information a service operation carries for authorization: who asks (NF type), which
operation, and which data set and resource. -/
structure Access where
  nfType : String
  operation : Method
  target : ResourceId
  deriving DecidableEq, Repr

/-- The authorization management of the UDR. Which NF type may do what on which data is left to
the deployment. -/
abbrev Policy := Access → Bool

/-! ## Requests and responses -/

/-- A request of a data operation. Every HTTP method carries the authorization information (NF
type, method, resource URI). -/
structure Request where
  nfType : String
  method : Method
  target : ResourceId
  /-- Query parameters restricting the data returned: attribute name and required value. -/
  filters : List (String × String) := []
  /-- Attributes to retrieve (empty: the whole record). -/
  fields : List String := []
  /-- `supported-features` query parameter. -/
  supportedFeatures : Option String := none
  content : Option Record := none
  ifMatch : Option Nat := none
  ifNoneMatch : Option Nat := none
  deriving Repr

/-- The authorization information of a request. -/
@[req "REQ-29504-5.2.1.2-002" "REQ-29504-5.2.1.2-003"]
def Request.access (q : Request) : Access := ⟨q.nfType, q.method, q.target⟩

/-- A response. -/
structure Response where
  status : Nat
  /-- Application error. -/
  cause : Option String := none
  content : Option Record := none
  /-- `Location` header. -/
  location : Option ResourceId := none
  /-- `ETag` header: the strong validator of the stored representation. -/
  etag : Option Nat := none
  deriving Repr

/-- An error response with its cause. -/
def Response.error (status : Nat) (cause : String) : Response := { status, cause := some cause }

/-! ## The store -/

/-- A stored record with its entity tag. -/
structure Entry where
  data : Record
  tag : Nat
  deriving DecidableEq, Repr

/-- The UDR: stored records, the next fresh tag, and the configured choices. -/
structure Store where
  records : List (ResourceId × Entry) := []
  nextTag : Nat := 1
  archetype : ResourceId → Archetype
  /-- Whether a successful PUT replacement returns `200 OK` with the representation. -/
  echoPut : Bool := false

/-- The entry of a resource. -/
def Store.find (s : Store) (r : ResourceId) : Option Entry := s.records.lookup r

/-- Write a record with a fresh tag. -/
def Store.write (s : Store) (r : ResourceId) (d : Record) : Store :=
  { s with records := (r, ⟨d, s.nextTag⟩) :: s.records.filter (·.1 != r), nextTag := s.nextTag + 1 }

/-- Remove a record. -/
def Store.erase (s : Store) (r : ResourceId) : Store :=
  { s with records := s.records.filter (·.1 != r) }

/-! ## Query (5.2.2.2) -/

/-- The default relationship between query parameters is the logical AND: a record matches when
every filter holds. -/
@[req "REQ-29504-5.2.2.1-001" "REQ-29504-5.2.2.2.1-003"]
def matchesFilters (filters : List (String × String)) (d : Record) : Bool :=
  filters.all fun f => d.contains f

/-- Restrict a representation to the requested attributes (retrieval of a subset). -/
@[req "REQ-29504-5.2.2.2.2-001" "REQ-29504-5.2.2.2.2-002" "REQ-29504-5.2.2.2.2-005"]
def project (fields : List String) (d : Record) : Record :=
  if fields.isEmpty then d else d.filter fun a => fields.contains a.1

/-- Omitting every filter matches every record, and one more filter only restricts. -/
theorem matchesFilters_nil (d : Record) : matchesFilters [] d = true := rfl

theorem matchesFilters_narrows (f : String × String) (fs : List (String × String)) (d : Record)
    (h : matchesFilters (f :: fs) d = true) : matchesFilters fs d = true := by
  simp only [matchesFilters, List.all_cons, Bool.and_eq_true] at h ⊢
  exact h.2

/-- Without `fields` the representation is whole, and `fields` only restricts it. -/
theorem project_nil (d : Record) : project [] d = d := rfl

theorem project_sublist (fields : List String) (d : Record) : (project fields d).Sublist d := by
  unfold project
  split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

/-- One data record that a query asks for: a data set, a data subset, a group of data in a subset
or one specific datum. -/
@[req "REQ-29504-5.2.2.2.1-002"]
inductive Granularity where
  | dataSet | dataSubset | group | specific
  deriving DecidableEq, Repr

/-- An attribute of a resource data type. -/
structure AttributeSpec where
  name : String
  mandatory : Bool
  deriving Repr

/-- A resource supporting retrieval of a subset has only optional or conditional attributes. -/
@[req "REQ-29504-5.2.2.2.3-001"]
def subsetRetrievalOk (supportsSubset : Bool) (type : List AttributeSpec) : Bool :=
  !supportsSubset || type.all (!·.mandatory)

/-- The GET operation. -/
@[req "REQ-29504-5.2.2.2.1-001" "REQ-29504-5.2.2.2.2-004" "REQ-29504-5.2.2.2.2-007"]
def get (s : Store) (q : Request) : Response :=
  match s.find q.target with
  | none => .error 404 "DATA_NOT_FOUND"
  | some e =>
    if q.ifNoneMatch == some e.tag then { status := 304, etag := some e.tag }
    else if matchesFilters q.filters e.data then
      { status := 200, content := some (project q.fields e.data), etag := some e.tag }
    else .error 404 "DATA_NOT_FOUND"

/-! ## Create, delete and update (5.2.2.3 to 5.2.2.5) -/

/-- `If-Match` holds when absent or equal to the current tag. -/
@[req "REQ-29504-6.1.2.2.5-002"]
def ifMatchOk (cond : Option Nat) (current : Option Nat) : Bool :=
  cond.isNone || cond == current

/-- Creation with PUT: the parent of the new resource is a Store, the content is the new data, and
success is `201 Created` with the created representation and its `Location`. -/
@[req "REQ-29504-5.2.2.3.2-001" "REQ-29504-5.2.2.3.2-002" "REQ-29504-5.2.2.3.2-003"
  "REQ-29504-5.2.2.3.2-004"]
def createPut (s : Store) (r : ResourceId) (d : Record) : Store × Response :=
  if s.archetype r.parent != .store then (s, .error 403 "CREATION_NOT_ALLOWED")
  else (s.write r d, { status := 201, content := some d, location := some r, etag := some s.nextTag })

/-- Creation with POST: the target is a Collection and the UDR creates a child resource. -/
@[req "REQ-29504-5.2.2.3.3-001" "REQ-29504-5.2.2.3.3-002" "REQ-29504-5.2.2.3.3-003"
  "REQ-29504-5.2.2.3.3-004"]
def createPost (s : Store) (r : ResourceId) (d : Record) : Store × Response :=
  if s.archetype r != .collection then (s, .error 403 "CREATION_NOT_ALLOWED")
  else
    let child := r.child (toString s.nextTag)
    (s.write child d,
      { status := 201
        content := some d
        location := some child
        etag := some s.nextTag })

/-- PUT on an existing record replaces the complete record: `204 No Content` or `200 OK`. -/
@[req "REQ-29504-5.2.2.5.1-002" "REQ-29504-5.2.2.5.3-001" "REQ-29504-5.2.2.5.3-002"]
def replace (s : Store) (r : ResourceId) (d : Record) : Store × Response :=
  (s.write r d,
    if s.echoPut then { status := 200, content := some d, etag := some s.nextTag }
    else { status := 204, etag := some s.nextTag })

/-- Merge of a partial document: a `some` value adds or replaces an attribute, `none` deletes it. -/
@[req "REQ-29504-5.2.2.5.1-001"]
def applyPatch (ops : List (String × Option String)) (d : Record) : Record :=
  ops.foldl (fun acc op =>
    let rest := acc.filter (·.1 != op.1)
    match op.2 with | none => rest | some v => rest ++ [(op.1, v)]) d

/-- PATCH modifies part of a record and answers `204 No Content`. In `content`, the value `""`
stands for the deletion of the attribute. -/
@[req "REQ-29504-5.2.2.5.2-001" "REQ-29504-5.2.2.5.2-002"]
def patch (s : Store) (r : ResourceId) (e : Entry) (d : Record) : Store × Response :=
  let ops := d.map fun a => (a.1, if a.2 == "" then none else some a.2)
  (s.write r (applyPatch ops e.data), { status := 204, etag := some s.nextTag })

/-- DELETE removes the record: `204 No Content` with no content; the request has none. -/
@[req "REQ-29504-5.2.2.4.1-001" "REQ-29504-5.2.2.4.2-001" "REQ-29504-5.2.2.4.2-002"
  "REQ-29504-5.2.2.4.2-003"]
def delete (s : Store) (q : Request) : Store × Response :=
  if q.content.isSome then (s, .error 400 "MANDATORY_IE_INCORRECT")
  else match s.find q.target with
    | none => (s, .error 404 "DATA_NOT_FOUND")
    | some _ => (s.erase q.target, { status := 204 })

/-- One authorized data operation. -/
def execute (s : Store) (q : Request) : Store × Response :=
  if !ifMatchOk q.ifMatch ((s.find q.target).map (·.tag)) then
    (s, .error 412 "INCORRECT_CONDITIONAL_REQUEST")
  else match q.method, q.content with
    | .get, _ => (s, get s q)
    | .delete, _ => delete s q
    | .post, some d => createPost s q.target d
    | .put, some d =>
      match s.find q.target with
      | none => createPut s q.target d
      | some _ => replace s q.target d
    | .patch, some d =>
      match s.find q.target with
      | none => (s, .error 404 "DATA_NOT_FOUND")
      | some e => patch s q.target e d
    | _, none => (s, .error 400 "MANDATORY_IE_MISSING")

/-- A request of the service: an illegal operation or access is refused with an explicit cause
before anything else. -/
@[req "REQ-29504-5.2.1.2-001" "REQ-29504-5.2.1.2-004"]
def step (policy : Policy) (s : Store) (q : Request) : Store × Response :=
  if policy q.access then execute s q else (s, .error 403 "NF_TYPE_NOT_ALLOWED")

/-! ## Properties -/

/-- An unauthorized request changes nothing and is answered with an explicit cause. -/
theorem unauthorized_refused (policy : Policy) (s : Store) (q : Request)
    (h : policy q.access = false) :
    (step policy s q).1.records = s.records ∧
      (step policy s q).2.cause = some "NF_TYPE_NOT_ALLOWED" := by
  simp [step, h, Response.error]

/-- A written record is found back. -/
theorem find_write (s : Store) (r : ResourceId) (d : Record) :
    (s.write r d).find r = some ⟨d, s.nextTag⟩ := by
  simp [Store.find, Store.write]

/-- A removed record is not found. -/
theorem find_erase (s : Store) (r : ResourceId) : (s.erase r).find r = none := by
  have h : ∀ l : List (ResourceId × Entry), (l.filter (·.1 != r)).lookup r = none := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      obtain ⟨k, v⟩ := a
      by_cases hk : k = r
      · simp [hk, ih]
      · have : (r == k) = false := by simpa using fun h => hk h.symm
        simp [hk, List.lookup, this, ih]
  simpa [Store.find, Store.erase] using h s.records

/-- After a successful creation the data can be queried. -/
@[req "REQ-29504-5.2.2.3.2-004"]
theorem get_after_createPut (s : Store) (nf : String) (r : ResourceId) (d : Record)
    (h : s.archetype r.parent = .store) :
    (get (createPut s r d).1 { nfType := nf, method := .get, target := r }).content = some d := by
  simp [createPut, h, get, find_write, matchesFilters, project]

/-- Once deleted, a record is reported as unavailable. -/
theorem get_after_erase (s : Store) (q : Request) :
    (get (s.erase q.target) q).status = 404 := by
  simp [get, find_erase, Response.error]

/-- A stale `If-Match` leaves the store unchanged and yields `412`. -/
@[req "REQ-29504-6.1.2.2.8-002"]
theorem stale_ifMatch_refused (s : Store) (q : Request) (t : Nat) (e : Entry)
    (hq : q.ifMatch = some t) (he : s.find q.target = some e) (hne : t ≠ e.tag) :
    (execute s q).1.records = s.records ∧ (execute s q).2.status = 412 := by
  simp [execute, ifMatchOk, hq, he, hne, Response.error]

/-- On failure the UDR returns an error code together with the cause: every error response of a
data operation carries one. -/
@[req "REQ-29504-5.2.2.2.2-008" "REQ-29504-5.2.2.3.2-005" "REQ-29504-5.2.2.3.3-005"
  "REQ-29504-5.2.2.4.2-004"]
theorem error_has_cause (policy : Policy) (s : Store) (q : Request)
    (h : 400 ≤ (step policy s q).2.status) : (step policy s q).2.cause.isSome = true := by
  revert h
  unfold step execute delete get createPost createPut replace patch Response.error
  repeat' split
  all_goals simp
  all_goals omega

/-- The same for the update operations, which add no success code at or above 400. -/
@[req "REQ-29504-5.2.2.5.2-003" "REQ-29504-5.2.2.5.3-003"]
theorem failed_update_has_cause (policy : Policy) (s : Store) (q : Request)
    (_ : q.method = .put ∨ q.method = .patch) (h : 400 ≤ (step policy s q).2.status) :
    (step policy s q).2.cause.isSome = true :=
  error_has_cause policy s q h

/-! ## Common procedures of the data set specifications -/

/-- The specifications that define the resources of the data sets and reuse these procedures. -/
def definingSpec : DataSet → String
  | .subscription => "29.505"
  | .policy | .exposure | .application => "29.519"
  | .aiot => "29.506"

/-- Query parameters other than the subset ones, the error codes and the procedures of each data
set come from TS 29.505, 29.519 and 29.506, and follow the failure mechanism of TS 29.500. -/
@[req "REQ-29504-5.2.2.1-004" "REQ-29504-5.2.2.2.2-003" "REQ-29504-5.2.2.2.2-009"]
def definedBy (d : DataSet) : String := definingSpec d

/-- The query parameter by which a consumer indicates its supported features. -/
@[req "REQ-29504-5.2.2.2.2-006"]
def Request.features (q : Request) : Option String := q.supportedFeatures

end FiveGLean.TS29504
