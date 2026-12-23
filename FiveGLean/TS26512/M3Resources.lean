/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.512: configuration of the 5GMS AS at reference point M3 (clauses 4.5 and 9)

The four configuration resource collections of the `Mas_Configuration` API (server certificates,
content preparation templates, content hosting configurations and content publishing
configurations) are one executable resource server `step`, parameterised by the resource kind.
The clauses of the specification repeat the same behaviour four times, so each theorem is stated
for every kind and links the four corresponding sentences.

The regular expression engine of the cache purge operation is an input (`Regex`); whether the AS
can modify a content preparation template, or (de)activate a configuration immediately, are inputs
of the operation.

Theorems also show that no sequence of operations breaks referential integrity between
configurations and the certificates and templates they cite, or brings a destroyed resource back.
-/

namespace FiveGLean.TS26512.M3

/-- The four resource collections of clauses 9.2 to 9.5. -/
inductive Kind where
  | certificate | template | hosting | publishing
  deriving DecidableEq, Repr, Inhabited

/-- Path segment of the collection (clauses 9.2.2, 9.3.2, 9.4.2 and 9.5.2). -/
def Kind.segment : Kind → String
  | .certificate => "certificates"
  | .template => "content-preparation-templates"
  | .hosting => "content-hosting-configurations"
  | .publishing => "content-publishing-configurations"

/-- A resource is identified by its collection and the identifier nominated by the AF. -/
abbrev Key := Kind × String

/-- A resource representation: the document and the resources it cites. -/
structure Rep where
  /-- The request body. -/
  body : String
  /-- Certificates and templates referenced by the document. -/
  refs : List Key := []
  deriving DecidableEq, Repr

/-- A resource currently held by the AS. -/
structure Entry where
  key : Key
  rep : Rep
  active : Bool := true
  deriving DecidableEq, Repr

/-- The state of one AS instance. -/
structure State where
  /-- Resources that exist. -/
  live : List Entry := []
  /-- Resources that existed and were destroyed. -/
  gone : List Key := []
  /-- Cached media resource URLs of each configuration. -/
  cache : List (Key × String) := []
  deriving Repr

/-- Whether a resource exists. -/
def State.has (s : State) (k : Key) : Bool := s.live.any (fun e => e.key == k)

/-- The entry of a resource. -/
def State.find (s : State) (k : Key) : Option Entry := s.live.find? (fun e => e.key == k)

/-- Identifiers in one collection. -/
def State.ids (s : State) (kd : Kind) : List String :=
  (s.live.filter (fun e => e.key.1 == kd)).map (fun e => e.key.2)

/-- A minimal PEM check: a certificate bundle that includes the private key. -/
def isCertBundle (body : String) : Bool :=
  (body.splitOn "BEGIN CERTIFICATE").length > 1 && (body.splitOn "PRIVATE KEY").length > 1

/-- Whether the referenced resources of a representation exist. -/
def State.refsOk (s : State) (rep : Rep) : Bool := rep.refs.all s.has

/-- A representation that the AS accepts for a collection. -/
def State.acceptable (s : State) (kd : Kind) (rep : Rep) : Bool :=
  s.refsOk rep && (kd != .certificate || isCertBundle rep.body)

/-- Response body. -/
inductive Body where
  | empty
  | ids (l : List String)
  | flag (b : Bool)
  | purged (n : Nat)
  /-- A `ProblemDetails` document (TS 29.571 clause 5.2.4.1). -/
  | problem
  deriving DecidableEq, Repr

/-- HTTP response. -/
structure Resp where
  status : Nat
  body : Body
  deriving DecidableEq, Repr

/-- An error response: a status code with a `ProblemDetails` body. -/
def err (status : Nat) : Resp := ⟨status, .problem⟩

/-- Response for a resource that does not exist: 410 if it was destroyed, else 404. -/
def State.missing (s : State) (k : Key) : Resp :=
  if k ∈ s.gone then err 410 else err 404

/-- Compiles a regular expression; `none` if it is syntactically malformed. -/
abbrev Regex := String → Option (String → Bool)

/-- The operations of the `Mas_Configuration` API. -/
inductive Op where
  | enumerate (kd : Kind)
  | create (k : Key) (rep : Rep)
  /-- `modifiable` tells whether the AS supports changing a content preparation template. -/
  | update (k : Key) (rep : Rep) (modifiable : Bool)
  | destroy (k : Key)
  /-- `immediate` tells whether the AS can apply the change at once. -/
  | setActive (k : Key) (desired : Bool) (immediate : Bool)
  | interrogate (k : Key)
  /-- The decoded `application/x-www-form-urlencoded` body. -/
  | purge (k : Key) (form : List (String × String))
  deriving Repr

/-- The compiled pattern of a purge request: exactly one pair with key `pattern`. -/
def purgePattern (rx : Regex) : List (String × String) → Option (String → Bool)
  | [("pattern", v)] => rx v
  | _ => none

/-- Cache entries of one configuration that the pattern selects. -/
def State.matching (s : State) (k : Key) (p : String → Bool) : List (Key × String) :=
  s.cache.filter (fun c => c.1 == k && p c.2)

/-- The AS resource server. -/
def step (rx : Regex) (s : State) : Op → State × Resp
  | .enumerate kd => (s, ⟨200, .ids (s.ids kd)⟩)
  | .create k rep =>
    if s.has k then (s, err 409)
    else if k ∈ s.gone then (s, err 410)
    else if !s.acceptable k.1 rep then (s, err 400)
    else ({ s with live := { key := k, rep := rep } :: s.live }, ⟨201, .empty⟩)
  | .update k rep modifiable =>
    match s.find k with
    | none => (s, s.missing k)
    | some e =>
      if e.rep = rep then (s, ⟨204, .empty⟩)
      else if k.1 == .template && !modifiable then (s, err 403)
      else if !s.acceptable k.1 rep then (s, err 400)
      else ({ s with live := s.live.map (fun x => if x.key == k then { x with rep := rep } else x) },
        ⟨200, .empty⟩)
  | .destroy k =>
    if !s.has k then (s, s.missing k)
    else if s.live.any (fun e => e.key != k && e.rep.refs.contains k) then (s, err 409)
    else ({ s with live := s.live.filter (fun e => e.key != k), gone := k :: s.gone }, ⟨204, .empty⟩)
  | .setActive k desired immediate =>
    match s.find k with
    | none => (s, s.missing k)
    | some e =>
      if e.active == desired then (s, ⟨204, .empty⟩)
      else if immediate then
        ({ s with live := s.live.map (fun x => if x.key == k then { x with active := desired } else x) },
          ⟨204, .empty⟩)
      else (s, ⟨202, .empty⟩)
  | .interrogate k =>
    match s.find k with
    | none => (s, s.missing k)
    | some e => (s, ⟨200, .flag e.active⟩)
  | .purge k form =>
    if !s.has k then (s, s.missing k)
    else match purgePattern rx form with
      | none => (s, err 400)
      | some p =>
        if (s.matching k p).isEmpty then (s, ⟨204, .empty⟩)
        else ({ s with cache := s.cache.filter (fun c => !(c.1 == k && p c.2)) },
          ⟨200, .purged (s.matching k p).length⟩)

/-- Applies a sequence of requests. -/
def run (rx : Regex) (s : State) (ops : List Op) : State :=
  ops.foldl (fun t op => (step rx t op).1) s

/-! ## Request shape -/

/-- HTTP methods of the API. -/
inductive Method where
  | get | post | put | delete
  deriving DecidableEq, Repr

/-- The method of each operation. -/
def Op.method : Op → Method
  | .enumerate _ => .get
  | .create .. => .post
  | .update .. => .put
  | .destroy _ => .delete
  | .setActive .. => .post
  | .interrogate _ => .get
  | .purge .. => .post

-- see AMB-2651208
/-- Base path of one collection (clauses 9.2.2 to 9.5.2), `apiVersion` being `v1`. -/
def basePath (apiRoot : String) (kd : Kind) : String :=
  apiRoot ++ "/3gpp-mas-configuration/v1/" ++ kd.segment ++ "/"

/-- The request URL: the base path with the sub-resource path appended. -/
def Op.url (apiRoot : String) : Op → String
  | .enumerate kd => basePath apiRoot kd
  | .create k _ => basePath apiRoot k.1 ++ k.2
  | .update k .. => basePath apiRoot k.1 ++ k.2
  | .destroy k => basePath apiRoot k.1 ++ k.2
  | .setActive k .. => basePath apiRoot k.1 ++ k.2 ++ "/active"
  | .interrogate k => basePath apiRoot k.1 ++ k.2 ++ "/active"
  | .purge k _ => basePath apiRoot k.1 ++ k.2 ++ "/purge"

/-- The request body as text; `none` when the message body is empty. -/
def Op.requestBody : Op → Option String
  | .enumerate _ => none
  | .create _ rep => some rep.body
  | .update _ rep _ => some rep.body
  | .destroy _ => none
  | .setActive _ desired _ => some (toString desired)
  | .interrogate _ => none
  | .purge _ form => some ("&".intercalate (form.map (fun p => p.1 ++ "=" ++ p.2)))

variable (rx : Regex) (s : State) (k : Key) (rep : Rep)

/-! ## Enumerate (clauses 4.5.2.2, 4.5.3.2, 4.5.4.2, 4.5.5.2) -/

@[req "REQ-26512-4.5.2.2-001" "REQ-26512-4.5.3.2-001" "REQ-26512-4.5.4.2-001"
  "REQ-26512-4.5.5.2-001"]
theorem method_enumerate (kd : Kind) : (Op.enumerate kd).method = .get := rfl

@[req "REQ-26512-4.5.2.2-002" "REQ-26512-4.5.3.2-002" "REQ-26512-4.5.4.2-002"
  "REQ-26512-4.5.5.2-002"]
theorem url_enumerate (root : String) (kd : Kind) :
    (Op.enumerate kd).url root = basePath root kd := rfl

@[req "REQ-26512-4.5.2.2-003" "REQ-26512-4.5.3.2-003" "REQ-26512-4.5.4.2-003"
  "REQ-26512-4.5.5.2-003"]
theorem enumerate_ok (kd : Kind) : (step rx s (.enumerate kd)).2.status = 200 := rfl

@[req "REQ-26512-4.5.2.2-004" "REQ-26512-4.5.3.2-004" "REQ-26512-4.5.4.2-004"
  "REQ-26512-4.5.5.2-004"]
theorem enumerate_body (kd : Kind) : (step rx s (.enumerate kd)).2.body = .ids (s.ids kd) := rfl

@[req "REQ-26512-4.5.2.2-005" "REQ-26512-4.5.3.2-005" "REQ-26512-4.5.4.2-005"
  "REQ-26512-4.5.5.2-005"]
theorem enumerate_empty (kd : Kind) (h : ∀ e ∈ s.live, e.key.1 ≠ kd) :
    (step rx s (.enumerate kd)).2.body = .ids [] := by
  have : s.live.filter (fun e => e.key.1 == kd) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simpa using h e he
  simp [step, State.ids, this]

/-! ## Create (clauses 4.5.2.3, 4.5.3.3, 4.5.4.3, 4.5.5.3) -/

@[req "REQ-26512-4.5.2.3-001" "REQ-26512-4.5.3.3-001" "REQ-26512-4.5.4.3-001"
  "REQ-26512-4.5.5.3-001"]
theorem method_create : (Op.create k rep).method = .post := rfl

@[req "REQ-26512-4.5.2.3-002" "REQ-26512-4.5.3.3-002" "REQ-26512-4.5.4.3-002"
  "REQ-26512-4.5.5.3-002"]
theorem url_create (root : String) : (Op.create k rep).url root = basePath root k.1 ++ k.2 := rfl

@[req "REQ-26512-4.5.2.3-003" "REQ-26512-4.5.3.3-003" "REQ-26512-4.5.4.3-003"
  "REQ-26512-4.5.5.3-003"]
theorem body_create : (Op.create k rep).requestBody = some rep.body := rfl

@[req "REQ-26512-4.5.2.3-004" "REQ-26512-4.5.3.3-004" "REQ-26512-4.5.4.3-004"
  "REQ-26512-4.5.5.3-004"]
theorem create_ok (h₁ : s.has k = false) (h₂ : k ∉ s.gone) (h₃ : s.acceptable k.1 rep = true) :
    (step rx s (.create k rep)).2 = ⟨201, .empty⟩ := by
  simp [step, h₁, h₂, h₃]

/-- The `Location` header: the request URL, or the resource on the instance that served it. -/
@[req "REQ-26512-4.5.2.3-005" "REQ-26512-4.5.3.3-005" "REQ-26512-4.5.4.3-005"
  "REQ-26512-4.5.5.3-005"]
def location (root : String) (k : Key) (rep : Rep) (servedBy : Option String) : String :=
  match servedBy with
  | none => (Op.create k rep).url root
  | some other => (Op.create k rep).url other

@[req "REQ-26512-4.5.2.3-006" "REQ-26512-4.5.3.3-006" "REQ-26512-4.5.4.3-006"
  "REQ-26512-4.5.5.3-006"]
theorem create_conflict (h : s.has k = true) : step rx s (.create k rep) = (s, err 409) := by
  simp [step, h]

@[req "REQ-26512-4.5.2.3-007" "REQ-26512-4.5.3.3-007" "REQ-26512-4.5.4.3-007"
  "REQ-26512-4.5.5.3-007"]
theorem create_conflict_problem (h : s.has k = true) :
    (step rx s (.create k rep)).2.body = .problem := by
  simp [step, h, err]

@[req "REQ-26512-4.5.2.3-008" "REQ-26512-4.5.3.3-008" "REQ-26512-4.5.4.3-011"
  "REQ-26512-4.5.5.3-011"]
theorem create_gone (h₁ : s.has k = false) (h₂ : k ∈ s.gone) :
    step rx s (.create k rep) = (s, err 410) := by
  simp [step, h₁, h₂]

@[req "REQ-26512-4.5.2.3-009" "REQ-26512-4.5.3.3-009" "REQ-26512-4.5.4.3-012"
  "REQ-26512-4.5.5.3-012"]
theorem create_gone_problem (h₁ : s.has k = false) (h₂ : k ∈ s.gone) :
    (step rx s (.create k rep)).2.body = .problem := by
  simp [step, h₁, h₂, err]

@[req "REQ-26512-4.5.4.3-008" "REQ-26512-4.5.5.3-008"]
theorem create_invalid_refs (h₁ : s.has k = false) (h₂ : k ∉ s.gone) (h₃ : s.refsOk rep = false) :
    (step rx s (.create k rep)).2.status = 400 := by
  simp [step, h₁, h₂, State.acceptable, h₃, err]

@[req "REQ-26512-4.5.4.3-009" "REQ-26512-4.5.5.3-009"]
theorem create_invalid_refs_problem (h₁ : s.has k = false) (h₂ : k ∉ s.gone)
    (h₃ : s.refsOk rep = false) : (step rx s (.create k rep)).2.body = .problem := by
  simp [step, h₁, h₂, State.acceptable, h₃, err]

@[req "REQ-26512-4.5.4.3-010" "REQ-26512-4.5.5.3-010"]
theorem create_invalid_refs_uncreated (h₁ : s.has k = false) (h₂ : k ∉ s.gone)
    (h₃ : s.refsOk rep = false) : (step rx s (.create k rep)).1 = s := by
  simp [step, h₁, h₂, State.acceptable, h₃]

/-! ## Update (clauses 4.5.2.5, 4.5.3.5, 4.5.4.5, 4.5.5.5) -/

@[req "REQ-26512-4.5.2.5-001" "REQ-26512-4.5.3.5-001" "REQ-26512-4.5.4.5-001"
  "REQ-26512-4.5.5.5-001"]
theorem method_update (m : Bool) : (Op.update k rep m).method = .put := rfl

@[req "REQ-26512-4.5.2.5-002" "REQ-26512-4.5.3.5-002" "REQ-26512-4.5.4.5-002"
  "REQ-26512-4.5.5.5-002"]
theorem url_update (root : String) (m : Bool) :
    (Op.update k rep m).url root = basePath root k.1 ++ k.2 := rfl

@[req "REQ-26512-4.5.2.5-003" "REQ-26512-4.5.3.5-003" "REQ-26512-4.5.4.5-003"
  "REQ-26512-4.5.5.5-003"]
theorem body_update (m : Bool) : (Op.update k rep m).requestBody = some rep.body := rfl

@[req "REQ-26512-4.5.2.5-004" "REQ-26512-4.5.3.5-004" "REQ-26512-4.5.4.5-004"
  "REQ-26512-4.5.5.5-004"]
theorem update_ok (m : Bool) (e : Entry) (h : s.find k = some e) (hne : e.rep ≠ rep)
    (hm : ¬(k.1 = .template ∧ m = false)) (hacc : s.acceptable k.1 rep = true) :
    (step rx s (.update k rep m)).2 = ⟨200, .empty⟩ := by
  have : (k.1 == Kind.template && !m) = false := by
    cases m <;> simp_all
  simp [step, h, hne, this, hacc]

@[req "REQ-26512-4.5.2.5-005" "REQ-26512-4.5.3.5-005" "REQ-26512-4.5.4.5-005"
  "REQ-26512-4.5.5.5-005"]
theorem update_noop (m : Bool) (e : Entry) (h : s.find k = some e) (heq : e.rep = rep) :
    step rx s (.update k rep m) = (s, ⟨204, .empty⟩) := by
  simp [step, h, heq]

@[req "REQ-26512-4.5.2.5-006" "REQ-26512-4.5.3.5-007" "REQ-26512-4.5.4.5-009"
  "REQ-26512-4.5.5.5-009"]
theorem update_gone (m : Bool) (h : s.find k = none) (hg : k ∈ s.gone) :
    (step rx s (.update k rep m)).2 = err 410 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.2.5-007" "REQ-26512-4.5.3.5-008" "REQ-26512-4.5.4.5-010"
  "REQ-26512-4.5.5.5-010"]
theorem update_notFound (m : Bool) (h : s.find k = none) (hg : k ∉ s.gone) :
    (step rx s (.update k rep m)).2 = err 404 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.2.5-008" "REQ-26512-4.5.3.5-009" "REQ-26512-4.5.4.5-011"
  "REQ-26512-4.5.5.5-011"]
theorem update_missing_problem (m : Bool) (h : s.find k = none) :
    (step rx s (.update k rep m)).2.body = .problem := by
  simp only [step, h, State.missing]
  split <;> rfl

@[req "REQ-26512-4.5.3.5-006"]
theorem update_unsupported (e : Entry) (i : String) (h : s.find (.template, i) = some e)
    (hne : e.rep ≠ rep) : (step rx s (.update (.template, i) rep false)).2 = err 403 := by
  simp [step, h, hne]

@[req "REQ-26512-4.5.4.5-006" "REQ-26512-4.5.5.5-006"]
theorem update_invalid_refs (m : Bool) (e : Entry) (h : s.find k = some e) (hne : e.rep ≠ rep)
    (hk : k.1 ≠ .template) (hr : s.refsOk rep = false) :
    (step rx s (.update k rep m)).2.status = 400 := by
  have : (k.1 == Kind.template && !m) = false := by simp [hk]
  simp [step, h, hne, this, State.acceptable, hr, err]

@[req "REQ-26512-4.5.4.5-007" "REQ-26512-4.5.5.5-007"]
theorem update_invalid_refs_problem (m : Bool) (e : Entry) (h : s.find k = some e)
    (hne : e.rep ≠ rep) (hk : k.1 ≠ .template) (hr : s.refsOk rep = false) :
    (step rx s (.update k rep m)).2.body = .problem := by
  have : (k.1 == Kind.template && !m) = false := by simp [hk]
  simp [step, h, hne, this, State.acceptable, hr, err]

@[req "REQ-26512-4.5.4.5-008" "REQ-26512-4.5.5.5-008"]
theorem update_invalid_refs_unchanged (m : Bool) (e : Entry) (h : s.find k = some e)
    (hne : e.rep ≠ rep) (hk : k.1 ≠ .template) (hr : s.refsOk rep = false) :
    (step rx s (.update k rep m)).1 = s := by
  have : (k.1 == Kind.template && !m) = false := by simp [hk]
  simp [step, h, hne, this, State.acceptable, hr]

/-! ## Destroy (clauses 4.5.2.6, 4.5.3.6, 4.5.4.6, 4.5.5.6) -/

@[req "REQ-26512-4.5.2.6-001" "REQ-26512-4.5.3.6-001" "REQ-26512-4.5.4.6-001"
  "REQ-26512-4.5.5.6-001"]
theorem method_destroy : (Op.destroy k).method = .delete := rfl

@[req "REQ-26512-4.5.2.6-002" "REQ-26512-4.5.3.6-002" "REQ-26512-4.5.4.6-002"
  "REQ-26512-4.5.5.6-002"]
theorem url_destroy (root : String) : (Op.destroy k).url root = basePath root k.1 ++ k.2 := rfl

@[req "REQ-26512-4.5.2.6-003" "REQ-26512-4.5.3.6-003" "REQ-26512-4.5.4.6-003"
  "REQ-26512-4.5.5.6-003"]
theorem body_destroy : (Op.destroy k).requestBody = none := rfl

@[req "REQ-26512-4.5.2.6-004" "REQ-26512-4.5.3.6-004" "REQ-26512-4.5.4.6-004"
  "REQ-26512-4.5.5.6-004"]
theorem destroy_ok (h : s.has k = true)
    (hr : s.live.any (fun e => e.key != k && e.rep.refs.contains k) = false) :
    (step rx s (.destroy k)).2 = ⟨204, .empty⟩ := by
  simp only [step, h, hr]
  rfl

/-- A destroyed resource is remembered: recreating it gives 410 (Gone). -/
@[req "REQ-26512-4.5.2.6-005" "REQ-26512-4.5.3.6-005" "REQ-26512-4.5.4.6-005"
  "REQ-26512-4.5.5.6-005"]
theorem recreate_after_destroy (h : s.has k = true)
    (hr : s.live.any (fun e => e.key != k && e.rep.refs.contains k) = false) :
    (step rx (step rx s (.destroy k)).1 (.create k rep)).2 = err 410 := by
  have hs : (step rx s (.destroy k)).1
      = { s with live := s.live.filter (fun e => e.key != k), gone := k :: s.gone } := by
    simp only [step, h, hr]
    rfl
  have hn : State.has { s with live := s.live.filter (fun e => e.key != k), gone := k :: s.gone } k
      = false := by
    simp [State.has]
  rw [hs, create_gone _ _ _ _ hn List.mem_cons_self]

@[req "REQ-26512-4.5.2.6-006" "REQ-26512-4.5.3.6-006"]
theorem destroy_referenced (h : s.has k = true)
    (hr : s.live.any (fun e => e.key != k && e.rep.refs.contains k) = true) :
    step rx s (.destroy k) = (s, err 409) := by
  simp only [step, h, hr]
  rfl

@[req "REQ-26512-4.5.2.6-007" "REQ-26512-4.5.3.6-007"]
theorem destroy_referenced_problem (h : s.has k = true)
    (hr : s.live.any (fun e => e.key != k && e.rep.refs.contains k) = true) :
    (step rx s (.destroy k)).2.body = .problem := by
  rw [destroy_referenced rx s k h hr]
  rfl

@[req "REQ-26512-4.5.2.6-008" "REQ-26512-4.5.3.6-008" "REQ-26512-4.5.4.6-006"
  "REQ-26512-4.5.5.6-006"]
theorem destroy_gone (h : s.has k = false) (hg : k ∈ s.gone) :
    step rx s (.destroy k) = (s, err 410) := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.2.6-009" "REQ-26512-4.5.3.6-009" "REQ-26512-4.5.4.6-007"
  "REQ-26512-4.5.5.6-007"]
theorem destroy_notFound (h : s.has k = false) (hg : k ∉ s.gone) :
    step rx s (.destroy k) = (s, err 404) := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.2.6-010" "REQ-26512-4.5.3.6-010" "REQ-26512-4.5.4.6-008"
  "REQ-26512-4.5.5.6-008"]
theorem destroy_missing_problem (h : s.has k = false) :
    (step rx s (.destroy k)).2.body = .problem := by
  have : (step rx s (.destroy k)).2 = s.missing k := by simp [step, h]
  rw [this, State.missing]
  split <;> rfl

/-! ## (De)activate (clauses 4.5.4.7 and 4.5.5.7) -/

@[req "REQ-26512-4.5.4.7-001" "REQ-26512-4.5.5.7-001"]
theorem method_setActive (d i : Bool) : (Op.setActive k d i).method = .post := rfl

@[req "REQ-26512-4.5.4.7-002" "REQ-26512-4.5.5.7-002"]
theorem url_setActive (root : String) (d i : Bool) :
    (Op.setActive k d i).url root = basePath root k.1 ++ k.2 ++ "/active" := rfl

@[req "REQ-26512-4.5.4.7-003" "REQ-26512-4.5.5.7-003"]
theorem body_setActive (d i : Bool) : (Op.setActive k d i).requestBody = some (toString d) := rfl

@[req "REQ-26512-4.5.4.7-004" "REQ-26512-4.5.5.7-004"]
theorem setActive_done (d i : Bool) (e : Entry) (h : s.find k = some e)
    (hd : e.active = d ∨ i = true) : (step rx s (.setActive k d i)).2 = ⟨204, .empty⟩ := by
  simp only [step, h]
  rcases hd with hd | hd
  · simp [hd]
  · subst hd
    split
    · rfl
    · rfl

@[req "REQ-26512-4.5.4.7-005" "REQ-26512-4.5.5.7-005"]
theorem setActive_pending (d : Bool) (e : Entry) (h : s.find k = some e) (hd : e.active ≠ d) :
    step rx s (.setActive k d false) = (s, ⟨202, .empty⟩) := by
  simp [step, h, hd]

/-- Polling the state of a configuration reports whether it is active. -/
@[req "REQ-26512-4.5.4.7-006" "REQ-26512-4.5.5.7-006"]
def poll (rx : Regex) (s : State) (k : Key) : Option Bool :=
  match (step rx s (.interrogate k)).2.body with
  | .flag b => some b
  | _ => none

@[req "REQ-26512-4.5.4.7-007" "REQ-26512-4.5.5.7-007"]
theorem setActive_gone (d i : Bool) (h : s.find k = none) (hg : k ∈ s.gone) :
    (step rx s (.setActive k d i)).2 = err 410 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.4.7-008" "REQ-26512-4.5.5.7-008"]
theorem setActive_notFound (d i : Bool) (h : s.find k = none) (hg : k ∉ s.gone) :
    (step rx s (.setActive k d i)).2 = err 404 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.4.7-009" "REQ-26512-4.5.5.7-009"]
theorem setActive_missing_problem (d i : Bool) (h : s.find k = none) :
    (step rx s (.setActive k d i)).2.body = .problem := by
  simp only [step, h, State.missing]
  split <;> rfl

/-! ## Interrogate the state (clauses 4.5.4.8 and 4.5.5.8) -/

@[req "REQ-26512-4.5.4.8-001" "REQ-26512-4.5.5.8-001"]
theorem method_interrogate : (Op.interrogate k).method = .get := rfl

@[req "REQ-26512-4.5.4.8-002" "REQ-26512-4.5.5.8-002"]
theorem url_interrogate (root : String) :
    (Op.interrogate k).url root = basePath root k.1 ++ k.2 ++ "/active" := rfl

@[req "REQ-26512-4.5.4.8-003" "REQ-26512-4.5.5.8-003"]
theorem body_interrogate : (Op.interrogate k).requestBody = none := rfl

@[req "REQ-26512-4.5.4.8-004" "REQ-26512-4.5.5.8-004"]
theorem interrogate_ok (e : Entry) (h : s.find k = some e) :
    step rx s (.interrogate k) = (s, ⟨200, .flag e.active⟩) := by
  simp [step, h]

@[req "REQ-26512-4.5.4.8-005" "REQ-26512-4.5.5.8-005"]
theorem interrogate_gone (h : s.find k = none) (hg : k ∈ s.gone) :
    (step rx s (.interrogate k)).2 = err 410 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.4.8-006" "REQ-26512-4.5.5.8-006"]
theorem interrogate_notFound (h : s.find k = none) (hg : k ∉ s.gone) :
    (step rx s (.interrogate k)).2 = err 404 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.4.8-007" "REQ-26512-4.5.5.8-007"]
theorem interrogate_missing_problem (h : s.find k = none) :
    (step rx s (.interrogate k)).2.body = .problem := by
  simp only [step, h, State.missing]
  split <;> rfl

/-! ## Purge the cache (clauses 4.5.4.9 and 4.5.5.9) -/

@[req "REQ-26512-4.5.4.9-001" "REQ-26512-4.5.5.9-001"]
theorem method_purge (f : List (String × String)) : (Op.purge k f).method = .post := rfl

@[req "REQ-26512-4.5.4.9-002" "REQ-26512-4.5.5.9-002"]
theorem url_purge (root : String) (f : List (String × String)) :
    (Op.purge k f).url root = basePath root k.1 ++ k.2 ++ "/purge" := rfl

@[req "REQ-26512-4.5.4.9-003" "REQ-26512-4.5.5.9-003"]
theorem body_purge (v : String) :
    (Op.purge k [("pattern", v)]).requestBody = some ("pattern" ++ "=" ++ v) := rfl

/-- Only a single pair with key `pattern` carrying a compilable expression is a valid body. -/
@[req "REQ-26512-4.5.4.9-004" "REQ-26512-4.5.5.9-004"]
theorem pattern_key (f : List (String × String)) (p : String → Bool)
    (h : purgePattern rx f = some p) : ∃ v, f = [("pattern", v)] ∧ rx v = some p := by
  unfold purgePattern at h
  split at h
  · exact ⟨_, rfl, h⟩
  · simp at h

@[req "REQ-26512-4.5.4.9-005" "REQ-26512-4.5.5.9-005" "REQ-26512-4.5.4.9-006"
  "REQ-26512-4.5.5.9-006"]
theorem purge_count (f : List (String × String)) (p : String → Bool) (h : s.has k = true)
    (hp : purgePattern rx f = some p) (hm : s.matching k p ≠ []) :
    (step rx s (.purge k f)).2 = ⟨200, .purged (s.matching k p).length⟩ ∧
      0 < (s.matching k p).length := by
  refine ⟨?_, List.length_pos_iff.2 hm⟩
  simp [step, h, hp, List.isEmpty_iff, hm]

@[req "REQ-26512-4.5.4.9-007" "REQ-26512-4.5.5.9-007"]
theorem purge_nothing (f : List (String × String)) (p : String → Bool) (h : s.has k = true)
    (hp : purgePattern rx f = some p) (hm : s.matching k p = []) :
    step rx s (.purge k f) = (s, ⟨204, .empty⟩) := by
  simp [step, h, hp, hm]

@[req "REQ-26512-4.5.4.9-008" "REQ-26512-4.5.5.9-008"]
theorem purge_malformed (f : List (String × String)) (h : s.has k = true)
    (hp : purgePattern rx f = none) : (step rx s (.purge k f)).2 = err 400 := by
  simp [step, h, hp]

@[req "REQ-26512-4.5.4.9-009" "REQ-26512-4.5.5.9-009"]
theorem purge_malformed_problem (f : List (String × String)) (h : s.has k = true)
    (hp : purgePattern rx f = none) : (step rx s (.purge k f)).2.body = .problem := by
  rw [purge_malformed rx s k f h hp]
  rfl

@[req "REQ-26512-4.5.4.9-010" "REQ-26512-4.5.5.9-010"]
theorem purge_gone (f : List (String × String)) (h : s.has k = false) (hg : k ∈ s.gone) :
    (step rx s (.purge k f)).2 = err 410 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.4.9-011" "REQ-26512-4.5.5.9-011"]
theorem purge_notFound (f : List (String × String)) (h : s.has k = false) (hg : k ∉ s.gone) :
    (step rx s (.purge k f)).2 = err 404 := by
  simp [step, h, State.missing, hg]

@[req "REQ-26512-4.5.4.9-012" "REQ-26512-4.5.5.9-012"]
theorem purge_missing_problem (f : List (String × String)) (h : s.has k = false) :
    (step rx s (.purge k f)).2.body = .problem := by
  have : (step rx s (.purge k f)).2 = s.missing k := by simp [step, h]
  rw [this, State.missing]
  split <;> rfl

/-! ## The M3 API of clause 9 -/

/-- The operation names of the tables of clauses 9.2.2 to 9.5.2 share the same URL rule. -/
@[req "REQ-26512-9.2.2-001" "REQ-26512-9.3.2-001" "REQ-26512-9.4.2-001"
  "REQ-26512-9.5.2-001"]
theorem url_appends_subResource (root : String) (kd : Kind) (i : String) :
    (Op.destroy (kd, i)).url root = (Op.enumerate kd).url root ++ i := rfl

@[req "REQ-26512-9.2.2-002" "REQ-26512-9.3.2-002" "REQ-26512-9.4.2-002"
  "REQ-26512-9.5.2-002"]
theorem body_enumerate (kd : Kind) : (Op.enumerate kd).requestBody = none := rfl

@[req "REQ-26512-9.3.2-006" "REQ-26512-9.4.2-006" "REQ-26512-9.5.2-006"]
theorem body_destroy_table : (Op.destroy k).requestBody = none := body_destroy k

/-- A certificate bundle without the private key is refused. -/
@[req "REQ-26512-9.2.2-004" "REQ-26512-9.2.3-001"]
theorem certificate_needs_key (i : String) (h₁ : s.has (.certificate, i) = false)
    (h₂ : (Kind.certificate, i) ∉ s.gone) (h : isCertBundle rep.body = false) :
    (step rx s (.create (.certificate, i) rep)).2 = err 400 := by
  simp [step, h₁, h₂, State.acceptable, h]

@[req "REQ-26512-9.2.2-005"]
theorem certificate_replacement_needs_key (i : String) (e : Entry)
    (h : s.find (.certificate, i) = some e) (hne : e.rep ≠ rep)
    (hb : isCertBundle rep.body = false) :
    (step rx s (.update (.certificate, i) rep true)).2 = err 400 := by
  simp [step, h, hne, State.acceptable, hb]

@[req "REQ-26512-9.3.2-004" "REQ-26512-9.4.2-004" "REQ-26512-9.5.2-004"]
theorem body_create_document : (Op.create k rep).requestBody = some rep.body := body_create k rep

@[req "REQ-26512-9.3.2-005" "REQ-26512-9.4.2-005" "REQ-26512-9.5.2-005"]
theorem body_replacement_document (m : Bool) :
    (Op.update k rep m).requestBody = some rep.body := body_update k rep m

/-- The purge request body names the URLs to purge by the pattern value. -/
@[req "REQ-26512-9.4.2-007" "REQ-26512-9.5.2-007"]
theorem purge_body_selects (f : List (String × String)) (p : String → Bool)
    (h : purgePattern rx f = some p) (c : Key × String) (hc : c ∈ s.matching k p) :
    p c.2 = true ∧ ∃ v, f = [("pattern", v)] := by
  obtain ⟨v, hv, _⟩ := pattern_key rx f p h
  have := (List.mem_filter.1 hc).2
  simp at this
  exact ⟨this.2, v, hv⟩

/-! ## Identifiers -/

/-- The AF keeps, for each M1 resource, the identifier it chose at M3: the two need not match. -/
@[req "REQ-26512-9.2.1-002" "REQ-26512-9.3.1-002" "REQ-26512-9.4.1-001" "REQ-26512-9.5.1-001"]
def m3Key (table : List (String × Key)) (m1Id : String) : Option Key :=
  (table.find? (fun p => p.1 == m1Id)).map (·.2)

/-- The `{afResourceId}` is unique within its collection: a second creation is refused. -/
@[req "REQ-26512-9.2.2-003" "REQ-26512-9.3.2-003" "REQ-26512-9.4.2-003" "REQ-26512-9.5.2-003"]
theorem resourceId_unique (rep' : Rep) (h₁ : s.has k = false) (h₂ : k ∉ s.gone)
    (h₃ : s.acceptable k.1 rep = true) :
    (step rx (step rx s (.create k rep)).1 (.create k rep')).2.status = 409 := by
  have : (step rx s (.create k rep)).1 = { s with live := { key := k, rep := rep } :: s.live } := by
    simp [step, h₁, h₂, h₃]
  rw [this, create_conflict rx _ k rep' (by simp [State.has])]
  rfl

/-! ## Invariants over every sequence of requests -/

/-- Every resource cited by an existing resource exists. -/
def State.Integrity (s : State) : Prop :=
  ∀ e ∈ s.live, ∀ r ∈ e.rep.refs, s.has r = true

/-- A destroyed resource does not exist. -/
def State.Tombstones (s : State) : Prop := ∀ k ∈ s.gone, s.has k = false

theorem has_cons (e : Entry) (l : List Entry) (s : State) (r : Key)
    (h : s.has r = true) (hl : s.live = l) :
    State.has { s with live := e :: l } r = true := by
  simp [State.has] at h ⊢
  subst hl
  exact Or.inr h

theorem has_map (f : Entry → Entry) (hf : ∀ e, (f e).key = e.key) (s : State) (r : Key) :
    State.has { s with live := s.live.map f } r = s.has r := by
  simp [State.has, List.any_map, Function.comp_def, hf]

theorem has_iff (s : State) (r : Key) : s.has r = true ↔ ∃ e ∈ s.live, e.key = r := by
  simp [State.has]

theorem acceptable_refs (kd : Kind) (h : s.acceptable kd rep = true) :
    ∀ r ∈ rep.refs, s.has r = true := by
  simp [State.acceptable, State.refsOk] at h
  intro r hr
  exact h.1 _ _ hr

theorem step_integrity (op : Op) (h : s.Integrity) : (step rx s op).1.Integrity := by
  cases op with
  | enumerate => exact h
  | create k rep =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · exact h
    rename_i hacc
    simp at hacc
    intro e he r hr
    have old : ∀ x ∈ s.live, ∀ r ∈ x.rep.refs, s.has r = true := h
    rcases List.mem_cons.1 he with rfl | he
    · exact has_cons _ _ _ _ (acceptable_refs _ _ _ hacc r hr) rfl
    · exact has_cons _ _ _ _ (old e he r hr) rfl
  | update k rep m =>
    simp only [step]
    split
    · exact h
    rename_i x hx
    split
    · exact h
    split
    · exact h
    split
    · exact h
    rename_i hacc
    simp at hacc
    have key_eq : ∀ e : Entry, (if e.key == k then { e with rep := rep } else e).key = e.key := by
      intro e
      split <;> rfl
    intro e he r hr
    rw [has_map _ key_eq]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    by_cases hk : (y.key == k) = true
    · simp [hk] at hr
      exact acceptable_refs _ _ _ hacc r hr
    · simp [hk] at hr
      exact h y hy r hr
  | destroy k =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    rename_i hnref
    intro e he r hr
    obtain ⟨hem, hek⟩ := List.mem_filter.1 he
    have hrk : r ≠ k := by
      intro hrk
      apply hnref
      rw [List.any_eq_true]
      exact ⟨e, hem, by simp [← hrk, hr]; simpa [hrk] using hek⟩
    obtain ⟨y, hy, hyr⟩ := (has_iff s r).1 (h e hem r hr)
    rw [has_iff]
    exact ⟨y, List.mem_filter.2 ⟨hy, by simpa [hyr] using hrk⟩, hyr⟩
  | setActive k d i =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · have key_eq : ∀ e : Entry,
          (if e.key == k then { e with active := d } else e).key = e.key := by
        intro e
        split <;> rfl
      intro e he r hr
      rw [has_map _ key_eq]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      by_cases hk : (y.key == k) = true
      · simp [hk] at hr
        exact h y hy r hr
      · simp [hk] at hr
        exact h y hy r hr
    · exact h
  | interrogate k =>
    simp only [step]
    split <;> exact h
  | purge k f =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · exact h
    · exact h

theorem step_tombstones (op : Op) (h : s.Tombstones) : (step rx s op).1.Tombstones := by
  cases op with
  | enumerate => exact h
  | create k rep =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · exact h
    rename_i _ hg _
    intro k' hk'
    have h0 : s.has k' = false := h k' hk'
    have hne : k ≠ k' := by
      rintro rfl
      exact hg hk'
    simp [State.has] at h0 ⊢
    exact ⟨hne, h0⟩
  | update k rep m =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · exact h
    split
    · exact h
    intro k' hk'
    rw [has_map _ (fun e => by split <;> rfl)]
    exact h k' hk'
  | destroy k =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    intro k' hk'
    have filt : ∀ r : Key, s.has r = false →
        State.has { s with live := s.live.filter (fun e => e.key != k), gone := k :: s.gone } r
          = false := by
      intro r hr
      simp [State.has] at hr ⊢
      intro x hx _
      exact hr x hx
    rcases List.mem_cons.1 hk' with rfl | hk'
    · simp [State.has]
    · exact filt k' (h k' hk')
  | setActive k d i =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · intro k' hk'
      rw [has_map _ (fun e => by split <;> rfl)]
      exact h k' hk'
    · exact h
  | interrogate k =>
    simp only [step]
    split <;> exact h
  | purge k f =>
    simp only [step]
    split
    · exact h
    split
    · exact h
    split
    · exact h
    · exact h

/-- A certificate that a configuration cites is held by the AS, whatever requests came before. -/
@[req "REQ-26512-9.2.1-001" "REQ-26512-9.3.1-001"]
theorem run_integrity (ops : List Op) (h : s.Integrity) : (run rx s ops).Integrity := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih _ (step_integrity rx s op h)

theorem run_tombstones (ops : List Op) (h : s.Tombstones) : (run rx s ops).Tombstones := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih _ (step_tombstones rx s op h)

theorem step_gone_mono (op : Op) (k' : Key) (h : k' ∈ s.gone) : k' ∈ (step rx s op).1.gone := by
  cases op <;> simp only [step] <;> repeat' split
  all_goals first
    | exact h
    | exact List.mem_cons_of_mem _ h

/-- Once destroyed, a resource is never created again by any later request. -/
theorem never_recreated (ops : List Op) (k' : Key) (h : k' ∈ s.gone) (ht : s.Tombstones) :
    (run rx s ops).has k' = false := by
  have hmono : ∀ (t : State), k' ∈ t.gone → k' ∈ (run rx t ops).gone := by
    induction ops with
    | nil => exact fun _ h => h
    | cons op ops ih => exact fun t ht => ih _ (step_gone_mono rx t op k' ht)
  exact run_tombstones rx s ops ht k' (hmono s h)

/-- The empty AS satisfies both invariants. -/
theorem empty_invariants : State.Integrity {} ∧ State.Tombstones {} :=
  ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩

end FiveGLean.TS26512.M3
