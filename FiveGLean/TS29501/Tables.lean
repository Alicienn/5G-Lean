/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Naming

/-!
# TS 29.501: presence conditions and resource tables (clauses 5.2.0 to 5.2.2)

* `Presence` (`M`, `C`, `O`) and the obligations they put on a sender (5.2.0);
* the resource structure and the tables that describe resources, URI variables, query parameters,
  request bodies and response bodies (5.2.1, 5.2.2), with the meaning of the data type notations
  `T`, `array(T)`, `map(T)` and `n/a`.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## Presence conditions (clause 5.2.0) -/

/-- Presence condition of an attribute, query parameter or data structure. -/
inductive Presence where
  /-- Mandatory. -/
  | M
  /-- Conditional. -/
  | C
  /-- Optional. -/
  | O
  deriving DecidableEq, Repr

/-- Cardinality column of the tables. -/
inductive Cardinality where
  | zeroOrOne | one | zeroOrMore | oneOrMore
  deriving DecidableEq, Repr

/-- Whether an element that is present is allowed (`conditionHolds` is the specified condition,
verifiable at the sender, of a conditional element). -/
@[req "REQ-29501-5.2.0-001" "REQ-29501-5.2.0-002" "REQ-29501-5.2.0-003"]
def presenceOk (p : Presence) (conditionHolds present : Bool) : Bool :=
  match p with
  | .M => present
  | .C => !conditionHolds || present
  | .O => true

/-- A mandatory element must be present. -/
theorem mandatory_present (c : Bool) : presenceOk .M c false = false := rfl

/-- An optional element may be omitted. -/
theorem optional_omittable (c : Bool) : presenceOk .O c false = true := rfl

/-! ## Data type notations (clause 5.2.2) -/

/-- A JSON value reduced to what the data type notations distinguish. -/
inductive JsonVal where
  | prim (kind : String)
  | obj (fields : List (String × JsonVal))
  | arr (elems : List JsonVal)
  deriving Repr

/-- Key types of a `map(T)`. -/
inductive MapKey where
  | integer | number | string
  deriving DecidableEq, Repr

/-- The notation of the Data type column. -/
inductive BodyType where
  /-- `n/a`: no body is allowed. -/
  | none
  /-- `T`. -/
  | plain (t : String)
  /-- `array(T)`. -/
  | array (t : String)
  /-- `map(T)`. -/
  | map (key : MapKey) (t : String)
  deriving DecidableEq, Repr

/-- Whether a body (absent or a JSON value) is allowed by the notation; `elemOk t v` decides whether
`v` is of data type `t`. -/
@[req "REQ-29501-5.2.2-011" "REQ-29501-5.2.2-012" "REQ-29501-5.2.2-013"]
def requestBodyOk (elemOk : String → JsonVal → Bool) (t : BodyType) : Option JsonVal → Bool
  | none => match t with | .none => true | _ => true
  | some v => match t with
    | .none => false
    | .plain d => elemOk d v
    | .array d => match v with | .arr es => es.all (elemOk d) | _ => false
    | .map _ d => match v with | .obj fs => fs.all (fun kv => elemOk d kv.2) | _ => false

/-- The same notation for the response body. -/
def responseBodyOk (elemOk : String → JsonVal → Bool) (t : BodyType) (b : Option JsonVal) : Bool :=
  requestBodyOk elemOk t b

/-- The body notation: with `T` the body is of type `T`, with `array(T)` it is an array of elements of
type `T`, with `map(T)` it is an object whose values are of type `T`. -/
theorem requestBodyOk_notation (elemOk : String → JsonVal → Bool) (d : String) (key : MapKey)
    (v : JsonVal) :
    (requestBodyOk elemOk (.plain d) (some v) = true ↔ elemOk d v = true) ∧
    (requestBodyOk elemOk (.array d) (some v) = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (requestBodyOk elemOk (.map key d) (some v) = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) := by
  refine ⟨Iff.rfl, ?_, ?_⟩ <;> cases v <;> simp [requestBodyOk]

/-- A response body indicated as `T` is of type `T`, as `array(T)` is an array of elements of type
`T`, and as `map(T)` is an object whose values are of type `T`. -/
@[req "REQ-29501-5.2.2-019" "REQ-29501-5.2.2-020" "REQ-29501-5.2.2-021"]
theorem responseBodyOk_form (elemOk : String → JsonVal → Bool) (d : String) (key : MapKey)
    (v : JsonVal) :
    (responseBodyOk elemOk (.plain d) (some v) = true ↔ elemOk d v = true) ∧
    (responseBodyOk elemOk (.array d) (some v) = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (responseBodyOk elemOk (.map key d) (some v) = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) :=
  requestBodyOk_notation elemOk d key v

/-- With `n/a` no body is allowed. -/
theorem none_forbids_body (f : String → JsonVal → Bool) (v : JsonVal) :
    requestBodyOk f .none (some v) = false ∧ responseBodyOk f .none (some v) = false := ⟨rfl, rfl⟩

/-- The Data type column of a body row: `n/a` when no body is allowed. -/
@[req "REQ-29501-5.2.2-014" "REQ-29501-5.2.2-022"]
def dataTypeColumnOk (bodyAllowed : Bool) (column : String) : Bool := bodyAllowed || column == "n/a"

/-- The cardinality of a body of a plain data type follows the presence: `1` for `M`, `0..1` for `C`
and `O`; it is left empty when no body is allowed. -/
def bodyCardinality (t : BodyType) (p : Presence) : Option Cardinality :=
  match t with
  | .none => none
  | _ => some (if p == .M then .one else .zeroOrOne)

/-- Whether the Cardinality column of a body row is filled as required: `1` or `0..1` by presence
for a plain data type, empty when no body is allowed. -/
@[req "REQ-29501-5.2.2-016" "REQ-29501-5.2.2-017" "REQ-29501-5.2.2-024" "REQ-29501-5.2.2-025"]
def bodyCardinalityOk (t : BodyType) (p : Presence) (c : Option Cardinality) : Bool :=
  match t with
  | .none => c.isNone
  | .plain _ => c == some (if p == .M then .one else .zeroOrOne)
  | _ => true

/-- The text of a presence condition. -/
def presenceText : Presence → String
  | .M => "M"
  | .C => "C"
  | .O => "O"

/-- The cardinality text. -/
def cardinalityText : Cardinality → String
  | .zeroOrOne => "0..1"
  | .one => "1"
  | .zeroOrMore => "0..N"
  | .oneOrMore => "1..N"

/-- Reads a Presence column. -/
def parsePresence (s : String) : Option Presence :=
  if s = "M" then some .M else if s = "C" then some .C else if s = "O" then some .O else none

/-- A Presence column holds `M`, `C` or `O` and nothing else. -/
@[req "REQ-29501-5.2.2-007" "REQ-29501-5.2.2-015" "REQ-29501-5.2.2-023"]
theorem parsePresence_isSome (s : String) :
    (parsePresence s).isSome ↔ s = "M" ∨ s = "C" ∨ s = "O" := by
  unfold parsePresence
  by_cases h1 : s = "M" <;> by_cases h2 : s = "C" <;> by_cases h3 : s = "O" <;> simp [h1, h2, h3]

/-- Reads a Cardinality column. -/
def parseCardinality (s : String) : Option Cardinality :=
  if s = "0..1" then some .zeroOrOne else if s = "1" then some .one
  else if s = "0..N" then some .zeroOrMore else if s = "1..N" then some .oneOrMore else none

/-- A Cardinality column of a query parameter holds `0..1`, `1`, `0..N` or `1..N`. -/
@[req "REQ-29501-5.2.2-008"]
theorem parseCardinality_isSome (s : String) :
    (parseCardinality s).isSome ↔ s = "0..1" ∨ s = "1" ∨ s = "0..N" ∨ s = "1..N" := by
  unfold parseCardinality
  by_cases h1 : s = "0..1" <;> by_cases h2 : s = "1" <;> by_cases h3 : s = "0..N" <;>
    by_cases h4 : s = "1..N" <;> simp [h1, h2, h3, h4]

/-- A query parameter row of table 5.2.2-2. -/
structure QueryParamRow where
  /-- Name, or `n/a` when no query parameter is defined. -/
  name : String
  /-- Data type. -/
  dataType : String
  /-- Presence. -/
  presence : Presence
  /-- Cardinality. -/
  cardinality : Cardinality
  /-- Optional features for which the parameter applies. -/
  applicability : List String := []
  deriving DecidableEq, Repr

/-- Query parameter rows: the name is `n/a` when none is defined, a parameter that applies only for
negotiated optional features names them. -/
@[req "REQ-29501-5.2.2-006" "REQ-29501-5.2.2-009"]
def queryRowsOk (rows : List QueryParamRow) (featureOnly : QueryParamRow → Bool) : Bool :=
  !rows.isEmpty && rows.all (fun r => (r.name != "n/a" || rows.length == 1) &&
    (r.name == "n/a" || queryParamNameOk r.name) &&
    (!featureOnly r || !r.applicability.isEmpty))

/-- A resource description checklist (clauses 5.2.1 and 5.2.2). -/
structure ResourceSpec where
  /-- The structure of resource URIs, resources, methods and custom operations is defined. -/
  structureDefined : Bool
  /-- Archetype used, from Annex C. -/
  archetypeFromAnnexC : Bool
  /-- Resource URI, URI variables and HTTP methods are specified. -/
  uriVariablesAndMethods : Bool
  /-- Variables are defined as in table 5.2.2-1. -/
  variablesTable : Bool
  /-- `{apiRoot}` defined once and referenced. -/
  apiRootReferenced : Bool
  /-- Every method describes its query parameters, request body and response body. -/
  methodsDescribed : Bool
  /-- Query parameters, request and response bodies follow tables 5.2.2-2 to 5.2.2-4. -/
  methodTables : Bool
  deriving DecidableEq, Repr

/-- The resource structure is defined with an archetype. -/
def resourceStructureOk (r : ResourceSpec) : Bool := r.structureDefined && r.archetypeFromAnnexC

/-- Resources and HTTP methods are specified with their tables. -/
def resourceMethodsOk (r : ResourceSpec) : Bool :=
  r.uriVariablesAndMethods && r.variablesTable && r.apiRootReferenced && r.methodsDescribed

/-- Tables of query parameters, request body and response body. -/
def methodTablesOk (r : ResourceSpec) : Bool := r.methodTables

/-- Status codes of a response table: the mandatory ones of the general table (TS 29.500) only when
specific clarifications are needed, and the applicable additional ones always. -/
@[req "REQ-29501-5.2.2-026" "REQ-29501-5.2.2-027"]
def statusTableOk (mandatory clarified additional table : List Nat) : Bool :=
  table.all (fun s => !mandatory.contains s || clarified.contains s) &&
  additional.all (fun s => table.contains s)

end FiveGLean.TS29501
