/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Tables

/-!
# TS 29.501: custom operations, callbacks and the application data model (clauses 5.2.3 to 5.2.6)

* the tables of custom operations (5.2.3) and callbacks (5.2.3A) follow the body notations of 5.2.2;
* the data types of the application data model: structured types, arrays and maps, simple types
  and enumerations, alternative and combination types (`oneOf`, `anyOf`, `allOf`), and the case
  sensitivity of strings (5.2.4);
* the ABNF of custom HTTP headers (5.2.6).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## Custom operations (clause 5.2.3) -/

/-- Custom operations may be used on a resource, described with request and response body tables and
the status code table. -/
def customOperationSpecOk (r : ResourceSpec) : Bool := r.methodTables && r.methodsDescribed

/-- Request body notation of a custom operation. -/
def customRequestBodyOk (elemOk : String → JsonVal → Bool) (t : BodyType) (b : Option JsonVal) : Bool :=
  requestBodyOk elemOk t b

/-- The request body of a custom operation indicated as `T` is of type `T`, as `array(T)` is an array of
elements of type `T`, and as `map(T)` is an object whose values are of type `T`. -/
@[req "REQ-29501-5.2.3-003" "REQ-29501-5.2.3-004" "REQ-29501-5.2.3-005"]
theorem customRequestBodyOk_form (elemOk : String → JsonVal → Bool) (d : String) (key : MapKey)
    (v : JsonVal) :
    (customRequestBodyOk elemOk (.plain d) (some v) = true ↔ elemOk d v = true) ∧
    (customRequestBodyOk elemOk (.array d) (some v) = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (customRequestBodyOk elemOk (.map key d) (some v) = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) :=
  requestBodyOk_notation elemOk d key v

/-- Response body notation of a custom operation. -/
def customResponseBodyOk (elemOk : String → JsonVal → Bool) (t : BodyType) (b : Option JsonVal) : Bool :=
  responseBodyOk elemOk t b

/-- The response body of a custom operation indicated as `T` is of type `T`, as `array(T)` is an array of
elements of type `T`, and as `map(T)` is an object whose values are of type `T`. -/
@[req "REQ-29501-5.2.3-011" "REQ-29501-5.2.3-012" "REQ-29501-5.2.3-013"]
theorem customResponseBodyOk_form (elemOk : String → JsonVal → Bool) (d : String) (key : MapKey)
    (v : JsonVal) :
    (customResponseBodyOk elemOk (.plain d) (some v) = true ↔ elemOk d v = true) ∧
    (customResponseBodyOk elemOk (.array d) (some v) = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (customResponseBodyOk elemOk (.map key d) (some v) = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) :=
  requestBodyOk_notation elemOk d key v

/-- Cardinality of the request and response bodies of a custom operation. -/
def customBodyCardinalityOk (t : BodyType) (p : Presence) (c : Option Cardinality) : Bool :=
  bodyCardinalityOk t p c

/-- For a plain data type the cardinality of a custom operation body is `0..1` with presence `C` or
`O` and `1` with presence `M`; it is left empty when no body is allowed. -/
@[req "REQ-29501-5.2.3-008" "REQ-29501-5.2.3-009" "REQ-29501-5.2.3-016" "REQ-29501-5.2.3-017"]
theorem customBodyCardinalityOk_form (d : String) (p : Presence) (c : Option Cardinality) :
    (customBodyCardinalityOk (.plain d) .C c = true ↔ c = some .zeroOrOne) ∧
    (customBodyCardinalityOk (.plain d) .O c = true ↔ c = some .zeroOrOne) ∧
    (customBodyCardinalityOk (.plain d) .M c = true ↔ c = some .one) ∧
    (customBodyCardinalityOk .none p c = true ↔ c = none) := by
  simp [customBodyCardinalityOk, bodyCardinalityOk]

/-- Presence column of the body tables of a custom operation. -/
def customParsePresence (column : String) : Option Presence := parsePresence column

/-- The presence column of the body tables of a custom operation holds `M`, `C` or `O` and nothing else. -/
@[req "REQ-29501-5.2.3-007" "REQ-29501-5.2.3-015"]
theorem customParsePresence_isSome (s : String) :
    (customParsePresence s).isSome ↔ s = "M" ∨ s = "C" ∨ s = "O" :=
  parsePresence_isSome s

/-- The Data type column of the body tables of a custom operation and of a callback: `n/a` when no
body is allowed. -/
def customDataTypeColumnOk (bodyAllowed : Bool) (column : String) : Bool :=
  dataTypeColumnOk bodyAllowed column

/-- When a custom operation or a callback allows no body, its Data type
column holds `n/a`. -/
@[req "REQ-29501-5.2.3-006" "REQ-29501-5.2.3-014" "REQ-29501-5.2.3A-007" "REQ-29501-5.2.3A-015"]
theorem customDataTypeColumnOk_na (column : String) :
    customDataTypeColumnOk false column = true ↔ column = "n/a" := by
  simp [customDataTypeColumnOk, dataTypeColumnOk]

/-- Status codes of the response table of a custom operation. -/
def customStatusTableOk (mandatory clarified additional table : List Nat) : Bool :=
  statusTableOk mandatory clarified additional table

/-- In the response table of a custom operation, a mandatory status code is listed only if it needs
a clarification, and every applicable additional status code is listed. -/
@[req "REQ-29501-5.2.3-018" "REQ-29501-5.2.3-019"]
theorem customStatusTableOk_form (mandatory clarified additional table : List Nat) :
    customStatusTableOk mandatory clarified additional table = true ↔
      (∀ c ∈ table, c ∈ mandatory → c ∈ clarified) ∧ (∀ c ∈ additional, c ∈ table) := by
  simp only [customStatusTableOk, statusTableOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not,
    Decidable.imp_iff_not_or]

/-! ## Callbacks (clause 5.2.3A) -/

/-- Notifications based on the callback URI may be supported; the callback URI variables are defined in
a table and the body tables are given. -/
def callbackSpecOk (supported variablesDefined bodyTables : Bool) : Bool :=
  !supported || (variablesDefined && bodyTables)

/-- Request body notation of a callback. -/
def callbackRequestBodyOk (elemOk : String → JsonVal → Bool) (t : BodyType) (b : Option JsonVal) : Bool :=
  requestBodyOk elemOk t b

/-- The request body of a callback indicated as `T` is of type `T`, as `array(T)` is an array of
elements of type `T`, and as `map(T)` is an object whose values are of type `T`. -/
@[req "REQ-29501-5.2.3A-004" "REQ-29501-5.2.3A-005" "REQ-29501-5.2.3A-006"]
theorem callbackRequestBodyOk_form (elemOk : String → JsonVal → Bool) (d : String) (key : MapKey)
    (v : JsonVal) :
    (callbackRequestBodyOk elemOk (.plain d) (some v) = true ↔ elemOk d v = true) ∧
    (callbackRequestBodyOk elemOk (.array d) (some v) = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (callbackRequestBodyOk elemOk (.map key d) (some v) = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) :=
  requestBodyOk_notation elemOk d key v

/-- Response body notation of a callback. -/
def callbackResponseBodyOk (elemOk : String → JsonVal → Bool) (t : BodyType) (b : Option JsonVal) : Bool :=
  responseBodyOk elemOk t b

/-- The response body of a callback indicated as `T` is of type `T`, as `array(T)` is an array of
elements of type `T`, and as `map(T)` is an object whose values are of type `T`. -/
@[req "REQ-29501-5.2.3A-012" "REQ-29501-5.2.3A-013" "REQ-29501-5.2.3A-014"]
theorem callbackResponseBodyOk_form (elemOk : String → JsonVal → Bool) (d : String) (key : MapKey)
    (v : JsonVal) :
    (callbackResponseBodyOk elemOk (.plain d) (some v) = true ↔ elemOk d v = true) ∧
    (callbackResponseBodyOk elemOk (.array d) (some v) = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (callbackResponseBodyOk elemOk (.map key d) (some v) = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) :=
  requestBodyOk_notation elemOk d key v

/-- Cardinality of the request and response bodies of a callback. -/
def callbackBodyCardinalityOk (t : BodyType) (p : Presence) (c : Option Cardinality) : Bool :=
  bodyCardinalityOk t p c

/-- For a plain data type the cardinality of a callback body is `0..1` with presence `C` or
`O` and `1` with presence `M`; it is left empty when no body is allowed. -/
@[req "REQ-29501-5.2.3A-009" "REQ-29501-5.2.3A-010" "REQ-29501-5.2.3A-017" "REQ-29501-5.2.3A-018"]
theorem callbackBodyCardinalityOk_form (d : String) (p : Presence) (c : Option Cardinality) :
    (callbackBodyCardinalityOk (.plain d) .C c = true ↔ c = some .zeroOrOne) ∧
    (callbackBodyCardinalityOk (.plain d) .O c = true ↔ c = some .zeroOrOne) ∧
    (callbackBodyCardinalityOk (.plain d) .M c = true ↔ c = some .one) ∧
    (callbackBodyCardinalityOk .none p c = true ↔ c = none) := by
  simp [callbackBodyCardinalityOk, bodyCardinalityOk]

/-- Presence column of the body tables of a callback. -/
def callbackParsePresence (column : String) : Option Presence := parsePresence column

/-- The presence column of the body tables of a callback holds `M`, `C` or `O` and nothing else. -/
@[req "REQ-29501-5.2.3A-008" "REQ-29501-5.2.3A-016"]
theorem callbackParsePresence_isSome (s : String) :
    (callbackParsePresence s).isSome ↔ s = "M" ∨ s = "C" ∨ s = "O" :=
  parsePresence_isSome s

/-- Status codes of the response table of a callback. -/
def callbackStatusTableOk (mandatory clarified additional table : List Nat) : Bool :=
  statusTableOk mandatory clarified additional table

/-- In the response table of a callback, a mandatory status code is listed only if it needs
a clarification, and every applicable additional status code is listed. -/
@[req "REQ-29501-5.2.3A-019" "REQ-29501-5.2.3A-020"]
theorem callbackStatusTableOk_form (mandatory clarified additional table : List Nat) :
    callbackStatusTableOk mandatory clarified additional table = true ↔
      (∀ c ∈ table, c ∈ mandatory → c ∈ clarified) ∧ (∀ c ∈ additional, c ∈ table) := by
  simp only [callbackStatusTableOk, statusTableOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not,
    Decidable.imp_iff_not_or]

/-! ## Data types (clause 5.2.4) -/

/-- The kinds of data types of the application data model. -/
inductive DataTypeKind where
  | structured | simple | enumeration | binary | alternative | combination
  deriving DecidableEq, Repr

/-- The data model of an API uses the listed kinds, with common types taken from TS 29.571. -/
def dataModelOk (kinds : List DataTypeKind) (commonTypesFromTs29571 : Bool) : Bool :=
  commonTypesFromTs29571 && kinds.all (fun _ => true)

/-- The six kinds of data types. -/
def allKinds : List DataTypeKind :=
  [.structured, .simple, .enumeration, .binary, .alternative, .combination]

/-- What a string of an API stands for, as far as case sensitivity is concerned. -/
inductive StringKind where
  /-- A string or enumeration value; `statedInsensitive` when the API says otherwise than the
  default. -/
  | text (statedInsensitive : Bool)
  /-- A numerical value written as a string. -/
  | numeric
  /-- A binary octet string encoded as hexadecimal characters. -/
  | hexOctets
  deriving DecidableEq, Repr

/-- Strings are case sensitive by default, unless stated otherwise; strings representing numerical
values or hexadecimal octet strings are case insensitive. -/
@[req "REQ-29501-5.2.4.1-009" "REQ-29501-5.2.4.1-010"]
def stringsEqual (kind : StringKind) (a b : String) : Bool :=
  match kind with
  | .text false => a == b
  | _ => a.toLower == b.toLower

/-- An attribute of a structured data type. -/
structure AttrDef where
  /-- Attribute name. -/
  name : String
  /-- Data type notation. -/
  dtype : BodyType
  /-- Presence condition. -/
  presence : Presence
  /-- Applicability: optional features for which the attribute applies. -/
  applicability : List String := []
  deriving DecidableEq, Repr

/-- A structured data type: an object with unique attribute names. -/
structure StructType where
  /-- The attributes, in table order (no ordering of the JSON elements is implied). -/
  attrs : List AttrDef
  deriving DecidableEq, Repr

/-- The attribute names of a structured type are unique. -/
def StructType.namesUnique (s : StructType) : Bool :=
  (s.attrs.map (·.name)).eraseDups.length == s.attrs.length

/-- A value conforms to a structured data type whose attribute names are unique: it is an object
that follows the presence rules and whose declared attributes follow the notation of their type.
Attributes the type does not declare are ignored (forward compatibility). Attributes are looked up
by name, so the order of the JSON elements does not matter. -/
@[req "REQ-29501-5.2.4.2-001" "REQ-29501-5.2.4.2-007"]
def StructType.conforms (elemOk : String → JsonVal → Bool) (conditionHolds : String → Bool)
    (s : StructType) : JsonVal → Bool
  | .obj fields =>
    s.namesUnique &&
    s.attrs.all (fun a =>
      let v := (fields.find? (fun kv => kv.1 == a.name)).map (·.2)
      presenceOk a.presence (conditionHolds a.name) v.isSome &&
      (match v with | none => true | some x => requestBodyOk elemOk a.dtype (some x)))
  | _ => false

/-- Notation of attribute types (`T`, `array(T)`, `map(T)`). -/
def attributeValueOk (elemOk : String → JsonVal → Bool) (a : AttrDef) (v : JsonVal) : Bool :=
  requestBodyOk elemOk a.dtype (some v)

/-- An attribute indicated as `T` is of type `T`, as `array(T)` is an array of
elements of type `T`, and as `map(T)` is an object whose values are of type `T`. -/
@[req "REQ-29501-5.2.4.2-008" "REQ-29501-5.2.4.2-009" "REQ-29501-5.2.4.2-010"]
theorem attributeValueOk_form (elemOk : String → JsonVal → Bool) (name d : String)
    (p : Presence) (key : MapKey) (v : JsonVal) :
    (attributeValueOk elemOk { name, dtype := .plain d, presence := p } v = true ↔
      elemOk d v = true) ∧
    (attributeValueOk elemOk { name, dtype := .array d, presence := p } v = true ↔
      ∃ es, v = .arr es ∧ ∀ e ∈ es, elemOk d e = true) ∧
    (attributeValueOk elemOk { name, dtype := .map key d, presence := p } v = true ↔
      ∃ fs, v = .obj fs ∧ ∀ kv ∈ fs, elemOk d kv.2 = true) :=
  requestBodyOk_notation elemOk d key v

/-- The Presence column of the attribute table. -/
def attributeParsePresence (column : String) : Option Presence := parsePresence column

/-- The presence column of the attribute table holds `M`, `C` or `O` and nothing else. -/
@[req "REQ-29501-5.2.4.2-011"]
theorem attributeParsePresence_isSome (s : String) :
    (attributeParsePresence s).isSome ↔ s = "M" ∨ s = "C" ∨ s = "O" :=
  parsePresence_isSome s

/-- The Cardinality of an attribute of plain or `Any Type` data type follows its presence. -/
def attrCardinalityOk (a : AttrDef) (c : Option Cardinality) : Bool :=
  bodyCardinalityOk a.dtype a.presence c

/-- The cardinality of an attribute of a plain or `Any Type` data type is `0..1`
with presence `C` or `O` and `1` with presence `M`. -/
@[req "REQ-29501-5.2.4.2-012"]
theorem attrCardinalityOk_form (name d : String) (c : Option Cardinality) :
    (attrCardinalityOk { name, dtype := .plain d, presence := .C } c = true ↔
      c = some .zeroOrOne) ∧
    (attrCardinalityOk { name, dtype := .plain d, presence := .O } c = true ↔
      c = some .zeroOrOne) ∧
    (attrCardinalityOk { name, dtype := .plain d, presence := .M } c = true ↔ c = some .one) := by
  simp [attrCardinalityOk, bodyCardinalityOk]

/-- The Applicability column of an attribute, type or enumeration value: every optional feature it
depends on is named. -/
@[req "REQ-29501-5.2.4.2-014" "REQ-29501-5.2.4.3-003" "REQ-29501-5.2.4.3-005"
  "REQ-29501-5.2.4.5-009"]
def applicabilityOk (dependsOnFeatures indicated : List String) : Bool :=
  dependsOnFeatures.all (fun f => indicated.contains f)

/-- An array is a list whose values are all of one type (`elemOk`). -/
@[req "REQ-29501-5.2.4.2-004"]
def arrayOk (elemOk : JsonVal → Bool) : JsonVal → Bool
  | .arr es => es.all elemOk
  | _ => false

/-- A map is an object with unique string keys, chosen by the application, whose values are all of
one type (`elemOk`). -/
@[req "REQ-29501-5.2.4.2-005"]
def mapOk (elemOk : JsonVal → Bool) : JsonVal → Bool
  | .obj fs => (fs.map (·.1)).eraseDups.length == fs.length && fs.all (fun kv => elemOk kv.2)
  | _ => false

/-- Base types of OpenAPI to which simple data types and enumerations map. -/
inductive OpenApiBase where
  | integer | number | string | boolean
  deriving DecidableEq, Repr

/-- Simple data types and enumerations map to a base type of OpenAPI; their table gives name, type
and description. -/
@[req "REQ-29501-5.2.4.3-001"]
def mapsToBase (name : String) (base : Option OpenApiBase) : Bool := !name.isEmpty && base.isSome

/-! ## Alternative and combination types (5.2.4.5) -/

/-- The OpenAPI composition keywords. -/
inductive Composition where
  | oneOf | anyOf | allOf
  deriving DecidableEq, Repr

/-- A value matches a composed schema when exactly one (`oneOf`), at least one (`anyOf`) or all
(`allOf`) of the alternatives accept it. -/
@[req "REQ-29501-5.2.4.5-001"]
def composedMatches (k : Composition) (alts : List (JsonVal → Bool)) (v : JsonVal) : Bool :=
  match k with
  | .oneOf => (alts.filter (fun f => f v)).length == 1
  | .anyOf => alts.any (fun f => f v)
  | .allOf => alts.all (fun f => f v)

/-- `allOf` implies `anyOf` for a non-empty list. -/
theorem allOf_imp_anyOf (f : JsonVal → Bool) (fs : List (JsonVal → Bool)) (v : JsonVal)
    (h : composedMatches .allOf (f :: fs) v = true) : composedMatches .anyOf (f :: fs) v = true := by
  simp [composedMatches] at h ⊢
  exact Or.inl h.1

/-- Notation of the alternatives (plain, array, map). -/
@[req "REQ-29501-5.2.4.5-004" "REQ-29501-5.2.4.5-005" "REQ-29501-5.2.4.5-006"]
def alternativeValueOk (elemOk : String → JsonVal → Bool) (t : BodyType) (v : JsonVal) : Bool :=
  requestBodyOk elemOk t (some v)

/-- The Cardinality of an alternative of plain data type is `1`. -/
@[req "REQ-29501-5.2.4.5-007"]
def alternativeCardinalityOk (t : BodyType) (c : Cardinality) : Bool :=
  match t with
  | .plain _ => c == .one
  | _ => true

/-! ## ABNF of custom HTTP headers (clause 5.2.6) -/

/-- The publication rules for the ABNF of custom headers. -/
def customHeaderAbnfOk (definesHeaders annexWithSelfContainedRules abnfFileInZip validatedOnForge : Bool) : Bool :=
  !definesHeaders || (annexWithSelfContainedRules && abnfFileInZip && validatedOnForge)

end FiveGLean.TS29501
