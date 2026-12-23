/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.549: vocabulary of the SEAL API definitions (clause 7)

Clause 7 of TS 29.549 describes each SEAL API with the same kinds of tables:
resource URIs, methods with their request and response bodies, headers, data
types with a presence column, enumerations, application errors and features.
This module gives those tables an executable form. `Apis/` holds the generated
instances and `Procedures/` the service procedures of clause 5.
-/

namespace FiveGLean.TS29549

/-- HTTP methods used by the SEAL APIs. -/
inductive Method
  | get | post | put | patch | delete
  deriving DecidableEq, Repr, Inhabited

/-- Presence indicator of the P column: mandatory, conditional, optional. -/
inductive Presence
  | m | c | o
  deriving DecidableEq, Repr, Inhabited

/-- Conditions found in the descriptions of attribute tables. -/
inductive Cond
  /-- The named attribute has one of the values. -/
  | attrIn (name : String) (values : List String)
  /-- The named attribute is present. -/
  | attrPresent (name : String)
  /-- The named feature is supported (clause 6.8). -/
  | feature (name : String)
  /-- A circumstance of the exchange, for example `response`. -/
  | context (name : String)
  | and (a b : Cond)
  | or (a b : Cond)
  | not (a : Cond)
  deriving Repr, Inhabited

/-- What a sender knows when it fills a data structure. -/
structure Ctx where
  /-- Attributes present, each with its value rendered as a string. -/
  attrs : List (String × String) := []
  features : List String := []
  flags : List String := []
  deriving Repr

/-- Whether a condition holds. -/
def Cond.holds : Cond → Ctx → Bool
  | .attrIn n vs, x => x.attrs.any fun a => a.1 == n && vs.contains a.2
  | .attrPresent n, x => x.attrs.any (·.1 == n)
  | .feature f, x => x.features.contains f
  | .context f, x => x.flags.contains f
  | .and a b, x => a.holds x && b.holds x
  | .or a b, x => a.holds x || b.holds x
  | .not a, x => !a.holds x

/-- Conditional presence rule of one attribute. -/
inductive Rule
  /-- The attribute shall be present when the condition holds. -/
  | requiredIf (c : Cond)
  /-- The attribute shall or may be present only when the condition holds. -/
  | onlyIf (c : Cond)
  /-- Present exactly when the condition holds. -/
  | iff (c : Cond)
  /-- The attribute shall not be present when the condition holds. -/
  | forbiddenIf (c : Cond)
  /-- The attribute may be present when the condition holds: a permission, which forbids
  nothing. -/
  | mayIf (c : Cond)
  deriving Repr, Inhabited

/-- Whether a rule accepts the presence (`present`) of the attribute. -/
def Rule.ok : Rule → Bool → Ctx → Bool
  | .requiredIf c, present, x => !c.holds x || present
  | .onlyIf c, present, x => !present || c.holds x
  | .iff c, present, x => present == c.holds x
  | .forbiddenIf c, present, x => !(c.holds x && present)
  | .mayIf _, _, _ => true

/-- One row of an attribute table. -/
structure Attr where
  name : String
  dtype : String
  presence : Presence
  cardinality : String
  rules : List Rule := []
  deriving Repr, Inhabited

/-- Whether the attribute is present in the context. -/
def Attr.present (a : Attr) (x : Ctx) : Bool := x.attrs.any (·.1 == a.name)

/-- Presence check of one attribute: mandatory ones are present and every
conditional rule is respected. -/
def Attr.ok (a : Attr) (x : Ctx) : Bool :=
  (a.presence != .m || a.present x) && a.rules.all (·.ok (a.present x) x)

/-- A structured data type. -/
structure DataType where
  name : String
  attrs : List Attr
  deriving Repr, Inhabited

/-- A data structure is accepted when every attribute row accepts it. -/
def DataType.accepts (d : DataType) (x : Ctx) : Bool := d.attrs.all (·.ok x)

/-- An accepted structure carries every mandatory attribute. -/
theorem DataType.accepts_mandatory (d : DataType) (x : Ctx) (a : Attr)
    (h : d.accepts x = true) (ha : a ∈ d.attrs) (hm : a.presence = .m) :
    a.present x = true := by
  have hok : a.ok x = true := List.all_eq_true.mp h a ha
  simp only [Attr.ok, hm, Bool.and_eq_true] at hok
  simpa using hok.1

/-- An enumeration: its literal values. -/
structure Enumeration where
  name : String
  values : List String
  deriving Repr, Inhabited

/-- Whether a string is a literal of the enumeration. -/
def Enumeration.has (e : Enumeration) (v : String) : Bool := e.values.contains v

/-- One response row: body data type (`n/a` when empty) and status code. -/
structure Response where
  body : String
  status : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The tables of one method, custom operation or notification. -/
structure Operation where
  method : Method
  query : List (String × Presence) := []
  request : List (String × Presence) := []
  responses : List Response := []
  /-- Response headers as (status, name, presence). -/
  headers : List (Nat × String × Presence) := []
  deriving Repr, Inhabited

/-- Whether the response table lists the status code. -/
def Operation.answers (op : Operation) (status : Nat) : Bool :=
  op.responses.any (·.status == status)

/-- Whether the header table of a status code defines the header. -/
def Operation.hasHeader (op : Operation) (status : Nat) (name : String) : Bool :=
  op.headers.any fun h => h.1 == status && h.2.1 == name

/-- Status codes that carry a `Location` header. -/
def Operation.located (op : Operation) : List Nat :=
  (op.headers.filter (·.2.1 == "Location")).map (·.1)

/-- A resource: URI suffix after the API URI and URI variables. -/
structure Resource where
  uri : String
  variables : List String
  deriving Repr, Inhabited

/-- One row of an application error table. -/
structure AppError where
  cause : String
  status : Nat
  deriving Repr, Inhabited

/-- Features of an API as (number, name), clause "Feature negotiation". -/
abbrev Features := List (Nat × String)

/-- Features supported by both ends (clause 6.8, TS 29.500 clause 6.6). -/
def negotiate (offered supported : Features) : Features :=
  offered.filter fun f => supported.contains f

/-- A negotiated feature was offered and is supported. -/
theorem mem_negotiate (a b : Features) (f : Nat × String) :
    f ∈ negotiate a b ↔ f ∈ a ∧ f ∈ b := by
  simp [negotiate]

/-- The API URI `{apiRoot}/<apiName>/<apiVersion>` (clause 6.5). -/
def apiUri (apiRoot apiName apiVersion : String) : String :=
  apiRoot ++ "/" ++ apiName ++ "/" ++ apiVersion

end FiveGLean.TS29549
