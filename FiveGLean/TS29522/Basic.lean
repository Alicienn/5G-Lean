/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.522: vocabulary of the NEF northbound APIs

The types used by the generated modules of this directory: an API (service, name, version),
its resources, the tables of one operation, references to other specifications and the
presence rules of the data type tables.
-/

namespace FiveGLean.TS29522

/-- One northbound API of the NEF. -/
structure Api where
  service : String
  name : String
  version : String
  deriving Repr, DecidableEq

/-- The API URI under a given `apiRoot`. -/
def Api.uri (a : Api) (apiRoot : String) : String :=
  apiRoot ++ "/" ++ a.name ++ "/" ++ a.version

/-- A resource or callback: URI (relative to the API URI for resources) and URI variables. -/
structure Resource where
  uri : String
  variables : List String
  deriving Repr, DecidableEq

/-- Tables of one operation: data types, status codes, causes, headers and query parameters. -/
structure Operation where
  method : String
  request : List String := []
  responses : List (String × Nat) := []
  causes : List (Nat × String) := []
  /-- Response headers as (status, name, presence). -/
  headers : List (Nat × String × String) := []
  /-- Query parameters as (name, presence). -/
  query : List (String × String) := []
  deriving Repr

/-- Whether the operation lists the status code. -/
def Operation.answers (op : Operation) (status : Nat) : Bool :=
  op.responses.any (·.2 == status)

/-- Whether the operation defines a response header for a status code. -/
def Operation.hasHeader (op : Operation) (status : Nat) (name : String) : Bool :=
  op.headers.any fun h => h.1 == status && h.2.1 == name

/-- Every redirection the operation may answer carries a `Location` header. -/
def Operation.redirectsLocated (op : Operation) : Bool :=
  [307, 308].all fun s => !op.answers s || op.hasHeader s "Location"

/-- A pointer of a normative sentence to another clause or table: the sentence is satisfied by the
text referred to, which this library formalizes (or not) where that specification lives. -/
structure Reference where
  /-- TS number, `"29522"` for the present document. -/
  ts : String
  /-- Clause or table number. -/
  place : String
  deriving Repr, DecidableEq

/-- Condition of a presence rule, over opaque sender situations and attribute presence. -/
inductive Cond where
  | tt
  /-- A named situation of the sender holds. -/
  | atom (name : String)
  /-- Another attribute is present. -/
  | has (attr : String)
  | not (c : Cond)
  | and (c d : Cond)
  | or (c d : Cond)
  deriving Repr, DecidableEq

/-- One rule of a data type table. -/
inductive Rule where
  /-- The attribute shall be present when the condition holds. -/
  | required (attr : String) (c : Cond)
  /-- The attribute shall not be present when the condition holds. -/
  | forbidden (attr : String) (c : Cond)
  /-- The attribute may be present only when the condition holds. -/
  | onlyIf (attr : String) (c : Cond)
  /-- The attribute may be present when the condition holds (permission, forbids nothing). -/
  | may (attr : String) (c : Cond)
  /-- When present and the condition holds, the attribute has this value. -/
  | value (attr : String) (v : String) (c : Cond)
  /-- The attribute conveys the named information (a definition, forbids nothing). -/
  | content (attr : String) (source : String)
  /-- Each key of the map attribute is the named value. -/
  | mapKey (attr : String) (key : String)
  /-- The attribute is deprecated in favour of another one. -/
  | deprecated (attr : String) (replacement : String)
  deriving Repr, DecidableEq

/-- A message: present attributes with their value. -/
abbrev Msg := List (String × String)

/-- Whether the attribute is present. -/
def Msg.has (m : Msg) (a : String) : Bool := m.any (·.1 == a)

/-- Evaluate a condition. -/
def Cond.eval (facts : String → Bool) (m : Msg) : Cond → Bool
  | .tt => true
  | .atom n => facts n
  | .has a => m.has a
  | .not c => !c.eval facts m
  | .and c d => c.eval facts m && d.eval facts m
  | .or c d => c.eval facts m || d.eval facts m

/-- Whether a message satisfies one rule. -/
def Rule.holds (facts : String → Bool) (m : Msg) : Rule → Bool
  | .required a c => !c.eval facts m || m.has a
  | .forbidden a c => !c.eval facts m || !m.has a
  | .onlyIf a c => !m.has a || c.eval facts m
  | .may _ _ => true
  | .value a v c => !c.eval facts m || m.all fun p => p.1 != a || p.2 == v
  | .content _ _ => true
  | .mapKey _ _ => true
  | .deprecated _ _ => true

/-- The rules a message breaks. -/
def violations (rules : List Rule) (facts : String → Bool) (m : Msg) : List Rule :=
  rules.filter fun r => !r.holds facts m

/-- A message is valid when it breaks no rule. -/
def valid (rules : List Rule) (facts : String → Bool) (m : Msg) : Bool :=
  (violations rules facts m).isEmpty

/-- A valid message satisfies every rule of the table. -/
theorem valid_iff (rules : List Rule) (facts : String → Bool) (m : Msg) :
    valid rules facts m = true ↔ ∀ r ∈ rules, r.holds facts m = true := by
  simp [valid, violations]

end FiveGLean.TS29522
