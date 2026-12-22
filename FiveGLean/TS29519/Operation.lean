/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29501.Methods

/-!
# TS 29.519: resources, operations and the checks derived from their tables

A resource clause of TS 29.519 gives the URI variables of a resource, and each method clause gives
tables of query parameters, request body, response bodies and response headers. The tables are data
(`PolicyOps`, `ApplicationOps`, `ExposureOps`); this module makes them executable.
-/

namespace FiveGLean.TS29519

open FiveGLean.TS29501 (Method)

/-- The "P" column of the tables: mandatory, conditional, optional or left blank. -/
inductive Presence where
  | mandatory | conditional | optional | unspecified
  deriving DecidableEq, Repr

/-- A resource: its URI below `{apiRoot}/nudr-dr/<apiVersion>` and its URI variables. -/
structure Resource where
  uri : String
  uriVars : List String
  deriving DecidableEq, Repr

/-- A URI query parameter. -/
structure Param where
  name : String
  dataType : String
  presence : Presence
  cardinality : String
  deriving DecidableEq, Repr

/-- A request body. -/
structure Body where
  dataType : String
  presence : Presence
  cardinality : String
  deriving DecidableEq, Repr

/-- A response body (empty `dataType`: no content). -/
structure Response where
  status : Nat
  dataType : String
  presence : Presence
  cardinality : String
  deriving DecidableEq, Repr

/-- A response header. -/
structure Header where
  name : String
  status : Nat
  presence : Presence
  deriving DecidableEq, Repr

/-- One method of one resource. The mandatory HTTP error codes of TS 29.500 apply in addition. -/
structure Operation where
  resource : Resource
  method : Method
  query : List Param
  requestBody : List Body
  responses : List Response
  headers : List Header
  deriving DecidableEq, Repr

/-- A query parameter that may carry several values (`1..N`, `0..N`). -/
def Param.multiple (p : Param) : Bool := p.cardinality.endsWith "N"

/-- A query as received: parameter names with their number of values. -/
abbrev Query := List (String × Nat)

/-- A query is accepted: every parameter is defined for the method, only array parameters carry more
than one value, and every mandatory parameter is present. -/
def Operation.acceptsQuery (o : Operation) (q : Query) : Bool :=
  (q.all fun a => o.query.any fun p => p.name == a.1 && (p.multiple || a.2 ≤ 1)) &&
  (o.query.all fun p => p.presence != .mandatory || q.any (fun a => a.1 == p.name))

/-- A request body type is accepted: one of the listed types, or none when the table lists none. -/
def Operation.acceptsBody (o : Operation) : Option String → Bool
  | some t => o.requestBody.any fun b => b.dataType == t
  | none => o.requestBody.all fun b => b.presence != .mandatory

/-- The response is one of the listed status codes with the listed data type. -/
def Operation.responseAllowed (o : Operation) (status : Nat) (dataType : String) : Bool :=
  o.responses.any fun r => r.status == status && r.dataType == dataType

/-- The headers a response with `status` has to carry. -/
def Operation.requiredHeaders (o : Operation) (status : Nat) : List String :=
  (o.headers.filter fun h => h.status == status && h.presence == .mandatory).map (·.name)

/-- An accepted query only uses parameters of the method. -/
theorem Operation.acceptsQuery_defined (o : Operation) (q : Query) (h : o.acceptsQuery q = true)
    (a : String × Nat) (ha : a ∈ q) : ∃ p ∈ o.query, p.name = a.1 := by
  simp only [acceptsQuery, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨p, hp, hn⟩ := h.1 a ha
  exact ⟨p, hp, by simpa using hn.1⟩

/-- An accepted query carries every mandatory parameter. -/
theorem Operation.acceptsQuery_mandatory (o : Operation) (q : Query) (h : o.acceptsQuery q = true)
    (p : Param) (hp : p ∈ o.query) (hm : p.presence = .mandatory) : ∃ a ∈ q, a.1 = p.name := by
  simp only [acceptsQuery, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 p hp
  simpa [hm] using this

end FiveGLean.TS29519
