/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# A minimal SIP message abstraction for TS 24.229

TS 24.229 profiles SIP (RFC 3261) and states, per procedure, which header fields and header
field parameters an entity sets, checks, removes or stores. This module models exactly that
level: a message is a start line, an ordered list of header fields (each a name, a value and
parameters) and a list of body parts identified by their content type. Wire syntax is out of
scope.

Header field names are compared as written: the model only ever produces the canonical names.
-/

namespace FiveGLean.TS24229

/-- A header field parameter; `value = none` is a parameter without a value (e.g. `;rport`). -/
structure Param where
  name : String
  value : Option String := none
  deriving DecidableEq, Repr

/-- One header field instance. -/
structure Header where
  name : String
  value : String := ""
  params : List Param := []
  deriving DecidableEq, Repr

/-- The start line of a SIP message. -/
inductive StartLine where
  | request (method uri : String)
  | response (code : Nat)
  deriving DecidableEq, Repr

/-- A SIP message. -/
structure Msg where
  start : StartLine
  headers : List Header := []
  /-- Content types of the body parts, with their (abstract) contents. -/
  bodies : List (String × String) := []
  deriving DecidableEq, Repr

namespace Header

/-- The first parameter with the given name. -/
def param? (h : Header) (n : String) : Option Param := h.params.find? (·.name == n)

def hasParam (h : Header) (n : String) : Bool := (h.param? n).isSome

/-- The value of a parameter, if present with a value. -/
def paramValue? (h : Header) (n : String) : Option String := (h.param? n).bind (·.value)

end Header

namespace Msg

/-- All header fields with the given name, in order. -/
def all (m : Msg) (n : String) : List Header := m.headers.filter (·.name == n)

/-- The first header field with the given name. -/
def header? (m : Msg) (n : String) : Option Header := m.headers.find? (·.name == n)

def has (m : Msg) (n : String) : Bool := m.headers.any (·.name == n)

/-- The values of all header fields with the given name. -/
def values (m : Msg) (n : String) : List String := (m.all n).map (·.value)

/-- Some header field called `n` carries the value `v` (e.g. an option-tag in `Require`). -/
def hasValue (m : Msg) (n v : String) : Bool := (m.values n).contains v

def add (m : Msg) (h : List Header) : Msg := { m with headers := m.headers ++ h }

/-- Remove all header fields with the given name. -/
def remove (m : Msg) (n : String) : Msg :=
  { m with headers := m.headers.filter (·.name != n) }

/-- The response code, if the message is a response. -/
def code? (m : Msg) : Option Nat :=
  match m.start with
  | .response c => some c
  | .request .. => none

theorem remove_has (m : Msg) (n : String) : (m.remove n).has n = false := by
  simp [remove, has, List.any_eq_false]

end Msg

/-- A header field without parameters. -/
def hdr (name value : String) : Header := { name, value }

/-- A parameter with a value. -/
def pv (name value : String) : Param := { name, value := some value }

/-- A parameter without a value. -/
def flag (name : String) : Param := { name }

end FiveGLean.TS24229
