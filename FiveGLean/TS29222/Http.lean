/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29222.Types

/-!
# TS 29.222: the request lines of the service operations

A service operation is a request with a method, a resource URI and a body data type. The URIs are
those of the resource tables of clauses 8 and 9.
-/

namespace FiveGLean.TS29222

/-- HTTP methods of the CAPIF APIs. -/
inductive Verb
  | get | post | put | patch | delete
  deriving DecidableEq, Repr, Inhabited

/-- Method, resource URI and body of the request that triggers a service operation. -/
structure Request where
  method : Verb
  uri : String
  body : Option String := none
  deriving DecidableEq, Repr, Inhabited

end FiveGLean.TS29222
