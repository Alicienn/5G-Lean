/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Table

/-!
# Condition cells of clause 7 tables

A row of a message table may list several conditions, each with its own
presence class. The text of a condition is not interpreted: the receiver
states whether it holds (`Receiver.cond`).
-/

namespace FiveGLean.TS29274.Msg

open FiveGLean.TS29274

/-- One condition cell of a table row. -/
structure Condition where
  row : Row
  presence : Presence
  deriving DecidableEq, Repr

/-- A sender includes the IE when the condition is mandatory or holds. -/
def Condition.requiresIe (c : Condition) (holds : Bool) : Bool :=
  match c.presence with
  | .mandatory => true
  | .conditional => holds
  | .conditionalOptional => holds
  | .optional => false

end FiveGLean.TS29274.Msg
