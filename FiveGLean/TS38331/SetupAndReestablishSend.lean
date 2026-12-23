/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.3.3: the establishment cause and the timing advance
report of `RRCSetupRequest`
-/

namespace FiveGLean.TS38331.SetupSend

open FiveGLean.Spec

inductive EstablishmentCause where
  | mpsPriorityAccess
  | upperLayers (cause : String)
  deriving Repr, DecidableEq

/-- After a release with redirection carrying `mpsPriorityIndication` the cause
is priority access. -/
@[req "REQ-38331-5.3.3.3-007" "REQ-38331-5.3.3.3-008"]
def cause (redirectedWithMps : Bool) (fromUpperLayers : String) : EstablishmentCause :=
  if redirectedWithMps then .mpsPriorityAccess else .upperLayers fromUpperLayers

/-- The timing advance report is indicated to lower layers when configured and
supported. -/
@[req "REQ-38331-5.3.3.3-009"]
def reportsTimingAdvance (enabled supported : Bool) : Bool := enabled && supported

end FiveGLean.TS38331.SetupSend
