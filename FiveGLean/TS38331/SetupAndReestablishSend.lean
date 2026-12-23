/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.3.3, 5.3.7.2, 5.3.7.4 and 5.3.7.5: sending the setup
and re-establishment messages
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

@[req "REQ-38331-5.3.3.3-009" "REQ-38331-5.3.7.4-020"]
def reportsTimingAdvance (enabled supported : Bool) : Bool := enabled && supported

inductive Step where
  | resumeSrb1
  | indicateTaReport
  | submit (message : String)
  | mbsInterestIndication
  | end_
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.4-019" "REQ-38331-5.3.7.4-021"]
def request (ta : Bool) : List Step :=
  .resumeSrb1 :: (if ta then [.indicateTaReport] else []) ++
    [.submit "RRCReestablishmentRequest"]

/-- The MBS interest indication is repeated when one was sent within the last
second before the radio link failure. -/
@[req "REQ-38331-5.3.7.5-031" "REQ-38331-5.3.7.5-032" "REQ-38331-5.3.7.5-033"]
def complete (mbsSentBeforeFailure : Option Nat) : List Step :=
  let repeated := mbsSentBeforeFailure.any (· ≤ 1000)
  .submit "RRCReestablishmentComplete" ::
    (if repeated then [.mbsInterestIndication] else []) ++ [.end_]

inductive Selection where
  | cell
  | cellOrRelay
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.2-077" "REQ-38331-5.3.7.2-078"]
def selection (remoteCapable : Bool) : Selection := if remoteCapable then .cellOrRelay else .cell

theorem request_resumes_first (ta : Bool) : (request ta).head? = some .resumeSrb1 := by
  cases ta <;> rfl

/-! ## Examples -/

#guard complete (some 400) =
  [.submit "RRCReestablishmentComplete", .mbsInterestIndication, .end_]

end FiveGLean.TS38331.SetupSend
