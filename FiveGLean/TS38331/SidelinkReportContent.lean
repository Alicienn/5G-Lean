/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.3.3: submission of `SidelinkUEInformationNR`

The contents of the message are in `SidelinkUeInfoMessage.lean`.
-/

namespace FiveGLean.TS38331.SidelinkReport

open FiveGLean.Spec

inductive Submission where
  | srb1
  /-- Embedded in E-UTRA `ULInformationTransferIRAT`. -/
  | srb1Irat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-082" "REQ-38331-5.8.3.3-083"]
def submission (connectedViaEutra : Bool) : Submission :=
  if connectedViaEutra then .srb1Irat else .srb1

end FiveGLean.TS38331.SidelinkReport
