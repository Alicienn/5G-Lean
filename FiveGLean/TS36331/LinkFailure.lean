/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.13 and 5.6.26: SCG and MCG failure information

On a secondary cell group failure the UE stops the SCG and tells the network
over the MCG. On a master cell group failure (fast MCG recovery) it suspends
the MCG and reports over the SCG, falling back to re-establishment when T316
expires.

Not modelled: the measurement results in the messages.
-/

namespace FiveGLean.TS36331.LinkFailure

/-- The parts of the UE that the two procedures touch. -/
structure State where
  mcgSuspended : Bool := false
  scgSuspended : Bool := false
  t307 : Bool := false
  t310 : Bool := false
  t312 : Bool := false
  t316 : Bool := false
  choEvaluation : Bool := false
  cpcEvaluation : Bool := false
  deriving Repr, DecidableEq

/-- What the UE does next. -/
inductive Output
  /-- `SCGFailureInformation(EUTRA)` towards the MCG. -/
  | scgFailureInformation
  /-- `MCGFailureInformation` over the split SRB1. -/
  | mcgFailureViaSrb1
  /-- `MCGFailureInformation` in `ULInformationTransferMRDC` over SRB3. -/
  | mcgFailureViaSrb3
  | reestablishment
  deriving Repr, DecidableEq

/-- SCG failure (clause 5.6.13.2): suspend the SCG and stop T307. -/
@[req "REQ-36331-5.6.13.2-002" "REQ-36331-5.6.13.2-004" "REQ-36331-5.6.13.2-005"
  "REQ-36331-5.6.13.2-006"]
def scgFailure (s : State) : State × Output :=
  ({ s with scgSuspended := true, t307 := false }, .scgFailureInformation)

/-- MCG failure (clauses 5.6.26.2 and 5.6.26.4): suspend the MCG, stop the
radio link timers and conditional reconfiguration evaluation, start T316 and
report over the split SRB1 if it exists, else over SRB3. -/
@[req "REQ-36331-5.6.26.2-002" "REQ-36331-5.6.26.2-003" "REQ-36331-5.6.26.2-004"
  "REQ-36331-5.6.26.2-006"]
def mcgFailure (s : State) (splitSrb1 : Bool) : State × Output :=
  ({ s with
      mcgSuspended := true, t310 := false, t312 := false, t316 := true,
      choEvaluation := false, cpcEvaluation := false },
    if splitSrb1 then .mcgFailureViaSrb1 else .mcgFailureViaSrb3)

/-- The report path (clause 5.6.26.4) and T316. -/
@[req "REQ-36331-5.6.26.4-008" "REQ-36331-5.6.26.4-009" "REQ-36331-5.6.26.4-010"]
def mcgReportPath (splitSrb1 : Bool) : Output :=
  (mcgFailure {} splitSrb1).2

/-- Expiry of T316 (clause 5.6.26.5): re-establish. -/
@[req "REQ-36331-5.6.26.5-002"]
def onT316Expiry (s : State) : State × Option Output :=
  if s.t316 then ({ s with t316 := false }, some .reestablishment) else (s, none)

/-- After an MCG failure the expiry of T316 leads to re-establishment. -/
theorem failure_then_expiry (s : State) (b : Bool) :
    (onT316Expiry (mcgFailure s b).1).2 = some .reestablishment := by
  simp [onT316Expiry, mcgFailure]

/-- An SCG failure leaves the MCG untouched. -/
theorem scg_keeps_mcg (s : State) : (scgFailure s).1.mcgSuspended = s.mcgSuspended := rfl

end FiveGLean.TS36331.LinkFailure
