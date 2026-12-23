/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.7.3 and 5.3.7.4: cell selection and the request

The actions on selecting a cell after T310 or a handover failure and the
fields of `RRCConnectionReestablishmentRequest`.
-/

namespace FiveGLean.TS36331.ReestablishmentRequest

inductive Step
  | unifiedAccessAlleviation
  | suspendRbs
  | resetMac
  | releaseScells
  | releaseScellGroups
  | physicalDefault
  | mrDcRelease
  | releaseRnSubframe
  | releaseLwa
  | releaseLwip
  | removeConditional
  | timeAlignment
  | reportTimingAdvance
  | leaveOtherRat
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

@[req "REQ-36331-5.3.7.3-003" "REQ-36331-5.3.7.3-008" "REQ-36331-5.3.7.3-009"
  "REQ-36331-5.3.7.3-010"]
def suitable (t309 scells : Bool) : List Step :=
  when_ t309 [.unifiedAccessAlleviation] ++ [.suspendRbs, .resetMac] ++
  when_ scells [.releaseScells]

@[req "REQ-36331-5.3.7.3-011" "REQ-36331-5.3.7.3-012" "REQ-36331-5.3.7.3-021"
  "REQ-36331-5.3.7.3-026"]
def releases (groups mrDc rn : Bool) : List Step :=
  when_ groups [.releaseScellGroups] ++ [.physicalDefault] ++ when_ mrDc [.mrDcRelease] ++
  when_ rn [.releaseRnSubframe]

@[req "REQ-36331-5.3.7.3-027" "REQ-36331-5.3.7.3-028" "REQ-36331-5.3.7.3-033"]
def offload (lwa lwip conditional : Bool) : List Step :=
  when_ lwa [.releaseLwa] ++ when_ lwip [.releaseLwip] ++ when_ conditional [.removeConditional]

@[req "REQ-36331-5.3.7.3-038" "REQ-36331-5.3.7.3-039"]
def access (taReport : Bool) : List Step :=
  .timeAlignment :: when_ taReport [.reportTimingAdvance]

/-- Selecting a suitable cell of another technology leaves to idle. -/
@[req "REQ-36331-5.3.7.3-042"]
def interRat : List Step := [.leaveOtherRat]

@[req "REQ-36331-5.3.7.3-001"]
theorem suspends_always (t s : Bool) : .suspendRbs ∈ suitable t s := by
  simp [suitable]

/-! ## The request -/

/-- The report records which cell was selected. -/
@[req "REQ-36331-5.3.7.4-001" "REQ-36331-5.3.7.4-002"]
def reconnectCell (fromRlfOrHandoverFailure : Bool) (selected : Nat) : Option Nat :=
  if fromRlfOrHandoverFailure then some selected else none

inductive MacInput
  | varShortMac
  | sourceRrcIntKey
  | countBearerDirectionOnes
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.7.4-003" "REQ-36331-5.3.7.4-006" "REQ-36331-5.3.7.4-007"
  "REQ-36331-5.3.7.4-008"]
def macInputs : List MacInput := [.varShortMac, .sourceRrcIntKey, .countBearerDirectionOnes]

/-- The NAS integrity values of an EPC UE using control plane optimisation. -/
@[req "REQ-36331-5.3.7.4-009" "REQ-36331-5.3.7.4-012" "REQ-36331-5.3.7.4-013"]
def nasFields (cpOptimisation : Bool) (mac count : Nat) : Option (Nat × Nat) :=
  if cpOptimisation then some (mac, count) else none

@[req "REQ-36331-5.3.7.4-010" "REQ-36331-5.3.7.4-011"]
def identity (fiveGc : Bool) (truncated5gsTmsi sTmsi : Nat) : Nat :=
  if fiveGc then truncated5gsTmsi else sTmsi

@[req "REQ-36331-5.3.7.4-017"]
def cqi (supported reporting : Bool) (value : Nat) : Option Nat :=
  if supported && reporting then some value else none

end FiveGLean.TS36331.ReestablishmentRequest
