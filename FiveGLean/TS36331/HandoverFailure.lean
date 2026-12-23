/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.6: handover failure with and without DAPS

The revert to the source configuration, the handover failure report and the
fallback to the source cell when DAPS bearers are configured.
-/

namespace FiveGLean.TS36331.HandoverFailure

/-- When the source cell is lost the UE reverts and re-establishes, else a DAPS
handover falls back to the source cell. -/
def fallsBackToSource (dapsConfigured sourceRlf : Bool) : Bool := dapsConfigured && !sourceRlf

/-- With `attemptCondReconf` everything is restored, else the physical, MAC and
SPS configurations are excluded. -/
def restoreExcept (attemptCondReconf : Bool) : List String :=
  if attemptCondReconf then [] else ["physicalConfigDedicated", "mac-MainConfig", "sps-Config"]

/-- What the report holds. -/
structure Report where
  plmns : List Nat
  lastServing : Option (Int × Option Int)
  neighbours : List (Nat × Int)
  location : Option (Int × Int)
  velocity : Option Nat
  failedCell : Nat
  previousCell : Option Nat
  elapsed : Option Nat
  crnti : Nat
  deriving Repr, DecidableEq

/-- What was measured and known when the failure was detected. -/
structure Measured where
  eplmns : List Nat
  serving : Option (Int × Option Int)
  neighbours : List (Nat × Int)
  location : Option (Int × Int)
  velocity : Option Nat
  target : Nat
  previous : Option Nat
  sinceCommand : Option Nat
  crnti : Nat
  deriving Repr, DecidableEq

/-- The old report is cleared and every field written from the measurements,
neighbours ordered best first. -/
@[req "REQ-36331-5.3.5.6-006" "REQ-36331-5.3.5.6-007"]
def record (m : Measured) : Report :=
  { plmns := m.eplmns, lastServing := m.serving,
    neighbours := m.neighbours.mergeSort fun a b => b.2 ≤ a.2, location := m.location,
    velocity := m.velocity, failedCell := m.target, previousCell := m.previous,
    elapsed := m.sinceCommand, crnti := m.crnti }

/-- The report may be dropped after 48 hours, at power off or detach. -/
@[req "REQ-36331-5.3.5.6-002"]
def mayDiscard (hoursSinceFailure : Nat) (powerOffOrDetach : Bool) : Bool :=
  powerOffOrDetach || decide (48 ≤ hoursSinceFailure)

/-- The actions after T304 expiry. -/
inductive Action
  | releaseTargetMac
  | reestablishTargetRlc (drb : Nat)
  | releaseTargetRlc (drb : Nat)
  | releaseDaps (drb : Nat)
  | revertDrb (drb : Nat)
  | discardSourceSrbData
  | reestablishSourceRlcSrb
  | releaseTargetPdcpSrb
  | releaseTargetRlcSrb
  | releaseTargetPhysical
  | resumeSourceSrbs
  | reportDapsFailure
  | revertSourceConfig (excluded : List String)
  | storeFailureReport (report : Report)
  | reestablish

def dapsBearer (drb : Nat) : List Action :=
  [.reestablishTargetRlc drb, .releaseTargetRlc drb, .releaseDaps drb]

def srbActions : List Action :=
  [.discardSourceSrbData, .reestablishSourceRlcSrb, .releaseTargetPdcpSrb, .releaseTargetRlcSrb]

@[req "REQ-36331-5.3.5.6-020" "REQ-36331-5.3.5.6-024" "REQ-36331-5.3.5.6-029"
  "REQ-36331-5.3.5.6-030"]
def fallback (dapsConfigured sourceRlf : Bool) (daps others : List Nat) : List Action :=
  if fallsBackToSource dapsConfigured sourceRlf then
    .releaseTargetMac :: daps.flatMap dapsBearer ++
    others.map Action.revertDrb ++ srbActions ++
    [.releaseTargetPhysical, .resumeSourceSrbs, .reportDapsFailure]
  else []

/-- Without DAPS, or with the source cell lost: revert, store the report unless
the handover came from conditional reconfiguration upon cell selection while
T311 ran, and re-establish. Else fall back to the source. -/
@[req "REQ-36331-5.3.5.6-003" "REQ-36331-5.3.5.6-004" "REQ-36331-5.3.5.6-019"]
def failureActions (dapsConfigured sourceRlf attemptCondReconf condUponSelection : Bool)
    (daps others : List Nat) (m : Measured) : List Action :=
  if fallsBackToSource dapsConfigured sourceRlf then
    fallback dapsConfigured sourceRlf daps others
  else
    [.revertSourceConfig (restoreExcept attemptCondReconf)] ++
    (if condUponSelection then [] else [.storeFailureReport (record m)]) ++ [.reestablish]

/-- Falling back to the source never re-establishes. -/
theorem fallback_no_reestablish (c r : Bool) (d o : List Nat) :
    .reestablish ∉ fallback c r d o := by
  cases c <;> cases r <;>
    simp [fallback, fallsBackToSource, dapsBearer, srbActions, List.mem_flatMap]

end FiveGLean.TS36331.HandoverFailure
