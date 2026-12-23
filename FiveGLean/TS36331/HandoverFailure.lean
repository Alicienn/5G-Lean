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
@[req "REQ-36331-5.3.5.6-003" "REQ-36331-5.3.5.6-004"]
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
@[req "REQ-36331-5.3.5.6-005" "REQ-36331-5.3.5.6-006" "REQ-36331-5.3.5.6-007"
  "REQ-36331-5.3.5.6-008"]
def record (m : Measured) : Report :=
  { plmns := m.eplmns, lastServing := m.serving,
    neighbours := m.neighbours.mergeSort fun a b => b.2 ≤ a.2, location := m.location,
    velocity := m.velocity, failedCell := m.target, previousCell := m.previous,
    elapsed := m.sinceCommand, crnti := m.crnti }

@[req "REQ-36331-5.3.5.6-009" "REQ-36331-5.3.5.6-010" "REQ-36331-5.3.5.6-011"
  "REQ-36331-5.3.5.6-012"]
theorem record_location (m : Measured) :
    (record m).location = m.location ∧ (record m).velocity = m.velocity ∧
      (record m).failedCell = m.target ∧ (record m).previousCell = m.previous := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36331-5.3.5.6-013" "REQ-36331-5.3.5.6-014" "REQ-36331-5.3.5.6-015"
  "REQ-36331-5.3.5.6-016"]
theorem record_elapsed (m : Measured) : (record m).elapsed = m.sinceCommand := rfl

@[req "REQ-36331-5.3.5.6-018"]
theorem record_crnti (m : Measured) : (record m).crnti = m.crnti := rfl

/-- The report may be dropped after 48 hours, at power off or detach. -/
@[req "REQ-36331-5.3.5.6-002"]
def mayDiscard (hoursSinceFailure : Nat) (powerOffOrDetach : Bool) : Bool :=
  powerOffOrDetach || decide (48 ≤ hoursSinceFailure)

/-- The actions of the fallback to the source cell. -/
inductive Action
  | releaseTargetMac
  | reestablishTargetRlc
  | releaseTargetRlc
  | releaseDaps
  | revertDrb
  | discardSourceSrbData
  | reestablishSourceRlcSrb
  | releaseTargetPdcpSrb
  | releaseTargetRlcSrb
  | releaseTargetPhysical
  | resumeSourceSrbs
  | reportDapsFailure
  | reestablish
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.5.6-021" "REQ-36331-5.3.5.6-022" "REQ-36331-5.3.5.6-023"]
def dapsBearer : List Action := [.reestablishTargetRlc, .releaseTargetRlc, .releaseDaps]

@[req "REQ-36331-5.3.5.6-025" "REQ-36331-5.3.5.6-026" "REQ-36331-5.3.5.6-027"
  "REQ-36331-5.3.5.6-028"]
def srbActions : List Action :=
  [.discardSourceSrbData, .reestablishSourceRlcSrb, .releaseTargetPdcpSrb, .releaseTargetRlcSrb]

@[req "REQ-36331-5.3.5.6-020" "REQ-36331-5.3.5.6-024" "REQ-36331-5.3.5.6-029"
  "REQ-36331-5.3.5.6-030"]
def fallback (daps others : List Nat) : List Action :=
  .releaseTargetMac :: (daps.flatMap fun _ => dapsBearer) ++
  (others.map fun _ => Action.revertDrb) ++ srbActions ++
  [.releaseTargetPhysical, .resumeSourceSrbs, .reportDapsFailure]

@[req "REQ-36331-5.3.5.6-019"]
def failureActions (dapsConfigured sourceRlf : Bool) (daps others : List Nat) : List Action :=
  if fallsBackToSource dapsConfigured sourceRlf then fallback daps others else [.reestablish]

/-- The DAPS handover failure is reported to the network. -/
@[req "REQ-36331-5.3.5.6-031"]
theorem fallback_reports (d o : List Nat) : .reportDapsFailure ∈ fallback d o := by
  simp [fallback]

/-- Falling back to the source never re-establishes. -/
theorem fallback_no_reestablish (d o : List Nat) : .reestablish ∉ fallback d o := by
  simp [fallback, dapsBearer, srbActions, List.mem_flatMap]

end FiveGLean.TS36331.HandoverFailure
