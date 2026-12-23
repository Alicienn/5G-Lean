/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.8: reconfiguration failure

What the UE does when it cannot comply with an `RRCReconfiguration` (5.3.5.8.2)
and when T304 or T420 expires (5.3.5.8.3). The decisions depend on the dual
connectivity case, the signalling bearer that carried the message and whether a
DAPS handover can fall back to the source cell. The `RRC_IDLE` and
re-establishment branches for NR standalone are also part of the state machine
`FiveGLean.TS38331.UE`.
-/

namespace FiveGLean.TS38331.ReconfigFailure

open FiveGLean.Spec

/-- The release cause given to upper layers. -/
inductive Cause where
  | other
  | rrcConnectionFailure
  deriving Repr, DecidableEq

/-- Instructions of the failure handling. -/
inductive Action where
  /-- Continue with the configuration used before the failed message was
  received (`beforeDetection` for a conditional reconfiguration). -/
  | keepPreviousConfiguration (beforeDetection : Bool)
  | scgFailureInformation
  | reestablish
  | goIdle (cause : Cause)
  | otherRatFailureActions
  | releaseDedicatedPreambles
  | releaseMsgAPusch
  | resetTargetMac
  | releaseTargetRlc
  | releaseDapsPdcp
  | keepSourceSrbStateVariables
  | releaseTargetSrbPdcp
  | releaseTargetSrbRlc
  | discardSourceSrbSdus
  | reestablishSourceSrbRlc
  | releaseTargetPhysical
  | discardTargetKeys
  | resumeSourceSrbs
  | revertNonDapsBearers
  | revertMeasurementConfig
  | storeHandoverFailure
  | dapsFailureInformation
  | revertSourceConfiguration (keepSrbPdcpState : Bool)
  | resetMac
  deriving Repr, DecidableEq

/-- The radio access the failed message came through and the dual connectivity
case. -/
inductive Path where
  /-- (NG)EN-DC, over SRB3 or SRB1. -/
  | enDc (srb3 : Bool)
  /-- NR standalone, NE-DC or NR-DC, over SRB3 or SRB1. -/
  | nr (srb3 : Bool)
  /-- Handover to NR from another RAT. -/
  | otherRat
  deriving Repr, DecidableEq

/-- The inability to comply. -/
structure Context where
  path : Path
  /-- Part of a conditional reconfiguration or LTM configuration. -/
  stored : Bool
  mcgSuspended : Bool
  asSecurity : Bool
  /-- SRB2 and at least one DRB or multicast MRB are set up. -/
  srb2AndDrb : Bool
  deriving Repr, DecidableEq

/-- Over SRB3 in (NG)EN-DC or NR-DC: keep the previous configuration, then
report the SCG failure, or re-establish when the MCG is suspended. -/
@[req "REQ-38331-5.3.5.8.2-002" "REQ-38331-5.3.5.8.2-003" "REQ-38331-5.3.5.8.2-004"
  "REQ-38331-5.3.5.8.2-005"]
def overSrb3 (c : Context) : List Action :=
  [.keepPreviousConfiguration c.stored,
    if c.mcgSuspended then .reestablish else .scgFailureInformation]

/-- Over SRB1 in (NG)EN-DC: keep the previous configuration and re-establish. -/
@[req "REQ-38331-5.3.5.8.2-006" "REQ-38331-5.3.5.8.2-007" "REQ-38331-5.3.5.8.2-008"]
def enDcOverSrb1 (c : Context) : List Action :=
  [.keepPreviousConfiguration c.stored, .reestablish]

/-- Over SRB1 in NR: keep the previous configuration, then go to `RRC_IDLE`
without AS security or without SRB2 and a DRB, and re-establish otherwise. -/
def nrOverSrb1 (c : Context) : List Action :=
  .keepPreviousConfiguration c.stored ::
    (if !c.asSecurity then [.goIdle .other]
     else if !c.srb2AndDrb then [.goIdle .rrcConnectionFailure] else [.reestablish])

/-- Inability to comply with (part of) the configuration (5.3.5.8.2). -/
def cannotComply (c : Context) : List Action :=
  match c.path with
  | .enDc true => overSrb3 c
  | .enDc false => enDcOverSrb1 c
  | .nr true => overSrb3 c
  | .nr false => nrOverSrb1 c
  | .otherRat => [.otherRatFailureActions]

/-- Without AS security the UE never re-establishes after a failure over SRB1
in NR. -/
theorem nr_no_security_idle (c : Context) (h : c.path = .nr false) (hs : c.asSecurity = false) :
    Action.reestablish ∉ cannotComply c ∧ Action.goIdle .other ∈ cannotComply c := by
  simp [cannotComply, h, nrOverSrb1, hs]

/-- Every branch of the NR/EN-DC cases ends in re-establishment, SCG failure
reporting or `RRC_IDLE`. -/
theorem cannotComply_recovers (c : Context) (h : c.path ≠ .otherRat) :
    Action.reestablish ∈ cannotComply c ∨ Action.scgFailureInformation ∈ cannotComply c ∨
      ∃ k, Action.goIdle k ∈ cannotComply c := by
  unfold cannotComply overSrb3 enDcOverSrb1 nrOverSrb1
  split <;> first | (exact absurd (by assumption) h) | skip
  all_goals
    cases c.mcgSuspended <;> cases c.asSecurity <;> cases c.srb2AndDrb <;> simp

/-! ## T304 and T420 expiry (5.3.5.8.3) -/

/-- What expired. -/
inductive Expiry where
  | mcgT304
  | t420
  /-- The target L2 U2N Relay UE changed its serving PCell. -/
  | relayPcellChanged
  | scgT304
  | otherRatT304
  deriving Repr, DecidableEq

/-- The context of a reconfiguration with sync failure. -/
structure SyncContext where
  /-- A DAPS bearer is configured and no radio link failure is detected in the
  source PCell. -/
  dapsFallback : Bool
  masterKeyUpdate : Bool
  /-- `attemptLTM-Switch` configured and an LTM cell switch caused the expiry. -/
  ltmAttempt : Bool
  /-- T304 was initiated upon cell selection performed while T311 was running. -/
  startedDuringReestablishment : Bool
  mcgSuspended : Bool
  nrDc : Bool
  deriving Repr, DecidableEq

/-- The dedicated random access resources are released. -/
@[req "REQ-38331-5.3.5.8.3-002" "REQ-38331-5.3.5.8.3-003"]
def releaseRachResources : List Action := [.releaseDedicatedPreambles, .releaseMsgAPusch]

/-- DAPS fallback: release the target MAC, RLC and DAPS PDCP entities. -/
@[req "REQ-38331-5.3.5.8.3-004" "REQ-38331-5.3.5.8.3-005" "REQ-38331-5.3.5.8.3-006"]
def dapsReleaseTarget : List Action := [.resetTargetMac, .releaseTargetRlc, .releaseDapsPdcp]

/-- DAPS fallback: the SRBs return to the source PCell. -/
@[req "REQ-38331-5.3.5.8.3-007" "REQ-38331-5.3.5.8.3-008" "REQ-38331-5.3.5.8.3-009"
  "REQ-38331-5.3.5.8.3-010"]
def dapsRestoreSrbs (c : SyncContext) : List Action :=
  (if c.masterKeyUpdate then [] else [.keepSourceSrbStateVariables]) ++
    [.releaseTargetSrbPdcp, .releaseTargetSrbRlc, .discardSourceSrbSdus]

/-- DAPS fallback: the rest of the source configuration. -/
@[req "REQ-38331-5.3.5.8.3-011" "REQ-38331-5.3.5.8.3-012" "REQ-38331-5.3.5.8.3-013"
  "REQ-38331-5.3.5.8.3-014"]
def dapsRestoreSource : List Action :=
  [.reestablishSourceSrbRlc, .releaseTargetPhysical, .discardTargetKeys, .resumeSourceSrbs]

/-- DAPS fallback: revert the other bearers and the measurements, and report. -/
@[req "REQ-38331-5.3.5.8.3-015" "REQ-38331-5.3.5.8.3-016" "REQ-38331-5.3.5.8.3-017"
  "REQ-38331-5.3.5.8.3-018"]
def dapsReport : List Action :=
  [.revertNonDapsBearers, .revertMeasurementConfig, .storeHandoverFailure, .dapsFailureInformation]

/-- Without DAPS fallback: return to the source configuration and
re-establish, storing the failure unless the switch was started during
re-establishment. -/
@[req "REQ-38331-5.3.5.8.3-019" "REQ-38331-5.3.5.8.3-020" "REQ-38331-5.3.5.8.3-021"]
def revertAndReestablish (c : SyncContext) : List Action :=
  [.revertSourceConfiguration c.ltmAttempt] ++
    (if c.startedDuringReestablishment then [] else [.storeHandoverFailure]) ++ [.reestablish]

/-- Reconfiguration with sync failure (5.3.5.8.3). -/
def syncFailure (e : Expiry) (c : SyncContext) : List Action :=
  match e with
  | .mcgT304 | .t420 | .relayPcellChanged =>
    releaseRachResources ++
      (if c.dapsFallback then dapsReleaseTarget ++ dapsRestoreSrbs c ++ dapsRestoreSource ++ dapsReport
       else revertAndReestablish c)
  | .scgT304 =>
    if c.mcgSuspended then [.reestablish]
    else releaseRachResources ++ [.scgFailureInformation]
  | .otherRatT304 => [.resetMac, .otherRatFailureActions]

/-- A DAPS fallback never re-establishes: the source PCell connection goes
on. -/
theorem daps_fallback_no_reestablishment (c : SyncContext) (h : c.dapsFallback = true) :
    Action.reestablish ∉ syncFailure .mcgT304 c := by
  cases hm : c.masterKeyUpdate <;>
    simp [syncFailure, h, releaseRachResources, dapsReleaseTarget, dapsRestoreSrbs, hm,
      dapsRestoreSource, dapsReport]

/-- Without DAPS fallback the MCG expiry re-establishes. -/
theorem mcg_expiry_reestablishes (c : SyncContext) (h : c.dapsFallback = false) :
    Action.reestablish ∈ syncFailure .mcgT304 c := by
  simp [syncFailure, h, revertAndReestablish]

#guard Action.reestablish ∈ cannotComply ⟨.nr false, false, false, true, true⟩
#guard Action.scgFailureInformation ∈
  syncFailure .scgT304 ⟨false, false, false, false, false, false⟩

end FiveGLean.TS38331.ReconfigFailure
