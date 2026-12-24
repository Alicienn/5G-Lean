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
  /-- Continue using the configuration used when the inability was detected
  (`atDetection`), else the one used before the reception of the message. -/
  | keepPreviousConfiguration (atDetection : Bool)
  | scgFailureInformation
  | reconfigurationEnds
  /-- Connection re-establishment of clause 5.3.7. -/
  | reestablish
  /-- Connection re-establishment of TS 36.331 clause 5.3.7. -/
  | reestablishEutra
  | goIdle (cause : Cause)
  | otherRatFailureActions
  | releaseDedicatedPreambles
  | releaseMsgAPusch
  | resetTargetMac
  | releaseTargetMacConfiguration
  | releaseTargetRlc (drb : Nat)
  | releaseTargetLch (drb : Nat)
  | releaseDapsPdcp (drb : Nat)
  | keepSourceSrbStateVariables (srb : Nat)
  | releaseTargetSrbPdcp (srb : Nat)
  | releaseTargetSrbRlc (srb : Nat)
  | releaseTargetSrbLch (srb : Nat)
  | discardSourceSrbSdus (srb : Nat)
  | reestablishSourceSrbRlc (srb : Nat)
  | releaseTargetPhysical
  | discardTargetKeys
  | resumeSourceSrbs
  | revertNonDapsBearer (rb : Nat)
  | revertMeasurementConfig
  | storeHandoverFailure
  | dapsFailureInformation
  | revertSourceConfiguration (keepMcgSrbPdcpState : Bool)
  | resetMac
  deriving Repr, DecidableEq

/-- The radio access the failed message came through, the dual connectivity
case and the signalling radio bearer. -/
inductive Path where
  /-- (NG)EN-DC, over SRB3 or SRB1. -/
  | enDc (srb3 : Bool)
  /-- NR standalone, NE-DC or NR-DC, over SRB3 or SRB1. -/
  | nr (srb3 : Bool)
  /-- Handover to NR from another RAT. -/
  | otherRat
  deriving Repr, DecidableEq

/-- A received `RRCReconfiguration` the UE may fail to apply. -/
structure Context where
  path : Path
  /-- The UE is unable to comply with (part of) the configuration. -/
  unable : Bool := true
  /-- Upper layers indicate that the `nas-Container` is invalid. -/
  nasContainerInvalid : Bool := false
  /-- Received as part of `ConditionalReconfiguration`. -/
  conditional : Bool := false
  /-- Received as part of `ltm-Config`. -/
  ltmConfig : Bool := false
  /-- Received as part of `ltm-ConfigNRDC`. -/
  ltmConfigNrDc : Bool := false
  mcgSuspended : Bool := false
  asSecurity : Bool := true
  /-- SRB2 and at least one DRB or multicast MRB (for IAB and NCR, SRB2) are
  set up. -/
  bearersSetUp : Bool := true
  deriving Repr, DecidableEq

/-! ### Inability to comply (5.3.5.8.2) -/

/-- (NG)EN-DC, message received over SRB3: keep the configuration, then report
the SCG failure, or with a suspended MCG re-establish as in TS 36.331. -/
@[req "REQ-38331-5.3.5.8.2-002" "REQ-38331-5.3.5.8.2-003" "REQ-38331-5.3.5.8.2-004"
  "REQ-38331-5.3.5.8.2-005"]
def enDcOverSrb3 (c : Context) : List Action :=
  if c.path = .enDc true && c.unable then
    [.keepPreviousConfiguration c.conditional,
      if c.mcgSuspended then .reestablishEutra else .scgFailureInformation,
      .reconfigurationEnds]
  else []

/-- (NG)EN-DC, message received over SRB1: keep the configuration and
re-establish as in TS 36.331. -/
@[req "REQ-38331-5.3.5.8.2-006" "REQ-38331-5.3.5.8.2-007" "REQ-38331-5.3.5.8.2-008"]
def enDcOverSrb1 (c : Context) : List Action :=
  if c.path = .enDc false && c.unable then
    [.keepPreviousConfiguration c.conditional, .reestablishEutra, .reconfigurationEnds]
  else []

/-- NR, message received over SRB3: keep the configuration, then report the SCG
failure, or with a suspended MCG re-establish. -/
@[req "REQ-38331-5.3.5.8.2-009" "REQ-38331-5.3.5.8.2-010" "REQ-38331-5.3.5.8.2-011"
  "REQ-38331-5.3.5.8.2-012"]
def nrOverSrb3 (c : Context) : List Action :=
  if c.path = .nr true && c.unable then
    [.keepPreviousConfiguration (c.conditional || c.ltmConfig),
      if c.mcgSuspended then .reestablish else .scgFailureInformation,
      .reconfigurationEnds]
  else []

/-- NR over SRB1: the configuration that stays in use. -/
@[req "REQ-38331-5.3.5.8.2-013" "REQ-38331-5.3.5.8.2-014"]
def nrSrb1Kept (c : Context) : Action :=
  .keepPreviousConfiguration (c.conditional || c.ltmConfig || c.ltmConfigNrDc)

/-- NR over SRB1, also with an invalid `nas-Container`: keep the configuration,
then go to `RRC_IDLE` without AS security or without SRB2 and a bearer, and
re-establish otherwise. -/
@[req "REQ-38331-5.3.5.8.2-015" "REQ-38331-5.3.5.8.2-016" "REQ-38331-5.3.5.8.2-017"]
def nrOverSrb1 (c : Context) : List Action :=
  if c.path = .nr false && (c.unable || c.nasContainerInvalid) then
    nrSrb1Kept c ::
      (if !c.asSecurity then [.goIdle .other]
       else if !c.bearersSetUp then [.goIdle .rrcConnectionFailure]
       else [.reestablish, .reconfigurationEnds])
  else []

/-- A message received via another RAT follows that RAT. -/
@[req "REQ-38331-5.3.5.8.2-018"]
def otherRatInability (c : Context) : List Action :=
  if c.path = .otherRat && (c.unable || c.nasContainerInvalid) then [.otherRatFailureActions]
  else []

/-- Inability to comply with (part of) the configuration (5.3.5.8.2). -/
def cannotComply (c : Context) : List Action :=
  enDcOverSrb3 c ++ enDcOverSrb1 c ++ nrOverSrb3 c ++ nrOverSrb1 c ++ otherRatInability c

/-- Without AS security the UE never re-establishes after a failure over SRB1
in NR. -/
theorem nr_no_security_idle (c : Context) (h : c.path = .nr false) (hs : c.asSecurity = false)
    (hu : c.unable = true) :
    Action.reestablish ∉ cannotComply c ∧ Action.goIdle .other ∈ cannotComply c := by
  simp [cannotComply, enDcOverSrb3, enDcOverSrb1, nrOverSrb3, nrOverSrb1, nrSrb1Kept,
    otherRatInability, h, hs, hu]

/-! ### T304 and T420 expiry (5.3.5.8.3) -/

/-- What expired. -/
inductive Expiry where
  | mcgT304
  | t420
  /-- The target L2 U2N Relay UE changed its serving PCell before the path
  switch. -/
  | relayPcellChanged
  | scgT304
  | otherRatT304
  deriving Repr, DecidableEq

/-- The expiries handled by the first branch of clause 5.3.5.8.3. -/
def Expiry.mcgFailure : Expiry → Bool
  | .mcgT304 | .t420 | .relayPcellChanged => true
  | .scgT304 | .otherRatT304 => false

/-- The context of a reconfiguration with sync failure. -/
structure SyncContext where
  /-- Dedicated preambles are configured in `rach-ConfigDedicated`. -/
  preambles : Bool := false
  /-- Dedicated msgA PUSCH resources are configured in it. -/
  msgAPusch : Bool := false
  /-- The DAPS bearers. -/
  dapsDrbs : List Nat := []
  /-- The bearers that are not DAPS bearers. -/
  otherRbs : List Nat := []
  srbs : List Nat := []
  /-- Radio link failure is detected in the source PCell. -/
  sourceRlf : Bool := false
  masterKeyUpdate : Bool := false
  /-- `attemptLTM-Switch` is configured. -/
  attemptLtmSwitch : Bool := false
  /-- The reconfiguration with sync was an LTM cell switch execution. -/
  ltmExecution : Bool := false
  /-- T304 was initiated upon cell selection performed while T311 was running. -/
  startedDuringReestablishment : Bool := false
  mcgSuspended : Bool := false
  /-- NR-DC, else (NG)EN-DC. -/
  nrDc : Bool := false
  deriving Repr, DecidableEq

/-- A DAPS bearer is configured and no radio link failure is detected in the
source PCell. -/
def SyncContext.dapsFallback (c : SyncContext) : Bool := !c.dapsDrbs.isEmpty && !c.sourceRlf

/-- The expiry is one of the first branch and the UE falls back to the source
PCell. -/
def fallsBack (e : Expiry) (c : SyncContext) : Bool := e.mcgFailure && c.dapsFallback

/-- The releases of the configured dedicated random access resources. -/
def dedicatedResources (c : SyncContext) : List Action :=
  (if c.preambles then [.releaseDedicatedPreambles] else []) ++
    (if c.msgAPusch then [.releaseMsgAPusch] else [])

/-- On the MCG failure, the configured dedicated random access resources are
released. -/
@[req "REQ-38331-5.3.5.8.3-002" "REQ-38331-5.3.5.8.3-003"]
def releaseRachResources (e : Expiry) (c : SyncContext) : List Action :=
  if !e.mcgFailure then [] else dedicatedResources c

/-- DAPS fallback: the target MAC, and for each DAPS bearer the target RLC
entities and logical channel and the DAPS PDCP configuration. -/
@[req "REQ-38331-5.3.5.8.3-004" "REQ-38331-5.3.5.8.3-005" "REQ-38331-5.3.5.8.3-006"]
def dapsReleaseTarget (e : Expiry) (c : SyncContext) : List Action :=
  if fallsBack e c then
    [.resetTargetMac, .releaseTargetMacConfiguration] ++
      c.dapsDrbs.flatMap (fun d => [.releaseTargetRlc d, .releaseTargetLch d, .releaseDapsPdcp d])
  else []

/-- DAPS fallback: each SRB leaves the target PCell; the source PDCP entity
keeps its state variables unless a `masterKeyUpdate` was received. -/
@[req "REQ-38331-5.3.5.8.3-007" "REQ-38331-5.3.5.8.3-008" "REQ-38331-5.3.5.8.3-009"
  "REQ-38331-5.3.5.8.3-010"]
def dapsRestoreSrbs (e : Expiry) (c : SyncContext) : List Action :=
  if fallsBack e c then
    c.srbs.flatMap (fun i =>
      (if c.masterKeyUpdate then [] else [.keepSourceSrbStateVariables i]) ++
      [.releaseTargetSrbPdcp i, .releaseTargetSrbRlc i, .releaseTargetSrbLch i,
        .discardSourceSrbSdus i])
  else []

/-- DAPS fallback: the source RLC entity of each SRB, the target physical
configuration and keys, and the suspended source SRBs. -/
@[req "REQ-38331-5.3.5.8.3-011" "REQ-38331-5.3.5.8.3-012" "REQ-38331-5.3.5.8.3-013"
  "REQ-38331-5.3.5.8.3-014"]
def dapsRestoreSource (e : Expiry) (c : SyncContext) : List Action :=
  if fallsBack e c then
    c.srbs.map .reestablishSourceSrbRlc ++
      [.releaseTargetPhysical, .discardTargetKeys, .resumeSourceSrbs]
  else []

/-- DAPS fallback: revert the other bearers and the measurements, store the
failure and report it. -/
@[req "REQ-38331-5.3.5.8.3-015" "REQ-38331-5.3.5.8.3-016" "REQ-38331-5.3.5.8.3-017"
  "REQ-38331-5.3.5.8.3-018"]
def dapsReport (e : Expiry) (c : SyncContext) : List Action :=
  if fallsBack e c then
    c.otherRbs.map .revertNonDapsBearer ++
      [.revertMeasurementConfig, .storeHandoverFailure, .dapsFailureInformation]
  else []

/-- Without DAPS fallback: return to the source configuration, keeping the PDCP
state variables of the MCG SRBs after a failed LTM cell switch with
`attemptLTM-Switch`; store the failure unless the switch was started during
re-establishment; re-establish. -/
@[req "REQ-38331-5.3.5.8.3-019" "REQ-38331-5.3.5.8.3-020" "REQ-38331-5.3.5.8.3-021"
  "REQ-38331-5.3.5.8.3-022"]
def revertAndReestablish (e : Expiry) (c : SyncContext) : List Action :=
  if e.mcgFailure && !c.dapsFallback then
    [.revertSourceConfiguration (c.attemptLtmSwitch && decide (e = .mcgT304) && c.ltmExecution)] ++
      (if c.startedDuringReestablishment then [] else [.storeHandoverFailure]) ++ [.reestablish]
  else []

/-- T304 of the SCG with MCG transmission: release the dedicated random access
resources that are configured. -/
@[req "REQ-38331-5.3.5.8.3-023" "REQ-38331-5.3.5.8.3-024"]
def scgReleaseRach (e : Expiry) (c : SyncContext) : List Action :=
  if decide (e = .scgT304) && !c.mcgSuspended then dedicatedResources c else []

/-- T304 of the SCG expires: with MCG transmission the failure is reported and
the reconfiguration ends; without it the connection is re-established, by the
NR procedure in NR-DC and the E-UTRA one in (NG)EN-DC. -/
@[req "REQ-38331-5.3.5.8.3-025" "REQ-38331-5.3.5.8.3-026" "REQ-38331-5.3.5.8.3-027"]
def scgT304Expiry (e : Expiry) (c : SyncContext) : List Action :=
  if e ≠ .scgT304 then []
  else if !c.mcgSuspended then [.scgFailureInformation, .reconfigurationEnds]
  else if c.nrDc then [.reestablish]
  else [.reestablishEutra]

/-- A failed handover to NR resets MAC and follows the other RAT. -/
@[req "REQ-38331-5.3.5.8.3-028" "REQ-38331-5.3.5.8.3-029"]
def handoverToNrFailure (e : Expiry) : List Action :=
  if e = .otherRatT304 then [.resetMac, .otherRatFailureActions] else []

/-- Reconfiguration with sync failure (5.3.5.8.3). -/
def syncFailure (e : Expiry) (c : SyncContext) : List Action :=
  match e with
  | .mcgT304 | .t420 | .relayPcellChanged =>
    releaseRachResources e c ++ dapsReleaseTarget e c ++ dapsRestoreSrbs e c ++
      dapsRestoreSource e c ++ dapsReport e c ++ revertAndReestablish e c
  | .scgT304 => scgReleaseRach e c ++ scgT304Expiry e c
  | .otherRatT304 => handoverToNrFailure e

/-- A DAPS fallback never re-establishes: the source PCell connection goes
on. -/
theorem daps_fallback_no_reestablishment (c : SyncContext) (h : c.dapsFallback = true) :
    Action.reestablish ∉ syncFailure .mcgT304 c := by
  cases hp : c.preambles <;> cases ha : c.msgAPusch <;> cases hm : c.masterKeyUpdate <;>
    simp [syncFailure, releaseRachResources, dedicatedResources, dapsReleaseTarget, dapsRestoreSrbs,
      dapsRestoreSource, dapsReport, revertAndReestablish, fallsBack, Expiry.mcgFailure, h,
      hp, ha, hm]

/-- Without DAPS fallback the MCG expiry re-establishes. -/
theorem mcg_expiry_reestablishes (c : SyncContext) (h : c.dapsFallback = false) :
    Action.reestablish ∈ syncFailure .mcgT304 c := by
  simp [syncFailure, revertAndReestablish, Expiry.mcgFailure, h]

#guard Action.reestablish ∈ cannotComply { path := .nr false }
#guard cannotComply { path := .nr false, unable := false } = []
#guard Action.scgFailureInformation ∈ syncFailure .scgT304 {}
#guard syncFailure .scgT304 { mcgSuspended := true } = [.reestablishEutra]

end FiveGLean.TS38331.ReconfigFailure
