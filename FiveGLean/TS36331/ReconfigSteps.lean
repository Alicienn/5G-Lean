/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.3: reconfiguration without mobility control

The ordered procedures of a reconfiguration message and the completion it sends.
-/

namespace FiveGLean.TS36331.ReconfigSteps

inductive Step
  | resetSourceMac
  | releaseSourceMac
  | reestablishSourceRlc (drb : Nat)
  | releaseSourceRlc (drb : Nat)
  | releaseDaps (drb : Nat)
  | releaseSourcePdcp (srb : Nat)
  | releaseSourceSrbRlc (srb : Nat)
  | releaseSourcePhysical
  | radioConfiguration
  | radioResource
  | scellRelease
  | scellAddMod
  | scellGroupRelease
  | scellGroupAddMod
  | scgReconfiguration
  | mrDcRelease
  | keyUpdate
  | nrReconfiguration
  | radioBearer1
  | radioBearer2
  | resumeBearers
  | sib1
  | sib2
  | sib31
  | forwardNas
  | measConfig
  | autonomousRemoval
  | otherConfig
  | attemptLocation
  | sidelink
  | v2xSidelink
  | nrSidelink
  | wlanOffload
  | wlanSteering
  | lwa
  | lwip
  | stopUlGaps
  | conditional
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

/-- The source side of one DAPS bearer. -/
def dapsBearer (drb : Nat) : List Step :=
  [.reestablishSourceRlc drb, .releaseSourceRlc drb, .releaseDaps drb]

/-- `daps-SourceRelease` releases the source cell group and keeps the target. -/
@[req "REQ-36331-5.3.5.3-004" "REQ-36331-5.3.5.3-008" "REQ-36331-5.3.5.3-009"
  "REQ-36331-5.3.5.3-010"]
def dapsRelease (dapsBearers srbs : List Nat) : List Step :=
  [.resetSourceMac, .releaseSourceMac] ++ dapsBearers.flatMap dapsBearer ++
  (srbs.flatMap fun srb => [.releaseSourcePdcp srb, .releaseSourceSrbRlc srb]) ++
  [.releaseSourcePhysical]

/-- What the message carries. -/
structure Msg where
  fullConfig : Bool
  dedicated : Bool
  scellRelease : Bool
  scellAddMod : Bool
  groupRelease : Bool
  groupAddMod : Bool
  scgConfiguration : Bool
  /-- A held split DRB has `pdcp-Config`. -/
  splitDrbWithPdcpConfig : Bool
  drbToAddMod : Bool
  nrConfigRelease : Bool
  endcReleaseAndAdd : Bool
  skCounter : Bool
  nrSecondary : Bool
  bearer1 : Bool
  bearer2 : Bool
  sib1 : Bool
  sib2 : Bool
  sib31 : Bool
  nas : Bool
  measConfig : Bool
  otherConfig : Bool
  obtainLocation : Bool
  slDiscConfig : Bool
  slCommConfig : Bool
  v2x : Bool
  nrSidelink : Bool
  wlanOffload : Bool
  rclwi : Bool
  lwa : Bool
  lwip : Bool
  /-- The message ends RRC connection establishment. -/
  atSetup : Bool
  noUlGapsNeeded : Bool
  condReconfig : Bool
  firstAfterReestablishment : Bool
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.5.3-013" "REQ-36331-5.3.5.3-015" "REQ-36331-5.3.5.3-016"
  "REQ-36331-5.3.5.3-017"]
def cells (m : Msg) : List Step :=
  when_ (m.firstAfterReestablishment && m.fullConfig) [.radioConfiguration] ++
  when_ m.dedicated [.radioResource] ++ when_ m.scellRelease [.scellRelease] ++
  when_ m.scellAddMod [.scellAddMod]

@[req "REQ-36331-5.3.5.3-018" "REQ-36331-5.3.5.3-019" "REQ-36331-5.3.5.3-020"
  "REQ-36331-5.3.5.3-021"]
def groups (m : Msg) : List Step :=
  when_ m.groupRelease [.scellGroupRelease] ++ when_ m.groupAddMod [.scellGroupAddMod] ++
  when_ (m.scgConfiguration || m.splitDrbWithPdcpConfig && m.dedicated && m.drbToAddMod)
    [.scgReconfiguration] ++
  when_ (m.nrConfigRelease || m.endcReleaseAndAdd) [.mrDcRelease]

@[req "REQ-36331-5.3.5.3-022" "REQ-36331-5.3.5.3-023" "REQ-36331-5.3.5.3-024"
  "REQ-36331-5.3.5.3-025"]
def nr (m : Msg) : List Step :=
  when_ m.skCounter [.keyUpdate] ++ when_ m.nrSecondary [.nrReconfiguration] ++
  when_ m.bearer1 [.radioBearer1] ++ when_ m.bearer2 [.radioBearer2]

@[req "REQ-36331-5.3.5.3-026" "REQ-36331-5.3.5.3-027" "REQ-36331-5.3.5.3-028"
  "REQ-36331-5.3.5.3-029"]
def broadcast (m : Msg) : List Step :=
  when_ m.firstAfterReestablishment [.resumeBearers] ++ when_ m.sib1 [.sib1] ++
  when_ m.sib2 [.sib2] ++ when_ m.sib31 [.sib31]

@[req "REQ-36331-5.3.5.3-031" "REQ-36331-5.3.5.3-032" "REQ-36331-5.3.5.3-033"]
def measurement (m : Msg) : List Step :=
  when_ m.nas [.forwardNas] ++ when_ m.measConfig [.measConfig] ++ [.autonomousRemoval] ++
  when_ m.otherConfig [.otherConfig]

@[req "REQ-36331-5.3.5.3-034" "REQ-36331-5.3.5.3-035" "REQ-36331-5.3.5.3-036"
  "REQ-36331-5.3.5.3-037"]
def sidelinks (m : Msg) : List Step :=
  when_ m.obtainLocation [.attemptLocation] ++
  when_ (m.slDiscConfig || m.slCommConfig) [.sidelink] ++
  when_ m.v2x [.v2xSidelink] ++ when_ m.nrSidelink [.nrSidelink]

@[req "REQ-36331-5.3.5.3-038" "REQ-36331-5.3.5.3-039" "REQ-36331-5.3.5.3-040"
  "REQ-36331-5.3.5.3-041"]
def offload (m : Msg) : List Step :=
  when_ m.wlanOffload [.wlanOffload] ++ when_ m.rclwi [.wlanSteering] ++
  when_ m.lwa [.lwa] ++ when_ m.lwip [.lwip]

@[req "REQ-36331-5.3.5.3-042" "REQ-36331-5.3.5.3-043"]
def tail (m : Msg) : List Step :=
  when_ (m.atSetup && m.noUlGapsNeeded) [.stopUlGaps] ++ when_ m.condReconfig [.conditional]

def steps (m : Msg) : List Step :=
  cells m ++ groups m ++ nr m ++ broadcast m ++ measurement m ++ sidelinks m ++ offload m ++ tail m

theorem autonomous_removal_always (m : Msg) : .autonomousRemoval ∈ steps m := by
  simp [steps, measurement]

/-! ## The complete message -/

structure Complete where
  perCcGaps : Bool
  numFreqEffective : Bool
  numFreqReduced : Bool
  scgResponse : Bool
  condId : Option Nat
  deriving Repr, DecidableEq

structure Held where
  gapRequested : Bool
  reducedPerformance : Bool
  nrSecondary : Bool
  selectedCond : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.5.3-044" "REQ-36331-5.3.5.3-045" "REQ-36331-5.3.5.3-046"
  "REQ-36331-5.3.5.3-047"]
def complete (h : Held) : Complete :=
  ⟨h.gapRequested, h.gapRequested, h.reducedPerformance, h.nrSecondary,
    if h.nrSecondary then h.selectedCond else none⟩

/-- How the message is sent. -/
inductive Transfer
  | embeddedNr
  | srb1
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.5.3-050"]
def transfer (neDc : Bool) : Transfer := if neDc then .embeddedNr else .srb1

/-- What the UE does when it cannot comply with a reconfiguration, after it has
kept the previous configuration (clause 5.3.5.5). -/
inductive ComplianceFailure
  /-- In NE-DC, re-establishment of TS 38.331. -/
  | nrReestablishment
  /-- Leave `RRC_CONNECTED` with release cause 'other'. -/
  | leaveOther
  | reestablish
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.5.5-004" "REQ-36331-5.3.5.5-005"]
def onCannotComply (neDc securityActivated : Bool) : ComplianceFailure :=
  if neDc then .nrReestablishment
  else if !securityActivated then .leaveOther else .reestablish

end FiveGLean.TS36331.ReconfigSteps
