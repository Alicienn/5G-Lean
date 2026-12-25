/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.29: SCG activation and deactivation

In plain words: a configured Secondary Cell Group (SCG) can be switched off to save power and
switched on again by the network. On activation the MAC entity asks the upper layers for a Random
Access procedure if the PSCell has lost its beam or its timing, restarts the suspended configured
grants of Type 1, resumes the normal SCG operation (SRS, CSI reports, PDCCH monitoring, PUCCH,
RACH) and sets the logical channel token buckets `Bj` to zero. On deactivation it deactivates the
SCells of the group, clears the downlink assignments and Type 2 grants, suspends the Type 1
grants, resets MAC and flushes the HARQ buffers; while deactivated the UE does not transmit SRS,
CSI, UL-SCH, PUCCH or RACH and does not monitor the PDCCH on the PSCell.

Main theorems: `scgStep_activate_ra_iff` (Random Access is requested exactly when the beam
failure counter reached the maximum or the PTAG timer is not running),
`scgStep_deactivate_actions`, `scgPermitted_deactivated`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- The SCG state seen by the MAC entity. -/
structure ScgState where
  active : Bool := true
  deriving Repr, DecidableEq

/-- Inputs: the indication of the upper layers with the facts the activation depends on. -/
inductive ScgInput where
  /-- Upper layers indicate that the SCG is activated. `bfiAtMax`: `BFI_COUNTER >=
  beamFailureInstanceMaxCount` for the PSCell; `ptagTatRunning`: the `timeAlignmentTimer`
  associated with the PTAG is running. -/
  | activated (bfiAtMax ptagTatRunning : Bool)
  | deactivated
  deriving Repr, DecidableEq

/-- Operations of the normal SCG operation (applied on activation, forbidden when deactivated). -/
inductive ScgOp where
  | srs
  | csiReport
  | pdcchMonitoring
  | pucch
  | rach
  | ulSch
  deriving Repr, DecidableEq

inductive ScgAction where
  /-- Indicate to upper layers that a Random Access Procedure (clause 5.1.1) is needed for SCG
  activation. -/
  | indicateRaNeeded
  /-- Activate the SCG according to the timing defined in TS 38.133. -/
  | activateScg
  /-- (Re-)initialize any suspended configured uplink grants of Type 1 of the PSCell according
  to the stored configuration, starting in the symbol given by clause 5.8.2.2. -/
  | reinitCgType1
  /-- Apply normal SCG operation of the operation. -/
  | normalOp (op : ScgOp)
  /-- Initialize `Bj` for each logical channel to zero. -/
  | initBj
  | deactivateScells
  | deactivateScg
  | clearDlAssignmentAndUlType2
  | suspendCgType1
  | resetMac
  | flushHarq
  deriving Repr, DecidableEq

/-- On SCG activation, request a Random Access procedure (clause 5.1.1) when the PSCell beam
failure counter reached the maximum or the PTAG time alignment timer is not running. -/
def scgActivateRaAction (bfiAtMax ptagTatRunning : Bool) : List ScgAction :=
  if bfiAtMax || !ptagTatRunning then [.indicateRaNeeded] else []

/-- SCG activation setup actions: activate the SCG (TS 38.133 timing) and (re-)initialize any
suspended configured uplink grants of Type 1 of the PSCell (clause 5.8.2.2). -/
def scgActivateSetupActions : List ScgAction :=
  [.activateScg, .reinitCgType1]

/-- Normal SCG operation actions for SRS, CSI reporting, PDCCH monitoring and PUCCH on the
PSCell. -/
def scgActivateNormalTxActions : List ScgAction :=
  [.normalOp .srs, .normalOp .csiReport, .normalOp .pdcchMonitoring, .normalOp .pucch]

/-- Normal SCG operation actions for RACH transmission on the PSCell and initializing `Bj` to
zero for each logical channel. -/
def scgActivateRachBjActions : List ScgAction :=
  [.normalOp .rach, .initBj]

/-- First group of SCG deactivation actions: deactivate SCG SCells (clause 5.9), deactivate the
SCG (TS 38.133 timing) and clear configured DL assignments and Type 2 UL grants. -/
def scgDeactivateGroupActions : List ScgAction :=
  [.deactivateScells, .deactivateScg, .clearDlAssignmentAndUlType2]

/-- Second group of SCG deactivation actions: suspend Type 1 configured UL grants, reset MAC
(clause 5.12) and flush all HARQ buffers associated with the PSCell. -/
def scgDeactivateResetActions : List ScgAction :=
  [.suspendCgType1, .resetMac, .flushHarq]

/-- The reaction to the indication of the upper layers (clause 5.29). -/
@[req "REQ-38321-5.29-001" "REQ-38321-5.29-004" "REQ-38321-5.29-005"]
def scgStep (_ : ScgState) : ScgInput → ScgState × List ScgAction
  | .activated bfi tat =>
    ({ active := true },
     scgActivateRaAction bfi tat ++ scgActivateSetupActions ++ scgActivateNormalTxActions ++
     scgActivateRachBjActions)
  | .deactivated =>
    ({ active := false }, scgDeactivateGroupActions ++ scgDeactivateResetActions)

def scgMachine : Machine ScgState ScgInput ScgAction where
  init := {}
  step := scgStep

/-- SRS, CSI reporting, UL-SCH and PUCCH transmissions on the PSCell: none while the SCG is
deactivated. -/
@[req "REQ-38321-5.29-018" "REQ-38321-5.29-019" "REQ-38321-5.29-020" "REQ-38321-5.29-021"]
def scgTransmissions (s : ScgState) : List ScgOp :=
  if s.active then [.srs, .csiReport, .ulSch, .pucch] else []

/-- RACH transmission and PDCCH monitoring on the PSCell: none while the SCG is deactivated. -/
@[req "REQ-38321-5.29-022" "REQ-38321-5.29-023"]
def scgRachAndPdcch (s : ScgState) : List ScgOp :=
  if s.active then [.rach, .pdcchMonitoring] else []

/-- Whether the operation is permitted on the PSCell. -/
def scgPermitted (s : ScgState) (op : ScgOp) : Bool :=
  (scgTransmissions s ++ scgRachAndPdcch s).contains op

theorem scgPermitted_deactivated (s : ScgState) (op : ScgOp) (h : s.active = false) :
    scgPermitted s op = false := by
  simp [scgPermitted, scgTransmissions, scgRachAndPdcch, h]

/-- While the SCG is deactivated, SRS, CSI reporting, UL-SCH and PUCCH are forbidden on the
PSCell. -/
theorem scgPermitted_deactivated_tx (s : ScgState) (h : s.active = false) :
    scgPermitted s .srs = false ∧
    scgPermitted s .csiReport = false ∧
    scgPermitted s .ulSch = false ∧
    scgPermitted s .pucch = false :=
  ⟨scgPermitted_deactivated s _ h, scgPermitted_deactivated s _ h,
    scgPermitted_deactivated s _ h, scgPermitted_deactivated s _ h⟩

/-- While the SCG is deactivated, RACH transmission and PDCCH monitoring are forbidden on the
PSCell. -/
theorem scgPermitted_deactivated_rach_pdcch (s : ScgState) (h : s.active = false) :
    scgPermitted s .rach = false ∧
    scgPermitted s .pdcchMonitoring = false :=
  ⟨scgPermitted_deactivated s _ h, scgPermitted_deactivated s _ h⟩

/-- SCG activation always schedules activation and Type 1 configured grant re-initialization. -/
theorem scgStep_activate_setup (s : ScgState) (b t : Bool) :
    ScgAction.activateScg ∈ (scgStep s (.activated b t)).2 ∧
    ScgAction.reinitCgType1 ∈ (scgStep s (.activated b t)).2 := by
  cases b <;> cases t <;> simp [scgStep, scgActivateRaAction, scgActivateSetupActions,
    scgActivateNormalTxActions, scgActivateRachBjActions]

/-- After the deactivation indication nothing is permitted, whatever the previous state. -/
theorem scgStep_deactivate_none (s : ScgState) (op : ScgOp) :
    scgPermitted (scgStep s .deactivated).1 op = false :=
  scgPermitted_deactivated _ op rfl

theorem scgStep_activate_permits (s : ScgState) (b t : Bool) (op : ScgOp) :
    scgPermitted (scgStep s (.activated b t)).1 op = true := by
  cases op <;> rfl

/-- When upper layers indicate that the SCG is activated, the MAC entity indicates to upper
layers that a Random Access procedure is needed exactly when the beam failure counter of the
PSCell reached the maximum or the PTAG time alignment timer is not running (clause 5.29). -/
@[req "REQ-38321-5.29-003"]
theorem scgStep_activate_ra_iff (s : ScgState) (b t : Bool) :
    ScgAction.indicateRaNeeded ∈ (scgStep s (.activated b t)).2 ↔ (b = true ∨ t = false) := by
  cases b <;> cases t <;> simp [scgStep, scgActivateRaAction, scgActivateSetupActions,
    scgActivateNormalTxActions, scgActivateRachBjActions]

theorem scgStep_deactivate_actions (s : ScgState) :
    (scgStep s .deactivated).2 =
      [.deactivateScells, .deactivateScg, .clearDlAssignmentAndUlType2, .suspendCgType1, .resetMac,
       .flushHarq] := rfl

/-- The activation always applies the normal operation on all five functions and initializes
`Bj`. -/
theorem scgStep_activate_normal (s : ScgState) (b t : Bool) :
    ScgAction.normalOp .srs ∈ (scgStep s (.activated b t)).2 ∧
    ScgAction.normalOp .csiReport ∈ (scgStep s (.activated b t)).2 ∧
    ScgAction.normalOp .pdcchMonitoring ∈ (scgStep s (.activated b t)).2 ∧
    ScgAction.normalOp .pucch ∈ (scgStep s (.activated b t)).2 ∧
    ScgAction.normalOp .rach ∈ (scgStep s (.activated b t)).2 ∧
    ScgAction.initBj ∈ (scgStep s (.activated b t)).2 := by
  cases b <;> cases t <;> simp [scgStep, scgActivateRaAction, scgActivateSetupActions,
    scgActivateNormalTxActions, scgActivateRachBjActions]

/-- When upper layers indicate that the SCG is activated, SRS transmissions, CSI
reporting, PDCCH monitoring and PUCCH transmissions on the PSCell resume (clause 5.29). -/
@[req "REQ-38321-5.29-006" "REQ-38321-5.29-007" "REQ-38321-5.29-008" "REQ-38321-5.29-009"]
theorem scgStep_activate_transmissions (s : ScgState) (b t : Bool) :
    ScgAction.normalOp .srs ∈ (scgStep s (.activated b t)).2 ∧
      ScgAction.normalOp .csiReport ∈ (scgStep s (.activated b t)).2 ∧
      ScgAction.normalOp .pdcchMonitoring ∈ (scgStep s (.activated b t)).2 ∧
      ScgAction.normalOp .pucch ∈ (scgStep s (.activated b t)).2 := by
  cases b <;> cases t <;> simp [scgStep, scgActivateRaAction, scgActivateSetupActions,
    scgActivateNormalTxActions, scgActivateRachBjActions]

/-- The same activation resumes RACH transmissions and initializes `Bj` (clause 5.29). -/
@[req "REQ-38321-5.29-010" "REQ-38321-5.29-011"]
theorem scgStep_activate_rach_bj (s : ScgState) (b t : Bool) :
    ScgAction.normalOp .rach ∈ (scgStep s (.activated b t)).2 ∧
      ScgAction.initBj ∈ (scgStep s (.activated b t)).2 := by
  cases b <;> cases t <;> simp [scgStep, scgActivateRaAction, scgActivateSetupActions,
    scgActivateNormalTxActions, scgActivateRachBjActions]

/-- When upper layers indicate that the SCG is deactivated, its SCells and the SCG are
deactivated and the configured assignments and Type 2 grants of the PSCell cleared
(clause 5.29). -/
@[req "REQ-38321-5.29-012" "REQ-38321-5.29-013" "REQ-38321-5.29-014"]
theorem scgStep_deactivate_group (s : ScgState) :
    ScgAction.deactivateScells ∈ (scgStep s .deactivated).2 ∧
      ScgAction.deactivateScg ∈ (scgStep s .deactivated).2 ∧
      ScgAction.clearDlAssignmentAndUlType2 ∈ (scgStep s .deactivated).2 := by
  simp [scgStep, scgDeactivateGroupActions, scgDeactivateResetActions]

/-- The same deactivation suspends Type 1 grants, resets MAC and flushes the HARQ buffers of
the PSCell (clause 5.29). -/
@[req "REQ-38321-5.29-015" "REQ-38321-5.29-016" "REQ-38321-5.29-017"]
theorem scgStep_deactivate_reset (s : ScgState) :
    ScgAction.suspendCgType1 ∈ (scgStep s .deactivated).2 ∧
      ScgAction.resetMac ∈ (scgStep s .deactivated).2 ∧
      ScgAction.flushHarq ∈ (scgStep s .deactivated).2 := by
  simp [scgStep, scgDeactivateGroupActions, scgDeactivateResetActions]

end FiveGLean.TS38321
