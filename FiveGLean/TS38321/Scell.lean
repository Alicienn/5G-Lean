/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Bwp
import FiveGLean.TS38321.Cg

/-!
# TS 38.321 clause 5.9: activation and deactivation of SCells

In plain words: an SCell is configured deactivated unless RRC says
otherwise. The network activates or deactivates it with a MAC CE; it is also
deactivated when its `sCellDeactivationTimer` runs out, and the SCells of a
deactivated SCG are deactivated with it. An activated SCell restarts its
timer whenever it is used. A deactivated SCell does no transmission or
monitoring, flushes its HARQ buffers and clears its grants.

One entity per SCell; a `TimedMachine` (docs/LTS.md), one tick is 1 ms, with
the timer `sCellDeactivationTimer`. The actions of the specification that
concern other entities are outputs.

Main theorems:

* `deactivate_actions`: every deactivation (MAC CE, timer expiry, SCG
  deactivation) flushes the HARQ buffers, stops both timers and aborts a
  Random Access procedure on the SCell.
* `activated_inv`: the deactivation timer only runs while the SCell is
  activated (checked as a one-step property of the handler).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- The timer of an SCell entity. -/
inductive ScellTimer where
  | sCellDeactivationTimer
  deriving Repr, DecidableEq, Inhabited

instance : Enum ScellTimer where
  all := [.sCellDeactivationTimer]
  complete t := by cases t; simp
  nodup := by simp

/-- RRC configuration of an SCell. -/
structure ScellConfig where
  /-- `sCellDeactivationTimer` in ms; `none` when not configured (always for
  the SCell with PUCCH). -/
  deactivationTimer : Option Nat := none
  /-- `firstActiveDownlinkBWP-Id` is the dormant BWP. -/
  firstBwpDormant : Bool := false
  /-- CSI logging is configured for the SCell. -/
  csiLogging : Bool := false
  /-- PUCCH is configured on the SCell. -/
  pucchConfigured : Bool := false
  deriving Repr, Inhabited

/-- Inputs of the SCell entity. -/
inductive ScellInput where
  /-- `sCellState` set to activated at SCell configuration. -/
  | configuredActivated
  /-- SCell Activation/Deactivation MAC CE or Enhanced one: `activate` for this
  SCell; `trs`: a TRS is indicated (Enhanced CE only). -/
  | macCe (activate : Bool) (enhanced : Bool) (trs : Bool)
  /-- The SCG associated with the SCell is deactivated. -/
  | scgDeactivated
  /-- PDCCH on the SCell, or on the Serving Cell scheduling it, indicates an uplink grant or a
  downlink assignment for the SCell. -/
  | pdcchIndicatesGrantOrAssignment
  /-- A MAC PDU is transmitted in a configured uplink grant; `lbtFailureIndication`: an LBT
  failure indication is received from lower layers. -/
  | macPduTransmittedInConfiguredGrant (lbtFailureIndication : Bool)
  /-- A MAC PDU is received in a configured downlink assignment. -/
  | macPduReceivedInConfiguredAssignment
  /-- Measurement reporting for fast unknown SCell activation is configured. -/
  | fastActivationReporting (b : Bool)
  /-- The active DL BWP of the SCell is (`true`) or is not the dormant BWP,
  indicated by the BWP entity after a BWP switch. -/
  | activeDlBwpDormant (b : Bool)
  deriving Repr, DecidableEq

/-- Outputs. -/
inductive ScellOutput where
  | indicateTrs
  /-- SRS transmissions on the SCell. -/
  | srsTransmissions
  /-- CSI reporting for the SCell. -/
  | csiReporting
  /-- PDCCH monitoring on the SCell. -/
  | pdcchMonitoringOnScell
  /-- PDCCH monitoring for the SCell. -/
  | pdcchMonitoringForScell
  /-- PUCCH transmissions on the SCell. -/
  | pucchTransmissions
  /-- CSI logging for the SCell (part of normal SCell operation, if configured). -/
  | csiLogging
  | stopBwpInactivityTimer
  | activateFirstBwps
  | reinitSuspendedCgType1
  | triggerPhr
  | deactivateScell
  | deactivateBwps
  | clearConfiguredAssignmentsAndType2Grants
  | clearSemiPersistentCsiPusch
  | suspendCgType1
  | flushHarq
  | cancelConsistentLbtFailure
  | abortRandomAccess
  | indicateActivationToUpperLayers
  deriving Repr, DecidableEq

/-- State of an SCell entity. -/
structure ScellState where
  activated : Bool := false
  fastReporting : Bool := false
  /-- The active DL BWP is the dormant BWP (set on activation from
  `firstActiveDownlinkBWP-Id`, then by `activeDlBwpDormant`). -/
  dlDormant : Bool := false
  deriving Repr, DecidableEq, Inhabited

abbrev ScellStep := ScellState × List (TimerCmd ScellTimer) × List ScellOutput

/-- Actions on deactivation (clause 5.9). -/
def deactivate (s : ScellState) : ScellStep :=
  ({ s with activated := false }, [.stop .sCellDeactivationTimer],
   [.deactivateScell, .stopBwpInactivityTimer, .deactivateBwps,
    .clearConfiguredAssignmentsAndType2Grants, .clearSemiPersistentCsiPusch, .suspendCgType1,
    .flushHarq, .cancelConsistentLbtFailure, .abortRandomAccess])

/-- The parts of normal SCell operation on an activated SCell: SRS transmissions, CSI reporting
and PDCCH monitoring on and for the SCell. -/
def scellNormalOperation : List ScellOutput :=
  [.srsTransmissions, .csiReporting, .pdcchMonitoringOnScell, .pdcchMonitoringForScell]

/-- Normal operation includes PUCCH transmissions on the SCell, if configured. -/
def scellPucchOperation (cfg : ScellConfig) : List ScellOutput :=
  if cfg.pucchConfigured then [.pucchTransmissions] else []

/-- CSI is logged for an SCell only when it is activated and CSI logging is configured. -/
@[req "REQ-38321-5.9-027"]
def scellCsiLogging (activated csiLoggingConfigured : Bool) : Bool :=
  activated && csiLoggingConfigured

/-- Whether the PDCCH is monitored for scheduling multiple cells of a set of
`MC-DCI-SetOfCells`: not when a deactivated SCell is a scheduled cell of the set
(`scheduledInSet`) with the search space for multi-cell DCI of the same
`searchSpaceId` as in the serving cell that configures the set
(`sameSearchSpaceId`). -/
@[req "REQ-38321-5.9-033"]
def scellMonitorsMultiCellDci (activated scheduledInSet sameSearchSpaceId : Bool) : Bool :=
  activated || !(scheduledInSet && sameSearchSpaceId)

/-- Actions on activation (clause 5.9). `wasDeactivated`: the SCell was
deactivated before; `trs`: a TRS is indicated; `viaMacCe`: the activation is by
an (Enhanced) SCell Activation/Deactivation MAC CE (not by `sCellState` at
configuration). The BWP activation and normal operation are done only when the
SCell was deactivated before (or is activated at configuration); the
`sCellDeactivationTimer` restart, the (re-)initialization of the configured
grants Type 1 and the PHR trigger are done at every activation as long as the
active DL BWP is not the dormant BWP. The activation indication to upper layers
is given only for a MAC CE that activates a deactivated SCell. -/
@[req "REQ-38321-5.9-010" "REQ-38321-5.9-011" "REQ-38321-5.9-014" "REQ-38321-5.9-006"]
def activate (cfg : ScellConfig) (s : ScellState) (wasDeactivated trs viaMacCe : Bool) :
    ScellStep :=
  let timer : List (TimerCmd ScellTimer) :=
    match cfg.deactivationTimer with
    | some v => [.start .sCellDeactivationTimer v]
    | none => []
  let dormant := if wasDeactivated then cfg.firstBwpDormant else s.dlDormant
  ({ s with activated := true, dlDormant := dormant }, timer,
   (if wasDeactivated && trs then [ScellOutput.indicateTrs] else []) ++
   (if wasDeactivated then
      (if cfg.firstBwpDormant then [ScellOutput.stopBwpInactivityTimer]
       else scellNormalOperation ++ scellPucchOperation cfg ++
         (if cfg.csiLogging then [ScellOutput.csiLogging] else [])) ++
      [.activateFirstBwps]
    else []) ++
   (if dormant then [] else [.reinitSuspendedCgType1, .triggerPhr]) ++
   (if viaMacCe && wasDeactivated && s.fastReporting then [.indicateActivationToUpperLayers]
    else []))

/-- On an SCell activation, the suspended configured uplink grants of configured grant Type 1 of
SCell `cell` are (re-)initialized from their stored configuration, with the first symbol and the
recurrence of clause 5.8.2 (`type1Init`), provided the activation asks for it: the active DL BWP is
not the dormant BWP (`activate`). -/
@[req "REQ-38321-5.9-013"]
def scellReinitCgType1 (p : FrameParams) (cfg : ScellConfig) (s : ScellState)
    (wasDeactivated trs viaMacCe : Bool) (cell : Nat) (stored : List StoredType1Grant) :
    List (Nat × Nat) :=
  if ScellOutput.reinitSuspendedCgType1 ∈ (activate cfg s wasDeactivated trs viaMacCe).2.2 then
    (stored.filter fun g => g.servingCell == cell).map fun g => type1Init p g.grant
  else []

/-- Restart of `sCellDeactivationTimer`, for an activated SCell that has one. -/
def restartDeactivationTimer (cfg : ScellConfig) (s : ScellState) :
    List (TimerCmd ScellTimer) :=
  match s.activated, cfg.deactivationTimer with
  | true, some v => [.start .sCellDeactivationTimer v]
  | _, _ => []

/-- The handler. -/
@[req "REQ-38321-5.9-024" "REQ-38321-5.9-035"]
def scellHandle (cfg : ScellConfig) (_ctx : TCtx ScellTimer) (s : ScellState) :
    TEvent ScellInput ScellTimer → ScellStep
  | .input .configuredActivated => activate cfg s true false false
  | .input (.macCe true _ trs) => activate cfg s (!s.activated) trs true
  | .input (.macCe false _ _) => if s.activated then deactivate s else (s, [], [])
  | .input .scgDeactivated => if s.activated then deactivate s else (s, [], [])
  | .input .pdcchIndicatesGrantOrAssignment => (s, restartDeactivationTimer cfg s, [])
  | .input (.macPduTransmittedInConfiguredGrant lbtFailureIndication) =>
    (s, if lbtFailureIndication then [] else restartDeactivationTimer cfg s, [])
  | .input .macPduReceivedInConfiguredAssignment => (s, restartDeactivationTimer cfg s, [])
  | .input (.fastActivationReporting b) => ({ s with fastReporting := b }, [], [])
  | .input (.activeDlBwpDormant b) => ({ s with dlDormant := b }, [], [])
  | .expiry .sCellDeactivationTimer =>
    if s.activated then deactivate s else (s, [], [])

/-- Whether the PDCCH is monitored for an SCell, that is for the grants and assignments of the
SCell, possibly on another scheduling cell: the scheduling cell may monitor its PDCCH
(`schedulingCellMonitors`), and nothing is monitored for a deactivated SCell (clause 5.9). -/
@[req "REQ-38321-5.9-031"]
def scellMonitorsPdcchForScell (s : ScellState) (schedulingCellMonitors : Bool) : Bool :=
  s.activated && schedulingCellMonitors

/-- What the MAC entity does on an SCell (clause 5.9): nothing but the
configured behaviour of the active BWP when activated; when deactivated no SRS,
CSI reporting or logging, UL-SCH, RACH, PDCCH monitoring (on and for the
SCell, including multi-cell DCI) or PUCCH. -/
@[req "REQ-38321-5.9-025" "REQ-38321-5.9-026" "REQ-38321-5.9-028" "REQ-38321-5.9-029"
  "REQ-38321-5.9-030" "REQ-38321-5.9-032"]
def scellBehavior (activated : Bool) (b : BwpBehavior) : BwpBehavior :=
  if activated then b
  else { ulSch := false, rach := false, pdcch := false, pucch := false, csi := false,
         csiAperiodic := false, srs := false, dlSch := false }

theorem scellBehavior_deactivated (b : BwpBehavior) :
    (scellBehavior false b).pdcch = false ∧ (scellBehavior false b).ulSch = false ∧
      (scellBehavior false b).dlSch = false := by simp [scellBehavior]

/-- The HARQ feedback for a MAC PDU containing an (Enhanced) SCell
Activation/Deactivation MAC CE is not impacted by the interruptions of the PCell, PSCell
and PUCCH SCell due to SCell activation/deactivation (TS 38.133). Whether a feedback
that is not protected by this sentence is impacted is decided by TS 38.133, not by this
clause: `harqFeedbackImpactedByScellInterruption` is that decision (an input). Returns whether the feedback is
impacted. -/
@[req "REQ-38321-5.9-036"]
def harqFeedbackSuppressedByInterruption
    (macPduContainsScellActDeactCe harqFeedbackImpactedByScellInterruption : Bool) : Bool :=
  !macPduContainsScellActDeactCe && harqFeedbackImpactedByScellInterruption

theorem scellCe_feedback_not_suppressed (i : Bool) :
    harqFeedbackSuppressedByInterruption true i = false := by
  simp [harqFeedbackSuppressedByInterruption]

/-- The SCell entity as a timed machine. -/
def scellMachine (cfg : ScellConfig) : TimedMachine ScellState ScellInput ScellOutput ScellTimer
    where
  init := {}
  handle := scellHandle cfg

/-- Every deactivation flushes the HARQ buffers, stops the timer and aborts the
Random Access procedure on the SCell. -/
theorem deactivate_actions (s : ScellState) :
    ScellOutput.flushHarq ∈ (deactivate s).2.2 ∧ ScellOutput.abortRandomAccess ∈ (deactivate s).2.2 ∧
    TimerCmd.stop ScellTimer.sCellDeactivationTimer ∈ (deactivate s).2.1 ∧
    (deactivate s).1.activated = false := by
  simp [deactivate]

/-- A deactivation MAC CE, a deactivated SCG or the expiry of the timer deactivates an
activated SCell, stops both timers and deactivates its BWPs (clause 5.9). -/
@[req "REQ-38321-5.9-015" "REQ-38321-5.9-016" "REQ-38321-5.9-017" "REQ-38321-5.9-018"]
theorem deactivation_timers (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (ev : TEvent ScellInput ScellTimer)
    (ht : (∃ e t, ev = .input (.macCe false e t)) ∨ ev = .input .scgDeactivated ∨
      ev = .expiry .sCellDeactivationTimer)
    (ha : s.activated = true) :
    ScellOutput.deactivateScell ∈ (scellHandle cfg ctx s ev).2.2 ∧
      TimerCmd.stop ScellTimer.sCellDeactivationTimer ∈ (scellHandle cfg ctx s ev).2.1 ∧
      ScellOutput.stopBwpInactivityTimer ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.deactivateBwps ∈ (scellHandle cfg ctx s ev).2.2 := by
  have h : scellHandle cfg ctx s ev = deactivate s := by
    rcases ht with ⟨e, t, rfl⟩ | rfl | rfl <;> simp [scellHandle, ha]
  rw [h]
  simp [deactivate]

/-- The same deactivation clears the configured assignments, Type 2 grants and
semi-persistent CSI resource and suspends Type 1 grants (clause 5.9). -/
@[req "REQ-38321-5.9-019" "REQ-38321-5.9-020" "REQ-38321-5.9-021"]
theorem deactivation_grants (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (ev : TEvent ScellInput ScellTimer)
    (ht : (∃ e t, ev = .input (.macCe false e t)) ∨ ev = .input .scgDeactivated ∨
      ev = .expiry .sCellDeactivationTimer)
    (ha : s.activated = true) :
    ScellOutput.clearConfiguredAssignmentsAndType2Grants ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.clearSemiPersistentCsiPusch ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.suspendCgType1 ∈ (scellHandle cfg ctx s ev).2.2 := by
  have h : scellHandle cfg ctx s ev = deactivate s := by
    rcases ht with ⟨e, t, rfl⟩ | rfl | rfl <;> simp [scellHandle, ha]
  rw [h]
  simp [deactivate]

/-- The same deactivation flushes the HARQ buffers and cancels consistent LBT failures
(clause 5.9). -/
@[req "REQ-38321-5.9-022" "REQ-38321-5.9-023"]
theorem deactivation_buffers (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (ev : TEvent ScellInput ScellTimer)
    (ht : (∃ e t, ev = .input (.macCe false e t)) ∨ ev = .input .scgDeactivated ∨
      ev = .expiry .sCellDeactivationTimer)
    (ha : s.activated = true) :
    ScellOutput.flushHarq ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.cancelConsistentLbtFailure ∈ (scellHandle cfg ctx s ev).2.2 := by
  have h : scellHandle cfg ctx s ev = deactivate s := by
    rcases ht with ⟨e, t, rfl⟩ | rfl | rfl <;> simp [scellHandle, ha]
  rw [h]
  simp [deactivate]

/-- An SCell that is activated at configuration, or activated by a MAC CE while
deactivated, with a non-dormant first downlink BWP, applies SRS, CSI reporting and
PDCCH monitoring on and for the SCell (clause 5.9). -/
@[req "REQ-38321-5.9-004" "REQ-38321-5.9-005" "REQ-38321-5.9-007" "REQ-38321-5.9-008"]
theorem activation_normalOperation (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (ev : TEvent ScellInput ScellTimer)
    (ht : ev = .input .configuredActivated ∨
      ((∃ e t, ev = .input (.macCe true e t)) ∧ s.activated = false))
    (hd : cfg.firstBwpDormant = false) :
    ScellOutput.srsTransmissions ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.csiReporting ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.pdcchMonitoringOnScell ∈ (scellHandle cfg ctx s ev).2.2 ∧
      ScellOutput.pdcchMonitoringForScell ∈ (scellHandle cfg ctx s ev).2.2 := by
  have h : ∃ t m, scellHandle cfg ctx s ev = activate cfg s true t m := by
    rcases ht with rfl | ⟨⟨e, t, rfl⟩, ha⟩
    · exact ⟨false, false, rfl⟩
    · exact ⟨t, true, by simp [scellHandle, ha]⟩
  obtain ⟨t, m, h⟩ := h
  rw [h]
  simp [activate, hd, scellNormalOperation, scellPucchOperation]

/-- The same activation applies PUCCH transmissions on the SCell, if configured
(clause 5.9). -/
@[req "REQ-38321-5.9-009"]
theorem activation_pucch (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (ev : TEvent ScellInput ScellTimer)
    (ht : ev = .input .configuredActivated ∨
      ((∃ e t, ev = .input (.macCe true e t)) ∧ s.activated = false))
    (hd : cfg.firstBwpDormant = false)
    (hp : cfg.pucchConfigured = true) :
    ScellOutput.pucchTransmissions ∈ (scellHandle cfg ctx s ev).2.2 := by
  have h : ∃ t m, scellHandle cfg ctx s ev = activate cfg s true t m := by
    rcases ht with rfl | ⟨⟨e, t, rfl⟩, ha⟩
    · exact ⟨false, false, rfl⟩
    · exact ⟨t, true, by simp [scellHandle, ha]⟩
  obtain ⟨t, m, h⟩ := h
  rw [h]
  simp [activate, hd, scellNormalOperation, scellPucchOperation, hp]

/-- The timer expiry of an activated SCell deactivates it. -/
theorem expiry_deactivates (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (h : s.activated = true) :
    (scellHandle cfg ctx s (.expiry .sCellDeactivationTimer)).1.activated = false := by
  simp [scellHandle, h, deactivate]

/-- A deactivation MAC CE for an activated SCell deactivates it. -/
theorem macCe_deactivates (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState) (e t : Bool)
    (h : s.activated = true) :
    (scellHandle cfg ctx s (.input (.macCe false e t))).1.activated = false := by
  simp [scellHandle, h, deactivate]

/-- Activation sets the state to activated. -/
theorem macCe_activates (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState) (e t : Bool) :
    (scellHandle cfg ctx s (.input (.macCe true e t))).1.activated = true := by
  simp [scellHandle, activate]

/-- A grant or assignment indicated for a deactivated SCell does not start the timer. -/
theorem activity_inactive (cfg : ScellConfig) (ctx : TCtx ScellTimer) (s : ScellState)
    (h : s.activated = false) :
    (scellHandle cfg ctx s (.input .pdcchIndicatesGrantOrAssignment)).2.1 = [] := by
  simp [scellHandle, restartDeactivationTimer, h]

end FiveGLean.TS38321
