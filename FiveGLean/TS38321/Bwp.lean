/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaProcedure

/-!
# TS 38.321 clauses 5.15 and 5.16: bandwidth part and SUL operation

In plain words: a cell can offer several bandwidth parts (BWPs); the UE
works on one active downlink BWP and one active uplink BWP at a time. The
network switches them by PDCCH or RRC, and a timer (`bwp-InactivityTimer`)
brings the UE back to a default BWP when no scheduling has been seen for a
while. The MAC entity also switches BWP by itself when it starts a Random
Access procedure on a BWP that has no PRACH occasions. A dormant BWP (SCells
only) is a BWP on which the UE does almost nothing.

The entity is a `TimedMachine` (docs/LTS.md); one tick is 1 ms. It has one
timer, `bwp-InactivityTimer`, for the active DL BWP of one Serving Cell. A
Random Access procedure that this entity stops or starts is signalled by the
outputs `stopRandomAccess` and `initiateRandomAccess`.

Main theorems:

* `expiry_switches_to_default`: expiry of `bwp-InactivityTimer` switches the
  active DL BWP to `defaultDownlinkBWP-Id` when configured.
* `expiry_switches_to_initial`: else to the initial DL BWP (the RedCap one
  where it applies).
* `behavior_dormant_silent` and `behavior_inactive_silent`: on a dormant or
  deactivated BWP, no PDCCH monitoring and no DL-SCH reception, and no uplink
  transmission at all on a deactivated one.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- BWP identity (`bwp-Id`). -/
abbrev BwpId := Nat

/-- RRC configuration of the BWPs of one Serving Cell, as far as clause 5.15
uses it. -/
structure BwpConfig where
  defaultDl : Option BwpId := none
  initialDl : BwpId := 0
  initialDlRedCap : Option BwpId := none
  initialUl : BwpId := 0
  initialUlRedCap : Option BwpId := none
  dormant : Option BwpId := none
  /-- `bwp-InactivityTimer` in ms; `none` when not configured. -/
  inactivityTimer : Option Nat := none
  /-- The UE is a RedCap or eRedCap UE. -/
  redCap : Bool := false
  isSpCell : Bool := true
  /-- The BWPs configured for the Serving Cell (`bwp-Id`s). -/
  bwps : List BwpId := []
  deriving Repr, Inhabited

/-- A Serving Cell may be configured with one or multiple BWPs, at most `maxBwp`
(clause 12 of TS 38.213); the dormant BWP of an SCell, when configured with
`dormantBWP-Id`, is one of them. -/
@[req "REQ-38321-5.15.1-001" "REQ-38321-5.15.1-002"]
def BwpConfig.wellFormed (c : BwpConfig) (maxBwp : Nat) : Bool :=
  decide (c.bwps.length ≤ maxBwp) && (c.dormant.all fun d => decide (d ∈ c.bwps))

/-- The timer of the entity. -/
inductive BwpTimer where
  | bwpInactivityTimer
  deriving Repr, DecidableEq, Inhabited

instance : Enum BwpTimer where
  all := [.bwpInactivityTimer]
  complete t := by cases t; simp
  nodup := by simp

/-- The initial DL BWP to which the UE returns when no default is configured:
`initialDownlinkBWP-RedCap` for an (e)RedCap UE when configured, else
`initialDownlinkBWP`. -/
def BwpConfig.fallbackDl (c : BwpConfig) : BwpId :=
  if c.redCap then c.initialDlRedCap.getD c.initialDl else c.initialDl

/-- The DL BWP the UE goes back to on expiry of `bwp-InactivityTimer`
(clause 5.15). -/
@[req "REQ-38321-5.15.1-057" "REQ-38321-5.15.1-058" "REQ-38321-5.15.1-059"]
def BwpConfig.expiryTarget (c : BwpConfig) : BwpId :=
  match c.defaultDl with
  | some d => d
  | none => c.fallbackDl

/-- Whether `bwp-InactivityTimer` applies when `b` is the active DL BWP: the
active BWP is neither the default one (or the initial one when there is no
default; for an (e)RedCap UE the RedCap initial one when configured) nor the
dormant one (clause 5.15). -/
def BwpConfig.timerApplies (c : BwpConfig) (b : BwpId) : Bool :=
  match c.defaultDl with
  | some d => b != d && c.dormant != some b
  | none =>
    if !c.redCap then b != c.initialDl && c.dormant != some b
    else match c.initialDlRedCap with
      | none => b != c.initialDl
      | some r => b != r

/-- State of the entity. -/
structure BwpState where
  activeDl : BwpId := 0
  activeUl : BwpId := 0
  /-- A Random Access procedure associated with this Serving Cell is
  ongoing. -/
  raOngoing : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Reasons for restarting `bwp-InactivityTimer` (clause 5.15). -/
inductive BwpActivity where
  /-- PDCCH for C-RNTI / CS-RNTI (or G-RNTI / G-CS-RNTI for multicast)
  indicating a downlink assignment or an uplink grant, on or for the active
  BWP. -/
  | pdcchAssignmentOrGrant
  /-- A MAC PDU transmitted in a configured uplink grant without LBT failure. -/
  | configuredUlTx
  /-- A MAC PDU received in a configured downlink assignment. -/
  | configuredDlRx
  deriving Repr, DecidableEq

/-- Inputs. -/
inductive BwpInput where
  /-- Activity of the kinds above. `raCompletedByThisPdcch`: the ongoing
  Random Access procedure completed upon reception of this PDCCH addressed to
  the C-RNTI. -/
  | activity (kind : BwpActivity) (raCompletedByThisPdcch : Bool)
  /-- PDCCH for BWP switching to DL BWP `target`. `raCompletedByCRnti`: it is
  the PDCCH addressed to the C-RNTI that completes the ongoing Random Access
  procedure. `switchDuringRa`: implementation decision when a Random Access
  procedure is ongoing (the specification leaves it to the UE). -/
  | pdcchSwitch (target : BwpId) (raCompletedByCRnti : Bool) (switchDuringRa : Bool)
  /-- RRC (re-)configuration for BWP switching. -/
  | rrcSwitch (dl ul : BwpId)
  /-- Random Access initiated on the Serving Cell, after carrier selection.
  `prachConfigured`: PRACH occasions are configured for the active UL BWP. -/
  | raInitiated (prachConfigured : Bool)
  | raFinished
  /-- The Serving Cell is activated: first active BWPs apply. -/
  | cellActivated (firstDl firstUl : BwpId) (dormantFirst : Bool)
  deriving Repr, DecidableEq

/-- Outputs. -/
inductive BwpOutput where
  | switchDl (id : BwpId)
  | switchUl (id : BwpId)
  | cancelConsistentLbtFailure
  | stopRandomAccess
  | initiateRandomAccess
  | stopSpCellInactivityTimer
  | startedInactivity
  /-- Clear any configured downlink assignment and any configured uplink grant
  Type 2: of a deactivated BWP (`some id`) or of the whole SCell when the active
  DL BWP becomes dormant (`none`). -/
  | clearConfiguredAssignmentAndType2Grant (bwp : Option BwpId)
  /-- Suspend any configured uplink grant Type 1 (same scope as above). -/
  | suspendCgType1 (bwp : Option BwpId)
  deriving Repr, DecidableEq

/-- Result of a step. -/
abbrev BwpStep := BwpState × List (TimerCmd BwpTimer) × List BwpOutput

/-- Start or restart `bwp-InactivityTimer` when it is configured. -/
def restartTimer (cfg : BwpConfig) : List (TimerCmd BwpTimer) :=
  match cfg.inactivityTimer with
  | some v => [.start .bwpInactivityTimer v]
  | none => []

/-- Timer commands after switching to DL BWP `b`: stop `bwp-InactivityTimer`
when `b` is the dormant BWP (clause 5.15.1), restart it if it applies there. -/
@[req "REQ-38321-5.15.1-016"]
def restartIfApplies (cfg : BwpConfig) (b : BwpId) : List (TimerCmd BwpTimer) :=
  if cfg.dormant == some b then [.stop .bwpInactivityTimer]
  else if cfg.timerApplies b then restartTimer cfg else []

/-- Effects of deactivating a BWP when switching away from it (clause 5.15.1):
clear its configured downlink assignment and Type 2 grants, suspend its Type 1
grants. -/
@[req "REQ-38321-5.15.1-037" "REQ-38321-5.15.1-038"]
def deactivationEffects (old : BwpId) : List BwpOutput :=
  [.clearConfiguredAssignmentAndType2Grant (some old), .suspendCgType1 (some old)]

/-- Effects of the active DL BWP becoming the dormant BWP of the SCell. -/
@[req "REQ-38321-5.15.1-026" "REQ-38321-5.15.1-027"]
def dormantEntryEffects : List BwpOutput :=
  [.clearConfiguredAssignmentAndType2Grant none, .suspendCgType1 none]

/-- Switch of the active DL BWP from `old` to `target`: deactivation effects of
the old BWP and, when the target is the dormant BWP, the dormant entry
effects. -/
def dlSwitchEffects (cfg : BwpConfig) (old target : BwpId) : List BwpOutput :=
  if old == target then []
  else deactivationEffects old ++ (if cfg.dormant == some target then dormantEntryEffects else [])

/-- Switch of the active UL BWP from `old` to `target`. -/
def ulSwitchEffects (old target : BwpId) : List BwpOutput :=
  if old == target then [] else deactivationEffects old

/-- Handler of the entity. -/
@[req "REQ-38321-5.15.1-040" "REQ-38321-5.15.1-041" "REQ-38321-5.15.1-042"
  "REQ-38321-5.15.1-043" "REQ-38321-5.15.1-044" "REQ-38321-5.15.1-045"
  "REQ-38321-5.15.1-046" "REQ-38321-5.15.1-047" "REQ-38321-5.15.1-048"
  "REQ-38321-5.15.1-049" "REQ-38321-5.15.1-050" "REQ-38321-5.15.1-051"
  "REQ-38321-5.15.1-052" "REQ-38321-5.15.1-053" "REQ-38321-5.15.1-054"
  "REQ-38321-5.15.1-055" "REQ-38321-5.15.1-056"]
def bwpHandle (cfg : BwpConfig) (_ctx : TCtx BwpTimer) (s : BwpState) :
    TEvent BwpInput BwpTimer → BwpStep
  | .input (.activity _ raCompleted) =>
    if cfg.timerApplies s.activeDl && (!s.raOngoing || raCompleted) then
      (s, restartTimer cfg, [])
    else (s, [], [])
  | .input (.pdcchSwitch target raCompletedByCRnti switchDuringRa) =>
    if !s.raOngoing || raCompletedByCRnti then
      ({ s with activeDl := target, raOngoing := s.raOngoing && !raCompletedByCRnti },
       restartIfApplies cfg target,
       [.cancelConsistentLbtFailure, .switchDl target] ++ dlSwitchEffects cfg s.activeDl target)
    else if switchDuringRa then
      ({ s with activeDl := target, raOngoing := false }, restartIfApplies cfg target,
       [.stopRandomAccess, .switchDl target] ++ dlSwitchEffects cfg s.activeDl target ++
         [.initiateRandomAccess])
    else (s, [], [])
  | .input (.rrcSwitch dl ul) =>
    ({ s with activeDl := dl, activeUl := ul, raOngoing := false },
     -- No sentence of clause 5.15.1 starts or restarts the timer on an RRC
     -- switch; it is stopped only when the new DL BWP is the dormant one.
     if cfg.dormant == some dl then [.stop .bwpInactivityTimer] else [],
     (if s.raOngoing then [BwpOutput.stopRandomAccess] else []) ++
       [.cancelConsistentLbtFailure, .switchDl dl, .switchUl ul] ++
       dlSwitchEffects cfg s.activeDl dl ++ ulSwitchEffects s.activeUl ul ++
       (if s.raOngoing then [.initiateRandomAccess] else []))
  | .input (.raInitiated prachConfigured) =>
    let ulTarget := if cfg.redCap then cfg.initialUlRedCap.getD cfg.initialUl else cfg.initialUl
    let dlTarget := cfg.fallbackDl
    let s1 : BwpState :=
      if !prachConfigured then
        { s with activeUl := ulTarget, activeDl := if cfg.isSpCell then dlTarget else s.activeDl,
                 raOngoing := true }
      else if cfg.isSpCell && s.activeDl != s.activeUl then
        { s with activeDl := s.activeUl, raOngoing := true }
      else { s with raOngoing := true }
    (s1, [.stop .bwpInactivityTimer],
     (if !prachConfigured then
        [BwpOutput.switchUl ulTarget] ++ ulSwitchEffects s.activeUl ulTarget ++
          (if cfg.isSpCell then [.switchDl dlTarget] ++ dlSwitchEffects cfg s.activeDl dlTarget
           else [])
      else if cfg.isSpCell && s.activeDl != s.activeUl then
        [.switchDl s.activeUl] ++ dlSwitchEffects cfg s.activeDl s.activeUl
      else []) ++
     (if cfg.isSpCell then [] else [.stopSpCellInactivityTimer]))
  | .input .raFinished => ({ s with raOngoing := false }, [], [])
  | .input (.cellActivated firstDl firstUl dormantFirst) =>
    ({ s with activeDl := firstDl, activeUl := firstUl },
     if dormantFirst then [.stop .bwpInactivityTimer] else [],
     [.switchDl firstDl, .switchUl firstUl] ++ (if dormantFirst then dormantEntryEffects else []))
  | .expiry .bwpInactivityTimer =>
    ({ s with activeDl := cfg.expiryTarget }, [],
     [.switchDl cfg.expiryTarget] ++ dlSwitchEffects cfg s.activeDl cfg.expiryTarget)

/-- The BWP entity as a timed machine. -/
def bwpMachine (cfg : BwpConfig) : TimedMachine BwpState BwpInput BwpOutput BwpTimer where
  init := {}
  handle := bwpHandle cfg

/-! ## Properties of the inactivity timer -/

/-- Expiry of `bwp-InactivityTimer` switches to `defaultDownlinkBWP-Id` when it
is configured. -/
theorem expiry_switches_to_default (cfg : BwpConfig) (ctx : TCtx BwpTimer) (s : BwpState)
    (d : BwpId) (h : cfg.defaultDl = some d) :
    (bwpHandle cfg ctx s (.expiry .bwpInactivityTimer)).1.activeDl = d ∧
    BwpOutput.switchDl d ∈ (bwpHandle cfg ctx s (.expiry .bwpInactivityTimer)).2.2 := by
  simp [bwpHandle, BwpConfig.expiryTarget, h]

/-- ... else to the initial DL BWP (the RedCap one for an (e)RedCap UE when
configured). -/
theorem expiry_switches_to_initial (cfg : BwpConfig) (ctx : TCtx BwpTimer) (s : BwpState)
    (h : cfg.defaultDl = none) :
    (bwpHandle cfg ctx s (.expiry .bwpInactivityTimer)).1.activeDl = cfg.fallbackDl := by
  simp [bwpHandle, BwpConfig.expiryTarget, h]

/-- After the expiry the timer no longer applies (the active BWP is the
default or initial one), so it is not restarted by itself, provided the
dormant BWP is not the target. -/
theorem expiry_timer_not_applicable (cfg : BwpConfig) (d : BwpId) (h : cfg.defaultDl = some d) :
    cfg.timerApplies cfg.expiryTarget = false := by
  simp [BwpConfig.timerApplies, BwpConfig.expiryTarget, h]

/-- A PDCCH scheduling activity restarts the timer when it applies and no
Random Access procedure interferes. -/
theorem activity_restarts (cfg : BwpConfig) (ctx : TCtx BwpTimer) (s : BwpState) (v : Nat)
    (k : BwpActivity) (hv : cfg.inactivityTimer = some v) (ha : cfg.timerApplies s.activeDl = true)
    (hr : s.raOngoing = false) :
    TimerCmd.start BwpTimer.bwpInactivityTimer v ∈
      (bwpHandle cfg ctx s (.input (.activity k false))).2.1 := by
  simp [bwpHandle, restartTimer, hv, ha, hr]

/-! ## What the MAC entity does on a BWP (clause 5.15) -/

/-- State of a BWP of an activated Serving Cell. -/
inductive BwpStatus where
  | active
  | dormant
  | inactive
  deriving Repr, DecidableEq

/-- What the MAC entity does on a BWP. -/
structure BwpBehavior where
  ulSch : Bool
  rach : Bool
  pdcch : Bool
  pucch : Bool
  /-- CSI reporting other than aperiodic CSI and mode-A UE-initiated CSI. -/
  csi : Bool
  /-- Aperiodic CSI and mode-A UE-initiated CSI reporting. -/
  csiAperiodic : Bool
  srs : Bool
  dlSch : Bool
  /-- CSI logging for the BWP, if configured. -/
  csiLogging : Bool := false
  /-- (Re-)initialization of the suspended configured uplink grants Type 1 on the
  BWP. -/
  cgType1Reinit : Bool := false
  /-- With `lbt-FailureRecoveryConfig` configured: `lbt-FailureDetectionTimer` is stopped,
  if running (clause 5.15.1, REQ-38321-5.15.1-013). -/
  lbtTimerStopped : Bool := false
  /-- With `lbt-FailureRecoveryConfig` configured: `LBT_COUNTER` is set to 0
  (REQ-38321-5.15.1-014). -/
  lbtCounterReset : Bool := false
  /-- With `lbt-FailureRecoveryConfig` configured: LBT failure indications are monitored
  (clause 5.21.2). -/
  lbtMonitoring : Bool := false
  /-- PDCCH monitoring for scheduling multiple cells (`MC-DCI-SetOfCells`). -/
  mcDciPdcch : Bool := false
  deriving Repr, DecidableEq

/-- Behaviour of the MAC entity on a BWP: all channels on an active BWP; on a
dormant BWP none of PDCCH, DL-SCH, UL-SCH, RACH, PUCCH, SRS, and CSI reporting
except aperiodic and mode-A UE-initiated CSI; none on an inactive one
(clause 5.15). `rachConfigured`:
PRACH occasions are configured on the BWP; `pucchConfigured`, `srsConfigured`:
the corresponding configuration exists. -/
@[req "REQ-38321-5.15.1-003" "REQ-38321-5.15.1-004" "REQ-38321-5.15.1-005"
  "REQ-38321-5.15.1-006" "REQ-38321-5.15.1-007" "REQ-38321-5.15.1-008"
  "REQ-38321-5.15.1-010" "REQ-38321-5.15.1-011" "REQ-38321-5.15.1-017"
  "REQ-38321-5.15.1-018" "REQ-38321-5.15.1-019"
  "REQ-38321-5.15.1-020" "REQ-38321-5.15.1-022" "REQ-38321-5.15.1-023" "REQ-38321-5.15.1-024"
  "REQ-38321-5.15.1-025" "REQ-38321-5.15.1-029" "REQ-38321-5.15.1-030"
  "REQ-38321-5.15.1-031" "REQ-38321-5.15.1-032" "REQ-38321-5.15.1-033"
  "REQ-38321-5.15.1-035" "REQ-38321-5.15.1-036" "REQ-38321-5.15.1-009"
  "REQ-38321-5.15.1-012" "REQ-38321-5.15.1-013" "REQ-38321-5.15.1-014"
  "REQ-38321-5.15.1-015" "REQ-38321-5.15.1-021" "REQ-38321-5.15.1-028"
  "REQ-38321-5.15.1-034"]
def bwpBehavior (st : BwpStatus) (rachConfigured pucchConfigured srsConfigured : Bool)
    (csiLoggingConfigured lbtRecoveryConfigured : Bool := false) :
    BwpBehavior :=
  match st with
  | .active =>
    { ulSch := true, rach := rachConfigured, pdcch := true, pucch := pucchConfigured,
      csi := true, csiAperiodic := true, srs := srsConfigured, dlSch := true,
      csiLogging := csiLoggingConfigured, cgType1Reinit := true,
      lbtTimerStopped := lbtRecoveryConfigured, lbtCounterReset := lbtRecoveryConfigured,
      lbtMonitoring := lbtRecoveryConfigured, mcDciPdcch := true }
  | .dormant =>
    { ulSch := false, rach := false, pdcch := false, pucch := false, csi := true,
      csiAperiodic := false, srs := false, dlSch := false }
  | .inactive =>
    { ulSch := false, rach := false, pdcch := false, pucch := false, csi := false,
      csiAperiodic := false, srs := false, dlSch := false }

/-- A UE Initiated Report Indication on PUCCH for a mode-B UE-initiated CSI report is not
transmitted when all the configured grants Type 1 indicated in the `CSI-ReportConfig`
are configured on deactivated BWPs (or on the PSCell of a deactivated SCG); `deact`
tells for each such grant whether it is. -/
@[req "REQ-38321-5.15.1-039"]
def uiReportIndicationAllowed (deact : List Bool) : Bool := deact.isEmpty || !(deact.all id)

theorem uiReportIndication_blocked (deact : List Bool) (h : deact ≠ []) (hall : ∀ b ∈ deact, b = true) :
    uiReportIndicationAllowed deact = false := by
  simp [uiReportIndicationAllowed]
  exact ⟨h, by simpa using hall⟩

/-- Random Access of an (e)RedCap UE in RRC_IDLE or RRC_INACTIVE (clause 5.15.1): the
BWP used for the Random Access procedure (not for a SIB1 request) and the DL BWP on
which the PDCCH is monitored. `siRequestExplicitSul`: initiated for SI request with the
Random Access resources explicitly provided by RRC and the selected carrier is SUL. -/
@[req "REQ-38321-5.15.1-060" "REQ-38321-5.15.1-061" "REQ-38321-5.15.1-062"
  "REQ-38321-5.15.1-063" "REQ-38321-5.15.1-064" "REQ-38321-5.15.1-065"]
def redCapIdleRaBwps (initialUl initialDl : BwpId) (initialUlRedCap initialDlRedCap : Option BwpId)
    (sib1Request siRequestExplicitSul : Bool) : Option (BwpId × BwpId) :=
  if sib1Request then none
  else
    some (initialUlRedCap.getD initialUl,
          match initialDlRedCap with
          | some r => if siRequestExplicitSul then initialDl else r
          | none => initialDl)

theorem behavior_dormant_silent (r p s : Bool) :
    let b := bwpBehavior .dormant r p s
    b.pdcch = false ∧ b.dlSch = false ∧ b.ulSch = false := by simp [bwpBehavior]

theorem behavior_inactive_silent (r p s : Bool) :
    let b := bwpBehavior .inactive r p s
    b.pdcch = false ∧ b.dlSch = false ∧ b.ulSch = false ∧ b.rach = false ∧ b.pucch = false ∧
      b.srs = false := by simp [bwpBehavior]

/-- On a dormant BWP CSI is reported except the aperiodic and mode-A
UE-initiated one. -/
theorem behavior_dormant_csi (r p s : Bool) :
    (bwpBehavior .dormant r p s).csi = true ∧ (bwpBehavior .dormant r p s).csiAperiodic = false := by
  simp [bwpBehavior]

/-! ## SUL operation (clause 5.16) -/

/-- A UL grant indicating an SUL switch is ignored while a Random Access
procedure is ongoing (clause 5.16). Returns whether the grant is ignored. -/
@[req "REQ-38321-5.16-001"]
def sulSwitchGrantIgnored (raOngoing indicatesSulSwitch : Bool) : Bool :=
  raOngoing && indicatesSulSwitch

theorem sulSwitchGrantIgnored_of_ra (b : Bool) (h : b = true) :
    sulSwitchGrantIgnored true b = true := by simp [sulSwitchGrantIgnored, h]

end FiveGLean.TS38321
