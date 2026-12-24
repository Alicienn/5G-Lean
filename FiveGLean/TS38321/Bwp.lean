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

/-- A Serving Cell is configured with one or multiple BWPs, at most `maxBwp`
(clause 12 of TS 38.213); a dormant BWP, configured with `dormantBWP-Id`, exists only
for an SCell and is one of them. -/
@[req "REQ-38321-5.15.1-001" "REQ-38321-5.15.1-002"]
def BwpConfig.wellFormed (c : BwpConfig) (maxBwp : Nat) : Bool :=
  decide (1 ≤ c.bwps.length) && decide (c.bwps.length ≤ maxBwp)
    && (c.dormant.all fun d => !c.isSpCell && decide (d ∈ c.bwps))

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
  /-- A MAC PDU transmitted in a configured uplink grant; `lbtFailed`: an LBT failure
  indication was received from lower layers. -/
  | configuredUlTx (lbtFailed : Bool := false)
  /-- A MAC PDU received in a configured downlink assignment. -/
  | configuredDlRx
  deriving Repr, DecidableEq

/-- What a PDCCH for BWP switching switches: a downlink assignment switches the DL BWP, an
uplink grant switches the UL BWP, and for unpaired spectrum the DL and UL BWPs are paired and
switch together (clause 5.15.1). -/
inductive BwpSwitchDir where
  | downlink
  | uplink
  | paired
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
      (dir : BwpSwitchDir := .downlink)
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

/-- When a BWP is deactivated, or the Serving Cell is the PSCell of a deactivated SCG:
clear its configured downlink assignment and Type 2 grants, suspend its Type 1 grants
(clause 5.15.1). -/
@[req "REQ-38321-5.15.1-037" "REQ-38321-5.15.1-038"]
def deactivationEffects (deactivated pscellOfDeactivatedScg : Bool) (old : BwpId) :
    List BwpOutput :=
  if deactivated || pscellOfDeactivatedScg then
    [.clearConfiguredAssignmentAndType2Grant (some old), .suspendCgType1 (some old)]
  else []

/-- When the active DL BWP of the SCell is the dormant BWP: clear the configured
downlink assignment and Type 2 grants of the SCell and suspend its Type 1 grants. -/
@[req "REQ-38321-5.15.1-026" "REQ-38321-5.15.1-027"]
def dormantEntryEffects (isDormant : Bool) : List BwpOutput :=
  if isDormant then [.clearConfiguredAssignmentAndType2Grant none, .suspendCgType1 none]
  else []

/-- Switch of the active DL BWP from `old` to `target`: deactivation effects of
the old BWP and, when the target is the dormant BWP, the dormant entry
effects. -/
def dlSwitchEffects (cfg : BwpConfig) (old target : BwpId) : List BwpOutput :=
  if old == target then []
  else deactivationEffects true false old ++ dormantEntryEffects (cfg.dormant == some target)

/-- Switch of the active UL BWP from `old` to `target`. -/
def ulSwitchEffects (old target : BwpId) : List BwpOutput :=
  if old == target then [] else deactivationEffects true false old

/-- The UL BWP to switch to upon Random Access initiation (5.15.1): when PRACH
occasions are not configured for the active UL BWP, `initialUplinkBWP-RedCap` for an
(e)RedCap UE when configured, else `initialUplinkBWP`; otherwise no switch. -/
def bwpRaInitUlTarget (cfg : BwpConfig) (prachConfigured : Bool) : Option BwpId :=
  if !prachConfigured then
    some (if cfg.redCap then cfg.initialUlRedCap.getD cfg.initialUl else cfg.initialUl)
  else none

/-- The DL BWP to switch to upon Random Access initiation (5.15.1), on the SpCell only:
when PRACH occasions are not configured, the (RedCap) initial DL BWP; otherwise, when
the active DL BWP does not have the `bwp-Id` of the active UL BWP, the DL BWP with that
`bwp-Id`. -/
def bwpRaInitDlTarget (cfg : BwpConfig) (s : BwpState) (prachConfigured : Bool) :
    Option BwpId :=
  if !cfg.isSpCell then none
  else if !prachConfigured then some cfg.fallbackDl
  else if s.activeDl != s.activeUl then some s.activeUl
  else none

/-- Stop `bwp-InactivityTimer` of this Serving Cell and, for an SCell, also
signal stopping the SpCell's `bwp-InactivityTimer` (5.15.1). -/
def bwpRaInitStopTimers (cfg : BwpConfig) : List (TimerCmd BwpTimer) × List BwpOutput :=
  ([.stop .bwpInactivityTimer], if cfg.isSpCell then [] else [.stopSpCellInactivityTimer])

/-- Handle Random Access initiation on a Serving Cell after carrier selection (5.15.1). -/
def bwpRaInitStep (cfg : BwpConfig) (s : BwpState) (prachConfigured : Bool) : BwpStep :=
  let ulTarget := bwpRaInitUlTarget cfg prachConfigured
  let dlTarget := bwpRaInitDlTarget cfg s prachConfigured
  let s1 : BwpState :=
    { s with activeUl := ulTarget.getD s.activeUl, activeDl := dlTarget.getD s.activeDl,
             raOngoing := true }
  let (tcmds, scellOut) := bwpRaInitStopTimers cfg
  (s1, tcmds,
   (match ulTarget with
    | some u => [BwpOutput.switchUl u] ++ ulSwitchEffects s.activeUl u
    | none => []) ++
   (match dlTarget with
    | some d => [.switchDl d] ++ dlSwitchEffects cfg s.activeDl d
    | none => []) ++ scellOut)

/-- Switch to the BWP indicated by a PDCCH: the DL BWP, the UL BWP, or both. -/
def bwpSwitchTo (cfg : BwpConfig) (s : BwpState) (dir : BwpSwitchDir) (target : BwpId) :
    BwpStep :=
  let dlOut := BwpOutput.switchDl target :: dlSwitchEffects cfg s.activeDl target
  let ulOut := BwpOutput.switchUl target :: ulSwitchEffects s.activeUl target
  match dir with
  | .downlink => ({ s with activeDl := target }, restartIfApplies cfg target, dlOut)
  | .uplink => ({ s with activeUl := target }, [], ulOut)
  | .paired =>
    ({ s with activeDl := target, activeUl := target }, restartIfApplies cfg target,
     dlOut ++ ulOut)

/-- Handle a PDCCH for BWP switching when no RA procedure interferes or when
this PDCCH addressed to C-RNTI completes the ongoing RA procedure (5.15.1). -/
def bwpPdcchSwitchNormal (cfg : BwpConfig) (s : BwpState) (target : BwpId)
    (raCompletedByCRnti : Bool) (dir : BwpSwitchDir) : BwpStep :=
  let (s', tmr, out) := bwpSwitchTo cfg s dir target
  ({ s' with raOngoing := s.raOngoing && !raCompletedByCRnti }, tmr,
   .cancelConsistentLbtFailure :: out)

/-- Handle a PDCCH for BWP switching (5.15.1): without an ongoing Random Access
procedure, or when this PDCCH completes it, cancel any triggered consistent LBT failure
and switch; during a procedure the UE chooses, and switching stops and re-initiates it. -/
def bwpPdcchSwitchStep (cfg : BwpConfig) (s : BwpState) (target : BwpId)
    (raCompletedByCRnti switchDuringRa : Bool) (dir : BwpSwitchDir := .downlink) : BwpStep :=
  if !s.raOngoing || raCompletedByCRnti then
    bwpPdcchSwitchNormal cfg s target raCompletedByCRnti dir
  else if switchDuringRa then
    let (s', tmr, out) := bwpSwitchTo cfg s dir target
    ({ s' with raOngoing := false }, tmr,
     .stopRandomAccess :: out ++ [.initiateRandomAccess])
  else (s, [], [])

/-- Handle RRC (re-)configuration for BWP switching, stopping and re-initiating
any ongoing RA procedure and cancelling consistent LBT failure (5.15.1). -/
def bwpRrcSwitchStep (cfg : BwpConfig) (s : BwpState) (dl ul : BwpId) : BwpStep :=
  ({ s with activeDl := dl, activeUl := ul, raOngoing := false },
   -- No sentence of clause 5.15.1 starts or restarts the timer on an RRC
   -- switch; it is stopped only when the new DL BWP is the dormant one.
   if cfg.dormant == some dl then [.stop .bwpInactivityTimer] else [],
   (if s.raOngoing then [BwpOutput.stopRandomAccess] else []) ++
     [.cancelConsistentLbtFailure, .switchDl dl, .switchUl ul] ++
     dlSwitchEffects cfg s.activeDl dl ++ ulSwitchEffects s.activeUl ul ++
     (if s.raOngoing then [.initiateRandomAccess] else []))

/-- Start or restart `bwp-InactivityTimer` on scheduling activity when it applies to the
active DL BWP and no Random Access procedure is ongoing (or this PDCCH completes it); a
transmission on a configured grant counts only without LBT failure indication
(5.15.1). -/
@[req "REQ-38321-5.15.1-056"]
def bwpActivityStep (cfg : BwpConfig) (s : BwpState) (kind : BwpActivity)
    (raCompleted : Bool) : BwpStep :=
  if kind != .configuredUlTx true && cfg.timerApplies s.activeDl
      && (!s.raOngoing || raCompleted) then
    (s, restartTimer cfg, [])
  else (s, [], [])

/-- On expiry of `bwp-InactivityTimer`: switch to `defaultDownlinkBWP-Id` when
configured, else to `initialDownlinkBWP-RedCap` for an (e)RedCap UE when configured,
else to `initialDownlinkBWP` (5.15.1). -/
def bwpExpiryStep (cfg : BwpConfig) (s : BwpState) : BwpStep :=
  ({ s with activeDl := cfg.expiryTarget }, [],
   [.switchDl cfg.expiryTarget] ++ dlSwitchEffects cfg s.activeDl cfg.expiryTarget)

/-- Handler of the entity. -/
def bwpHandle (cfg : BwpConfig) (_ctx : TCtx BwpTimer) (s : BwpState) :
    TEvent BwpInput BwpTimer → BwpStep
  | .input (.activity kind raCompleted) => bwpActivityStep cfg s kind raCompleted
  | .input (.pdcchSwitch target raCompletedByCRnti switchDuringRa dir) =>
    bwpPdcchSwitchStep cfg s target raCompletedByCRnti switchDuringRa dir
  | .input (.rrcSwitch dl ul) => bwpRrcSwitchStep cfg s dl ul
  | .input (.raInitiated prachConfigured) => bwpRaInitStep cfg s prachConfigured
  | .input .raFinished => ({ s with raOngoing := false }, [], [])
  | .input (.cellActivated firstDl firstUl dormantFirst) =>
    ({ s with activeDl := firstDl, activeUl := firstUl },
     if dormantFirst then [.stop .bwpInactivityTimer] else [],
     [.switchDl firstDl, .switchUl firstUl] ++ dormantEntryEffects dormantFirst)
  | .expiry .bwpInactivityTimer => bwpExpiryStep cfg s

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
  simp [bwpHandle, bwpExpiryStep, BwpConfig.expiryTarget, h]

/-- ... else to the initial DL BWP (the RedCap one for an (e)RedCap UE when
configured). -/
theorem expiry_switches_to_initial (cfg : BwpConfig) (ctx : TCtx BwpTimer) (s : BwpState)
    (h : cfg.defaultDl = none) :
    (bwpHandle cfg ctx s (.expiry .bwpInactivityTimer)).1.activeDl = cfg.fallbackDl := by
  simp [bwpHandle, bwpExpiryStep, BwpConfig.expiryTarget, h]

/-- `bwp-InactivityTimer` applies to the active DL BWP and expires: the DL BWP is switched
to `defaultDownlinkBWP-Id` when configured, else to `initialDownlinkBWP-RedCap` for an
(e)RedCap UE when configured, else to `initialDownlinkBWP`. -/
@[req "REQ-38321-5.15.1-057" "REQ-38321-5.15.1-058" "REQ-38321-5.15.1-059"]
theorem expiry_switches_when_applicable (cfg : BwpConfig) (ctx : TCtx BwpTimer) (s : BwpState)
    (_h : cfg.timerApplies s.activeDl = true) :
    let r := bwpHandle cfg ctx s (.expiry .bwpInactivityTimer)
    (∀ d, cfg.defaultDl = some d → r.1.activeDl = d) ∧
      (cfg.defaultDl = none → cfg.redCap = true → ∀ b, cfg.initialDlRedCap = some b →
        r.1.activeDl = b) ∧
      (cfg.defaultDl = none → cfg.redCap = false ∨ cfg.initialDlRedCap = none →
        r.1.activeDl = cfg.initialDl) := by
  refine ⟨fun d hd => ?_, fun hd hr b hb => ?_, fun hd hr => ?_⟩
  · simp [bwpHandle, bwpExpiryStep, BwpConfig.expiryTarget, hd]
  · simp [bwpHandle, bwpExpiryStep, BwpConfig.expiryTarget, BwpConfig.fallbackDl, hd, hr, hb]
  · rcases hr with hr | hr <;>
      simp [bwpHandle, bwpExpiryStep, BwpConfig.expiryTarget, BwpConfig.fallbackDl, hd, hr]

/-- After the expiry the timer no longer applies (the active BWP is the
default or initial one), so it is not restarted by itself, provided the
dormant BWP is not the target. -/
theorem expiry_timer_not_applicable (cfg : BwpConfig) (d : BwpId) (h : cfg.defaultDl = some d) :
    cfg.timerApplies cfg.expiryTarget = false := by
  simp [BwpConfig.timerApplies, BwpConfig.expiryTarget, h]

/-- A PDCCH scheduling activity restarts the timer when it applies and no
Random Access procedure interferes. -/
theorem activity_restarts (cfg : BwpConfig) (ctx : TCtx BwpTimer) (s : BwpState) (v : Nat)
    (k : BwpActivity) (hk : k ≠ .configuredUlTx true) (hv : cfg.inactivityTimer = some v)
    (ha : cfg.timerApplies s.activeDl = true) (hr : s.raOngoing = false) :
    TimerCmd.start BwpTimer.bwpInactivityTimer v ∈
      (bwpHandle cfg ctx s (.input (.activity k false))).2.1 := by
  simp [bwpHandle, bwpActivityStep, restartTimer, hk, hv, ha, hr]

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

/-- The conditions on a BWP of an activated Serving Cell that clause 5.15.1 tests. -/
structure BwpCond where
  /-- The BWP is deactivated. -/
  deactivated : Bool := false
  /-- The active DL BWP of the Serving Cell is the dormant BWP. -/
  dormant : Bool := false
  pscellOfDeactivatedScg : Bool := false
  deriving Repr, DecidableEq

/-- Activated, the active DL BWP is not the dormant one and the Serving Cell is not the
PSCell of a deactivated SCG. -/
def BwpCond.isActive (c : BwpCond) : Bool :=
  !c.deactivated && !c.dormant && !c.pscellOfDeactivatedScg

/-- Activated (and not the PSCell of a deactivated SCG) with the dormant BWP as active DL
BWP. -/
def BwpCond.isDormant (c : BwpCond) : Bool :=
  !c.deactivated && c.dormant && !c.pscellOfDeactivatedScg

/-- The MAC entity transmits on UL-SCH on the BWP: only when active. -/
def bwpUlSch (c : BwpCond) : Bool := c.isActive

/-- The MAC entity transmits on RACH: when active and PRACH occasions are configured. -/
@[req "REQ-38321-5.15.1-005" "REQ-38321-5.15.1-024" "REQ-38321-5.15.1-030"]
def bwpRach (c : BwpCond) (prachConfigured : Bool) : Bool := c.isActive && prachConfigured

/-- The MAC entity transmits PUCCH: when active and PUCCH is configured. -/
@[req "REQ-38321-5.15.1-007" "REQ-38321-5.15.1-025" "REQ-38321-5.15.1-032"]
def bwpPucch (c : BwpCond) (pucchConfigured : Bool) : Bool := c.isActive && pucchConfigured

/-- The MAC entity monitors the PDCCH on or for the BWP: only when active. -/
def bwpPdcch (c : BwpCond) : Bool := c.isActive

/-- The MAC entity receives DL-SCH on the BWP: only when active. -/
def bwpDlSch (c : BwpCond) : Bool := c.isActive

/-- CSI reporting: everything when active; on a dormant BWP everything except aperiodic
CSI and mode-A UE-initiated CSI; nothing when inactive. -/
@[req "REQ-38321-5.15.1-008" "REQ-38321-5.15.1-033"]
def bwpCsiReport (c : BwpCond) (aperiodicOrModeAUeInitiated : Bool) : Bool :=
  c.isActive || (c.isDormant && !aperiodicOrModeAUeInitiated)

/-- Whether CSI is reported on the BWP and whether it is reported for the BWP. -/
structure BwpCsiReportingScope where
  onTheBwp : Bool
  forTheBwp : Bool
  deriving Repr, DecidableEq

/-- CSI reporting on the BWP and CSI reporting for the BWP. A CSI report is carried on the
BWP only when the BWP is active, so a dormant BWP carries none, while CSI other than
aperiodic and mode-A UE-initiated CSI is still reported for it. -/
@[req "REQ-38321-5.15.1-020"]
def bwpCsiReporting (c : BwpCond) (aperiodicOrModeAUeInitiated : Bool) : BwpCsiReportingScope :=
  { onTheBwp := c.isActive, forTheBwp := bwpCsiReport c aperiodicOrModeAUeInitiated }

/-- The MAC entity logs CSI for the BWP: when active and configured. -/
def bwpCsiLogging (c : BwpCond) (configured : Bool) : Bool := c.isActive && configured

/-- The MAC entity transmits SRS: when active and configured. -/
def bwpSrs (c : BwpCond) (configured : Bool) : Bool := c.isActive && configured

/-- Suspended configured uplink grants Type 1 are (re-)initialized on an active BWP. -/
def bwpCgType1Reinit (c : BwpCond) : Bool := c.isActive

/-- Consistent LBT failure actions on a BWP. -/
inductive BwpLbtAction where
  | stopDetectionTimer
  | setCounterToZero
  | monitorIndications
  deriving Repr, DecidableEq

/-- On an active BWP with `lbt-FailureRecoveryConfig`: stop
`lbt-FailureDetectionTimer`, set `LBT_COUNTER` to 0 and monitor LBT failure
indications. -/
def bwpLbtActions (c : BwpCond) (lbtRecoveryConfigured : Bool) : List BwpLbtAction :=
  if c.isActive && lbtRecoveryConfigured then
    [.stopDetectionTimer, .setCounterToZero, .monitorIndications]
  else []

/-- PDCCH monitoring for scheduling multiple cells for a set in `MC-DCI-SetOfCells` that
includes the Serving Cell: not on a dormant BWP when the SCell is configured as a scheduled
cell of the set (`scheduledInSet`) with the search space for multi-cell DCI of the same
`searchSpaceId` as the cell in which the set is configured (`sameSearchSpaceId`). -/
@[req "REQ-38321-5.15.1-028"]
def bwpMonitorsMultiCellDci (c : BwpCond) (scheduledInSet sameSearchSpaceId : Bool) : Bool :=
  !(c.isDormant && scheduledInSet && sameSearchSpaceId)

/-- The conditions of a BWP in one of its three statuses. -/
def bwpCondOf : BwpStatus → BwpCond
  | .active => {}
  | .dormant => { dormant := true }
  | .inactive => { deactivated := true }

/-- Behaviour of the MAC entity on a BWP, channel by channel (clause 5.15.1), under the
conditions the clause tests. `rachConfigured`: PRACH occasions are configured on the BWP;
`pucchConfigured`, `srsConfigured`: the corresponding configuration exists. -/
def bwpBehaviorOfCond (c : BwpCond) (rachConfigured pucchConfigured srsConfigured : Bool)
    (csiLoggingConfigured lbtRecoveryConfigured : Bool := false) :
    BwpBehavior :=
  let lbt := bwpLbtActions c lbtRecoveryConfigured
  { ulSch := bwpUlSch c, rach := bwpRach c rachConfigured, pdcch := bwpPdcch c,
    pucch := bwpPucch c pucchConfigured, csi := bwpCsiReport c false,
    csiAperiodic := bwpCsiReport c true, srs := bwpSrs c srsConfigured, dlSch := bwpDlSch c,
    csiLogging := bwpCsiLogging c csiLoggingConfigured, cgType1Reinit := bwpCgType1Reinit c,
    lbtTimerStopped := lbt.contains .stopDetectionTimer,
    lbtCounterReset := lbt.contains .setCounterToZero,
    lbtMonitoring := lbt.contains .monitorIndications,
    mcDciPdcch := bwpPdcch c && bwpMonitorsMultiCellDci c true true }

/-- Behaviour of the MAC entity on a BWP in one of its three statuses. -/
def bwpBehavior (st : BwpStatus) (rachConfigured pucchConfigured srsConfigured : Bool)
    (csiLoggingConfigured lbtRecoveryConfigured : Bool := false) :
    BwpBehavior :=
  bwpBehaviorOfCond (bwpCondOf st) rachConfigured pucchConfigured srsConfigured
    csiLoggingConfigured lbtRecoveryConfigured

/-- The MAC entity transmits on UL-SCH on the BWP exactly when the BWP is activated, the active
DL BWP is not the dormant one and the Serving Cell is not the PSCell of a deactivated SCG. -/
@[req "REQ-38321-5.15.1-004" "REQ-38321-5.15.1-023" "REQ-38321-5.15.1-029"]
theorem behavior_ulSch_iff_active (c : BwpCond) (r p s l o : Bool) :
    (bwpBehaviorOfCond c r p s l o).ulSch = c.isActive := rfl

/-- The same for the monitoring of the PDCCH on or for the BWP. -/
@[req "REQ-38321-5.15.1-006" "REQ-38321-5.15.1-017" "REQ-38321-5.15.1-018"
  "REQ-38321-5.15.1-031"]
theorem behavior_pdcch_iff_active (c : BwpCond) (r p s l o : Bool) :
    (bwpBehaviorOfCond c r p s l o).pdcch = c.isActive := rfl

/-- The same for the reception of DL-SCH on the BWP. -/
@[req "REQ-38321-5.15.1-011" "REQ-38321-5.15.1-019" "REQ-38321-5.15.1-036"]
theorem behavior_dlSch_iff_active (c : BwpCond) (r p s l o : Bool) :
    (bwpBehaviorOfCond c r p s l o).dlSch = c.isActive := rfl

/-- CSI is logged for the BWP exactly when the BWP is active and CSI logging is configured. -/
@[req "REQ-38321-5.15.1-009" "REQ-38321-5.15.1-021" "REQ-38321-5.15.1-034"]
theorem behavior_csiLogging (c : BwpCond) (r p s csiLoggingConfigured o : Bool) :
    (bwpBehaviorOfCond c r p s csiLoggingConfigured o).csiLogging
      = (c.isActive && csiLoggingConfigured) := rfl

/-- SRS is transmitted on the BWP exactly when the BWP is active and SRS is configured. -/
@[req "REQ-38321-5.15.1-010" "REQ-38321-5.15.1-022" "REQ-38321-5.15.1-035"]
theorem behavior_srs (c : BwpCond) (r p srsConfigured l o : Bool) :
    (bwpBehaviorOfCond c r p srsConfigured l o).srs = (c.isActive && srsConfigured) := rfl

/-- What is transmitted on PUCCH for a `CSI-ReportConfig` of mode-B UE-initiated CSI
reporting. -/
inductive UiReportTransmission where
  | uiReportIndicationOnPucch
  deriving Repr, DecidableEq

/-- For mode-B UE-initiated CSI reporting, no UE Initiated Report Indication on PUCCH is
transmitted when all the configured grants Type 1 indicated in the `CSI-ReportConfig` are
configured on deactivated BWPs (or on the PSCell of a deactivated SCG); the list tells for
each such grant whether it is. -/
@[req "REQ-38321-5.15.1-039"]
def uiReportIndications (modeBUeInitiatedCsiReporting : Bool)
    (type1GrantOnDeactivatedBwpOrScg : List Bool) : List UiReportTransmission :=
  if !modeBUeInitiatedCsiReporting || type1GrantOnDeactivatedBwpOrScg.isEmpty
      || !(type1GrantOnDeactivatedBwpOrScg.all id) then
    [.uiReportIndicationOnPucch]
  else []

theorem uiReportIndication_blocked (deact : List Bool) (h : deact ≠ [])
    (hall : ∀ b ∈ deact, b = true) : uiReportIndications true deact = [] := by
  have hb : deact.all id = true := by simpa using hall
  simp [uiReportIndications, h, hb]

/-- UL BWP of the Random Access procedure of an (e)RedCap UE (`redCap`) in RRC_IDLE or
RRC_INACTIVE (`idleOrInactive`), not for a SIB1 request: `initialUplinkBWP-RedCap` when
configured for the selected carrier, else `initialUplinkBWP` (5.15.1). -/
@[req "REQ-38321-5.15.1-061" "REQ-38321-5.15.1-062"]
def redCapIdleUlBwp (redCap idleOrInactive sib1Request : Bool) (initialUl : BwpId)
    (initialUlRedCap : Option BwpId) : Option BwpId :=
  if redCap && idleOrInactive && !sib1Request then some (initialUlRedCap.getD initialUl) else none

/-- DL BWP on which such a UE monitors the PDCCH: with `initialDownlinkBWP-RedCap`
configured, `initialDownlinkBWP` for an SI request (`siRequest`) whose Random Access
Resources have been explicitly provided by RRC (`explicitSiResources`) on a SUL carrier
(`sulCarrier`), else the RedCap one; without it `initialDownlinkBWP` (5.15.1). -/
@[req "REQ-38321-5.15.1-063" "REQ-38321-5.15.1-064" "REQ-38321-5.15.1-065"]
def redCapIdleDlBwp (redCap idleOrInactive sib1Request : Bool) (initialDl : BwpId)
    (initialDlRedCap : Option BwpId) (siRequest explicitSiResources sulCarrier : Bool) :
    Option BwpId :=
  if redCap && idleOrInactive && !sib1Request then
    some (match initialDlRedCap with
      | some r => if siRequest && explicitSiResources && sulCarrier then initialDl else r
      | none => initialDl)
  else none

/-- The UL and DL BWPs of the Random Access of an (e)RedCap UE in RRC_IDLE or
RRC_INACTIVE (clause 5.15.1). -/
def redCapIdleRaBwps (initialUl initialDl : BwpId) (initialUlRedCap initialDlRedCap : Option BwpId)
    (sib1Request siRequest explicitSiResources sulCarrier : Bool) : Option (BwpId × BwpId) :=
  match redCapIdleUlBwp true true sib1Request initialUl initialUlRedCap,
      redCapIdleDlBwp true true sib1Request initialDl initialDlRedCap siRequest
        explicitSiResources sulCarrier with
  | some u, some d => some (u, d)
  | _, _ => none

theorem behavior_dormant_silent (r p s : Bool) :
    let b := bwpBehavior .dormant r p s
    b.pdcch = false ∧ b.dlSch = false ∧ b.ulSch = false := by
  simp [bwpBehavior, bwpBehaviorOfCond, bwpCondOf, bwpUlSch, bwpPdcch, bwpDlSch, BwpCond.isActive]

theorem behavior_inactive_silent (r p s : Bool) :
    let b := bwpBehavior .inactive r p s
    b.pdcch = false ∧ b.dlSch = false ∧ b.ulSch = false ∧ b.rach = false ∧ b.pucch = false ∧
      b.srs = false := by
  simp [bwpBehavior, bwpBehaviorOfCond, bwpCondOf, bwpUlSch, bwpPdcch, bwpDlSch, bwpRach, bwpPucch, bwpSrs,
    BwpCond.isActive]

/-- On a dormant BWP CSI is reported except the aperiodic and mode-A
UE-initiated one. -/
theorem behavior_dormant_csi (r p s : Bool) :
    (bwpBehavior .dormant r p s).csi = true ∧ (bwpBehavior .dormant r p s).csiAperiodic = false := by
  simp [bwpBehavior, bwpBehaviorOfCond, bwpCondOf, bwpCsiReport, BwpCond.isActive, BwpCond.isDormant]

/-! ## Random Access initiation and BWP switching, as reactions to their events -/

/-- Upon Random Access initiation without PRACH occasions on the active UL BWP, an
(e)RedCap UE configured with `initialUplinkBWP-RedCap` switches its active UL BWP to it. -/
@[req "REQ-38321-5.15.1-041"]
theorem ra_initiated_switches_ul_to_redCap (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (u : BwpId) (hr : cfg.redCap = true) (hu : cfg.initialUlRedCap = some u) :
    let step := bwpHandle cfg ctx s (.input (.raInitiated false))
    step.1.activeUl = u ∧ .switchUl u ∈ step.2.2 := by
  simp [bwpHandle, bwpRaInitStep, bwpRaInitUlTarget, hr, hu]

/-- Otherwise (not an (e)RedCap UE, or no `initialUplinkBWP-RedCap`), it switches to
`initialUplinkBWP`. -/
@[req "REQ-38321-5.15.1-042"]
theorem ra_initiated_switches_ul_to_initial (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (h : cfg.redCap = false ∨ cfg.initialUlRedCap = none) :
    let step := bwpHandle cfg ctx s (.input (.raInitiated false))
    step.1.activeUl = cfg.initialUl ∧ .switchUl cfg.initialUl ∈ step.2.2 := by
  rcases h with h | h <;> simp [bwpHandle, bwpRaInitStep, bwpRaInitUlTarget, h]

/-- On the SpCell without PRACH occasions, an (e)RedCap UE configured with
`initialDownlinkBWP-RedCap` switches its active DL BWP to it. -/
@[req "REQ-38321-5.15.1-043"]
theorem ra_initiated_switches_dl_to_redCap (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (d : BwpId) (hsp : cfg.isSpCell = true) (hr : cfg.redCap = true)
    (hd : cfg.initialDlRedCap = some d) :
    let step := bwpHandle cfg ctx s (.input (.raInitiated false))
    step.1.activeDl = d ∧ .switchDl d ∈ step.2.2 := by
  simp [bwpHandle, bwpRaInitStep, bwpRaInitDlTarget, BwpConfig.fallbackDl, hsp, hr, hd]

/-- Otherwise, on the SpCell, it switches to `initialDownlinkBWP`. -/
@[req "REQ-38321-5.15.1-044"]
theorem ra_initiated_switches_dl_to_initial (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (hsp : cfg.isSpCell = true)
    (h : cfg.redCap = false ∨ cfg.initialDlRedCap = none) :
    let step := bwpHandle cfg ctx s (.input (.raInitiated false))
    step.1.activeDl = cfg.initialDl ∧ .switchDl cfg.initialDl ∈ step.2.2 := by
  rcases h with h | h <;>
    simp [bwpHandle, bwpRaInitStep, bwpRaInitDlTarget, BwpConfig.fallbackDl, hsp, h]

/-- With PRACH occasions configured, on the SpCell, a DL BWP whose `bwp-Id` differs from
that of the active UL BWP is switched to the DL BWP with that `bwp-Id`. -/
@[req "REQ-38321-5.15.1-045"]
theorem ra_initiated_aligns_dl_with_ul (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (hsp : cfg.isSpCell = true) (h : s.activeDl ≠ s.activeUl) :
    let step := bwpHandle cfg ctx s (.input (.raInitiated true))
    step.1.activeDl = s.activeUl ∧ .switchDl s.activeUl ∈ step.2.2 := by
  simp [bwpHandle, bwpRaInitStep, bwpRaInitDlTarget, hsp, h]

/-- Upon Random Access initiation, the `bwp-InactivityTimer` of the Serving Cell is
stopped. -/
@[req "REQ-38321-5.15.1-046"]
theorem ra_initiated_stops_inactivity_timer (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (prachConfigured : Bool) :
    (bwpHandle cfg ctx s (.input (.raInitiated prachConfigured))).2.1 =
      [.stop .bwpInactivityTimer] := by
  simp [bwpHandle, bwpRaInitStep, bwpRaInitStopTimers]

/-- Upon Random Access initiation on an SCell, the SpCell's `bwp-InactivityTimer` is
stopped too. -/
@[req "REQ-38321-5.15.1-047"]
theorem ra_initiated_on_scell_stops_spcell_timer (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (prachConfigured : Bool) (h : cfg.isSpCell = false) :
    .stopSpCellInactivityTimer ∈
      (bwpHandle cfg ctx s (.input (.raInitiated prachConfigured))).2.2 := by
  simp [bwpHandle, bwpRaInitStep, bwpRaInitStopTimers, h]

/-- A PDCCH for BWP switching, without an ongoing Random Access procedure or completing
it with the C-RNTI, cancels any triggered consistent LBT failure. -/
@[req "REQ-38321-5.15.1-050"]
theorem pdcch_switch_cancels_lbt_failure (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (target : BwpId) (raCompletedByCRnti switchDuringRa : Bool)
    (dir : BwpSwitchDir) (h : s.raOngoing = false ∨ raCompletedByCRnti = true) :
    .cancelConsistentLbtFailure ∈ (bwpHandle cfg ctx s
      (.input (.pdcchSwitch target raCompletedByCRnti switchDuringRa dir))).2.2 := by
  rcases h with h | h <;>
    simp [bwpHandle, bwpPdcchSwitchStep, bwpPdcchSwitchNormal, h]

/-- In the same cases, the BWP switching to the BWP indicated by the PDCCH is
performed. -/
@[req "REQ-38321-5.15.1-051"]
theorem pdcch_switch_switches_to_indicated (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (target : BwpId) (raCompletedByCRnti switchDuringRa : Bool)
    (dir : BwpSwitchDir) (h : s.raOngoing = false ∨ raCompletedByCRnti = true) :
    let out := (bwpHandle cfg ctx s
      (.input (.pdcchSwitch target raCompletedByCRnti switchDuringRa dir))).2.2
    (dir ≠ .uplink → .switchDl target ∈ out) ∧ (dir ≠ .downlink → .switchUl target ∈ out) := by
  rcases h with h | h <;> cases dir <;>
    simp [bwpHandle, bwpPdcchSwitchStep, bwpPdcchSwitchNormal, bwpSwitchTo, h]

/-- During a Random Access procedure, a PDCCH for BWP switching that does not complete
it is switched or ignored as the UE decides, whereas the one completing it with the
C-RNTI is always followed. -/
@[req "REQ-38321-5.15.1-052"]
theorem pdcch_switch_during_ra_is_ue_choice (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (target : BwpId) (switchDuringRa : Bool) (h : s.raOngoing = true) :
    (bwpHandle cfg ctx s (.input (.pdcchSwitch target false false .downlink))) = (s, [], []) ∧
    .switchDl target ∈ (bwpHandle cfg ctx s
      (.input (.pdcchSwitch target false true .downlink))).2.2 ∧
    .switchDl target ∈ (bwpHandle cfg ctx s
      (.input (.pdcchSwitch target true switchDuringRa .downlink))).2.2 := by
  simp [bwpHandle, bwpPdcchSwitchStep, bwpPdcchSwitchNormal, bwpSwitchTo, h]

/-- If the UE decides to switch during a Random Access procedure, it stops the procedure,
switches and then initiates a new one; if it ignores the PDCCH, the procedure goes on. -/
@[req "REQ-38321-5.15.1-053"]
theorem pdcch_switch_during_ra_restarts_ra (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (target : BwpId) (dir : BwpSwitchDir) (h : s.raOngoing = true) :
    (bwpHandle cfg ctx s (.input (.pdcchSwitch target false true dir))).2.2 =
      .stopRandomAccess :: (bwpSwitchTo cfg s dir target).2.2 ++ [.initiateRandomAccess] ∧
    bwpHandle cfg ctx s (.input (.pdcchSwitch target false false dir)) = (s, [], []) := by
  simp [bwpHandle, bwpPdcchSwitchStep, h]

/-- An RRC (re-)configuration for BWP switching during a Random Access procedure stops
it, switches, and then initiates a new one. -/
@[req "REQ-38321-5.15.1-054"]
theorem rrc_switch_during_ra_restarts_ra (cfg : BwpConfig) (ctx : TCtx BwpTimer)
    (s : BwpState) (dl ul : BwpId) (h : s.raOngoing = true) :
    (bwpHandle cfg ctx s (.input (.rrcSwitch dl ul))).2.2 =
      .stopRandomAccess :: ([.cancelConsistentLbtFailure, .switchDl dl, .switchUl ul] ++
        dlSwitchEffects cfg s.activeDl dl ++ ulSwitchEffects s.activeUl ul) ++
        [.initiateRandomAccess] := by
  simp [bwpHandle, bwpRrcSwitchStep, h]

/-! ## SUL operation (clause 5.16) -/

/-- What the MAC entity does with a UL grant. -/
inductive UlGrantHandling where
  | processUlGrant
  | ignoreUlGrant
  deriving Repr, DecidableEq

/-- A UL grant indicating an SUL switch is ignored while a Random Access procedure is
ongoing (clause 5.16). -/
@[req "REQ-38321-5.16-001"]
def sulSwitchGrantHandling (raOngoing ulGrantIndicatesSulSwitch : Bool) : UlGrantHandling :=
  if raOngoing && ulGrantIndicatesSulSwitch then .ignoreUlGrant else .processUlGrant

theorem sulSwitchGrantHandling_of_ra :
    sulSwitchGrantHandling true true = .ignoreUlGrant := rfl

end FiveGLean.TS38321
