/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 clause 5.4.6: power headroom reporting

In plain words: the gNB needs to know how much transmit power the UE has left
so that it does not schedule more than the UE can send. The UE reports its
power headroom (PHR) when the path loss or the power backoff changed a lot, when
a periodic timer expires, when the function is (re)configured, when a cell or
cell group is activated, or when a multi-path-exposure (MPE) or power class
event occurs. `phr-ProhibitTimer` limits how often the change-driven reports
are sent. When an uplink resource for a new transmission can carry the PHR MAC
CE, the UE picks the CE format from its configuration, fills it with values
obtained from the physical layer, restarts the timers and cancels all
triggered reports.

The numerical values themselves (Type 1/2/3 power headroom, P_CMAX, MPE, DPC)
come from the physical layer and are not computed here; the module decides
when a PHR is triggered, which MAC CE format is generated and which timers
move. Timers count ms.

Theorems: `pathloss_trigger_needs_prohibit_expired`, `generate_cancels_all`,
`generate_restarts_timers`, `first_resource_starts_periodic`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- RRC parameters of the PHR procedure that the decision logic needs. -/
structure PhrConfig where
  /-- `phr-PeriodicTimer` in ticks (none: infinity). -/
  periodicTicks : Option Nat := none
  prohibitTicks : Nat := 1
  mpeProhibitTicks : Nat := 1
  /-- `phr-Tx-PowerFactorChange` in dB. -/
  txPowerFactorChange : Nat := 1
  mpeThreshold : Nat := 0
  multiplePhr : Bool := false
  assumedPusch : Bool := false
  twoPhrMode : Bool := false
  /-- Some serving cell of the entity is configured with `multipanelSchemeSDM/SFN`. -/
  anyMultipanel : Bool := false
  /-- Some serving cell is configured with multiple TRP PUSCH repetition. -/
  anyMtrpRepetition : Bool := false
  mpeReportingFr2 : Bool := false
  mpeReportingFr2R17 : Bool := false
  /-- The UE supports `mTRP-PUSCH-PHR-Type1-Reporting-r17`. -/
  mtrpType1Reporting : Bool := false
  /-- `dpc-Reporting-FR1` is configured. -/
  dpcReportingFr1 : Bool := false
  /-- `phr-Type2OtherCell` is true. -/
  type2OtherCell : Bool := false
  /-- The other MAC entity is an E-UTRA MAC entity. -/
  otherMacEutra : Bool := false
  /-- `phr-ModeOtherCG` is set to `real` by upper layers. -/
  modeOtherCgReal : Bool := false
  deriving Repr

/-- The PHR MAC CE formats (6.1.3.8, 6.1.3.9, 6.1.3.48-51, 6.1.3.78, 6.1.3.79,
6.1.3.81, 6.1.3.82). -/
inductive PhrFormat where
  | single
  | singleAssumedPusch
  | enhancedSingle
  | enhancedSingleMtrp
  | enhancedSingleStx2p
  | multiple
  | multipleAssumedPusch
  | enhancedMultiple
  | enhancedMultipleMtrp
  | enhancedMultipleStx2p
  deriving Repr, DecidableEq

/-- The MAC CE the procedure instructs Multiplexing and Assembly to generate.
`cellMultipanel` / `cellMtrp` tell for the PCell (single entry) whether it is
configured with `multipanelScheme*` / multiple TRP PUSCH repetition. -/
def phrFormat (c : PhrConfig) (cellMultipanel cellMtrp : Bool) : PhrFormat :=
  if c.multiplePhr then
    if c.mpeReportingFr2R17 then .enhancedMultiple
    else if c.twoPhrMode && c.anyMultipanel then .enhancedMultipleStx2p
    else if c.twoPhrMode && c.anyMtrpRepetition then .enhancedMultipleMtrp
    else if c.assumedPusch then .multipleAssumedPusch
    else .multiple
  else
    if c.mpeReportingFr2R17 then .enhancedSingle
    else if c.twoPhrMode && cellMultipanel then .enhancedSingleStx2p
    else if c.twoPhrMode && cellMtrp then .enhancedSingleMtrp
    else if c.assumedPusch then .singleAssumedPusch
    else .single

/-- Timers of the procedure. -/
inductive PhrTimer where
  | periodic
  | prohibit
  | mpeProhibit
  deriving Repr, DecidableEq, Inhabited

instance : Enum PhrTimer where
  all := [.periodic, .prohibit, .mpeProhibit]
  complete t := by cases t <;> simp
  nodup := by decide

/-- State: a PHR is triggered; an MPE P-MPR report is among the triggers; the
first uplink resource since the last MAC reset was already seen. -/
structure PhrState where
  triggered : Bool := false
  mpeTriggered : Bool := false
  seenFirstResource : Bool := false
  /-- Latest path loss change in dB since the last PHR transmission. -/
  pathlossDb : Nat := 0
  /-- Latest required power backoff change in dB since the last PHR transmission, on a cell with
  UL resources or PUCCH. -/
  backoffDb : Nat := 0
  deriving Repr, DecidableEq

/-- The events that trigger a PHR unconditionally (5.4.6, list of events). -/
inductive PhrEvent where
  /-- (Re)configuration of the PHR function, not used to disable it. -/
  | configured
  | scellActivated
  | scgActivated
  | pscellAdded
  | bwpSwitchedFromDormant
  /-- Power class change reporting (`dpc-Reporting-FR1`) triggered. -/
  | dpcReport
  deriving Repr, DecidableEq

/-- Inputs of the procedure. -/
inductive PhrInput where
  | event (e : PhrEvent)
  /-- The path loss changed by `db` dB since the last PHR for some activated serving cell whose
  active DL BWP is not dormant; `ulResources`: the MAC entity has UL resources for a new
  transmission. -/
  | pathlossChange (db : Nat) (ulResources : Bool)
  /-- The required power backoff changed by `db` dB since the last PHR on a
  cell with UL resources or PUCCH. -/
  | powerBackoffChange (db : Nat) (ulResourcesOrPucch : Bool)
  /-- Measured P-MPR for MPE (FR2): the current value, the value before the
  change, and the change in dB since the last PHR. -/
  | mpe (pmpr prevPmpr changeDb : Nat)
  /-- UL resources are allocated for a new transmission; whether they can
  accommodate the PHR MAC CE plus its subheader after LCP, and the format
  parameters of the PCell. -/
  | ulResources (accommodates cellMultipanel cellMtrp : Bool)
  /-- The grant fits all pending data but not the PHR CE, during SDT. -/
  | sdtGrantTooSmall
  | macReset
  deriving Repr

/-- Output: the PHR MAC CE format to generate and transmit. -/
inductive PhrOutput where
  | generate (f : PhrFormat)
  deriving Repr, DecidableEq

/-- The path loss trigger: `phr-ProhibitTimer` is not running (it expires or has expired), the
path loss has changed more than `phr-Tx-PowerFactorChange` dB (`db`, for a pathloss reference of
an activated serving cell whose active DL BWP is not dormant, since the last PHR transmission), and
the MAC entity has UL resources for a new transmission. -/
def phrChangeTrigger (c : PhrConfig) (prohibitRunning : Bool) (db : Nat) (ulResources : Bool) :
    Bool :=
  !prohibitRunning && ulResources && decide (c.txPowerFactorChange < db)

/-- A pathloss reference RS with the state of its Serving Cell: activated, whether its active DL
BWP is the dormant one, and the change in dB since the last PHR transmission. -/
structure PhrPathlossRs where
  activated : Bool := true
  dormantDlBwp : Bool := false
  changeDb : Nat
  deriving Repr

/-- The path loss trigger over the pathloss references of the activated Serving Cells whose
active DL BWP is not dormant: one of them is enough. -/
@[req "REQ-38321-5.4.6-002"]
def phrPathlossTriggers (c : PhrConfig) (prohibitRunning : Bool) (rs : List PhrPathlossRs)
    (ulResources : Bool) : Bool :=
  rs.any fun r => r.activated && !r.dormantDlBwp &&
    phrChangeTrigger c prohibitRunning r.changeDb ulResources

/-- The first UL resource for a new transmission since the last MAC reset starts
`phr-PeriodicTimer`. -/
@[req "REQ-38321-5.4.6-004"]
def phrFirstResourceCmds (c : PhrConfig) (seenFirstResource : Bool) : List (TimerCmd PhrTimer) :=
  if seenFirstResource then []
  else match c.periodicTicks with | some v => [.start .periodic v] | none => []

/-- Timer actions when a PHR is reported: `mpe-ProhibitTimer` for an MPE P-MPR report, then
`phr-PeriodicTimer` and `phr-ProhibitTimer` (start or restart). -/
def phrReportCmds (c : PhrConfig) (mpeReport : Bool) : List (TimerCmd PhrTimer) :=
  (if mpeReport then [.start .mpeProhibit c.mpeProhibitTicks] else [])
  ++ (match c.periodicTicks with | some v => [.start .periodic v] | none => [])
  ++ [.start .prohibit c.prohibitTicks]

/-- Cancellation when a PHR is reported: all triggered PHRs, including the triggered MPE P-MPR
reporting; the changes are measured again from this transmission. -/
def phrCancelAll (s : PhrState) : PhrState :=
  { s with triggered := false, mpeTriggered := false, pathlossDb := 0, backoffDb := 0 }

/-- During an ongoing SDT procedure (clause 5.27), when the UL grant(s) accommodate all pending
data but not the PHR MAC CE plus its subheader in addition, all triggered PHRs are cancelled. -/
@[req "REQ-38321-5.4.6-057"]
def phrSdtCancel (sdtOngoing fitsData fitsPhrToo : Bool) (s : PhrState) : PhrState :=
  if sdtOngoing && fitsData && !fitsPhrToo then
    { s with triggered := false, mpeTriggered := false }
  else s

/-- The handler of the PHR procedure. A change seen while `phr-ProhibitTimer` runs is kept in the
state and triggers the PHR at the first UL resource after the timer has expired. -/
def phrHandle (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState) :
    TEvent PhrInput PhrTimer → PhrState × List (TimerCmd PhrTimer) × List PhrOutput
  | .input (.event _) => ({ s with triggered := true }, [], [])
  | .input (.pathlossChange db res) =>
    ({ s with pathlossDb := db,
              triggered := s.triggered ||
                phrChangeTrigger c (ctx.timers.isRunning .prohibit) db res }, [], [])
  | .input (.powerBackoffChange db res) =>
    ({ s with backoffDb := if res then db else 0 }, [], [])
  | .input (.mpe pmpr prevPmpr change) =>
    -- the P-MPR is at least `mpe-Threshold`, or it changed by more than
    -- `phr-Tx-PowerFactorChange` dB due to the measured P-MPR being at least
    -- `mpe-Threshold` (before or after the change)
    if c.mpeReportingFr2 && !ctx.timers.isRunning .mpeProhibit &&
        (decide (c.mpeThreshold ≤ pmpr) ||
          (decide (c.txPowerFactorChange < change) && decide (c.mpeThreshold ≤ prevPmpr)))
    then ({ s with triggered := true, mpeTriggered := true }, [], []) else (s, [], [])
  | .input (.ulResources acc mp mt) =>
    let running := ctx.timers.isRunning .prohibit
    let s1 := { s with seenFirstResource := true,
                       triggered := s.triggered || phrChangeTrigger c running s.pathlossDb true
                         || phrChangeTrigger c running s.backoffDb true }
    if s1.triggered && acc then
      (phrCancelAll s1,
        phrFirstResourceCmds c s.seenFirstResource ++ phrReportCmds c s.mpeTriggered,
        [.generate (phrFormat c mp mt)])
    else (s1, phrFirstResourceCmds c s.seenFirstResource, [])
  | .input .sdtGrantTooSmall => (phrSdtCancel true true false s, [], [])
  -- MAC reset (5.12): triggered PHRs are cancelled and the timers stopped; the next first UL
  -- resource starts `phr-PeriodicTimer` (5.4.6)
  | .input .macReset => ({}, [.stop .periodic, .stop .prohibit, .stop .mpeProhibit], [])
  | .expiry .periodic => ({ s with triggered := true }, [], [])
  | .expiry _ => (s, [], [])

/-- The PHR procedure as a timed machine. -/
def PhrMachine (c : PhrConfig) : TimedMachine PhrState PhrInput PhrOutput PhrTimer where
  init := {}
  handle := phrHandle c

/-- While `phr-ProhibitTimer` runs, a path loss change does not trigger a PHR. -/
theorem pathloss_trigger_needs_prohibit_expired (c : PhrConfig) (ctx : TCtx PhrTimer)
    (s : PhrState) (db : Nat) (res : Bool) (h : ctx.timers.isRunning .prohibit = true) :
    (phrHandle c ctx s (.input (.pathlossChange db res))).1.triggered = s.triggered := by
  simp [phrHandle, phrChangeTrigger, h]

/-- A path loss change seen while the prohibit timer ran is not lost: the first UL resource after
the timer stopped triggers and generates the PHR. -/
theorem pathloss_change_kept (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (hr : ctx.timers.isRunning .prohibit = false)
    (h : c.txPowerFactorChange < s.pathlossDb) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
      = [.generate (phrFormat c mp mt)] := by
  simp [phrHandle, phrChangeTrigger, hr, h]

/-- Generating a PHR cancels all triggered PHRs (and MPE P-MPR reports). -/
theorem generate_cancels_all (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).1.triggered = false := by
  simp [phrHandle, phrCancelAll, h]

/-- Generating a PHR restarts `phr-ProhibitTimer`. -/
theorem generate_restarts_prohibit (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) :
    TimerCmd.start PhrTimer.prohibit c.prohibitTicks ∈
      (phrHandle c ctx s (.input (.ulResources true mp mt))).2.1 := by
  simp [phrHandle, phrReportCmds, h]

/-- The first uplink resource for a new transmission since the MAC reset starts
`phr-PeriodicTimer`. -/
theorem first_resource_starts_periodic (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (acc mp mt : Bool) (v : Nat) (hv : c.periodicTicks = some v)
    (h : s.seenFirstResource = false) :
    TimerCmd.start PhrTimer.periodic v ∈
      (phrHandle c ctx s (.input (.ulResources acc mp mt))).2.1 := by
  unfold phrHandle
  simp only [phrFirstResourceCmds, h, hv]
  split <;> simp

/-- A PHR MAC CE is generated only if one was triggered, before or by this UL resource. -/
theorem generate_requires_trigger (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (acc mp mt : Bool) (f : PhrFormat)
    (h : PhrOutput.generate f ∈ (phrHandle c ctx s (.input (.ulResources acc mp mt))).2.2) :
    (s.triggered || phrChangeTrigger c (ctx.timers.isRunning .prohibit) s.pathlossDb true
      || phrChangeTrigger c (ctx.timers.isRunning .prohibit) s.backoffDb true) = true := by
  cases ht : (s.triggered || phrChangeTrigger c (ctx.timers.isRunning .prohibit) s.pathlossDb true
      || phrChangeTrigger c (ctx.timers.isRunning .prohibit) s.backoffDb true)
  · simp [phrHandle, ht] at h
  · rfl

/-- On a UL resource that accommodates the MAC CE, a triggered PHR is generated in the format of
`phrFormat`. -/
theorem phr_generates (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState) (mp mt : Bool)
    (h : s.triggered = true) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
      = [.generate (phrFormat c mp mt)] := by
  simp [phrHandle, h]

/-- Multiple Entry PHR: the enhanced format with `mpe-Reporting-FR2-r17`, else the STx2P or
multiple TRP enhanced format with `twoPHRMode` and such a Serving Cell. -/
@[req "REQ-38321-5.4.6-032" "REQ-38321-5.4.6-033" "REQ-38321-5.4.6-034"]
theorem phr_generates_multiple_enhanced (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) (hm : c.multiplePhr = true) :
    (c.mpeReportingFr2R17 = true →
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
          = [.generate .enhancedMultiple]) ∧
      (c.mpeReportingFr2R17 = false → c.twoPhrMode = true → c.anyMultipanel = true →
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
          = [.generate .enhancedMultipleStx2p]) ∧
      (c.mpeReportingFr2R17 = false → c.twoPhrMode = true → c.anyMultipanel = false →
        c.anyMtrpRepetition = true →
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
          = [.generate .enhancedMultipleMtrp]) := by
  simp only [phr_generates c ctx s mp mt h]
  refine ⟨fun h1 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_⟩ <;> simp [phrFormat, *]

/-- Multiple Entry PHR otherwise: with assumed PUSCH when so configured, else the basic one. -/
@[req "REQ-38321-5.4.6-035" "REQ-38321-5.4.6-036"]
theorem phr_generates_multiple (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) (hm : c.multiplePhr = true)
    (hr : c.mpeReportingFr2R17 = false)
    (ht : (c.twoPhrMode && c.anyMultipanel) = false ∧
      (c.twoPhrMode && c.anyMtrpRepetition) = false) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
      = [.generate (if c.assumedPusch then .multipleAssumedPusch else .multiple)] := by
  rw [phr_generates c ctx s mp mt h]
  simp only [phrFormat, hm, hr, ht.1, ht.2, ite_true, Bool.false_eq_true, ite_false]

/-- Single Entry PHR: the enhanced format with `mpe-Reporting-FR2-r17`, else the STx2P or
multiple TRP enhanced format with `twoPHRMode` and such a PCell. -/
@[req "REQ-38321-5.4.6-047" "REQ-38321-5.4.6-048" "REQ-38321-5.4.6-049"]
theorem phr_generates_single_enhanced (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) (hm : c.multiplePhr = false) :
    (c.mpeReportingFr2R17 = true →
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
          = [.generate .enhancedSingle]) ∧
      (c.mpeReportingFr2R17 = false → c.twoPhrMode = true → mp = true →
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
          = [.generate .enhancedSingleStx2p]) ∧
      (c.mpeReportingFr2R17 = false → c.twoPhrMode = true → mp = false → mt = true →
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
          = [.generate .enhancedSingleMtrp]) := by
  simp only [phr_generates c ctx s mp mt h]
  refine ⟨fun h1 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_⟩ <;> simp [phrFormat, *]

/-- Single Entry PHR otherwise: with assumed PUSCH when so configured, else the basic one. -/
@[req "REQ-38321-5.4.6-050" "REQ-38321-5.4.6-051"]
theorem phr_generates_single (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) (hm : c.multiplePhr = false)
    (hr : c.mpeReportingFr2R17 = false)
    (ht : (c.twoPhrMode && mp) = false ∧ (c.twoPhrMode && mt) = false) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).2.2
      = [.generate (if c.assumedPusch then .singleAssumedPusch else .single)] := by
  rw [phr_generates c ctx s mp mt h]
  simp only [phrFormat, hm, hr, ht.1, ht.2, Bool.false_eq_true, ite_false]

/-- A generated PHR starts or restarts `mpe-ProhibitTimer` if it is an MPE P-MPR report,
`phr-PeriodicTimer` and `phr-ProhibitTimer`. -/
@[req "REQ-38321-5.4.6-052" "REQ-38321-5.4.6-054" "REQ-38321-5.4.6-055"]
theorem phr_report_timers (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState) (mp mt : Bool)
    (h : s.triggered = true) :
    (s.mpeTriggered = true → TimerCmd.start PhrTimer.mpeProhibit c.mpeProhibitTicks ∈
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.1) ∧
      (∀ v, c.periodicTicks = some v → TimerCmd.start PhrTimer.periodic v ∈
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.1) ∧
      TimerCmd.start PhrTimer.prohibit c.prohibitTicks ∈
        (phrHandle c ctx s (.input (.ulResources true mp mt))).2.1 := by
  simp only [phrHandle, h, Bool.true_or, Bool.and_true, ite_true, phrReportCmds]
  refine ⟨fun hm => by simp [hm], fun v hv => by simp [hv], by simp⟩

/-- A generated PHR cancels the triggered MPE P-MPR reporting and all triggered PHRs. -/
@[req "REQ-38321-5.4.6-053" "REQ-38321-5.4.6-056"]
theorem phr_report_cancels (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState) (mp mt : Bool)
    (h : s.triggered = true) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).1.mpeTriggered = false ∧
      (phrHandle c ctx s (.input (.ulResources true mp mt))).1.triggered = false := by
  simp [phrHandle, phrCancelAll, h]

end FiveGLean.TS38321
