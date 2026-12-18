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
@[req "REQ-38321-5.4.6-032" "REQ-38321-5.4.6-033" "REQ-38321-5.4.6-034" "REQ-38321-5.4.6-035"
  "REQ-38321-5.4.6-036" "REQ-38321-5.4.6-047" "REQ-38321-5.4.6-048" "REQ-38321-5.4.6-049"
  "REQ-38321-5.4.6-050" "REQ-38321-5.4.6-051"]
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
  /-- The path loss changed by `db` dB for some activated serving cell since
  the last PHR, with UL resources for a new transmission available. -/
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

/-- The handler of the PHR procedure. -/
def phrHandle (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState) :
    TEvent PhrInput PhrTimer → PhrState × List (TimerCmd PhrTimer) × List PhrOutput
  | .input (.event _) => ({ s with triggered := true }, [], [])
  | .input (.pathlossChange db res) =>
    if !ctx.timers.isRunning .prohibit && res && decide (c.txPowerFactorChange < db)
    then ({ s with triggered := true }, [], []) else (s, [], [])
  | .input (.powerBackoffChange db res) =>
    if !ctx.timers.isRunning .prohibit && res && decide (c.txPowerFactorChange < db)
    then ({ s with triggered := true }, [], []) else (s, [], [])
  | .input (.mpe pmpr prevPmpr change) =>
    -- the P-MPR is at least `mpe-Threshold`, or it changed by more than
    -- `phr-Tx-PowerFactorChange` dB due to the measured P-MPR being at least
    -- `mpe-Threshold` (before or after the change)
    if c.mpeReportingFr2 && !ctx.timers.isRunning .mpeProhibit &&
        (decide (c.mpeThreshold ≤ pmpr) ||
          (decide (c.txPowerFactorChange < change) && decide (c.mpeThreshold ≤ prevPmpr)))
    then ({ s with triggered := true, mpeTriggered := true }, [], []) else (s, [], [])
  | .input (.ulResources acc mp mt) =>
    let startFirst : List (TimerCmd PhrTimer) :=
      if s.seenFirstResource then []
      else match c.periodicTicks with | some v => [.start .periodic v] | none => []
    let s1 := { s with seenFirstResource := true }
    if s.triggered && acc then
      ({ s1 with triggered := false, mpeTriggered := false },
        startFirst
        ++ (if s.mpeTriggered then [.start .mpeProhibit c.mpeProhibitTicks] else [])
        ++ (match c.periodicTicks with | some v => [.start .periodic v] | none => [])
        ++ [.start .prohibit c.prohibitTicks],
        [.generate (phrFormat c mp mt)])
    else (s1, startFirst, [])
  | .input .sdtGrantTooSmall => ({ s with triggered := false, mpeTriggered := false }, [], [])
  -- since the last MAC reset (5.4.6): the next first UL resource starts `phr-PeriodicTimer`
  | .input .macReset => ({ s with seenFirstResource := false }, [], [])
  | .expiry .periodic => ({ s with triggered := true }, [], [])
  | .expiry _ => (s, [], [])

/-- The PHR procedure as a timed machine. -/
@[req "REQ-38321-5.4.6-001" "REQ-38321-5.4.6-002" "REQ-38321-5.4.6-003" "REQ-38321-5.4.6-004"
  "REQ-38321-5.4.6-052" "REQ-38321-5.4.6-053" "REQ-38321-5.4.6-054" "REQ-38321-5.4.6-055"
  "REQ-38321-5.4.6-056" "REQ-38321-5.4.6-057"]
def PhrMachine (c : PhrConfig) : TimedMachine PhrState PhrInput PhrOutput PhrTimer where
  init := {}
  handle := phrHandle c

/-- While `phr-ProhibitTimer` runs, a path loss change does not trigger a PHR. -/
@[req "REQ-38321-5.4.6-002"]
theorem pathloss_trigger_needs_prohibit_expired (c : PhrConfig) (ctx : TCtx PhrTimer)
    (s : PhrState) (db : Nat) (res : Bool) (h : ctx.timers.isRunning .prohibit = true) :
    (phrHandle c ctx s (.input (.pathlossChange db res))).1 = s := by
  simp [phrHandle, h]

/-- Generating a PHR cancels all triggered PHRs (and MPE P-MPR reports). -/
@[req "REQ-38321-5.4.6-056" "REQ-38321-5.4.6-053"]
theorem generate_cancels_all (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) :
    (phrHandle c ctx s (.input (.ulResources true mp mt))).1.triggered = false := by
  simp [phrHandle, h]

/-- Generating a PHR restarts `phr-ProhibitTimer`. -/
@[req "REQ-38321-5.4.6-055"]
theorem generate_restarts_prohibit (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (mp mt : Bool) (h : s.triggered = true) :
    TimerCmd.start PhrTimer.prohibit c.prohibitTicks ∈
      (phrHandle c ctx s (.input (.ulResources true mp mt))).2.1 := by
  simp [phrHandle, h]

/-- The first uplink resource for a new transmission since the MAC reset starts
`phr-PeriodicTimer`. -/
@[req "REQ-38321-5.4.6-004"]
theorem first_resource_starts_periodic (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (acc mp mt : Bool) (v : Nat) (hv : c.periodicTicks = some v)
    (h : s.seenFirstResource = false) :
    TimerCmd.start PhrTimer.periodic v ∈
      (phrHandle c ctx s (.input (.ulResources acc mp mt))).2.1 := by
  unfold phrHandle
  simp only [h, hv]
  split <;> simp

/-- A PHR MAC CE is generated only if one was triggered. -/
@[req "REQ-38321-5.4.6-003"]
theorem generate_requires_trigger (c : PhrConfig) (ctx : TCtx PhrTimer) (s : PhrState)
    (acc mp mt : Bool) (f : PhrFormat)
    (h : PhrOutput.generate f ∈ (phrHandle c ctx s (.input (.ulResources acc mp mt))).2.2) :
    s.triggered = true := by
  simp only [phrHandle] at h
  by_cases ht : s.triggered = true ∧ acc = true
  · exact ht.1
  · simp [ht] at h

end FiveGLean.TS38321
