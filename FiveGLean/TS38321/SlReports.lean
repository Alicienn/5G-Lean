/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlHarq
import FiveGLean.TS38321.Bsr
import FiveGLean.TS38321.Lcp

/-!
# TS 38.321 clauses 5.22.1.5 to 5.22.1.10 and 5.22.1.12: sidelink scheduling request and reports

In plain words: sidelink reports follow one pattern. Something triggers a report
(new sidelink data, a CSI request from the peer, an inter-UE coordination request,
a DRX command decision, a SL-PRS request). When the UE has resources for a new
transmission that can carry the corresponding MAC CE and its subheader, the MAC CE
is generated and the trigger is cancelled. Otherwise, in mode 1 (the gNB schedules),
the UE sends a scheduling request on the uplink so that the gNB gives the missing
grant. Reports with a latency bound (SL-CSI reporting, inter-UE coordination
information) run a timer; the trigger is cancelled when it expires. This module has
the SL buffer status report (triggers, report format, timers), the SR cancellation
rules, the latency-bound report machine for SL-CSI and SL-IUC information, the
one-shot report rules (IUC request, IUC information by condition, SL DRX Command, SL-PRS
resource request) and the handling of a received IUC information MAC CE.

Theorems: `slLatencyMachine_cancel_on_expiry` (a report whose timer expires is
cancelled), `slLatency_generate_cancels` (generating the CE cancels the trigger),
`slBsr_atMostOne`, `slBsr_regular_over_padding`, `slSrOnPdu_keeps_after_assembly`,
`slCe_sr_iff`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Scheduling request cancellation (5.22.1.5) -/

/-- What triggered a pending scheduling request. -/
inductive SlSrTrigger where
  | slBsr
  | lbtFailure
  | csiReport
  | drxCommand
  | prsRequest
  deriving Repr, DecidableEq

/-- A pending scheduling request of the sidelink: what triggered it, its destination (SL-CSI
reporting and SL-DRX Command indication), whether it was triggered prior to the assembly of the
MAC PDU at hand, and the index of its `sr-ProhibitTimer`. -/
structure SlSr where
  trigger : SlSrTrigger
  dest : Nat := 0
  beforeAssembly : Bool := true
  prohibitTimer : Nat := 0
  deriving Repr, DecidableEq

/-- The pending SRs left after an event, and the `sr-ProhibitTimer`s to stop. -/
structure SlSrOutcome where
  pending : List SlSr
  stoppedTimers : List Nat
  deriving Repr, DecidableEq

/-- Cancel the pending SRs selected by `cancel` and stop each respective `sr-ProhibitTimer`. -/
def slSrCancelWhere (pending : List SlSr) (cancel : SlSr → Bool) : SlSrOutcome :=
  { pending := pending.filter (!cancel ·),
    stoppedTimers := (pending.filter cancel).map (·.prohibitTimer) }

/-- Cancellation on the transmission of a MAC PDU. `pdu` lists the MAC CEs of the PDU, each with
whether it reports up to (and including) the last event that triggered its procedure prior to the
assembly. SL-BSR and SL-PRS resource request SRs need such a CE and were triggered prior to the
assembly. SL LBT failure SRs need the SL LBT failure MAC CE, or all the triggered Sidelink
consistent LBT failures of the SL BWP being cancelled. -/
@[req "REQ-38321-5.22.1.5-003" "REQ-38321-5.22.1.5-004" "REQ-38321-5.22.1.5-009"]
def slSrOnPdu (pending : List SlSr) (pdu : List (SlSrTrigger × Bool)) (allLbtCancelled : Bool) :
    SlSrOutcome :=
  slSrCancelWhere pending fun p =>
    match p.trigger with
    | .slBsr => p.beforeAssembly && pdu.contains (.slBsr, true)
    | .lbtFailure => pdu.any (·.1 == .lbtFailure) || allLbtCancelled
    | .prsRequest => p.beforeAssembly && pdu.contains (.prsRequest, true)
    | .csiReport | .drxCommand => false

/-- What the SL grant(s) can accommodate, and the reports of each destination. -/
structure SlSrGrant where
  /-- All pending data available for transmission in sidelink fits. -/
  allDataFits : Bool := false
  /-- All pending aperiodic SL-PRS transmissions fit. -/
  allPrsFits : Bool := false
  /-- Destinations whose Sidelink CSI Reporting MAC CE fits. -/
  csiCeFits : List Nat := []
  /-- Destinations whose Sidelink DRX Command MAC CE fits. -/
  drxCeFits : List Nat := []
  /-- Destinations with SL-CSI reporting triggered and not cancelled. -/
  csiTriggered : List Nat := []
  /-- Destinations with an SL-DRX Command indication triggered and not cancelled. -/
  drxTriggered : List Nat := []
  /-- Destinations whose triggered SL-CSI reporting is cancelled due to latency
  non-fulfilment. -/
  csiLate : List Nat := []
  deriving Repr

/-- Cancellation when the SL grant(s) can accommodate what the SR was triggered for, or when the
SL-CSI reporting is cancelled due to latency non-fulfilment. -/
@[req "REQ-38321-5.22.1.5-005" "REQ-38321-5.22.1.5-006" "REQ-38321-5.22.1.5-007"
  "REQ-38321-5.22.1.5-010"]
def slSrOnGrant (pending : List SlSr) (g : SlSrGrant) : SlSrOutcome :=
  slSrCancelWhere pending fun p =>
    match p.trigger with
    | .slBsr => g.allDataFits
    | .csiReport =>
      (g.csiTriggered.contains p.dest && g.csiCeFits.contains p.dest) || g.csiLate.contains p.dest
    | .drxCommand => g.drxTriggered.contains p.dest && g.drxCeFits.contains p.dest
    | .prsRequest => g.allPrsFits
    | .lbtFailure => false

/-- The triggers whose pending SRs do not survive the configuration of mode 2. -/
def slSrCancelledByMode2 : SlSrTrigger → Bool
  | .slBsr | .csiReport | .drxCommand => true
  | .lbtFailure | .prsRequest => false

/-- RRC configures Sidelink resource allocation mode 2: the pending SRs triggered by the Sidelink
BSR, the SL-CSI report or the Sidelink DRX Command indication are cancelled. -/
@[req "REQ-38321-5.22.1.5-008"]
def slSrOnMode2 (pending : List SlSr) : List SlSr :=
  pending.filter fun p => !slSrCancelledByMode2 p.trigger

/-- A BSR SR triggered after the assembly of the MAC PDU stays pending when the PDU is sent. -/
theorem slSrOnPdu_keeps_after_assembly (pending : List SlSr) (pdu : List (SlSrTrigger × Bool))
    (allLbtCancelled : Bool) (p : SlSr) (hp : p ∈ pending) (ht : p.trigger = .slBsr)
    (hb : p.beforeAssembly = false) : p ∈ (slSrOnPdu pending pdu allLbtCancelled).pending := by
  simp [slSrOnPdu, slSrCancelWhere, hp, ht, hb]

/-- A pending SR triggered by the Sidelink consistent LBT failure recovery without a
corresponding SR configuration initiates a Random Access procedure and is cancelled. -/
def slLbtSrNeedsRa (hasSrConfig : Bool) : Bool := !hasSrConfig

/-- The SR configuration of an SR triggered by a sidelink logical channel or the SL-CSI
reporting or the SL-PRS resource request: the one mapped to it (zero or one). The priority of
the SR is the priority of the logical channel (or MAC CE) that triggered it. -/
def slSrConfig (mapped : Option Nat) : Option Nat := mapped

/-! ## Sidelink buffer status report (5.22.1.6) -/

/-- The three SL-BSR timers. -/
inductive SlBsrTimer where
  | periodic
  | retx
  | srDelay
  deriving Repr, DecidableEq, Inhabited

instance : Enum SlBsrTimer where
  all := [.periodic, .retx, .srDelay]
  complete t := by cases t <;> simp
  nodup := by decide

/-- RRC parameters of the SL-BSR (ticks). -/
structure SlBsrConfig where
  periodicTicks : Option Nat := none
  retxTicks : Nat := 1
  srDelayTicks : Nat := 1
  deriving Repr

/-- The SL-BSR kinds. -/
inductive SlBsrKind where
  | regular
  | periodic
  | padding
  deriving Repr, DecidableEq

/-- Triggered SL-BSRs. -/
structure SlBsrState where
  regular : Bool := false
  periodic : Bool := false
  padding : Bool := false
  /-- Some logical channel of an LCG contains SL data. -/
  hasData : Bool := false
  /-- `sl-logicalChannelSR-DelayTimerApplied` is true for the highest priority logical channel
  that has data. -/
  topDelayApplied : Bool := false
  deriving Repr

def SlBsrState.any (s : SlBsrState) : Bool := s.regular || s.periodic || s.padding

/-- Regular SL-BSR trigger in mode 1: SL data of a logical channel of an LCG of a Destination
(`newLcg`, `none` when the channel belongs to no LCG of a Destination) becomes available, and either it has higher priority than the data in the logical channels of any
LCG of the same Destination, or none of them has data. -/
@[req "REQ-38321-5.22.1.6-002" "REQ-38321-5.22.1.6-003" "REQ-38321-5.22.1.6-004"]
def slBsrRegularTrigger (mode1 : Bool) (newLcg : Option Nat) (newPriority : Nat)
    (others : List Nat) : Bool :=
  mode1 && newLcg.isSome && (others.isEmpty || others.all fun p => decide (newPriority < p))

/-- Mapping restrictions of the logical channel that triggered an SL-BSR: `sl-AllowedSCS-List`
and `sl-MaxPUSCH-Duration`, each when configured. -/
structure SlBsrMapping where
  allowedScs : Option (List Nat) := none
  maxPuschDuration : Option Nat := none
  deriving Repr

/-- Inputs of the SL-BSR procedure. -/
inductive SlBsrInput where
  /-- New SL data of an LCG becomes available; `trigger` is the result of
  `slBsrRegularTrigger`; `delayApplied`: `sl-logicalChannelSR-DelayTimerApplied` is true for the
  logical channel. -/
  | dataAvailable (trigger delayApplied : Bool)
  /-- UL resources are allocated and the padding bits left after a Padding BSR was triggered fit
  an SL-BSR MAC CE plus its subheader. -/
  | paddingFits
  /-- Whether some logical channel of an LCG contains SL data, and whether the SR delay timer is
  applied for the highest priority one. -/
  | setHasData (b : Bool) (topDelayApplied : Bool := false)
  /-- Evaluation against the UL-SCH resources: available for a new transmission, accommodate the
  SL-BSR MAC CE plus subheader after LCP; `mapping`: the restrictions of the triggering channel;
  `scs` and `duration`: Subcarrier Spacing index and PUSCH transmission duration of the
  resources; `allTruncated`: every generated SL-BSR is truncated. -/
  | evaluate (available accommodates : Bool) (mapping : SlBsrMapping) (scs duration : Nat)
    (allTruncated : Bool)
  | newDataGrant
  /-- A MAC PDU with an SL-BSR MAC CE is transmitted. `coversLast`: the CE contains the buffer
  status up to (and including) the last event that triggered an SL-BSR prior to the assembly;
  `since`: the triggers raised after the assembly. -/
  | pduWithBsr (coversLast : Bool) (since : SlBsrState)
  /-- The SL grant(s) can accommodate all pending data: the pending SR(s) are cancelled
  (mandatory) and the MAC entity may cancel the triggered SL-BSRs (`cancel`, its choice). -/
  | grantFitsAllData (cancel : Bool)
  /-- RRC configures Sidelink resource allocation mode 2. -/
  | rrcMode2
  deriving Repr

inductive SlBsrOutput where
  | generate (kind : SlBsrKind)
  | triggerSr
  | cancelSr
  deriving Repr, DecidableEq

/-- A Regular SL-BSR starts or restarts `sl-logicalChannelSR-DelayTimer` when the delay is
applied for its logical channel, and otherwise stops it. -/
def slBsrDelayCmds (cfg : SlBsrConfig) (delayApplied : Bool) : List (TimerCmd SlBsrTimer) :=
  if delayApplied then [.start .srDelay cfg.srDelayTicks] else [.stop .srDelay]

/-- The SL-BSR MAC CE generated, if any: one, when an SL-BSR is triggered and not cancelled and
the UL-SCH resources are available for a new transmission and accommodate it. The Regular and the
Periodic SL-BSR precede the padding one. -/
@[req "REQ-38321-5.22.1.6-014" "REQ-38321-5.22.1.6-019"]
def slBsrGenerate (s : SlBsrState) (available accommodates : Bool) : Option SlBsrKind :=
  if s.any && (available && accommodates) then
    some (if s.regular then .regular else if s.periodic then .periodic else .padding)
  else none

/-- Timers on generating an SL-BSR: `sl-periodicBSR-Timer` starts or restarts unless all the
generated SL-BSRs are Truncated, and `sl-retxBSR-Timer` starts or restarts. -/
def slBsrGenerateCmds (cfg : SlBsrConfig) (allTruncated : Bool) : List (TimerCmd SlBsrTimer) :=
  (match cfg.periodicTicks with
   | some p => if allTruncated then [] else [.start .periodic p]
   | none => []) ++ [.start .retx cfg.retxTicks]

/-- A Regular SL-BSR whose `sl-logicalChannelSR-DelayTimer` is not running triggers a
Scheduling Request when there is no UL-SCH resource for a new transmission, when the resources
cannot accommodate the SL-BSR, or when their Subcarrier Spacing index or PUSCH duration is not
allowed by the restrictions of the triggering channel. -/
@[req "REQ-38321-5.22.1.6-017"]
def slBsrSrNeeded (regular delayRunning available accommodates : Bool) (m : SlBsrMapping)
    (scs duration : Nat) : Bool :=
  regular && !delayRunning && (!available || !accommodates ||
    (match m.allowedScs with | some l => !l.contains scs | none => false) ||
    (match m.maxPuschDuration with | some d => decide (d < duration) | none => false))

/-- `sl-retxBSR-Timer` restarts upon an SL grant for new data on any SL-SCH. -/
def slBsrNewGrantCmds (cfg : SlBsrConfig) : List (TimerCmd SlBsrTimer) :=
  [.start .retx cfg.retxTicks]

/-- No SL-BSR is triggered any more. -/
def SlBsrState.cancelAll (s : SlBsrState) : SlBsrState :=
  { s with regular := false, periodic := false, padding := false }

/-- A transmitted MAC PDU with an SL-BSR MAC CE that contains the buffer status up to the last
triggering event cancels all the SL-BSRs triggered prior to its assembly; those raised since stay
triggered. -/
@[req "REQ-38321-5.22.1.6-022"]
def slBsrOnPdu (s : SlBsrState) (coversLast : Bool) (since : SlBsrState) :
    SlBsrState × List SlBsrOutput :=
  if coversLast then
    ({ s with regular := since.regular, periodic := since.periodic, padding := since.padding },
      [.cancelSr])
  else (s, [])

/-- SL grants that accommodate all pending data: the triggered SL-BSRs may be cancelled
(`cancel`, the choice of the UE); the pending SR is cancelled. -/
@[req "REQ-38321-5.22.1.6-021"]
def slBsrOnGrantFits (s : SlBsrState) (cancel : Bool) : SlBsrState × List SlBsrOutput :=
  ((if cancel then s.cancelAll else s), [.cancelSr])

/-- RRC configures mode 2: all SL-BSRs are cancelled and the retransmission and periodic timers
are stopped. -/
@[req "REQ-38321-5.22.1.6-023"]
def slBsrOnMode2 (s : SlBsrState) :
    SlBsrState × List (TimerCmd SlBsrTimer) × List SlBsrOutput :=
  (s.cancelAll, [.stop .retx, .stop .periodic], [.cancelSr])

/-- Handler of the SL-BSR procedure. A Regular SL-BSR, triggered by new data or by the expiry of
`sl-retxBSR-Timer`, runs the delay timer commands of its logical channel. -/
@[req "REQ-38321-5.22.1.6-006" "REQ-38321-5.22.1.6-015" "REQ-38321-5.22.1.6-016"
  "REQ-38321-5.22.1.6-020"]
def slBsrHandle (cfg : SlBsrConfig) (ctx : TCtx SlBsrTimer) (s : SlBsrState) :
    TEvent SlBsrInput SlBsrTimer → SlBsrState × List (TimerCmd SlBsrTimer) × List SlBsrOutput
  | .input (.dataAvailable trig delayApplied) =>
    if trig then
      ({ s with regular := true, hasData := true }, slBsrDelayCmds cfg delayApplied, [])
    else ({ s with hasData := true }, [], [])
  | .input .paddingFits => ({ s with padding := true }, [], [])
  | .input (.setHasData b d) => ({ s with hasData := b, topDelayApplied := d }, [], [])
  | .input (.evaluate avail acc m scs duration allTrunc) =>
    let gen := slBsrGenerate s avail acc
    (s, if gen.isSome then slBsrGenerateCmds cfg allTrunc else [],
      (match gen with | some k => [.generate k] | none => []) ++
      (if slBsrSrNeeded s.regular (ctx.timers.isRunning .srDelay) avail acc m scs duration then
        [.triggerSr] else []))
  | .input .newDataGrant => (s, slBsrNewGrantCmds cfg, [])
  | .input (.pduWithBsr covers since) =>
    ((slBsrOnPdu s covers since).1, [], (slBsrOnPdu s covers since).2)
  | .input (.grantFitsAllData cancel) =>
    ((slBsrOnGrantFits s cancel).1, [], (slBsrOnGrantFits s cancel).2)
  | .input .rrcMode2 => slBsrOnMode2 s
  | .expiry .retx =>
    if s.hasData then ({ s with regular := true }, slBsrDelayCmds cfg s.topDelayApplied, [])
    else (s, [], [])
  | .expiry .periodic => ({ s with periodic := true }, [], [])
  | .expiry .srDelay => (s, [], [])

/-- The SL-BSR procedure as a timed machine. -/
def SlBsrMachine (cfg : SlBsrConfig) : TimedMachine SlBsrState SlBsrInput SlBsrOutput SlBsrTimer where
  init := {}
  handle := slBsrHandle cfg

/-- A MAC PDU contains at most one SL-BSR MAC CE: the evaluation generates at most one. -/
@[req "REQ-38321-5.22.1.6-018"]
theorem slBsr_atMostOne (cfg : SlBsrConfig) (ctx : TCtx SlBsrTimer) (s : SlBsrState)
    (a b d : Bool) (m : SlBsrMapping) (scs duration : Nat) :
    ((slBsrHandle cfg ctx s (.input (.evaluate a b m scs duration d))).2.2.filter
      (fun o => match o with | .generate _ => true | _ => false)).length ≤ 1 := by
  simp only [slBsrHandle]
  cases slBsrGenerate s a b <;>
    cases slBsrSrNeeded s.regular (ctx.timers.isRunning .srDelay) a b m scs duration <;> simp

/-- A triggered Regular or Periodic SL-BSR is never reported as a padding SL-BSR. -/
theorem slBsr_regular_over_padding (s : SlBsrState) (a b : Bool)
    (h : (s.regular || s.periodic) = true) : slBsrGenerate s a b ≠ some .padding := by
  unfold slBsrGenerate
  cases hr : s.regular <;> cases hp : s.periodic <;> simp_all

/-- The expiry of `sl-retxBSR-Timer` triggers a Regular SL-BSR if a logical channel of an LCG contains SL
data; the expiry of `sl-periodicBSR-Timer` triggers a Periodic SL-BSR. -/
theorem slBsr_retx_expiry (cfg : SlBsrConfig) (ctx : TCtx SlBsrTimer) (s : SlBsrState)
    (h : s.hasData = true) :
    (slBsrHandle cfg ctx s (.expiry .retx)).1.regular = true := by
  simp [slBsrHandle, h]

/-- Format of the report: the prioritized LCGs are reported in a Truncated SL-BSR when the grant
cannot accommodate them (the SL-BSR is then prioritized in LCP); otherwise all LCGs with data
when the grant fits their report, else a Truncated SL-BSR with as many LCGs as possible. For a
Padding SL-BSR the padding bits decide in the same way. -/
inductive SlBsrFormat where
  | allLcgs
  | truncated
  /-- Truncated, for the prioritized LCGs only, and the SL-BSR is prioritized in LCP. -/
  | truncatedPrioritized
  deriving Repr, DecidableEq

/-- The LCG(s) of the Destination(s) are prioritized: for a Regular or Periodic SL-BSR (`kind`),
`sl-PrioritizationThres` is configured and
the highest priority value of the channels with SL data is lower than it, and
`ul-PrioritizationThres` is configured and the highest priority value of the channels with UL data
is equal to or higher than it. -/
@[req "REQ-38321-5.22.1.6-008"]
def slPrioritizeLcgs (kind : SlBsrKind) (slThres ulThres : Option Nat) (slHighest : Nat)
    (ulHighest : Option Nat) : Bool :=
  decide (kind ≠ .padding) &&
  (match slThres with | some t => decide (slHighest < t) | none => false) &&
    (match ulThres, ulHighest with | some t, some u => decide (t ≤ u) | _, _ => false)

/-- The format. `ulBsrTriggered`: the Buffer Status reporting procedure of clause 5.4.5 has at
least one BSR triggered and not cancelled. `notPrioritizedBsr`: the SL-BSR is considered as not
prioritized. -/
@[req "REQ-38321-5.22.1.6-011"]
def slBsrFormat (padding prioritizing ulBsrTriggered notPrioritizedBsr : Bool)
    (availBits allBits prioBits : Nat) : SlBsrFormat :=
  if padding then (if allBits ≤ availBits then .allLcgs else .truncated)
  else if prioritizing && ulBsrTriggered && notPrioritizedBsr && availBits < prioBits then
    .truncatedPrioritized
  else if allBits ≤ availBits then .allLcgs
  else .truncated

/-- Only a Truncated SL-BSR is produced when the grant is smaller than the report for all LCGs. -/
theorem slBsrFormat_small (padding p u n : Bool) (a b c : Nat) (h : a < b) :
    slBsrFormat padding p u n a b c ≠ .allLcgs := by
  unfold slBsrFormat
  split
  · split <;> simp; omega
  · split <;> simp; omega

/-- Octets of an SL-BSR MAC CE with `n` entries (two octets each) and its MAC subheader (with an
8-bit or a 16-bit `L` field). -/
def slBsrCeBytes (n : Nat) : Nat := 2 * n + (if 2 * n < 256 then 2 else 3)

/-- The LCGs of a Truncated SL-BSR: as many as fit in `availBytes`, taken from `lcgs`, which is in
decreasing order of the highest priority of their channels with data (clause 6.1.3.33). The list
is the prioritized LCGs for the report of clause 5.22.1.6 that prioritizes the SL-BSR, and all the
LCGs with data otherwise. -/
def slTruncatedLcgs {α : Type} (lcgs : List α) (availBytes : Nat) : List α :=
  lcgs.take (((List.range (lcgs.length + 1)).filter
    fun n => decide (slBsrCeBytes n ≤ availBytes)).getLastD 0)

/-- The LCGs reported for a format: all of them, or as many as fit, taken from the prioritized
ones only when the SL-BSR is truncated because it could not carry all of those. -/
def slBsrReportedLcgs {α : Type} (f : SlBsrFormat) (prioritized : α → Bool) (lcgs : List α)
    (availBytes : Nat) : List α :=
  match f with
  | .allLcgs => lcgs
  | .truncatedPrioritized => slTruncatedLcgs (lcgs.filter prioritized) availBytes
  | .truncated => slTruncatedLcgs lcgs availBytes

/-- The item of logical channel prioritization (clause 5.4.3.1.3) under which a non-padding SL-BSR
MAC CE competes: the prioritized place when the SL-BSR is considered prioritized (`prioritized`) or
is prioritized by the procedure of this clause. -/
def slBsrLcpItem (prioritized : Bool) (f : SlBsrFormat) : UlItem :=
  if prioritized || f == .truncatedPrioritized then .prioritizedSlBsrCe
  else .slBsrCeNotPrioritizedNotPadding

/-- A Regular or Periodic SL-BSR that is not prioritized, with a triggered BSR of clause 5.4.5 and a
grant too small for all the prioritized LCGs, is prioritized for logical channel prioritization and
reports as many prioritized LCGs as fit. -/
@[req "REQ-38321-5.22.1.6-009" "REQ-38321-5.22.1.6-010"]
theorem slBsrReport_prioritized {α : Type} (p : α → Bool) (lcgs : List α)
    (availBits allBits prioBits availBytes : Nat) (h : availBits < prioBits) :
    let f := slBsrFormat false true true true availBits allBits prioBits
    slBsrLcpItem false f = .prioritizedSlBsrCe ∧
      slBsrReportedLcgs f p lcgs availBytes = slTruncatedLcgs (lcgs.filter p) availBytes := by
  simp [slBsrFormat, slBsrLcpItem, slBsrReportedLcgs, h]

/-- Otherwise, when a grant cannot carry all the LCGs with data, a Truncated SL-BSR reports as many
of them as fit. -/
@[req "REQ-38321-5.22.1.6-012"]
theorem slBsrReport_truncated {α : Type} (p : α → Bool) (lcgs : List α)
    (prioritizing ulBsr notPrio : Bool) (availBits allBits prioBits availBytes : Nat)
    (hp : ¬ (prioritizing = true ∧ ulBsr = true ∧ notPrio = true ∧ availBits < prioBits))
    (h : ¬ allBits ≤ availBits) :
    slBsrReportedLcgs (slBsrFormat false prioritizing ulBsr notPrio availBits allBits prioBits)
        p lcgs availBytes = slTruncatedLcgs lcgs availBytes := by
  have hf : slBsrFormat false prioritizing ulBsr notPrio availBits allBits prioBits
      = .truncated := by
    have hc : (prioritizing && ulBsr && notPrio && decide (availBits < prioBits)) = false := by
      cases prioritizing <;> cases ulBsr <;> cases notPrio <;> simp_all
    simp [slBsrFormat, hc, h]
  simp [hf, slBsrReportedLcgs]

/-! ## Latency-bound reports: SL-CSI reporting and SL-IUC information (5.22.1.7, 5.22.1.10.1) -/

inductive SlRptTimer where
  | report
  deriving Repr, DecidableEq, Inhabited

instance : Enum SlRptTimer where
  all := [.report]
  complete t := by cases t; simp
  nodup := by decide

inductive SlRptInput where
  /-- The report is triggered (by an SCI for the SL-CSI request, by a Sidelink IUC Request MAC
  CE alone or with an SCI for the IUC information). -/
  | trigger
  /-- Evaluation: SL resources are allocated for a new transmission (on the carrier where the
  request was received for SL-CSI) and the SL-SCH resources accommodate the MAC CE and its
  subheader after LCP. -/
  | check (accommodates : Bool)
  deriving Repr

inductive SlRptOutput where
  | generateCe
  | triggerSr
  | cancelled
  deriving Repr, DecidableEq

structure SlRptState where
  triggered : Bool := false
  deriving Repr

/-- A triggered report starts its timer (`sl-CSI-ReportTimer` or `sl-IUC-ReportTimer`, with the
value of the latency bound) if it is not running. -/
def slRptStartCmds (latency : Nat) (running : Bool) : List (TimerCmd SlRptTimer) :=
  if running then [] else [.start .report latency]

/-- The effects of generating the report MAC CE: the timer is stopped and the trigger is
cancelled (`slRptHandle` tests the conditions). -/
def slRptGenerate : SlRptState × List (TimerCmd SlRptTimer) × List SlRptOutput :=
  ({ triggered := false }, [.stop .report], [.generateCe])

/-- Without such resources a Scheduling Request is triggered for the SL-CSI reporting
(`srInMode1`) in Sidelink resource allocation mode 1. -/
def slRptSr (srInMode1 mode1 : Bool) : List SlRptOutput :=
  if srInMode1 && mode1 then [.triggerSr] else []

/-- Handler of a latency-bound report: when the timer expires the report is cancelled. Otherwise,
for a triggered report, if the SL-SCH resources accommodate the MAC CE, it is generated, the timer
is stopped and the trigger cancelled (`slRptGenerate`); see also `slRptStartCmds` and `slRptSr`. -/
@[req "REQ-38321-5.22.1.10.1-004" "REQ-38321-5.22.1.10.1-005" "REQ-38321-5.22.1.10.1-006"]
def slRptHandle (latency : Nat) (srInMode1 : Bool) (mode1 : Bool) (ctx : TCtx SlRptTimer)
    (s : SlRptState) :
    TEvent SlRptInput SlRptTimer → SlRptState × List (TimerCmd SlRptTimer) × List SlRptOutput
  | .input .trigger => ({ triggered := true }, [], [])
  | .input (.check acc) =>
    if s.triggered then
      let start := slRptStartCmds latency (ctx.timers.isRunning .report)
      if acc then (slRptGenerate.1, start ++ slRptGenerate.2.1, slRptGenerate.2.2)
      else (s, start, slRptSr srInMode1 mode1)
    else (s, [], [])
  | .expiry .report => ({ triggered := false }, [], if s.triggered then [.cancelled] else [])

def SlCsiMachine (latency : Nat) (mode1 : Bool) :
    TimedMachine SlRptState SlRptInput SlRptOutput SlRptTimer where
  init := {}
  handle := slRptHandle latency true mode1

def SlIucInfoMachine (latency : Nat) :
    TimedMachine SlRptState SlRptInput SlRptOutput SlRptTimer where
  init := {}
  handle := slRptHandle latency false false

/-- A triggered report, not cancelled, whose timer is not running starts it. -/
@[req "REQ-38321-5.22.1.7-002" "REQ-38321-5.22.1.10.1-002"]
theorem slLatency_start (l : Nat) (sr m acc : Bool) (ctx : TCtx SlRptTimer) (s : SlRptState)
    (h : s.triggered = true) (hr : ctx.timers.isRunning .report = false) :
    TimerCmd.start SlRptTimer.report l ∈ (slRptHandle l sr m ctx s (.input (.check acc))).2.1 := by
  cases acc <;> simp [slRptHandle, slRptStartCmds, slRptGenerate, h, hr]

/-- A triggered SL-CSI reporting without resources that accommodate its MAC CE triggers a
Scheduling Request in mode 1. -/
@[req "REQ-38321-5.22.1.7-007"]
theorem slLatency_sr (l : Nat) (ctx : TCtx SlRptTimer) (s : SlRptState)
    (h : s.triggered = true) :
    (slRptHandle l true true ctx s (.input (.check false))).2.2 = [.triggerSr] := by
  simp [slRptHandle, slRptSr, h]

/-- When the timer expires the triggered report is cancelled. -/
@[req "REQ-38321-5.22.1.7-003" "REQ-38321-5.22.1.10.1-003"]
theorem slLatencyMachine_cancel_on_expiry (l : Nat) (sr m : Bool) (ctx : TCtx SlRptTimer)
    (s : SlRptState) :
    (slRptHandle l sr m ctx s (.expiry .report)).1.triggered = false := rfl

/-- Generating the MAC CE cancels the trigger and stops the timer. -/
@[req "REQ-38321-5.22.1.7-004" "REQ-38321-5.22.1.7-005" "REQ-38321-5.22.1.7-006"]
theorem slLatency_generate_cancels (l : Nat) (sr m : Bool) (ctx : TCtx SlRptTimer)
    (s : SlRptState) (h : s.triggered = true) :
    slRptHandle l sr m ctx s (.input (.check true)) =
      ({ triggered := false },
        (if ctx.timers.isRunning .report then [] else [.start .report l]) ++ [.stop .report],
        [.generateCe]) := by
  simp [slRptHandle, slRptStartCmds, slRptGenerate, h]

/-- A scheduling request is triggered exactly when a triggered SL-CSI report does not fit in the
resources and mode 1 is configured. -/
theorem slCe_sr_iff (l : Nat) (sr m acc : Bool) (ctx : TCtx SlRptTimer) (s : SlRptState) :
    SlRptOutput.triggerSr ∈ (slRptHandle l sr m ctx s (.input (.check acc))).2.2 ↔
      s.triggered = true ∧ acc = false ∧ sr = true ∧ m = true := by
  cases h : s.triggered <;> cases acc <;> cases sr <;> cases m <;>
    simp [slRptHandle, slRptGenerate, slRptSr, h]

/-! ## One-shot reports: IUC request, IUC information by condition, SL DRX Command (5.22.1.9, 5.22.1.10.1, 5.28.3) -/

inductive SlCeAction where
  | generateCe
  | cancelTrigger
  | triggerSr
  deriving Repr, DecidableEq

/-- A triggered report that needs no timer: if SL resources are allocated for a new
transmission and can accommodate the MAC CE and its subheader after LCP, the MAC CE is generated
and the trigger cancelled; otherwise, with `srInMode1` and mode 1, a scheduling request is
triggered. -/
def slCeStep (triggered accommodates srInMode1 mode1 : Bool) : List SlCeAction :=
  if triggered then
    if accommodates then [.generateCe, .cancelTrigger]
    else if srInMode1 && mode1 then [.triggerSr] else []
  else []

/-- The Inter-UE Coordination Request. -/
@[req "REQ-38321-5.22.1.9-002" "REQ-38321-5.22.1.9-003"]
def slIucRequestStep (triggered accommodates : Bool) : List SlCeAction :=
  slCeStep triggered accommodates false false

/-- The Inter-UE Coordination Information triggered by condition. -/
@[req "REQ-38321-5.22.1.10.1-008" "REQ-38321-5.22.1.10.1-009"]
def slIucInfoByConditionStep (triggered accommodates : Bool) : List SlCeAction :=
  slCeStep triggered accommodates false false

/-- The SL DRX Command indication, which triggers a Scheduling Request in mode 1 when the MAC CE
does not fit. -/
@[req "REQ-38321-5.28.3-006" "REQ-38321-5.28.3-007" "REQ-38321-5.28.3-008"]
def slDrxCommandStep (triggered accommodates mode1 : Bool) : List SlCeAction :=
  slCeStep triggered accommodates true mode1

theorem slCeStep_generate_cancels (s m : Bool) :
    slCeStep true true s m = [.generateCe, .cancelTrigger] := rfl

/-- Actions on a received Sidelink Inter-UE Coordination Information MAC CE. -/
inductive SlIucRxAction where
  /-- Indicate the received non-preferred resource set to the physical layer. -/
  | indicateNonPreferred
  deriving Repr, DecidableEq

/-- Reception of a Sidelink Inter-UE Coordination Information MAC CE: with scheme 1 configured, a
non-preferred resource set is indicated to the physical layer if the UE uses full or partial
sensing in the pool where the set is located. -/
@[req "REQ-38321-5.22.1.10.2-002"]
def slIucInfoReceived (scheme1 nonPreferred sensing : Bool) : List SlIucRxAction :=
  if scheme1 && nonPreferred && sensing then [.indicateNonPreferred] else []

/-! ## SL-PRS resource request (5.22.1.12) -/

/-- The SL-PRS Resource Request is triggered when aperiodic SL-PRS is triggered and resource
allocation scheme 1 is configured. -/
@[req "REQ-38321-5.22.1.12-002"]
def slPrsRequestTrigger (scheme1 aperiodicPrs : Bool) : Bool := scheme1 && aperiodicPrs

/-- With the UL-SCH resources available for a new transmission that accommodate the SL-PRS
Resource Request MAC CE plus subheader, it is generated; otherwise an SR is triggered. -/
@[req "REQ-38321-5.22.1.12-004" "REQ-38321-5.22.1.12-005"]
def slPrsRequestStep (triggered ulAvailable accommodates : Bool) : List SlCeAction :=
  if triggered then (if ulAvailable && accommodates then [.generateCe] else [.triggerSr]) else []

/-- The triggered request is cancelled when a MAC PDU with the MAC CE indicating the request for all
pending aperiodic SL-PRS transmissions since the last transmission of the MAC CE is transmitted
(and may be cancelled when the SL grant accommodates all of them: the UE's choice `chooseCancel`). -/
@[req "REQ-38321-5.22.1.12-006" "REQ-38321-5.22.1.12-007"]
def slPrsRequestCancelled (pduWithCeForAll grantAccommodatesAll chooseCancel : Bool) : Bool :=
  pduWithCeForAll || (grantAccommodatesAll && chooseCancel)

end FiveGLean.TS38321
