/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlHarq
import FiveGLean.TS38321.Bsr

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
`slBsr_atMostOne`, `slBsr_regular_over_padding`, `slSrCancelled_bsr_pdu`,
`slCe_sr_only_without_resources`.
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

/-- Events that cancel it. -/
inductive SlSrEvent where
  /-- A MAC PDU is transmitted that includes the MAC CE reporting up to (and including) the last
  triggering event (SL-BSR MAC CE, SL LBT failure MAC CE, SL-PRS Resource Request MAC CE), or all
  triggered Sidelink consistent LBT failures of the SL BWP are cancelled. -/
  | pduWithCe
  /-- The SL grant(s) can accommodate all pending data (SL-BSR), the Sidelink CSI Reporting MAC
  CE, the Sidelink DRX Command MAC CE, or all pending aperiodic SL-PRS transmissions. -/
  | grantAccommodates
  /-- The triggered SL-CSI reporting is cancelled due to latency non-fulfilment. -/
  | csiLatencyCancel
  /-- RRC configures Sidelink resource allocation mode 2. -/
  | rrcMode2
  deriving Repr, DecidableEq

/-- The pending SR is cancelled (and its `sr-ProhibitTimer` stopped) by the event. -/
@[req "REQ-38321-5.22.1.5-003" "REQ-38321-5.22.1.5-004" "REQ-38321-5.22.1.5-005"
  "REQ-38321-5.22.1.5-006" "REQ-38321-5.22.1.5-007" "REQ-38321-5.22.1.5-008"
  "REQ-38321-5.22.1.5-009" "REQ-38321-5.22.1.5-010"]
def slSrCancelled : SlSrTrigger → SlSrEvent → Bool
  | .slBsr, .pduWithCe => true
  | .slBsr, .grantAccommodates => true
  | .slBsr, .rrcMode2 => true
  | .lbtFailure, .pduWithCe => true
  | .csiReport, .grantAccommodates => true
  | .csiReport, .csiLatencyCancel => true
  | .csiReport, .rrcMode2 => true
  | .drxCommand, .grantAccommodates => true
  | .drxCommand, .rrcMode2 => true
  | .prsRequest, .pduWithCe => true
  | .prsRequest, .grantAccommodates => true
  | _, _ => false

theorem slSrCancelled_bsr_pdu : slSrCancelled .slBsr .pduWithCe = true := rfl

/-- A pending SR triggered by the Sidelink consistent LBT failure recovery without a
corresponding SR configuration initiates a Random Access procedure and is cancelled. -/
@[req "REQ-38321-5.22.1.5-001"]
def slLbtSrNeedsRa (hasSrConfig : Bool) : Bool := !hasSrConfig

/-- The SR configuration of an SR triggered by a sidelink logical channel or the SL-CSI
reporting or the SL-PRS resource request: the one mapped to it (zero or one). The priority of
the SR is the priority of the logical channel (or MAC CE) that triggered it. -/
@[req "REQ-38321-5.22.1.5-001" "REQ-38321-5.22.1.5-002"]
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
  deriving Repr

def SlBsrState.any (s : SlBsrState) : Bool := s.regular || s.periodic || s.padding

/-- Regular SL-BSR trigger in mode 1: SL data of a logical channel of an LCG of a Destination
becomes available, and either it has higher priority than the data in the logical channels of any
LCG of the same Destination, or none of them has data. -/
@[req "REQ-38321-5.22.1.6-001" "REQ-38321-5.22.1.6-002" "REQ-38321-5.22.1.6-003"
  "REQ-38321-5.22.1.6-004"]
def slBsrRegularTrigger (newPriority : Nat) (others : List Nat) : Bool :=
  others.isEmpty || others.all fun p => decide (newPriority < p)

/-- Inputs of the SL-BSR procedure. -/
inductive SlBsrInput where
  /-- New SL data of an LCG becomes available; `trigger` is the result of
  `slBsrRegularTrigger`; `delayApplied`: `sl-logicalChannelSR-DelayTimerApplied` is true for the
  logical channel. -/
  | dataAvailable (trigger delayApplied : Bool)
  /-- UL resources are allocated and the padding bits left after a Padding BSR was triggered fit
  an SL-BSR MAC CE plus its subheader. -/
  | paddingFits
  | setHasData (b : Bool)
  /-- Evaluation against the UL-SCH resources: available for a new transmission, accommodate the
  SL-BSR MAC CE plus subheader after LCP, `sl-AllowedSCS-List` and `sl-MaxPUSCH-Duration` of the
  triggering channel are satisfied; `allTruncated`: every generated SL-BSR is truncated. -/
  | evaluate (available accommodates mappingOk allTruncated : Bool)
  | newDataGrant
  /-- A MAC PDU with an SL-BSR covering the last triggering event is transmitted. -/
  | pduWithBsr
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

/-- Handler of the SL-BSR procedure. -/
def slBsrHandle (cfg : SlBsrConfig) (ctx : TCtx SlBsrTimer) (s : SlBsrState) :
    TEvent SlBsrInput SlBsrTimer → SlBsrState × List (TimerCmd SlBsrTimer) × List SlBsrOutput
  | .input (.dataAvailable trig delayApplied) =>
    if trig then
      ({ s with regular := true, hasData := true },
        if delayApplied then [.start .srDelay cfg.srDelayTicks] else [.stop .srDelay], [])
    else ({ s with hasData := true }, [], [])
  | .input .paddingFits => ({ s with padding := true }, [], [])
  | .input (.setHasData b) => ({ s with hasData := b }, [], [])
  | .input (.evaluate avail acc mapOk allTrunc) =>
    let gen : Option SlBsrKind :=
      if s.any then
        (if avail && acc then some (if s.regular then .regular else if s.periodic then .periodic
                                    else .padding) else none)
      else none
    let timers : List (TimerCmd SlBsrTimer) :=
      match gen with
      | some _ =>
        (match cfg.periodicTicks with
         | some p => if allTrunc then [] else [.start .periodic p]
         | none => []) ++ [.start .retx cfg.retxTicks]
      | none => []
    let sr : Bool := s.regular && !ctx.timers.isRunning .srDelay
        && (!avail || !acc || !mapOk)
    (s, timers, (match gen with | some k => [.generate k] | none => []) ++ (if sr then [.triggerSr] else []))
  | .input .newDataGrant => (s, [.start .retx cfg.retxTicks], [])
  | .input .pduWithBsr => ({ s with regular := false, periodic := false, padding := false }, [], [.cancelSr])
  | .input (.grantFitsAllData cancel) =>
    ((if cancel then { s with regular := false, periodic := false, padding := false } else s),
      [], [.cancelSr])
  | .input .rrcMode2 =>
    ({ s with regular := false, periodic := false, padding := false },
      [.stop .retx, .stop .periodic], [.cancelSr])
  | .expiry .retx => ({ s with regular := s.regular || s.hasData }, [], [])
  | .expiry .periodic => ({ s with periodic := true }, [], [])
  | .expiry .srDelay => (s, [], [])

/-- The SL-BSR procedure as a timed machine. -/
@[req "REQ-38321-5.22.1.6-005" "REQ-38321-5.22.1.6-006" "REQ-38321-5.22.1.6-013"
  "REQ-38321-5.22.1.6-014" "REQ-38321-5.22.1.6-015" "REQ-38321-5.22.1.6-016"
  "REQ-38321-5.22.1.6-017" "REQ-38321-5.22.1.6-020" "REQ-38321-5.22.1.6-021"
  "REQ-38321-5.22.1.6-022" "REQ-38321-5.22.1.6-023"]
def SlBsrMachine (cfg : SlBsrConfig) : TimedMachine SlBsrState SlBsrInput SlBsrOutput SlBsrTimer where
  init := {}
  handle := slBsrHandle cfg

/-- A MAC PDU contains at most one SL-BSR MAC CE: the evaluation generates at most one. -/
@[req "REQ-38321-5.22.1.6-018"]
theorem slBsr_atMostOne (cfg : SlBsrConfig) (ctx : TCtx SlBsrTimer) (s : SlBsrState)
    (a b c d : Bool) :
    ((slBsrHandle cfg ctx s (.input (.evaluate a b c d))).2.2.filter
      (fun o => match o with | .generate _ => true | _ => false)).length ≤ 1 := by
  simp only [slBsrHandle]
  split <;> split <;> simp_all <;> split <;> simp_all

/-- The Regular and Periodic SL-BSR take precedence over the padding SL-BSR. -/
@[req "REQ-38321-5.22.1.6-019"]
theorem slBsr_regular_over_padding (cfg : SlBsrConfig) (ctx : TCtx SlBsrTimer)
    (s : SlBsrState) (h : s.regular = true) :
    (slBsrHandle cfg ctx s (.input (.evaluate true true true false))).2.2.head? = some (.generate .regular) := by
  simp [slBsrHandle, SlBsrState.any, h]

/-- The expiry of `sl-retxBSR-Timer` triggers a Regular SL-BSR if a logical channel of an LCG contains SL
data; the expiry of `sl-periodicBSR-Timer` triggers a Periodic SL-BSR. -/
@[req "REQ-38321-5.22.1.6-001"]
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

@[req "REQ-38321-5.22.1.6-007" "REQ-38321-5.22.1.6-008" "REQ-38321-5.22.1.6-009" "REQ-38321-5.22.1.6-010"
  "REQ-38321-5.22.1.6-011" "REQ-38321-5.22.1.6-012"]
def slBsrFormat (padding : Bool) (prioritizing notPrioritizedBsr : Bool) (availBits allBits prioBits : Nat) :
    SlBsrFormat :=
  if padding then (if allBits ≤ availBits then .allLcgs else .truncated)
  else if prioritizing && notPrioritizedBsr && availBits < prioBits then .truncatedPrioritized
  else if allBits ≤ availBits then .allLcgs
  else .truncated

/-- Only a Truncated SL-BSR is produced when the grant is smaller than the report for all LCGs. -/
theorem slBsrFormat_small (padding p n : Bool) (a b c : Nat) (h : a < b) :
    slBsrFormat padding p n a b c ≠ .allLcgs := by
  unfold slBsrFormat
  split
  · split <;> simp <;> omega
  · split <;> simp <;> omega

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

/-- Handler of a latency-bound report: when triggered, the timer (`sl-CSI-ReportTimer` or
`sl-IUC-ReportTimer`, with the value of the latency bound) is started if it is not running; when it
expires the report is cancelled; otherwise, if the resources accommodate the MAC CE it is generated,
the timer is stopped and the trigger cancelled; otherwise, with `srInMode1` (SL-CSI) and mode 1, a
scheduling request is triggered. -/
def slRptHandle (latency : Nat) (srInMode1 : Bool) (mode1 : Bool) (ctx : TCtx SlRptTimer)
    (s : SlRptState) :
    TEvent SlRptInput SlRptTimer → SlRptState × List (TimerCmd SlRptTimer) × List SlRptOutput
  | .input .trigger => ({ triggered := true }, [], [])
  | .input (.check acc) =>
    if s.triggered then
      let start : List (TimerCmd SlRptTimer) :=
        if ctx.timers.isRunning .report then [] else [.start .report latency]
      if acc then ({ triggered := false }, start ++ [.stop .report], [.generateCe])
      else (s, start, if srInMode1 && mode1 then [.triggerSr] else [])
    else (s, [], [])
  | .expiry .report => ({ triggered := false }, [], if s.triggered then [.cancelled] else [])

@[req "REQ-38321-5.22.1.7-001" "REQ-38321-5.22.1.7-002" "REQ-38321-5.22.1.7-003"
  "REQ-38321-5.22.1.7-004" "REQ-38321-5.22.1.7-005" "REQ-38321-5.22.1.7-006"
  "REQ-38321-5.22.1.7-007"]
def SlCsiMachine (latency : Nat) (mode1 : Bool) :
    TimedMachine SlRptState SlRptInput SlRptOutput SlRptTimer where
  init := {}
  handle := slRptHandle latency true mode1

@[req "REQ-38321-5.22.1.10.1-001" "REQ-38321-5.22.1.10.1-002" "REQ-38321-5.22.1.10.1-003"
  "REQ-38321-5.22.1.10.1-004" "REQ-38321-5.22.1.10.1-005" "REQ-38321-5.22.1.10.1-006"]
def SlIucInfoMachine (latency : Nat) :
    TimedMachine SlRptState SlRptInput SlRptOutput SlRptTimer where
  init := {}
  handle := slRptHandle latency false false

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
  simp [slRptHandle, h]

/-- A scheduling request is only triggered when the resources cannot accommodate the CE. -/
@[req "REQ-38321-5.22.1.7-007"]
theorem slCe_sr_only_without_resources (l : Nat) (sr m : Bool) (ctx : TCtx SlRptTimer)
    (s : SlRptState) :
    SlRptOutput.triggerSr ∈ (slRptHandle l sr m ctx s (.input (.check true))).2.2 → False := by
  simp only [slRptHandle]
  split <;> simp

/-! ## One-shot reports: IUC request, IUC information by condition, SL DRX Command (5.22.1.9, 5.22.1.10.1, 5.28.3) -/

inductive SlCeAction where
  | generateCe
  | cancelTrigger
  | triggerSr
  deriving Repr, DecidableEq

/-- A triggered report that needs no timer: if SL resources are allocated for a new
transmission and can accommodate the MAC CE and its subheader after LCP, the MAC CE is generated
and the trigger cancelled; otherwise, for the SL DRX Command in mode 1 (`srInMode1`), a
scheduling request is triggered. -/
@[req "REQ-38321-5.22.1.9-001" "REQ-38321-5.22.1.9-002" "REQ-38321-5.22.1.9-003"
  "REQ-38321-5.22.1.10.1-007" "REQ-38321-5.22.1.10.1-008" "REQ-38321-5.22.1.10.1-009"
  "REQ-38321-5.28.3-005" "REQ-38321-5.28.3-006" "REQ-38321-5.28.3-007" "REQ-38321-5.28.3-008"]
def slCeStep (triggered accommodates srInMode1 mode1 : Bool) : List SlCeAction :=
  if triggered then
    if accommodates then [.generateCe, .cancelTrigger]
    else if srInMode1 && mode1 then [.triggerSr] else []
  else []

theorem slCeStep_generate_cancels (s m : Bool) :
    slCeStep true true s m = [.generateCe, .cancelTrigger] := rfl

/-- Reception of a Sidelink Inter-UE Coordination Information MAC CE: with scheme 1
configured, a non-preferred resource set is indicated to the physical layer if the UE uses full or
partial sensing in the pool where the set is located. -/
@[req "REQ-38321-5.22.1.10.2-001" "REQ-38321-5.22.1.10.2-002"]
def slIucInfoReceived (scheme1 nonPreferred sensing : Bool) : Bool :=
  scheme1 && nonPreferred && sensing

/-! ## SL-PRS resource request (5.22.1.12) -/

/-- The SL-PRS Resource Request is triggered when aperiodic SL-PRS is triggered and resource
allocation scheme 1 is configured. -/
@[req "REQ-38321-5.22.1.12-001" "REQ-38321-5.22.1.12-002"]
def slPrsRequestTrigger (scheme1 aperiodicPrs : Bool) : Bool := scheme1 && aperiodicPrs

/-- With the UL-SCH resources available for a new transmission that accommodate the SL-PRS
Resource Request MAC CE plus subheader, it is generated; otherwise an SR is triggered. -/
@[req "REQ-38321-5.22.1.12-003" "REQ-38321-5.22.1.12-004" "REQ-38321-5.22.1.12-005"]
def slPrsRequestStep (triggered ulAvailable accommodates : Bool) : List SlCeAction :=
  if triggered then (if ulAvailable && accommodates then [.generateCe] else [.triggerSr]) else []

/-- The triggered request is cancelled when a MAC PDU with the MAC CE indicating the request for all
pending aperiodic SL-PRS transmissions since the last transmission of the MAC CE is transmitted
(and may be cancelled when the SL grant accommodates all of them: the UE's choice `chooseCancel`). -/
@[req "REQ-38321-5.22.1.12-006" "REQ-38321-5.22.1.12-007"]
def slPrsRequestCancelled (pduWithCeForAll grantAccommodatesAll chooseCancel : Bool) : Bool :=
  pduWithCeForAll || (grantAccommodatesAll && chooseCancel)

end FiveGLean.TS38321
