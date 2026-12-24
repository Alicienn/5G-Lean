/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Drx

/-!
# TS 38.321 clauses 5.7, 5.7a and 5.7b: DRX for MBS broadcast and multicast

In plain words: a UE that receives multicast or broadcast services (MBS) can
save power with a DRX functionality of its own for each group identity
(G-RNTI, or G-CS-RNTI for semi-persistent multicast). It works like unicast DRX:
an on-duration timer starts at the beginning of each cycle, an inactivity timer
keeps the UE awake after a new multicast transmission, and for multicast with
HARQ feedback a round-trip timer (`drx-HARQ-RTT-TimerDL-PTM`) and a retransmission
timer (`drx-RetransmissionTimerDL-PTM`) wait for a retransmission. Where the
round trip is long (non-terrestrial networks) the round-trip timer is started
with the extra UE-gNB RTT (`HARQ-RTT-TimerDL-PTM-NTN`).

`MbsDrxMachine` is one such DRX context. It has three modes: broadcast DRX
(5.7a), multicast DRX configured (5.7b) and multicast DRX not configured while a
common frequency resource for multicast is configured and unicast DRX is (the
multicast reception then follows the unicast timers). The machine also stops
the unicast `drx-RetransmissionTimerDL` of the process and starts the unicast
`drx-HARQ-RTT-TimerDL` when the clause says so, so its timer type contains
those unicast timers; a host maps them onto the timers of `DrxMachine`.

Modelling choices: at the beginning of a cycle the timer `slotOffsetPtm` (of the
value `drx-SlotOffsetPTM`, when it is not zero) runs first and its expiry starts
`drx-onDurationTimerPTM`, so the on-duration timer, and with it the Active Time, really
starts after the offset; `onDurationScheduled` announces the cycle start and the offset. The
conditions on the transmission (HARQ feedback enabled, first HARQ-ACK mode, NTN,
RRC_INACTIVE) are inputs (`McTxCtx`).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- The DRX mode of the context (clauses 5.7a and 5.7b). -/
inductive MbsMode where
  /-- Broadcast DRX for a G-RNTI (5.7a). -/
  | broadcast
  /-- Multicast DRX configured for a G-RNTI or G-CS-RNTI (5.7b). -/
  | multicastConfigured
  /-- Multicast DRX not configured, `cfr-ConfigMulticast` configured for an
  active BWP and unicast DRX configured (5.7b). -/
  | multicastUnicastDrx
  deriving Repr, DecidableEq

/-- Timers of an MBS DRX context, plus the unicast timers it acts on. -/
inductive MbsTimer where
  | onDurationPtm
  /-- The wait of `drx-SlotOffsetPTM` before `drx-onDurationTimerPTM` starts. -/
  | slotOffsetPtm
  | inactivityPtm
  | rttPtm (h : DrxHarqId)
  | rttPtmNtn (h : DrxHarqId)
  | retxPtm (h : DrxHarqId)
  /-- Unicast `drx-HARQ-RTT-TimerDL` and `HARQ-RTT-TimerDL-NTN`. -/
  | rttUni (h : DrxHarqId)
  | rttUniNtn (h : DrxHarqId)
  /-- Unicast `drx-RetransmissionTimerDL`. -/
  | retxUni (h : DrxHarqId)
  deriving Repr, DecidableEq

instance : Inhabited MbsTimer := ⟨.onDurationPtm⟩

instance : Enum MbsTimer where
  all := [.onDurationPtm, .slotOffsetPtm, .inactivityPtm] ++ (List.finRange 16).map .rttPtm
    ++ (List.finRange 16).map .rttPtmNtn ++ (List.finRange 16).map .retxPtm
    ++ (List.finRange 16).map .rttUni ++ (List.finRange 16).map .rttUniNtn
    ++ (List.finRange 16).map .retxUni
  complete t := by
    cases t <;> simp [List.mem_append, List.mem_map, List.mem_finRange]
  nodup := by
    set_option maxRecDepth 20000 in decide

/-- RRC parameters and capabilities of the context. Timer values in ms. -/
structure MbsDrxConfig where
  mode : MbsMode
  /-- `drx-onDurationTimerPTM`. -/
  onDurationTicks : Nat := 1
  /-- `drx-SlotOffsetPTM`. -/
  slotOffset : Nat := 0
  /-- `drx-InactivityTimerPTM`. -/
  inactivityTicks : Nat := 1
  /-- `drx-LongCycle-PTM` and `drx-StartOffset-PTM`. -/
  longCycle : Nat := 1
  startOffset : Nat := 0
  /-- `drx-HARQ-RTT-TimerDL-PTM`, if configured. -/
  rttPtmTicks : Option Nat := none
  /-- `drx-RetransmissionTimerDL-PTM`. -/
  retxPtmTicks : Nat := 1
  /-- The unicast `drx-HARQ-RTT-TimerDL`. -/
  rttUniTicks : Nat := 1
  /-- A CS-RNTI is configured. -/
  csRntiConfigured : Bool := false
  /-- The UE supports `harq-RTT-TimerDL-ForNTN-MulticastMBS-r17`. -/
  ntnMulticastCap : Bool := false
  /-- The UE supports `ptm-RetransmissionInactive`. -/
  ptmRetxInactiveCap : Bool := false
  /-- Unicast DRX is configured (otherwise the MAC entity monitors the PDCCH
  continuously for unicast). -/
  unicastDrx : Bool := true
  deriving Repr

/-- How a DL multicast transmission is signalled. -/
inductive McSrc where
  /-- PDCCH addressed to the G-RNTI. -/
  | pdcchGRnti
  /-- PDCCH addressed to the G-CS-RNTI. -/
  | pdcchGCsRnti
  /-- A MAC PDU received in a configured downlink multicast assignment. -/
  | configured
  deriving Repr, DecidableEq

/-- The circumstances of a DL multicast transmission. -/
structure McTxCtx where
  /-- HARQ feedback for MBS multicast is enabled. -/
  feedbackEnabled : Bool := true
  /-- The first HARQ-ACK reporting mode (ack-nack) is used. -/
  ackNack : Bool := true
  /-- The transmission is received on a non-terrestrial network. -/
  ntn : Bool := false
  /-- Multicast in RRC_INACTIVE. -/
  rrcInactive : Bool := false
  /-- The latest available UE-gNB RTT. -/
  rtt : Nat := 0
  deriving Repr

/-- Start of the PTM round-trip timer of a process: with the UE-gNB RTT added
when the NTN variant applies (`HARQ-RTT-TimerDL-PTM-NTN` is set to
`drx-HARQ-RTT-TimerDL-PTM` plus the RTT, then started after the feedback
transmission), else `drx-HARQ-RTT-TimerDL-PTM`. -/
def startRttPtm (c : MbsDrxConfig) (h : DrxHarqId) (useNtn : Bool) (rtt : Nat) :
    List (TimerCmd MbsTimer) :=
  match c.rttPtmTicks with
  | none => []
  | some v => if useNtn then [.start (.rttPtmNtn h) (v + rtt)] else [.start (.rttPtm h) v]

/-- Same for the unicast round-trip timer (`HARQ-RTT-TimerDL-NTN` equals
`drx-HARQ-RTT-TimerDL` plus the RTT). -/
def startRttUni (c : MbsDrxConfig) (h : DrxHarqId) (useNtn : Bool) (rtt : Nat) :
    List (TimerCmd MbsTimer) :=
  if useNtn then [.start (.rttUniNtn h) (c.rttUniTicks + rtt)] else [.start (.rttUni h) c.rttUniTicks]

/-- Whether unicast RTT timer actions apply for the given DL multicast source. -/
def mcUniAllowed (c : MbsDrxConfig) (src : McSrc) : Bool :=
  match src with
  | .pdcchGRnti => true
  | .pdcchGCsRnti | .configured => c.csRntiConfigured

/-- Timer commands when multicast DRX is not configured and unicast DRX is
configured: stop `drx-RetransmissionTimerDL` and, when allowed with ack-nack
and HARQ feedback enabled, start `HARQ-RTT-TimerDL-NTN` or `drx-HARQ-RTT-TimerDL`. -/
def mcDlUnicastDrxCmds (c : MbsDrxConfig) (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  let useNtn := x.ntn && c.ntnMulticastCap
  [.stop (.retxUni h)]
    ++ (if mcUniAllowed c src && x.ackNack && x.feedbackEnabled then startRttUni c h useNtn x.rtt
        else [])

/-- PTM round-trip timer commands for a configured multicast DL assignment with
HARQ feedback enabled (5.7b). -/
def mcDlCfgFbPtmCmds (c : MbsDrxConfig) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  startRttPtm c h (x.ntn && c.ntnMulticastCap) x.rtt

/-- Unicast round-trip timer commands for a configured multicast DL assignment
with HARQ feedback enabled, ack-nack mode and CS-RNTI configured (5.7b). -/
def mcDlCfgFbUniCmds (c : MbsDrxConfig) (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  if x.ackNack && mcUniAllowed c src then
    startRttUni c h (x.ntn && c.ntnMulticastCap) x.rtt
  else []

/-- PTM round-trip timer commands for a configured multicast DL assignment
without HARQ feedback when `drx-HARQ-RTT-TimerDL-PTM` is configured (5.7b). -/
def mcDlCfgNoFbPtmCmds (c : MbsDrxConfig) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  if c.rttPtmTicks.isSome then startRttPtm c h (x.ntn && c.ntnMulticastCap) x.rtt else []

/-- Stop PTM and unicast retransmission timers on a configured multicast DL assignment (5.7b). -/
def mcDlCfgStopRetxCmds (h : DrxHarqId) : List (TimerCmd MbsTimer) :=
  [.stop (.retxPtm h), .stop (.retxUni h)]

/-- PTM round-trip timer commands for a PDCCH multicast DL transmission with
HARQ feedback enabled (5.7b). -/
def mcDlPdcchFbPtmCmds (c : MbsDrxConfig) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  startRttPtm c h (x.ntn && c.ntnMulticastCap) x.rtt

/-- Unicast round-trip timer commands for a PDCCH multicast DL transmission
with HARQ feedback enabled and ack-nack mode (5.7b). -/
def mcDlPdcchFbUniCmds (c : MbsDrxConfig) (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  if x.ackNack && mcUniAllowed c src then
    startRttUni c h (x.ntn && c.ntnMulticastCap) x.rtt
  else []

/-- PTM round-trip timer commands for a PDCCH multicast DL transmission in
RRC_INACTIVE without HARQ feedback when `ptm-RetransmissionInactive` applies (5.7b). -/
def mcDlPdcchInactiveNoFbCmds (c : MbsDrxConfig) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  if x.ntn && c.ptmRetxInactiveCap then startRttPtm c h true x.rtt
  else if c.ptmRetxInactiveCap then startRttPtm c h false x.rtt
  else []

/-- PTM round-trip timer commands for a PDCCH multicast DL transmission without
HARQ feedback when `drx-HARQ-RTT-TimerDL-PTM` is configured (5.7b). -/
def mcDlPdcchNoFbPtmCmds (c : MbsDrxConfig) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  if c.rttPtmTicks.isSome then startRttPtm c h (x.ntn && c.ntnMulticastCap) x.rtt else []

/-- Stop PTM and unicast retransmission timers on a PDCCH multicast DL transmission (5.7b). -/
def mcDlPdcchStopRetxCmds (h : DrxHarqId) : List (TimerCmd MbsTimer) :=
  [.stop (.retxPtm h), .stop (.retxUni h)]

/-- The timer commands for a DL multicast transmission (PDCCH or configured
assignment) for HARQ process `h` (clause 5.7b). -/
def mcDlCmds (c : MbsDrxConfig) (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  match c.mode with
  | .broadcast => []
  | .multicastUnicastDrx => mcDlUnicastDrxCmds c src x h
  | .multicastConfigured =>
    match src with
    | .configured =>
      (if x.feedbackEnabled then mcDlCfgFbPtmCmds c x h ++ mcDlCfgFbUniCmds c src x h
       else mcDlCfgNoFbPtmCmds c x h)
      ++ mcDlCfgStopRetxCmds h
    | .pdcchGRnti | .pdcchGCsRnti =>
      (if x.feedbackEnabled then mcDlPdcchFbPtmCmds c x h ++ mcDlPdcchFbUniCmds c src x h
       else if c.rttPtmTicks.isSome then
         (if x.rrcInactive then mcDlPdcchInactiveNoFbCmds c x h
          else mcDlPdcchNoFbPtmCmds c x h)
       else [])
      ++ mcDlPdcchStopRetxCmds h

/-- State of an MBS DRX context: the processes whose last data was not
successfully decoded. -/
structure MbsState where
  notDecoded : List DrxHarqId := []
  deriving Repr

/-- Inputs of the context. -/
inductive MbsInput where
  /-- Beginning of a subframe. -/
  | beginningOfSubframe (sfn sub : Nat)
  /-- A PDCCH occasion for the G-RNTI or G-CS-RNTI. -/
  | occasion
  /-- A PDCCH occasion for the unicast RNTIs. -/
  | unicastOccasion
  /-- A unicast DL transmission (PDCCH or configured downlink assignment). -/
  | unicastDl (h : DrxHarqId)
  /-- A DL multicast (or broadcast) transmission for a process. -/
  | mcDl (h : DrxHarqId) (src : McSrc) (x : McTxCtx)
  /-- The first symbol after the end of a PDCCH reception that indicates a new DL
  multicast / broadcast transmission (an SPS activation counts). -/
  | firstSymbolAfterPdcchNewMcTx
  /-- Decoding result of the DL data of a process. -/
  | dlResult (h : DrxHarqId) (ok : Bool)
  /-- A DRX Command MAC CE by a PDCCH addressed to a G-RNTI or G-CS-RNTI, or in
  a configured downlink multicast assignment. -/
  | drxCommand

/-- Outputs. -/
inductive MbsOutput where
  /-- Start `drx-onDurationTimerPTM` after `drx-SlotOffsetPTM`. -/
  | onDurationScheduled (slotOffset : Nat)
  /-- Monitor the PDCCH for the G-RNTI / G-CS-RNTI. -/
  | monitorPdcch
  /-- Monitor the PDCCH for the unicast RNTIs. -/
  | monitorPdcchUnicast
  deriving Repr, DecidableEq

/-- The context is in Active Time for its G-RNTI / G-CS-RNTI: the on-duration or
inactivity timer runs, or (multicast) a PTM retransmission timer runs. -/
def mbsActiveTime (c : MbsDrxConfig) (ts : Timers MbsTimer) : Bool :=
  ts.isRunning .onDurationPtm || ts.isRunning .inactivityPtm
  || (c.mode != .broadcast && (List.finRange 16).any fun h => ts.isRunning (.retxPtm h))

/-- Whether PDCCH must be monitored on an occasion for this MBS context:
always when multicast DRX is not configured (unicast DRX applies), else in
Active Time (clauses 5.7a and 5.7b). -/
def mbsShouldMonitorOccasion (c : MbsDrxConfig) (ts : Timers MbsTimer) : Bool :=
  c.mode == .multicastUnicastDrx || mbsActiveTime c ts

/-- The unicast PDCCH is monitored continuously: unicast DRX is not configured
and multicast DRX is configured (clause 5.7). -/
def mbsMonitorsUnicast (c : MbsDrxConfig) : Bool :=
  !c.unicastDrx && c.mode == .multicastConfigured

/-- On a unicast DL transmission of process `h` (PDCCH or configured downlink
assignment), without unicast DRX and with multicast DRX, the PTM
retransmission timer of the process stops. -/
def mbsUnicastDlCmds (c : MbsDrxConfig) (h : DrxHarqId) : List (TimerCmd MbsTimer) :=
  if mbsMonitorsUnicast c then [.stop (.retxPtm h)] else []

/-- At the beginning of subframe `sub` of frame `sfn`, when the cycle formula
holds, `drx-onDurationTimerPTM` starts after `drx-SlotOffsetPTM`. -/
def mbsCycleStart (c : MbsDrxConfig) (sfn sub : Nat) :
    List (TimerCmd MbsTimer) × List MbsOutput :=
  if longStart c.longCycle c.startOffset sfn sub && c.mode != .multicastUnicastDrx then
    if c.slotOffset = 0 then
      ([.start .onDurationPtm c.onDurationTicks], [.onDurationScheduled 0])
    else ([.start .slotOffsetPtm c.slotOffset], [.onDurationScheduled c.slotOffset])
  else ([], [])

/-- A PDCCH indicating a new broadcast or multicast transmission in Active Time
starts or restarts `drx-InactivityTimerPTM`. -/
def mbsNewTxCmds (c : MbsDrxConfig) (ts : Timers MbsTimer) : List (TimerCmd MbsTimer) :=
  if mbsActiveTime c ts then [.start .inactivityPtm c.inactivityTicks] else []

/-- A DRX Command MAC CE for the G-RNTI or G-CS-RNTI stops
`drx-onDurationTimerPTM` (also while it waits for its slot offset) and
`drx-InactivityTimerPTM`. -/
def mbsDrxCommandCmds : List (TimerCmd MbsTimer) :=
  [.stop .onDurationPtm, .stop .slotOffsetPtm, .stop .inactivityPtm]

/-- Expiry of a PTM round-trip timer (terrestrial or NTN) of a process whose
data was not successfully decoded starts `drx-RetransmissionTimerDL-PTM`. -/
def mbsRttExpiryCmds (c : MbsDrxConfig) (s : MbsState) (h : DrxHarqId) :
    List (TimerCmd MbsTimer) :=
  if h ∈ s.notDecoded then [.start (.retxPtm h) c.retxPtmTicks] else []

/-- The handler of one MBS DRX context. -/
def mbsHandle (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState) :
    TEvent MbsInput MbsTimer → MbsState × List (TimerCmd MbsTimer) × List MbsOutput
  | .input (.beginningOfSubframe sfn sub) => (s, mbsCycleStart c sfn sub)
  | .input .occasion =>
    if mbsShouldMonitorOccasion c ctx.timers then (s, [], [.monitorPdcch])
    else (s, [], [])
  | .input .unicastOccasion =>
    if mbsMonitorsUnicast c then (s, [], [.monitorPdcchUnicast]) else (s, [], [])
  | .input (.unicastDl h) => (s, mbsUnicastDlCmds c h, [])
  | .input (.mcDl h src x) =>
    -- With multicast DRX, a PDCCH transmission is only monitored in Active Time.
    if src != .configured && c.mode == .multicastConfigured && !mbsActiveTime c ctx.timers then
      (s, [], [])
    else (s, mcDlCmds c src x h, [])
  | .input .firstSymbolAfterPdcchNewMcTx => (s, mbsNewTxCmds c ctx.timers, [])
  | .input (.dlResult h ok) =>
    ({ notDecoded := if ok then s.notDecoded.filter (· ≠ h)
                     else if h ∈ s.notDecoded then s.notDecoded else h :: s.notDecoded }, [], [])
  | .input .drxCommand => (s, mbsDrxCommandCmds, [])
  | .expiry .slotOffsetPtm => (s, [.start .onDurationPtm c.onDurationTicks], [])
  | .expiry (.rttPtm h) => (s, mbsRttExpiryCmds c s h, [])
  | .expiry (.rttPtmNtn h) => (s, mbsRttExpiryCmds c s h, [])
  | .expiry _ => (s, [], [])

/-- One MBS DRX context as a timed machine. For a broadcast context the clause
5.7a applies (the on-duration and inactivity timers of the G-RNTI), for a
multicast context 5.7b. -/
def MbsDrxMachine (c : MbsDrxConfig) : TimedMachine MbsState MbsInput MbsOutput MbsTimer where
  init := {}
  handle := mbsHandle c

/-! ### Properties -/

/-- A DRX Command MAC CE stops `drx-onDurationTimerPTM` (also while it waits for
its slot offset) and `drx-InactivityTimerPTM`. -/
@[req "REQ-38321-5.7-040" "REQ-38321-5.7-041"]
theorem mbs_drxCommand_stops (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState) :
    (mbsHandle c ctx s (.input .drxCommand)).2.1
      = [.stop .onDurationPtm, .stop .slotOffsetPtm, .stop .inactivityPtm] :=
  rfl

/-- The cycle start condition of the PTM DRX is the Long cycle formula with
`drx-LongCycle-PTM` and `drx-StartOffset-PTM`; with a non-zero
`drx-SlotOffsetPTM` the cycle start only starts the offset wait, not the
on-duration timer. -/
theorem mbs_cycle_start_waits_offset (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode ≠ .multicastUnicastDrx) (sfn sub : Nat)
    (h : longStart c.longCycle c.startOffset sfn sub = true) (ho : c.slotOffset ≠ 0) :
    mbsHandle c ctx s (.input (.beginningOfSubframe sfn sub)) =
      (s, [.start .slotOffsetPtm c.slotOffset], [.onDurationScheduled c.slotOffset]) := by
  simp [mbsHandle, mbsCycleStart, h, hm, ho]

/-- Without an offset the on-duration timer starts at the cycle start. -/
theorem mbs_cycle_start_no_offset (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode ≠ .multicastUnicastDrx) (sfn sub : Nat)
    (h : longStart c.longCycle c.startOffset sfn sub = true) (ho : c.slotOffset = 0) :
    mbsHandle c ctx s (.input (.beginningOfSubframe sfn sub)) =
      (s, [.start .onDurationPtm c.onDurationTicks], [.onDurationScheduled 0]) := by
  simp [mbsHandle, mbsCycleStart, h, hm, ho]

/-- When the cycle formula holds, `drx-onDurationTimerPTM` starts after `drx-SlotOffsetPTM`
counted from the beginning of the subframe. -/
@[req "REQ-38321-5.7-016" "REQ-38321-5.7-042"]
theorem mbs_onDurationPtm_starts_after_slot_offset (c : MbsDrxConfig) (ctx : TCtx MbsTimer)
    (s : MbsState) (hm : c.mode ≠ .multicastUnicastDrx) (sfn sub : Nat)
    (h : longStart c.longCycle c.startOffset sfn sub = true) (ho : c.slotOffset ≠ 0) :
    (mbsHandle c ctx s (.input (.beginningOfSubframe sfn sub))).2.1
      = [.start .slotOffsetPtm c.slotOffset] ∧
    (mbsHandle c ctx s (.expiry .slotOffsetPtm)).2.1
      = [.start .onDurationPtm c.onDurationTicks] :=
  ⟨by simp [mbsHandle, mbsCycleStart, h, hm, ho], rfl⟩

/-- After `drx-SlotOffsetPTM`, `drx-onDurationTimerPTM` starts. -/
theorem mbs_onDuration_after_offset (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState) :
    (mbsHandle c ctx s (.expiry .slotOffsetPtm)).2.1 = [.start .onDurationPtm c.onDurationTicks] :=
  rfl

/-- A new multicast or broadcast transmission signalled by a PDCCH while the context is in Active
Time starts or restarts `drx-InactivityTimerPTM` in the first symbol after the PDCCH reception. -/
@[req "REQ-38321-5.7-018" "REQ-38321-5.7-058"]
theorem mbs_mcNew_starts_inactivity (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (h : mbsActiveTime c ctx.timers = true) :
    (mbsHandle c ctx s (.input .firstSymbolAfterPdcchNewMcTx)).2.1 = [.start .inactivityPtm c.inactivityTicks] := by
  simp [mbsHandle, mbsNewTxCmds, h]

/-- The PDCCH for the G-RNTI or G-CS-RNTI is monitored in Active Time. -/
@[req "REQ-38321-5.7-017" "REQ-38321-5.7-043"]
theorem mbs_monitor_in_active_time (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (h : mbsActiveTime c ctx.timers = true) :
    (mbsHandle c ctx s (.input .occasion)).2.2 = [.monitorPdcch] := by
  simp [mbsHandle, mbsShouldMonitorOccasion, h]

/-- With multicast DRX not configured (`cfr-ConfigMulticast` configured and unicast DRX
configured), the PDCCH for the G-RNTI or G-CS-RNTI is monitored on every occasion. -/
@[req "REQ-38321-5.7-021"]
theorem mbs_monitor_without_multicast_drx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (h : c.mode = .multicastUnicastDrx) :
    (mbsHandle c ctx s (.input .occasion)).2.2 = [.monitorPdcch] := by
  simp [mbsHandle, mbsShouldMonitorOccasion, h]

/-- With unicast DRX not configured and multicast DRX configured, the unicast PDCCH is
monitored on every occasion. -/
@[req "REQ-38321-5.7-007"]
theorem mbs_monitor_unicast_without_drx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hu : c.unicastDrx = false) (hm : c.mode = .multicastConfigured) :
    (mbsHandle c ctx s (.input .unicastOccasion)).2.2 = [.monitorPdcchUnicast] := by
  simp [mbsHandle, mbsMonitorsUnicast, hu, hm]

/-- In the same case, a unicast DL transmission (configured assignment or PDCCH) stops
`drx-RetransmissionTimerDL-PTM` of the HARQ process. -/
@[req "REQ-38321-5.7-008"]
theorem mbs_unicastDl_stops_retxPtm (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hu : c.unicastDrx = false) (hm : c.mode = .multicastConfigured) (h : DrxHarqId) :
    (mbsHandle c ctx s (.input (.unicastDl h))).2.1 = [.stop (.retxPtm h)] := by
  simp [mbsHandle, mbsUnicastDlCmds, mbsMonitorsUnicast, hu, hm]

/-- The expiry of `drx-HARQ-RTT-TimerDL-PTM` of a process whose data was not successfully
decoded starts `drx-RetransmissionTimerDL-PTM`. -/
@[req "REQ-38321-5.7-038"]
theorem mbs_rttPtm_expiry_starts_retx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (h : DrxHarqId) (hn : h ∈ s.notDecoded) :
    (mbsHandle c ctx s (.expiry (.rttPtm h))).2.1 = [.start (.retxPtm h) c.retxPtmTicks] := by
  simp [mbsHandle, mbsRttExpiryCmds, hn]

/-- The same at the expiry of `HARQ-RTT-TimerDL-PTM-NTN`. -/
@[req "REQ-38321-5.7-039"]
theorem mbs_rttPtmNtn_expiry_starts_retx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (h : DrxHarqId) (hn : h ∈ s.notDecoded) :
    (mbsHandle c ctx s (.expiry (.rttPtmNtn h))).2.1 = [.start (.retxPtm h) c.retxPtmTicks] := by
  simp [mbsHandle, mbsRttExpiryCmds, hn]

/-- With multicast DRX configured, a DL multicast transmission stops the PTM and
the unicast retransmission timers of the process. -/
@[req "REQ-38321-5.7-036" "REQ-38321-5.7-037"]
theorem mcDl_stops_retx (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    TimerCmd.stop (MbsTimer.retxPtm h) ∈ mcDlCmds c src x h ∧
    TimerCmd.stop (MbsTimer.retxUni h) ∈ mcDlCmds c src x h := by
  cases src <;> simp [mcDlCmds, hm, mcDlCfgStopRetxCmds, mcDlPdcchStopRetxCmds]

/-- With multicast DRX not configured, the unicast retransmission timer stops. -/
@[req "REQ-38321-5.7-022"]
theorem mcDl_unicast_stops_retx (c : MbsDrxConfig) (hm : c.mode = .multicastUnicastDrx)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    TimerCmd.stop (MbsTimer.retxUni h) ∈ mcDlCmds c src x h := by
  simp [mcDlCmds, hm, mcDlUnicastDrxCmds]

/-- With HARQ feedback enabled on an NTN and UE support, the PTM round-trip timer
is the NTN variant set to `drx-HARQ-RTT-TimerDL-PTM` plus the RTT. -/
@[req "REQ-38321-5.7-027" "REQ-38321-5.7-028"]
theorem mcDl_ntn_value (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured) (v : Nat)
    (hv : c.rttPtmTicks = some v) (hc : c.ntnMulticastCap = true) (src : McSrc) (x : McTxCtx)
    (h : DrxHarqId) (hf : x.feedbackEnabled = true) (hn : x.ntn = true) :
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∈ mcDlCmds c src x h := by
  cases src <;>
    simp [mcDlCmds, hm, mcDlCfgFbPtmCmds, mcDlPdcchFbPtmCmds, startRttPtm, hv, hc, hf, hn]

/-- Without NTN or without the UE support, the PTM round-trip timer starts with
`drx-HARQ-RTT-TimerDL-PTM`. -/
@[req "REQ-38321-5.7-029"]
theorem mcDl_terrestrial_value (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured) (v : Nat)
    (hv : c.rttPtmTicks = some v) (src : McSrc) (x : McTxCtx)
    (h : DrxHarqId) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttPtm h) v ∈ mcDlCmds c src x h := by
  cases src <;>
    simp [mcDlCmds, hm, mcDlCfgFbPtmCmds, mcDlPdcchFbPtmCmds, startRttPtm, hv, hf, hn]

/-- With multicast DRX not configured, ack-nack mode and HARQ feedback enabled, on
an NTN with UE support the unicast round-trip timer is the NTN variant set to
`drx-HARQ-RTT-TimerDL` plus the RTT. -/
@[req "REQ-38321-5.7-023" "REQ-38321-5.7-024"]
theorem mcDl_unicast_rtt_ntn (c : MbsDrxConfig) (hm : c.mode = .multicastUnicastDrx)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) (ha : mcUniAllowed c src = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true) (hn : x.ntn = true)
    (hc : c.ntnMulticastCap = true) :
    TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt) ∈ mcDlCmds c src x h := by
  simp [mcDlCmds, hm, mcDlUnicastDrxCmds, startRttUni, ha, hk, hf, hn, hc]

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL` starts. -/
@[req "REQ-38321-5.7-025"]
theorem mcDl_unicast_rtt_plain (c : MbsDrxConfig) (hm : c.mode = .multicastUnicastDrx)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) (ha : mcUniAllowed c src = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks ∈ mcDlCmds c src x h := by
  simp [mcDlCmds, hm, mcDlUnicastDrxCmds, startRttUni, ha, hk, hf, hn]

/-- Configured multicast assignment with HARQ feedback enabled, ack-nack mode and
CS-RNTI configured, on an NTN with UE support: the NTN unicast round-trip timer. -/
@[req "REQ-38321-5.7-030" "REQ-38321-5.7-031"]
theorem mcDl_cfg_uni_ntn (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured)
    (x : McTxCtx) (h : DrxHarqId) (hcs : c.csRntiConfigured = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true) (hn : x.ntn = true)
    (hc : c.ntnMulticastCap = true) :
    TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt)
      ∈ mcDlCmds c .configured x h := by
  simp [mcDlCmds, hm, mcDlCfgFbUniCmds, mcUniAllowed, startRttUni, hcs, hk, hf, hn, hc]

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL` starts. -/
@[req "REQ-38321-5.7-032"]
theorem mcDl_cfg_uni_plain (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured)
    (x : McTxCtx) (h : DrxHarqId) (hcs : c.csRntiConfigured = true)
    (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks ∈ mcDlCmds c .configured x h := by
  simp [mcDlCmds, hm, mcDlCfgFbUniCmds, mcUniAllowed, startRttUni, hcs, hk, hf, hn]

/-- Configured multicast assignment without HARQ feedback, with
`drx-HARQ-RTT-TimerDL-PTM` configured, on an NTN with UE support. -/
@[req "REQ-38321-5.7-033" "REQ-38321-5.7-034"]
theorem mcDl_cfg_nofb_ntn (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured)
    (v : Nat) (hv : c.rttPtmTicks = some v) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt) ∈ mcDlCmds c .configured x h := by
  simp [mcDlCmds, hm, mcDlCfgNoFbPtmCmds, startRttPtm, hv, hf, hn, hc]

/-- Same without NTN or UE support: `drx-HARQ-RTT-TimerDL-PTM` starts. -/
@[req "REQ-38321-5.7-035"]
theorem mcDl_cfg_nofb_plain (c : MbsDrxConfig) (hm : c.mode = .multicastConfigured)
    (v : Nat) (hv : c.rttPtmTicks = some v) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = false) (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttPtm h) v ∈ mcDlCmds c .configured x h := by
  simp [mcDlCmds, hm, mcDlCfgNoFbPtmCmds, startRttPtm, hv, hf, hn]

/-- With multicast DRX configured, a PDCCH multicast transmission received in
Active Time produces the commands of `mcDlCmds`. -/
theorem mbsHandle_pdcch_active (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (ha : mbsActiveTime c ctx.timers = true) (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 = mcDlCmds c src x h := by
  simp [mbsHandle, ha]

/-- PDCCH multicast transmission in Active Time with HARQ feedback enabled, on an
NTN with UE support: the NTN PTM round-trip timer. -/
@[req "REQ-38321-5.7-044" "REQ-38321-5.7-045"]
theorem mcDl_pdcch_fb_ptm_ntn (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (v : Nat) (hv : c.rttPtmTicks = some v) (src : McSrc) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = true) (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  rw [mbsHandle_pdcch_active c ctx s ha]
  exact mcDl_ntn_value c hm v hv hc src x h hf hn

/-- Same without NTN or UE support. -/
@[req "REQ-38321-5.7-046"]
theorem mcDl_pdcch_fb_ptm_plain (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (v : Nat) (hv : c.rttPtmTicks = some v) (src : McSrc) (x : McTxCtx) (h : DrxHarqId)
    (hf : x.feedbackEnabled = true) (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttPtm h) v
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  rw [mbsHandle_pdcch_active c ctx s ha]
  exact mcDl_terrestrial_value c hm v hv src x h hf hn

/-- PDCCH multicast transmission in Active Time, HARQ feedback enabled, ack-nack
mode, G-RNTI or G-CS-RNTI with CS-RNTI, on an NTN with UE support: the NTN unicast
round-trip timer. -/
@[req "REQ-38321-5.7-047" "REQ-38321-5.7-048"]
theorem mcDl_pdcch_fb_uni_ntn (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (src : McSrc) (hsrc : src ≠ .configured) (hu : mcUniAllowed c src = true)
    (x : McTxCtx) (h : DrxHarqId) (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    TimerCmd.start (MbsTimer.rttUniNtn h) (c.rttUniTicks + x.rtt)
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  have h1 : mcDlPdcchFbUniCmds c src x h = [.start (.rttUniNtn h) (c.rttUniTicks + x.rtt)] := by
    unfold mcDlPdcchFbUniCmds startRttUni
    rw [hk, hu, hn, hc]; rfl
  rw [mbsHandle_pdcch_active c ctx s ha]
  cases src
  · simp [mcDlCmds, hm, hf, h1]
  · simp [mcDlCmds, hm, hf, h1]
  · exact absurd rfl hsrc

/-- Same without NTN or UE support. -/
@[req "REQ-38321-5.7-049"]
theorem mcDl_pdcch_fb_uni_plain (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (src : McSrc) (hsrc : src ≠ .configured) (hu : mcUniAllowed c src = true)
    (x : McTxCtx) (h : DrxHarqId) (hk : x.ackNack = true) (hf : x.feedbackEnabled = true)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttUni h) c.rttUniTicks
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  have h1 : mcDlPdcchFbUniCmds c src x h = [.start (.rttUni h) c.rttUniTicks] := by
    unfold mcDlPdcchFbUniCmds startRttUni
    rw [hk, hu, hn]; rfl
  rw [mbsHandle_pdcch_active c ctx s ha]
  cases src
  · simp [mcDlCmds, hm, hf, h1]
  · simp [mcDlCmds, hm, hf, h1]
  · exact absurd rfl hsrc

/-- PDCCH multicast transmission in Active Time in RRC_INACTIVE without HARQ
feedback, on an NTN, with `drx-HARQ-RTT-TimerDL-PTM` configured and
`ptm-RetransmissionInactive` supported. -/
@[req "REQ-38321-5.7-050" "REQ-38321-5.7-051"]
theorem mcDl_pdcch_inactive_ntn (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (v : Nat) (hv : c.rttPtmTicks = some v) (src : McSrc) (hsrc : src ≠ .configured)
    (x : McTxCtx) (h : DrxHarqId) (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = true)
    (hn : x.ntn = true) (hc : c.ptmRetxInactiveCap = true) :
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  have h1 : mcDlPdcchInactiveNoFbCmds c x h = [.start (.rttPtmNtn h) (v + x.rtt)] := by
    simp [mcDlPdcchInactiveNoFbCmds, startRttPtm, hv, hn, hc]
  rw [mbsHandle_pdcch_active c ctx s ha]
  cases src
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · exact absurd rfl hsrc

/-- Same without NTN: `drx-HARQ-RTT-TimerDL-PTM` starts. -/
@[req "REQ-38321-5.7-052"]
theorem mcDl_pdcch_inactive_plain (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (v : Nat) (hv : c.rttPtmTicks = some v) (src : McSrc) (hsrc : src ≠ .configured)
    (x : McTxCtx) (h : DrxHarqId) (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = true)
    (hn : x.ntn = false) (hc : c.ptmRetxInactiveCap = true) :
    TimerCmd.start (MbsTimer.rttPtm h) v
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  have h1 : mcDlPdcchInactiveNoFbCmds c x h = [.start (.rttPtm h) v] := by
    simp [mcDlPdcchInactiveNoFbCmds, startRttPtm, hv, hn, hc]
  rw [mbsHandle_pdcch_active c ctx s ha]
  cases src
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · exact absurd rfl hsrc

/-- PDCCH multicast transmission in Active Time without HARQ feedback, outside
RRC_INACTIVE, with `drx-HARQ-RTT-TimerDL-PTM` configured, on an NTN with UE
support. -/
@[req "REQ-38321-5.7-053" "REQ-38321-5.7-054"]
theorem mcDl_pdcch_nofb_ntn (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (v : Nat) (hv : c.rttPtmTicks = some v) (src : McSrc) (hsrc : src ≠ .configured)
    (x : McTxCtx) (h : DrxHarqId) (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = false)
    (hn : x.ntn = true) (hc : c.ntnMulticastCap = true) :
    TimerCmd.start (MbsTimer.rttPtmNtn h) (v + x.rtt)
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  have h1 : mcDlPdcchNoFbPtmCmds c x h = [.start (.rttPtmNtn h) (v + x.rtt)] := by
    simp [mcDlPdcchNoFbPtmCmds, startRttPtm, hv, hn, hc]
  rw [mbsHandle_pdcch_active c ctx s ha]
  cases src
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · exact absurd rfl hsrc

/-- Same without NTN or UE support. -/
@[req "REQ-38321-5.7-055"]
theorem mcDl_pdcch_nofb_plain (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (v : Nat) (hv : c.rttPtmTicks = some v) (src : McSrc) (hsrc : src ≠ .configured)
    (x : McTxCtx) (h : DrxHarqId) (hf : x.feedbackEnabled = false) (hr : x.rrcInactive = false)
    (hn : (x.ntn && c.ntnMulticastCap) = false) :
    TimerCmd.start (MbsTimer.rttPtm h) v
      ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  have h1 : mcDlPdcchNoFbPtmCmds c x h = [.start (.rttPtm h) v] := by
    unfold mcDlPdcchNoFbPtmCmds startRttPtm
    rw [hv, hn]; rfl
  rw [mbsHandle_pdcch_active c ctx s ha]
  cases src
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · simp [mcDlCmds, hm, hf, hv, hr, h1]
  · exact absurd rfl hsrc

/-- A PDCCH multicast transmission received in Active Time stops the PTM and the
unicast retransmission timers of the process. -/
@[req "REQ-38321-5.7-056" "REQ-38321-5.7-057"]
theorem mcDl_pdcch_stops_retx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hm : c.mode = .multicastConfigured) (ha : mbsActiveTime c ctx.timers = true)
    (src : McSrc) (x : McTxCtx) (h : DrxHarqId) :
    TimerCmd.stop (MbsTimer.retxPtm h) ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 ∧
    TimerCmd.stop (MbsTimer.retxUni h) ∈ (mbsHandle c ctx s (.input (.mcDl h src x))).2.1 := by
  rw [mbsHandle_pdcch_active c ctx s ha]
  exact mcDl_stops_retx c hm src x h

/-- Expiry of a PTM round-trip timer starts the PTM retransmission timer when the
data was not successfully decoded. -/
theorem mbs_rtt_expiry_starts_retx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (h : DrxHarqId) (hn : h ∈ s.notDecoded) :
    (mbsHandle c ctx s (.expiry (.rttPtm h))).2.1 = [.start (.retxPtm h) c.retxPtmTicks] ∧
    (mbsHandle c ctx s (.expiry (.rttPtmNtn h))).2.1 = [.start (.retxPtm h) c.retxPtmTicks] := by
  simp [mbsHandle, mbsRttExpiryCmds, hn]

/-- Without unicast DRX, a unicast DL transmission stops the PTM retransmission
timer of the process while the PDCCH is monitored continuously. -/
theorem unicast_without_drx (c : MbsDrxConfig) (ctx : TCtx MbsTimer) (s : MbsState)
    (hd : c.unicastDrx = false) (hm : c.mode = .multicastConfigured) (h : DrxHarqId) :
    (mbsHandle c ctx s (.input .unicastOccasion)).2.2 = [.monitorPdcchUnicast] ∧
    (mbsHandle c ctx s (.input (.unicastDl h))).2.1 = [.stop (.retxPtm h)] := by
  simp [mbsHandle, mbsMonitorsUnicast, mbsUnicastDlCmds, hd, hm]

end FiveGLean.TS38321
