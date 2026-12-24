/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 clause 5.7: discontinuous reception (DRX)

In plain words: a UE in RRC_CONNECTED does not have to listen to the PDCCH all
the time. DRX divides time into cycles. At the start of each cycle the UE listens
for `drx-onDurationTimer`; if the network schedules something it keeps listening
while `drx-InactivityTimer` runs; after a transmission with HARQ feedback it
sleeps for the HARQ round-trip time (`drx-HARQ-RTT-Timer`) and then listens
again while a retransmission timer runs. When the inactivity timer ends or a DRX
Command MAC CE arrives the UE moves to the short cycle (for
`drx-ShortCycleTimer` cycles) and then to the long cycle. The UE is in Active
Time whenever one of these timers runs, or another procedure (random access,
a pending scheduling request, ...) requires it.

This module has the cycle-start formulas as executable functions (integer
cycles, and non-integer cycles with the `DRX_SFN_COUNTER` term, computed on
exact rationals `num/den`), the Active Time predicate, and a timed machine for
one DRX group. Timers count ms. A MAC entity with two DRX groups is modelled by
two instances; the NTN timers `HARQ-RTT-Timer*-NTN` are the RTT timers started
with `drx-HARQ-RTT-Timer + UE-gNB RTT` (AMB-9705). Not modelled: sidelink and
MBS (PTM) timers, DCP / LP-WUS decision details (the outcome is an input), CSI
and SRS transmission restrictions outside Active Time, HARQ processes above 15.

Theorems: `activeTime_of_inactivity` (Active Time while `drx-InactivityTimer`
runs, also for the on-duration and retransmission timers), `newTx_starts_inactivity`,
`longStart_periodic`, `shortStart_periodic`, `longStart_at_offset`,
`drxCommand_stops_onDuration_inactivity`, `inactivity_expiry_cycle`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Cycle formulas -/

/-- Subframe number counted from SFN 0: `SFN x 10 + subframe number`. -/
def subframeCount (sfn sub : Nat) : Nat := sfn * 10 + sub

/-- Start of a Short DRX cycle, integer length: `[(SFN x 10) + subframe]
modulo drx-ShortCycle = drx-StartOffset modulo drx-ShortCycle`. -/
def shortStart (shortCycle startOffset sfn sub : Nat) : Bool :=
  decide (subframeCount sfn sub % shortCycle = startOffset % shortCycle)

/-- Start of a Long DRX cycle, integer length: `[(SFN x 10) + subframe]
modulo drx-LongCycle = drx-StartOffset`. -/
def longStart (longCycle startOffset sfn sub : Nat) : Bool :=
  decide (subframeCount sfn sub % longCycle = startOffset)

/-- A non-integer cycle `num/den` ms: `floor([x] modulo (num/den)) = target`
computed exactly: `x mod (num/den) = ((x x den) mod num) / den`. -/
def modFloorEq (x : Int) (num den : Nat) (target : Nat) : Bool :=
  let r := (x * den) % (num : Int)
  decide ((target : Int) * den ≤ r ∧ r < ((target : Int) + 1) * den)

/-- Start of a Short DRX cycle with `drx-NonIntegerShortCycle = num/den`:
`floor([(DRX_SFN_COUNTER x 10240) + (SFN x 10) + subframe - drx-StartOffset]
modulo drx-NonIntegerShortCycle) = 0`. -/
@[req "REQ-38321-5.7-013"]
def shortStartNonInt (num den startOffset counter sfn sub : Nat) : Bool :=
  modFloorEq ((counter * 10240 + subframeCount sfn sub : Nat) - (startOffset : Int)) num den 0

/-- Start of a Long DRX cycle with `drx-NonIntegerLongCycle = num/den`:
`floor([(DRX_SFN_COUNTER x 10240) + (SFN x 10) + subframe] modulo
drx-NonIntegerLongCycle) = drx-StartOffset`. -/
@[req "REQ-38321-5.7-013"]
def longStartNonInt (num den startOffset counter sfn sub : Nat) : Bool :=
  modFloorEq ((counter * 10240 + subframeCount sfn sub : Nat) : Int) num den startOffset

/-- The Long cycle start condition repeats every `drx-LongCycle` subframes. -/
theorem longStart_periodic (L off n : Nat) :
    (decide ((n + L) % L = off) : Bool) = decide (n % L = off) := by simp

theorem shortStart_periodic (L off n : Nat) :
    (decide ((n + L) % L = off % L) : Bool) = decide (n % L = off % L) := by simp

/-- The cycle starts at the subframe given by the offset: the on-duration of
cycle `k` begins at subframe `k x L + off` when `off < L`. -/
theorem longStart_at_offset (L off k : Nat) (h : off < L) :
    longStart L off 0 (k * L + off) = true := by
  unfold longStart subframeCount
  simp only [Nat.zero_mul, Nat.zero_add, decide_eq_true_eq]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt h

/-- `DRX_SFN_COUNTER` initialisation on (re)configuration with
`drx-TimeReferenceSFN` received in the first half of a hyper frame. -/
def initSfnCounter (timeReferenceSfnIncluded : Bool) (sfnAtReception : Nat) : Nat :=
  if timeReferenceSfnIncluded && decide (sfnAtReception ≤ 511) then 1 else 0

/-! ## Timers and configuration -/

/-- HARQ process index (NR has at most 16 DL HARQ processes). -/
abbrev DrxHarqId := Fin 16

/-- Timers of one DRX group. -/
inductive DrxTimer where
  | onDuration
  | inactivity
  | shortCycle
  | rttDl (h : DrxHarqId)
  | retxDl (h : DrxHarqId)
  | rttUl (h : DrxHarqId)
  | retxUl (h : DrxHarqId)
  deriving Repr, DecidableEq

instance : Inhabited DrxTimer := ⟨.onDuration⟩

instance : Enum DrxTimer where
  all := [.onDuration, .inactivity, .shortCycle] ++ (List.finRange 16).map .rttDl
    ++ (List.finRange 16).map .retxDl ++ (List.finRange 16).map .rttUl
    ++ (List.finRange 16).map .retxUl
  complete t := by
    cases t <;> simp [List.mem_append, List.mem_map, List.mem_finRange]
  nodup := by
    set_option maxRecDepth 20000 in decide

/-- RRC parameters of the DRX group, timer values in ms. -/
structure DrxConfig where
  onDurationTicks : Nat
  inactivityTicks : Nat
  retxDlTicks : Nat
  retxUlTicks : Nat
  rttDlTicks : Nat
  rttUlTicks : Nat
  longCycle : Nat
  startOffset : Nat
  /-- `drx-ShortCycle`, if configured. -/
  shortCycle : Option Nat := none
  /-- `drx-ShortCycleTimer`: number of short cycles. -/
  shortCycleTimerCycles : Nat := 1
  deriving Repr

/-- Which cycle the group uses. -/
inductive CycleKind where
  | short
  | long
  deriving Repr, DecidableEq

/-- State of one DRX group. -/
structure DrxState where
  cycle : CycleKind := .long
  /-- DL HARQ processes whose last data was not successfully decoded. -/
  notDecoded : List DrxHarqId := []
  deriving Repr

/-- Which HARQ RTT timer a DL or UL HARQ process of the group starts (5.7). -/
inductive RttMode where
  /-- No `downlinkHARQ-FeedbackDisabled` / `uplinkHARQ-Mode` in the Serving Cell:
  `drx-HARQ-RTT-TimerDL` / `UL`. -/
  | plain
  /-- Cell with `downlinkHARQ-FeedbackDisabled` and a process with HARQ feedback
  enabled (DL), or cell with `uplinkHARQ-Mode` and a `HARQModeA` process (UL):
  the NTN timer, set to the drx value plus the latest UE-gNB RTT. -/
  | ntn (ueGnbRtt : Nat)
  /-- The cell has the configuration but this process has HARQ feedback disabled
  (DL) or is `HARQModeB` (UL): no RTT timer is started. -/
  | noTimer
  deriving Repr, DecidableEq

/-- The RTT timer command of a process, given the base value of the timer. -/
def RttMode.startCmds (m : RttMode) (t : DrxTimer) (base : Nat) : List (TimerCmd DrxTimer) :=
  match m with
  | .plain => [.start t base]
  | .ntn rtt => [.start t (base + rtt)]
  | .noTimer => []

/-- The DL HARQ RTT timer of a process after the DL HARQ feedback: in a cell with
`downlinkHARQ-FeedbackDisabled`, `HARQ-RTT-TimerDL-NTN` (drx value plus the latest UE-gNB
RTT) for a process with HARQ feedback enabled and no timer otherwise; else
`drx-HARQ-RTT-TimerDL`. Called at the first symbol after the end of the transmission that
carries the feedback (clause 5.7). -/
def dlRttStart (cellFeedbackDisabled procFeedbackEnabled : Bool) (ueGnbRtt : Nat)
    (h : DrxHarqId) (rttDlTicks : Nat) : List (TimerCmd DrxTimer) :=
  (if cellFeedbackDisabled then
    (if procFeedbackEnabled then RttMode.ntn ueGnbRtt else RttMode.noTimer)
  else RttMode.plain).startCmds (.rttDl h) rttDlTicks

/-- Inputs of the DRX group. -/
inductive DrxInput where
  /-- Beginning of a subframe; `onDurationAllowed` is the outcome of the DCP
  / LP-WUS conditions for the Long cycle (true when DCP is not configured). -/
  | subframe (sfn sub : Nat) (onDurationAllowed : Bool)
  /-- A PDCCH indicates a new transmission (DL, UL or SL) in the group; a PDCCH
  activating SPS or configured grant Type 2 counts. -/
  | newTx
  /-- A DL transmission for a HARQ process (PDCCH or configured assignment):
  the retransmission timer stops. -/
  | dlTx (h : DrxHarqId)
  /-- The first symbol after the end of the transmission carrying the DL HARQ
  feedback of a process: the RTT timer starts. -/
  | firstSymbolAfterDlHarqFeedback (h : DrxHarqId)
      (cellFeedbackDisabled procFeedbackEnabled : Bool) (ueGnbRtt : Nat)
  /-- Decoding result of the DL data of a HARQ process. -/
  | dlResult (h : DrxHarqId) (ok : Bool)
  /-- A UL transmission for a HARQ process (PDCCH or configured grant). -/
  | ulTx (h : DrxHarqId) (mode : RttMode)
  /-- Acknowledgement received for a UL HARQ process. -/
  | ulAck (h : DrxHarqId)
  /-- DRX Command MAC CE (via PDCCH or configured assignment for unicast). -/
  | drxCommand
  | longDrxCommand

/-- Outputs: the cycle start decisions, for observation. -/
inductive DrxOutput where
  | onDurationStarted
  | useShortCycle
  | useLongCycle
  deriving Repr, DecidableEq

/-- Timer commands and cycle change when `drx-InactivityTimer` expires or a DRX
Command arrives: short cycle if configured, else long. -/
def enterCycle (c : DrxConfig) : CycleKind × List (TimerCmd DrxTimer) × List DrxOutput :=
  match c.shortCycle with
  | some sc => (.short, [.start .shortCycle (c.shortCycleTimerCycles * sc)], [.useShortCycle])
  | none => (.long, [], [.useLongCycle])

/-- The handler of one DRX group. -/
def drxHandle (c : DrxConfig) (_ : TCtx DrxTimer) (s : DrxState) :
    TEvent DrxInput DrxTimer → DrxState × List (TimerCmd DrxTimer) × List DrxOutput
  | .input (.subframe sfn sub allowed) =>
    let start : Bool :=
      match s.cycle, c.shortCycle with
      | .short, some sc => shortStart sc c.startOffset sfn sub
      | _, _ => longStart c.longCycle c.startOffset sfn sub && allowed
    if start then (s, [.start .onDuration c.onDurationTicks], [.onDurationStarted])
    else (s, [], [])
  | .input .newTx => (s, [.start .inactivity c.inactivityTicks], [])
  | .input (.dlTx h) => (s, [.stop (.retxDl h)], [])
  | .input (.firstSymbolAfterDlHarqFeedback h cellDisabled procEnabled rtt) =>
    (s, dlRttStart cellDisabled procEnabled rtt h c.rttDlTicks, [])
  | .input (.dlResult h ok) =>
    ({ s with notDecoded := if ok then s.notDecoded.filter (· ≠ h)
                            else if h ∈ s.notDecoded then s.notDecoded else h :: s.notDecoded },
      [], [])
  | .input (.ulTx h mode) =>
    (s, mode.startCmds (.rttUl h) c.rttUlTicks ++ [.stop (.retxUl h)], [])
  | .input (.ulAck h) => (s, [.stop (.retxUl h)], [])
  | .input .drxCommand =>
    let r := enterCycle c
    ({ s with cycle := r.1 }, [.stop .onDuration, .stop .inactivity] ++ r.2.1, r.2.2)
  | .input .longDrxCommand =>
    ({ s with cycle := .long }, [.stop .onDuration, .stop .inactivity, .stop .shortCycle],
      [.useLongCycle])
  | .expiry .inactivity =>
    let r := enterCycle c
    ({ s with cycle := r.1 }, r.2.1, r.2.2)
  | .expiry .shortCycle => ({ s with cycle := .long }, [], [.useLongCycle])
  | .expiry (.rttDl h) =>
    (s, if h ∈ s.notDecoded then [.start (.retxDl h) c.retxDlTicks] else [], [])
  | .expiry (.rttUl h) => (s, [.start (.retxUl h) c.retxUlTicks], [])
  | .expiry _ => (s, [], [])

/-- One DRX group as a timed machine. -/
def DrxMachine (c : DrxConfig) : TimedMachine DrxState DrxInput DrxOutput DrxTimer where
  init := {}
  handle := drxHandle c

/-! ## Active Time -/

/-- Conditions of Active Time that come from other procedures: random access
timers (`ra-ContentionResolutionTimer`, `msgB-ResponseWindow`), a pending SR
sent on PUCCH, a C-RNTI PDCCH awaited after an RAR, RACH-less LTM or handover,
a mode-A UE-initiated CSI report awaiting its PDCCH, and `lpwus-PDCCH-MonitoringTimer`
(started by an LP-WUS indication). -/
structure ActiveFlags where
  raContentionResolutionRunning : Bool := false
  msgBResponseWindowRunning : Bool := false
  srPendingOnPucch : Bool := false
  awaitingCRntiPdcchAfterRar : Bool := false
  rachLessLtmOngoing : Bool := false
  rachLessHoOngoing : Bool := false
  awaitingCsiPdcch : Bool := false
  lpwusMonitoringRunning : Bool := false
  deriving Repr

def ActiveFlags.any (f : ActiveFlags) : Bool :=
  f.raContentionResolutionRunning || f.msgBResponseWindowRunning || f.srPendingOnPucch
  || f.awaitingCRntiPdcchAfterRar || f.rachLessLtmOngoing || f.rachLessHoOngoing
  || f.awaitingCsiPdcch || f.lpwusMonitoringRunning

/-- Some DL or UL retransmission timer runs. -/
def anyRetx (ts : Timers DrxTimer) : Bool :=
  (List.finRange 16).any fun h => ts.isRunning (.retxDl h) || ts.isRunning (.retxUl h)

/-- The group is in Active Time. -/
def activeTime (ts : Timers DrxTimer) (f : ActiveFlags) : Bool :=
  ts.isRunning .onDuration || ts.isRunning .inactivity || anyRetx ts || f.any

/-- Active Time includes the time while `drx-InactivityTimer` runs. -/
theorem activeTime_of_inactivity (ts : Timers DrxTimer) (f : ActiveFlags)
    (h : ts.isRunning .inactivity = true) : activeTime ts f = true := by
  simp [activeTime, h]

theorem activeTime_of_onDuration (ts : Timers DrxTimer) (f : ActiveFlags)
    (h : ts.isRunning .onDuration = true) : activeTime ts f = true := by
  simp [activeTime, h]

theorem activeTime_of_retxDl (ts : Timers DrxTimer) (f : ActiveFlags) (i : DrxHarqId)
    (h : ts.isRunning (.retxDl i) = true) : activeTime ts f = true := by
  simp only [activeTime, anyRetx, Bool.or_eq_true, List.any_eq_true]
  left; right
  exact ⟨i, List.mem_finRange i, by simp [h]⟩

theorem activeTime_of_retxUl (ts : Timers DrxTimer) (f : ActiveFlags) (i : DrxHarqId)
    (h : ts.isRunning (.retxUl i) = true) : activeTime ts f = true := by
  simp only [activeTime, anyRetx, Bool.or_eq_true, List.any_eq_true]
  left; right
  exact ⟨i, List.mem_finRange i, by simp [h]⟩

/-! ## Behaviour -/

/-- A DL transmission stops the retransmission timer of its process. -/
theorem dlTx_stops_retx (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState) (h : DrxHarqId) :
    (drxHandle c ctx s (.input (.dlTx h))).2.1 = [.stop (.retxDl h)] := rfl

/-- At the first symbol after the DL HARQ feedback the RTT timer of the process starts: in a cell
with `downlinkHARQ-FeedbackDisabled`, `HARQ-RTT-TimerDL-NTN` for a process with HARQ feedback
enabled, else `drx-HARQ-RTT-TimerDL`. -/
@[req "REQ-38321-5.7-010" "REQ-38321-5.7-011" "REQ-38321-5.7-012"]
theorem dl_rtt_starts_after_harq_feedback (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState)
    (h : DrxHarqId) (cellFeedbackDisabled procFeedbackEnabled : Bool) (ueGnbRtt : Nat) :
    (drxHandle c ctx s (.input (.firstSymbolAfterDlHarqFeedback h cellFeedbackDisabled
      procFeedbackEnabled ueGnbRtt))).2.1
      = dlRttStart cellFeedbackDisabled procFeedbackEnabled ueGnbRtt h c.rttDlTicks := rfl

/-- For a process with HARQ feedback disabled in a cell with
`downlinkHARQ-FeedbackDisabled`, no RTT timer starts. -/
theorem dlFeedback_noTimer (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState) (h : DrxHarqId)
    (r : Nat) :
    (drxHandle c ctx s (.input (.firstSymbolAfterDlHarqFeedback h true false r))).2.1 = [] := rfl

/-- With feedback enabled in such a cell, the NTN timer is the drx value plus the
UE-gNB RTT. -/
theorem dlFeedback_ntn (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState) (h : DrxHarqId)
    (r : Nat) :
    (drxHandle c ctx s (.input (.firstSymbolAfterDlHarqFeedback h true true r))).2.1
      = [.start (.rttDl h) (c.rttDlTicks + r)] := rfl

/-- `drx-ShortCycleTimer`: with a Short DRX cycle configured, the expiry of
`drx-InactivityTimer` switches to the Short cycle and starts the timer for
`drx-ShortCycleTimer` Short cycles; at its expiry the Long cycle is used again. -/
@[req "REQ-38321-5.7-004"]
theorem short_cycle_followed_for_shortCycleTimer (c : DrxConfig) (ctx : TCtx DrxTimer)
    (s : DrxState) (sc : Nat) (h : c.shortCycle = some sc) :
    (drxHandle c ctx s (.expiry .inactivity)).1.cycle = .short ∧
    (drxHandle c ctx s (.expiry .inactivity)).2.1
      = [.start .shortCycle (c.shortCycleTimerCycles * sc)] ∧
    (drxHandle c ctx s (.expiry .shortCycle)).1.cycle = .long := by
  simp [drxHandle, enterCycle, h]

variable (c : DrxConfig) (ord : ExpiryOrder DrxTimer)

/-- A PDCCH indicating a new transmission starts or restarts
`drx-InactivityTimer`, so the group is in Active Time afterwards. -/
theorem newTx_starts_inactivity (s : TState DrxState DrxTimer) (f : ActiveFlags) :
    activeTime (((DrxMachine c).toMachine ord).step s (.input .newTx)).1.timers f = true := by
  apply activeTime_of_inactivity
  simp [TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react, DrxMachine,
    drxHandle, Timers.start_running]

/-- A DRX Command MAC CE stops the on-duration and inactivity timers. -/
theorem drxCommand_stops_onDuration_inactivity (s : TState DrxState DrxTimer) :
    let s' := (((DrxMachine c).toMachine ord).step s (.input .drxCommand)).1
    s'.timers.isRunning .onDuration = false ∧ s'.timers.isRunning .inactivity = false := by
  simp [TimedMachine.toMachine, TimedMachine.handleEvent, TimedMachine.react, DrxMachine,
    drxHandle, enterCycle]
  split <;> simp [Timers.applyAll, Timers.apply, Timers.start, Timers.stop, Timers.isRunning]

/-- When `drx-InactivityTimer` expires the Short cycle is used if configured,
the Long cycle otherwise. -/
theorem inactivity_expiry_cycle (ctx : TCtx DrxTimer) (s : DrxState) :
    (drxHandle c ctx s (.expiry .inactivity)).1.cycle =
      (if c.shortCycle.isSome then .short else .long) := by
  simp only [drxHandle, enterCycle]
  cases c.shortCycle <;> simp

end FiveGLean.TS38321
