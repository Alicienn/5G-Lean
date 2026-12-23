/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon
import FiveGLean.TS36321.Values

/-!
# TS 36.321 clause 5.7: discontinuous reception (DRX)

In plain words: to save battery the phone listens to the control channel only
part of the time. A DRX **cycle** starts with `onDurationTimer`; new traffic
keeps the phone awake through `drx-InactivityTimer`; after a block it waits a
HARQ round trip before it listens for a retransmission. When traffic stops it
goes to the short cycle first (if configured) and then to the long cycle.
**Active Time** is when any of the conditions of 5.7 holds.

`drx` is a timed machine, with one timer unit per subframe; `newSubframe n`
(with `n = 10 SFN + subframe`) evaluates the start of a cycle. `activeTime` is
the Active Time predicate and `scptmStart` the start condition of the SC-PTM
DRX.

Theorems: `drx_short_only_if_configured` (every reachable state),
`drxCommand_stops`, `longDrxCommand_long`, `inactivity_expiry_short`,
`rtt_expiry_starts_retx`, `shortStart_periodic`, `longStart_periodic`.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Spec

/-! ## Cycle starts -/

/-- Start of a Long DRX cycle: `(10 SFN + subframe) mod longDRX-Cycle =
drxStartOffset`. -/
def longCycleStart (long offset n : Nat) : Bool := decide (n % long = offset)

/-- Start of a Short DRX cycle: `(10 SFN + subframe) mod shortDRX-Cycle =
drxStartOffset mod shortDRX-Cycle`. -/
def shortCycleStart (short offset n : Nat) : Bool := decide (n % short = offset % short)

theorem longCycleStart_periodic (L o n : Nat) :
    longCycleStart L o (n + L) = longCycleStart L o n := by
  simp [longCycleStart]

theorem shortCycleStart_periodic (S o n : Nat) :
    shortCycleStart S o (n + S) = shortCycleStart S o n := by
  simp [shortCycleStart]

/-- With the long cycle a multiple of the short one, every long cycle start is a
short cycle start. -/
theorem longStart_isShortStart (S k o n : Nat) (h : longCycleStart (S * k) o n = true) :
    shortCycleStart S o n = true := by
  simp only [longCycleStart, shortCycleStart, decide_eq_true_eq] at h ⊢
  rw [← Nat.mod_mul_right_mod n S k, h]

/-- Start of the SC-PTM on duration: `(10240 H-SFN + 10 SFN + subframe) mod
SCPTM-SchedulingCycle = SCPTM-SchedulingOffset`; H-SFN is 0 when not
configured. -/
@[req "REQ-36321-5.7-047" "REQ-36321-5.7-048"]
def scptmStart (cycle offset : Nat) (hsfn : Option Nat) (sfn sub : Nat) : Bool :=
  decide ((hsfn.getD 0 * 10240 + sfn * 10 + sub) % cycle = offset)

theorem scptmStart_noHsfn (c o s b : Nat) : scptmStart c o none s b = longCycleStart c o (s * 10 + b) := by
  simp [scptmStart, longCycleStart]

/-! ## The timed machine -/

inductive DrxTimer where
  | onDuration
  | inactivity
  | shortCycle
  | harqRtt (i : Fin 16)
  | retx (i : Fin 16)
  | ulHarqRtt (i : Fin 16)
  | ulRetx (i : Fin 16)
  deriving DecidableEq, Repr

def DrxTimer.list : List DrxTimer :=
  [.onDuration, .inactivity, .shortCycle] ++ (List.finRange 16).map .harqRtt ++
    (List.finRange 16).map .retx ++ (List.finRange 16).map .ulHarqRtt ++
    (List.finRange 16).map .ulRetx

theorem DrxTimer.list_complete (t : DrxTimer) : t ∈ DrxTimer.list := by
  cases t <;> simp [DrxTimer.list, List.mem_finRange]

set_option maxRecDepth 20000 in
theorem DrxTimer.list_nodup : DrxTimer.list.Nodup := by decide

instance : Enum DrxTimer := ⟨DrxTimer.list, DrxTimer.list_complete, DrxTimer.list_nodup⟩

structure DrxCfg where
  onDuration : Nat
  inactivity : Nat
  longCycle : Nat
  startOffset : Nat
  /-- `shortDRX-Cycle` and `drxShortCycleTimer`, in subframes, if the short
  cycle is configured. -/
  short : Option (Nat × Nat)
  retxDl : Nat
  retxUl : Nat
  harqRtt : Nat
  ulHarqRtt : Nat
  nbIot : Bool
  /-- `mpdcch-UL-HARQ-ACK-FeedbackConfig` is configured. -/
  mpdcchFeedback : Bool

structure DrxSt where
  useShort : Bool := false
  /-- The data of the DL HARQ process was successfully decoded. -/
  decoded : Fin 16 → Bool := fun _ => false
  /-- A Scheduling Request is sent and pending. -/
  srPending : Bool := false
  /-- `mac-ContentionResolutionTimer` is running. -/
  contentionRunning : Bool := false
  /-- A PDCCH with a new transmission is still expected after a successful
  Random Access Response for a preamble not selected by MAC. -/
  awaitPdcchAfterRar : Bool := false
  /-- A synchronous UL retransmission grant can occur and the buffer has data. -/
  ulRetxPossible : Bool := false
  /-- Repetitions of an UL bundle are being sent with MPDCCH feedback. -/
  repeating : Bool := false
  /-- NB-IoT: multiple TBs scheduled, inactivity restarts after all RTT
  timers. -/
  multiTb : Bool := false

inductive DrxIn where
  /-- Subframe `n = 10 SFN + subframe` starts. -/
  | newSubframe (n : Nat)
  /-- A DL transmission for HARQ process `proc` (PDCCH or configured
  assignment); `feedback` says whether HARQ feedback is enabled. -/
  | dl (proc : Fin 16) (newTx : Bool) (feedback : Bool) (multiTb : Bool)
  | dlDecoded (proc : Fin 16) (ok : Bool)
  /-- An UL transmission for an asynchronous or autonomous process; `modeB` is
  HARQ mode B. -/
  | ul (proc : Fin 16) (newTx : Bool) (modeB : Bool) (multiTb : Bool)
  | sidelinkNewTx
  /-- The last repetition of an UL bundle was sent (MPDCCH feedback). -/
  | puschEnd (proc : Fin 16) (modeB : Bool) (ackReceived : Bool)
  | ulFeedback (proc : Fin 16)
  | drxCommand
  | longDrxCommand
  | srPending (b : Bool)
  | contention (running : Bool)
  | rarContentionFree
  | crntiNewTx
  | ulRetxPossible (b : Bool)
  | repetitions (b : Bool)

inductive DrxOut where
  | onDurationStarted
  deriving DecidableEq, Repr

/-- Start or restart the inactivity timer for a new transmission; for NB-IoT
with a single HARQ process or multiple TBs it is stopped instead. -/
@[req "REQ-36321-5.7-034" "REQ-36321-5.7-035" "REQ-36321-5.7-036" "REQ-36321-5.7-037"]
def onNewTx (c : DrxCfg) (singleOrMulti : Bool) : List (TimerCmd DrxTimer) :=
  if c.nbIot then
    if singleOrMulti then [.stop .inactivity, .stop .onDuration]
    else [.start .inactivity c.inactivity, .stop .onDuration]
  else [.start .inactivity c.inactivity]

/-- The switch after the inactivity timer expires or a DRX Command is
received. -/
@[req "REQ-36321-5.7-012" "REQ-36321-5.7-013" "REQ-36321-5.7-014"]
def toShortOrLong (c : DrxCfg) (s : DrxSt) : DrxSt × List (TimerCmd DrxTimer) :=
  match c.short with
  | some (_, t) => ({ s with useShort := true }, [.start .shortCycle t])
  | none => ({ s with useShort := false }, [])

/-- Whether an input subframe starts `onDurationTimer`. NB-IoT also needs a
HARQ process with neither RTT timer running. -/
def cycleStart (c : DrxCfg) (s : DrxSt) (ts : Timers DrxTimer) (n : Nat) : Bool :=
  let start := match c.short with
    | some (cyc, _) =>
      if s.useShort then shortCycleStart cyc c.startOffset n
      else longCycleStart c.longCycle c.startOffset n
    | none => longCycleStart c.longCycle c.startOffset n
  let free := !c.nbIot ||
    (List.finRange 16).any (fun i => !ts.isRunning (.harqRtt i) && !ts.isRunning (.ulHarqRtt i))
  start && free

/-- The reaction to an input. -/
@[req "REQ-36321-5.7-016" "REQ-36321-5.7-017" "REQ-36321-5.7-025" "REQ-36321-5.7-029"]
def drxInput (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) :
    DrxIn → DrxSt × List (TimerCmd DrxTimer) × List DrxOut
  | .newSubframe n =>
    if cycleStart c s ctx.timers n then
      (s, [.start .onDuration c.onDuration], [.onDurationStarted])
    else (s, [], [])
  | .dl i newTx feedback multi =>
    let s := { s with multiTb := multi,
                      decoded := fun j => if j = i then !newTx && s.decoded j else s.decoded j }
    let rtt := if feedback then [.start (.harqRtt i) c.harqRtt] else []
    let stopUl := if c.nbIot then (List.finRange 16).map (fun k => .stop (.ulRetx k)) else []
    let tx := if newTx then onNewTx c true else []
    (s, rtt ++ [.stop (.retx i)] ++ stopUl ++ tx, [])
  | .dlDecoded i ok =>
    ({ s with decoded := fun j => if j = i then ok || s.decoded j else s.decoded j }, [], [])
  | .ul i newTx modeB multi =>
    let rtt := if !c.mpdcchFeedback && !modeB then [.start (.ulHarqRtt i) c.ulHarqRtt] else []
    let stopDl := if c.nbIot then (List.finRange 16).map (fun k => .stop (.retx k)) else []
    let tx := if newTx then onNewTx c true else []
    ({ s with multiTb := multi }, rtt ++ [.stop (.ulRetx i)] ++ stopDl ++ tx, [])
  | .sidelinkNewTx => (s, [.start .inactivity c.inactivity], [])
  | .puschEnd i modeB ack =>
    if c.mpdcchFeedback && !ack && !modeB then (s, [.start (.ulRetx i) c.retxUl], [])
    else (s, [], [])
  | .ulFeedback i => (s, [.stop (.ulRetx i)], [])
  | .drxCommand =>
    let r := toShortOrLong c s
    (r.1, [.stop .onDuration, .stop .inactivity] ++ r.2, [])
  | .longDrxCommand =>
    ({ s with useShort := false }, [.stop .onDuration, .stop .inactivity, .stop .shortCycle], [])
  | .srPending b => ({ s with srPending := b }, [], [])
  | .contention b => ({ s with contentionRunning := b }, [], [])
  | .rarContentionFree => ({ s with awaitPdcchAfterRar := true }, [], [])
  | .crntiNewTx => ({ s with awaitPdcchAfterRar := false }, [], [])
  | .ulRetxPossible b => ({ s with ulRetxPossible := b }, [], [])
  | .repetitions b => ({ s with repeating := b }, [], [])

/-- Restarting the inactivity timer on an RTT expiry in NB-IoT: immediately, or
for multiple TBs once all RTT timers have expired. -/
@[req "REQ-36321-5.7-005" "REQ-36321-5.7-006" "REQ-36321-5.7-008" "REQ-36321-5.7-009"]
def nbInactivity (c : DrxCfg) (s : DrxSt) (ts : Timers DrxTimer) (fired : DrxTimer) :
    List (TimerCmd DrxTimer) :=
  if !c.nbIot then []
  else if s.multiTb &&
      (List.finRange 16).any (fun i => (.harqRtt i != fired) && ts.isRunning (.harqRtt i)) then []
  else [.start .inactivity c.inactivity]

/-- The reaction to a timer expiry. -/
@[req "REQ-36321-5.7-004" "REQ-36321-5.7-007" "REQ-36321-5.7-015"]
def drxExpiry (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) :
    DrxTimer → DrxSt × List (TimerCmd DrxTimer) × List DrxOut
  | .harqRtt i =>
    let retx := if s.decoded i then [] else [.start (.retx i) c.retxDl]
    (s, retx ++ nbInactivity c s ctx.timers (.harqRtt i), [])
  | .ulHarqRtt i =>
    (s, [.start (.ulRetx i) c.retxUl] ++ nbInactivity c s ctx.timers (.ulHarqRtt i), [])
  | .inactivity =>
    let r := toShortOrLong c s
    (r.1, r.2, [])
  | .shortCycle => ({ s with useShort := false }, [], [])
  | _ => (s, [], [])

def drx (c : DrxCfg) : TimedMachine DrxSt DrxIn DrxOut DrxTimer where
  init := {}
  handle ctx s
    | .input i => drxInput c ctx s i
    | .expiry t => drxExpiry c ctx s t

/-! ## Active Time -/

/-- The Active Time of a DRX configured MAC entity. -/
@[req "REQ-36321-5.7-002" "REQ-36321-5.7-019"]
def activeTime (ts : Timers DrxTimer) (s : DrxSt) : Bool :=
  ts.isRunning .onDuration || ts.isRunning .inactivity ||
    (List.finRange 16).any (fun i => ts.isRunning (.retx i) || ts.isRunning (.ulRetx i)) ||
    s.contentionRunning || s.srPending || s.ulRetxPossible || s.awaitPdcchAfterRar || s.repeating

theorem activeTime_of_onDuration (ts : Timers DrxTimer) (s : DrxSt)
    (h : ts.isRunning .onDuration = true) : activeTime ts s = true := by
  simp [activeTime, h]

theorem activeTime_of_inactivity (ts : Timers DrxTimer) (s : DrxSt)
    (h : ts.isRunning .inactivity = true) : activeTime ts s = true := by
  simp [activeTime, h]

theorem activeTime_of_retx (ts : Timers DrxTimer) (s : DrxSt) (i : Fin 16)
    (h : ts.isRunning (.retx i) = true) : activeTime ts s = true := by
  have : (List.finRange 16).any
      (fun i => ts.isRunning (.retx i) || ts.isRunning (.ulRetx i)) = true :=
    List.any_eq_true.2 ⟨i, List.mem_finRange i, by simp [h]⟩
  simp [activeTime, this]

theorem activeTime_of_sr (ts : Timers DrxTimer) (s : DrxSt) (h : s.srPending = true) :
    activeTime ts s = true := by
  simp [activeTime, h]

/-- Without DRX the PDCCH is monitored continuously; with DRX in Active Time,
in subframes that are free for monitoring (not used for half-duplex uplink or
guard, no measurement or sidelink gap, and for NB-IoT not needed for uplink or
other reception). -/
@[req "REQ-36321-5.7-001" "REQ-36321-5.7-019" "REQ-36321-5.7-021"]
def monitorPdcch (drxConfigured active pdcchSubframe blocked : Bool) : Bool :=
  if drxConfigured then active && pdcchSubframe && !blocked else true

theorem monitorPdcch_noDrx (a p b : Bool) : monitorPdcch false a p b = true := rfl

/-- CQI/PMI/RI/PTI/CRI on PUCCH is reported only if, five TTIs earlier, the MAC
entity was in Active Time, or with `cqi-Mask` if `onDurationTimer` was
running. -/
@[req "REQ-36321-5.7-041" "REQ-36321-5.7-042" "REQ-36321-5.7-043"]
def csiReportAllowed (cqiMask onDurationBefore activeBefore : Bool) : Bool :=
  if cqiMask then onDurationBefore else activeBefore

/-! ## NB-IoT inactivity start -/

/-- After a DL transmission with disabled feedback: last PDSCH repetition plus
12 subframes plus the distance to the next PDCCH occasion. -/
@[req "REQ-36321-5.7-022" "REQ-36321-5.7-023"]
def nbDlInactivityStart (lastRep deltaPdcch : Nat) : Nat := lastRep + 12 + deltaPdcch

/-- After a PUSCH in HARQ mode B: plus 1 subframe and the distance to the next
PDCCH occasion. -/
@[req "REQ-36321-5.7-032" "REQ-36321-5.7-033"]
def nbUlInactivityStart (lastRep deltaPdcch : Nat) : Nat := lastRep + 1 + deltaPdcch

theorem nbUlInactivityStart_lt_dl (r d : Nat) :
    nbUlInactivityStart r d < nbDlInactivityStart r d := by
  unfold nbUlInactivityStart nbDlInactivityStart
  omega

/-! ## Properties -/

/-- The short cycle is only used when it is configured, in every state the
machine can reach, for every order of timer expiries. -/
theorem drx_short_only_if_configured (c : DrxCfg) (ord : ExpiryOrder DrxTimer) :
    ((drx c).toMachine ord).Stable (fun s => s.st.useShort = true → c.short.isSome = true) := by
  refine FiveGLean.TS38321.toMachine_stable_st (drx c) ord
    (fun s => s.useShort = true → c.short.isSome = true) ?_
  have key : ∀ s : DrxSt, (s.useShort = true → c.short.isSome = true) →
      (toShortOrLong c s).1.useShort = true → c.short.isSome = true := by
    intro s h
    unfold toShortOrLong
    split <;> simp_all
  intro ctx s e h
  cases e with
  | input i =>
    cases i <;> simp only [drx, drxInput] <;> try exact h
    · split <;> exact h
    · split <;> exact h
    · exact key s h
    · intro x
      exact absurd x (by simp)
  | expiry t =>
    cases t <;> simp only [drx, drxExpiry] <;> try exact h
    · exact key s h
    · intro x
      exact absurd x (by simp)

/-- A DRX Command or Long DRX Command stops `onDurationTimer` and
`drx-InactivityTimer`. -/
@[req "REQ-36321-5.7-010" "REQ-36321-5.7-011"]
theorem drxCommand_stops (c : DrxCfg) (s : TState DrxSt DrxTimer) (i : DrxIn)
    (hi : i = .drxCommand ∨ i = .longDrxCommand) (t : DrxTimer)
    (ht : t = .onDuration ∨ t = .inactivity) :
    ((drx c).handleEvent s (.input i)).1.timers.isRunning t = false := by
  have e : ((drx c).handleEvent s (.input i)).1.timers
      = s.timers.applyAll (drxInput c ⟨s.timers, s.now⟩ s.st i).2.1 := rfl
  rw [e]
  rcases hi with rfl | rfl
  · cases hs : c.short with
    | none =>
      rcases ht with rfl | rfl <;>
        simp [drxInput, toShortOrLong, hs, Timers.applyAll, Timers.isRunning, Timers.apply]
    | some p =>
      rcases ht with rfl | rfl <;>
        simp [drxInput, toShortOrLong, hs, Timers.applyAll, Timers.isRunning, Timers.apply]
  · rcases ht with rfl | rfl <;>
      simp [drxInput, Timers.applyAll, Timers.isRunning, Timers.apply]

/-- A Long DRX Command stops `drxShortCycleTimer` and the long cycle is used. -/
@[req "REQ-36321-5.7-016" "REQ-36321-5.7-017"]
theorem longDrxCommand_long (c : DrxCfg) (s : TState DrxSt DrxTimer) :
    ((drx c).handleEvent s (.input .longDrxCommand)).1.st.useShort = false ∧
      ((drx c).handleEvent s (.input .longDrxCommand)).1.timers.isRunning .shortCycle = false := by
  refine ⟨rfl, ?_⟩
  have e : ((drx c).handleEvent s (.input .longDrxCommand)).1.timers
      = s.timers.applyAll (drxInput c ⟨s.timers, s.now⟩ s.st .longDrxCommand).2.1 := rfl
  rw [e]
  simp [drxInput, Timers.applyAll, Timers.isRunning, Timers.apply]

/-- After `drx-InactivityTimer` expires with a short cycle configured, the short
cycle is used and `drxShortCycleTimer` runs. -/
theorem inactivity_expiry_short (c : DrxCfg) (cyc t : Nat) (h : c.short = some (cyc, t))
    (s : TState DrxSt DrxTimer) :
    ((drx c).handleEvent s (.expiry .inactivity)).1.st.useShort = true ∧
      ((drx c).handleEvent s (.expiry .inactivity)).1.timers.isRunning .shortCycle = true := by
  have e : ((drx c).handleEvent s (.expiry .inactivity)).1
      = { s with st := (toShortOrLong c s.st).1,
                 timers := s.timers.applyAll (toShortOrLong c s.st).2 } := rfl
  rw [e]
  simp [toShortOrLong, h, Timers.applyAll, Timers.isRunning, Timers.apply]

/-- When the HARQ RTT timer of an undecoded process expires, its retransmission
timer starts, so the UE is in Active Time. -/
theorem rtt_expiry_starts_retx (c : DrxCfg) (s : TState DrxSt DrxTimer) (i : Fin 16)
    (h : s.st.decoded i = false) (hn : c.nbIot = false) :
    ((drx c).handleEvent s (.expiry (.harqRtt i))).1.timers.isRunning (.retx i) = true := by
  have e : ((drx c).handleEvent s (.expiry (.harqRtt i))).1.timers
      = s.timers.applyAll (drxExpiry c ⟨s.timers, s.now⟩ s.st (.harqRtt i)).2.1 := rfl
  rw [e]
  simp [drxExpiry, nbInactivity, h, hn, Timers.applyAll, Timers.isRunning, Timers.apply]

/-! ## The HARQ timer reactions, case by case -/

/-- A DL transmission with HARQ feedback starts the HARQ RTT Timer of its
process and stops its retransmission timer. -/
@[req "REQ-36321-5.7-024" "REQ-36321-5.7-026" "REQ-36321-5.7-027"]
theorem drxInput_dl (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) (i : Fin 16)
    (n feedback multi : Bool) (h : feedback = true) :
    TimerCmd.start (.harqRtt i) c.harqRtt ∈ (drxInput c ctx s (.dl i n feedback multi)).2.1 ∧
      TimerCmd.stop (.retx i) ∈ (drxInput c ctx s (.dl i n feedback multi)).2.1 := by
  simp [drxInput, h]

/-- An UL transmission starts the UL HARQ RTT Timer (without MPDCCH feedback
and not in HARQ mode B) and stops the UL retransmission timer. -/
@[req "REQ-36321-5.7-028" "REQ-36321-5.7-030"]
theorem drxInput_ul (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) (i : Fin 16)
    (n modeB multi : Bool) (hm : c.mpdcchFeedback = false) (h : modeB = false) :
    TimerCmd.start (.ulHarqRtt i) c.ulHarqRtt ∈ (drxInput c ctx s (.ul i n modeB multi)).2.1 ∧
      TimerCmd.stop (.ulRetx i) ∈ (drxInput c ctx s (.ul i n modeB multi)).2.1 := by
  simp [drxInput, hm, h]

/-- With MPDCCH feedback, the UL retransmission timer starts at the last
repetition if no feedback was received. -/
@[req "REQ-36321-5.7-031"]
theorem drxInput_puschEnd (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) (i : Fin 16)
    (hm : c.mpdcchFeedback = true) :
    (drxInput c ctx s (.puschEnd i false false)).2.1 = [.start (.ulRetx i) c.retxUl] := by
  simp [drxInput, hm]

/-- UL HARQ feedback stops the UL retransmission timer of the process. -/
@[req "REQ-36321-5.7-038" "REQ-36321-5.7-040"]
theorem drxInput_ulFeedback (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) (i : Fin 16) :
    (drxInput c ctx s (.ulFeedback i)).2.1 = [.stop (.ulRetx i)] := rfl

/-! ## SC-PTM DRX -/

inductive ScPtmUe where
  | blOrCe
  | nbIot
  | other
  deriving DecidableEq, Repr

inductive ScPtmAct where
  | startOnDuration
  | stopOnDuration
  | stopInactivity
  /-- Start the inactivity timer in the subframe of the last PDSCH repetition. -/
  | inactivityAtLastRepetition
  /-- Start it in the first subframe of the next PDCCH occasion after that. -/
  | inactivityAtNextOccasion
  | startInactivity
  deriving DecidableEq, Repr

/-- Reactions of one subframe for a G-RNTI or SC-RNTI: `cycle` is `scptmStart`,
`dl` says that the PDCCH indicates a DL transmission in the Active Time. -/
@[req "REQ-36321-5.7-048" "REQ-36321-5.7-050" "REQ-36321-5.7-051" "REQ-36321-5.7-052"]
def scPtmDrx (ue : ScPtmUe) (cycle dl : Bool) : List ScPtmAct :=
  (if cycle then [.startOnDuration] else []) ++
    if dl then
      match ue with
      | .blOrCe => [.inactivityAtLastRepetition]
      | .nbIot => [.stopOnDuration, .stopInactivity, .inactivityAtNextOccasion]
      | .other => [.startInactivity]
    else []

/-- The UE monitors the PDCCH while either timer runs. -/
@[req "REQ-36321-5.7-049"]
def scPtmMonitor (onDurationRunning inactivityRunning : Bool) : Bool :=
  onDurationRunning || inactivityRunning

@[req "REQ-36321-5.7-053"]
theorem scPtmDrx_nbIot (c : Bool) : .inactivityAtNextOccasion ∈ scPtmDrx .nbIot c true := by
  cases c <;> simp [scPtmDrx]

@[req "REQ-36321-5.7-054"]
theorem scPtmDrx_other : scPtmDrx .other false true = [.startInactivity] := rfl

/-! ## DRX per subframe, remaining cases -/

/-- The DRX procedure runs each subframe: a new cycle starts `onDurationTimer`. -/
@[req "REQ-36321-5.7-003" "REQ-36321-5.7-018"]
theorem drxInput_newSubframe (c : DrxCfg) (ctx : TCtx DrxTimer) (s : DrxSt) (n : Nat)
    (h : cycleStart c s ctx.timers n = true) :
    (drxInput c ctx s (.newSubframe n)).2.1 = [.start .onDuration c.onDuration] := by
  simp [drxInput, h]

/-- In the Active Time a subframe signalled as downlink by eIMTA is monitored
too. -/
@[req "REQ-36321-5.7-020"]
def monitorEimta (active eimtaDownlink : Bool) : Bool := active && eimtaDownlink

/-- UL feedback for all processes of a completed transmission stops all their UL
retransmission timers. -/
@[req "REQ-36321-5.7-039"]
def stopAllUlRetx : List (TimerCmd DrxTimer) := (List.finRange 16).map (fun i => .stop (.ulRetx i))

/-- NB-IoT: the UE monitors the partial PDCCH periods covered by
`onDurationTimer`. -/
@[req "REQ-36321-5.7-044" "REQ-36321-5.7-045"]
def monitorPartialPeriod (onDurationRunning : Bool) : Bool := onDurationRunning

/-- DRX of a G-RNTI or SC-RNTI is configured by RRC per identifier. -/
@[req "REQ-36321-5.7-046"]
def scPtmMonitorFor (drxConfigured onDurationRunning inactivityRunning : Bool) : Bool :=
  !drxConfigured || scPtmMonitor onDurationRunning inactivityRunning

end FiveGLean.TS36321
