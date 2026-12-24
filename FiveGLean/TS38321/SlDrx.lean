/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlCommon

/-!
# TS 38.321 clause 5.28: sidelink discontinuous reception (SL DRX)

In plain words: a UE that receives on the sidelink may sleep between cycles. Per
destination (a pair of Source and Destination Layer-2 IDs for unicast, a Destination
Layer-2 ID for groupcast and broadcast) the UE runs a cycle: at the start of each cycle
the on-duration timer runs; an SCI that announces a new transmission starts the
inactivity timer; after a transmission the HARQ round-trip timer of the Sidelink process
runs (the UE may sleep) and, if the TB was not decoded, the retransmission timer runs
afterwards (the UE listens). The UE is in SL Active time while a timer runs or one of
the other conditions of 5.28.2 holds. The transmitting UE knows the Active time of the
destination from the same timers, which is why its resource (re)selection only picks
resources inside it (5.22.1.1, 5.22.1.2).

Timers count slots (one tick is one slot, `slotsPerMs` slots per millisecond); cycles
are in milliseconds. One `SlDrxMachine` is one destination; a MAC entity with several
destinations instantiates it once per destination. The start of the HARQ RTT timer depends
on the PSFCH configuration and on what happens to the feedback: `slRttStart` gives the
event after which it starts as a function of the conditions of 5.28.2, and
`slRttDuration` its duration.

The Uu DRX part of the sidelink (clause 5.7: `drx-HARQ-RTT-TimerSL`,
`drx-RetransmissionTimerSL`) is in `uuSlRttStart` and `uuSlOnRttExpiry`.

Theorems: `slActive_of_timers` (Active time while a timer runs), `slStartOffset_lt`,
`slCycleStart_periodic`, `slSelectCycle_mem`, `slSelectCycle_le`, `slDrxCommand_stops`,
`slRtt_expiry_retx`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Cycle derivation (5.28.2) -/

/-- Selection of the `sl-DRX-GC-BC-Cycle`: the candidate values are those mapped from the QoS
profiles of the destination in `sl-DRX-GC-BC-PerQoS-List` and, if at least one QoS profile
cannot be mapped, the value of `sl-DefaultDRX-GC-BC`. A single value is selected as it is,
several values: the shortest. -/
def slSelectCycle (mapped : List Nat) (dflt : Option Nat) (anyUnmapped : Bool) : Option Nat :=
  (mapped ++ (if anyUnmapped then dflt.toList else [])).min?

/-- Selection of the on-duration timer or of the inactivity timer: a single value as it is, several
values: the longest. -/
def slSelectTimer (mapped : List Nat) (dflt : Option Nat) (anyUnmapped : Bool) : Option Nat :=
  (mapped ++ (if anyUnmapped then dflt.toList else [])).max?

/-- The `sl-DRX-GC-BC-Cycle` of a destination associated to groupcast or broadcast (a unicast pair
takes its cycle from the PC5 configuration, not from this selection). -/
@[req "REQ-38321-5.28.2-002" "REQ-38321-5.28.2-003"]
def slSelectGcBcCycle (cast : SlCast) (mapped : List Nat) (dflt : Option Nat)
    (anyUnmapped : Bool) : Option Nat :=
  if cast = .unicast then none else slSelectCycle mapped dflt anyUnmapped

/-- The `sl-DRX-GC-BC-OnDurationTimer` of a destination associated to groupcast or broadcast. -/
@[req "REQ-38321-5.28.2-004" "REQ-38321-5.28.2-005"]
def slSelectGcBcOnDuration (cast : SlCast) (mapped : List Nat) (dflt : Option Nat)
    (anyUnmapped : Bool) : Option Nat :=
  if cast = .unicast then none else slSelectTimer mapped dflt anyUnmapped

/-- Selection of the `sl-DRX-GC-InactivityTimer`, which applies to a groupcast destination only. -/
@[req "REQ-38321-5.28.2-006" "REQ-38321-5.28.2-007"]
def slSelectInactivityTimer (cast : SlCast) (mapped : List Nat) (dflt : Option Nat)
    (anyUnmapped : Bool) : Option Nat :=
  if cast = .groupcast then slSelectTimer mapped dflt anyUnmapped else none

theorem slSelectCycle_mem (m : List Nat) (d : Option Nat) (u : Bool) (c : Nat)
    (h : slSelectCycle m d u = some c) : c ∈ m ++ (if u then d.toList else []) :=
  List.min?_mem h

/-- The selected cycle is not longer than any candidate (the shortest). -/
theorem slSelectCycle_le (m : List Nat) (d : Option Nat) (u : Bool) (c x : Nat)
    (h : slSelectCycle m d u = some c) (hx : x ∈ m ++ (if u then d.toList else [])) : c ≤ x :=
  (List.min?_eq_some_iff.mp h).2 x hx

theorem slSelectTimer_ge (m : List Nat) (d : Option Nat) (u : Bool) (c x : Nat)
    (h : slSelectTimer m d u = some c) (hx : x ∈ m ++ (if u then d.toList else [])) : x ≤ c :=
  (List.max?_eq_some_iff.mp h).2 x hx

/-- For groupcast, broadcast, the Direct Link Establishment Request of unicast and discovery
reception: `sl-drx-StartOffset (ms) = Destination Layer-2 ID modulo sl-DRX-GC-BC-Cycle (ms)`. -/
def slStartOffset (dstL2 cycle : Nat) : Nat := dstL2 % cycle

/-- `sl-drx-SlotOffset (ms) = (Destination Layer-2 ID modulo slots per subframe) / (slots per
subframe)`, returned as the numerator in slots (`< slotsPerSubframe`): the offset is
`slotOffsetSlots / slotsPerSubframe` ms. -/
def slSlotOffset (dstL2 slotsPerSubframe : Nat) : Nat := dstL2 % slotsPerSubframe

theorem slStartOffset_lt (dst cycle : Nat) (h : 0 < cycle) : slStartOffset dst cycle < cycle :=
  Nat.mod_lt _ h

theorem slSlotOffset_lt (dst n : Nat) (h : 0 < n) : slSlotOffset dst n < n := Nat.mod_lt _ h

/-- Start of an SL DRX cycle: `[(DFN x 10) + subframe number] modulo cycle = sl-drx-StartOffset`. -/
def slCycleStart (cycle startOffset dfn sub : Nat) : Bool :=
  decide ((dfn * 10 + sub) % cycle = startOffset)

/-- The cycle start condition repeats every cycle. -/
theorem slCycleStart_periodic (cycle off n : Nat) :
    (decide ((n + cycle) % cycle = off) : Bool) = decide (n % cycle = off) := by simp

/-! ## HARQ RTT timer (5.28.2) -/

/-- Where the HARQ RTT timer starts. -/
inductive SlRttStart where
  /-- The slot following the end of the PSSCH transmission. -/
  | afterPssch
  /-- The first slot after the end of the corresponding PSFCH transmission. -/
  | afterPsfchTx
  /-- The first slot after the end of the corresponding PSFCH resource (feedback not transmitted). -/
  | afterPsfchResource
  /-- The first slot after the end of the last PSFCH occasion. -/
  | afterLastOccasion
  deriving Repr, DecidableEq

/-- Start of the timer for unicast with HARQ feedback enabled and PSFCH configured. `occasions`:
`sl-NumPSFCH-Occasions` is configured; `sent`: the SL HARQ feedback is transmitted successfully
(else: not in any occasion, or not because of UL/SL prioritization or SL LBT failure). -/
def slRttStartUnicast (occasions sent : Bool) : SlRttStart :=
  if occasions then (if sent then .afterPsfchTx else .afterLastOccasion)
  else (if sent then .afterPsfchTx else .afterPsfchResource)

/-- Start of the timer for groupcast with positive-negative acknowledgement and PSFCH configured. -/
def slRttStartGroupPosNeg (occasions sent : Bool) : SlRttStart :=
  if occasions then .afterLastOccasion
  else if sent then .afterPsfchTx else .afterPsfchResource

/-- Start of the timer for groupcast with negative-only acknowledgement and PSFCH configured. A
positive acknowledgement transmits nothing. -/
def slRttStartGroupNegOnly (positiveAck sent : Bool) : SlRttStart :=
  if positiveAck then .afterPsfchResource
  else if sent then .afterPsfchTx else .afterPsfchResource

/-- Start of the timer with HARQ feedback disabled by the SCI and PSFCH configured.
`retxScheduled`: retransmission resources are scheduled in the SCI. -/
def slRttStartDisabled (retxScheduled occasions : Bool) : SlRttStart :=
  if retxScheduled then .afterPssch
  else if occasions then .afterLastOccasion else .afterPsfchResource

/-- The start of the `sl-drx-HARQ-RTT-Timer` for an SCI that indicates an SL transmission. `none`
for broadcast with HARQ feedback enabled, for which clause 5.28.2 gives no rule. -/
def slRttStart (psfchConfigured feedbackEnabled : Bool) (cast : SlCast)
    (negativeOnly occasions positiveAck sent retxScheduled : Bool) : Option SlRttStart :=
  if !psfchConfigured then some .afterPssch
  else if feedbackEnabled then
    match cast with
    | .unicast => some (slRttStartUnicast occasions sent)
    | .groupcast =>
      some (if negativeOnly then slRttStartGroupNegOnly positiveAck sent
            else slRttStartGroupPosNeg occasions sent)
    | .broadcast => none
  else some (slRttStartDisabled retxScheduled occasions)

/-- `slRttStart` under the outer condition of clause 5.28.2: nothing is started when the SL DRX is
not in Active time (`active`). -/
def slRttStartOnSci (active psfchConfigured feedbackEnabled : Bool) (cast : SlCast)
    (negativeOnly occasions positiveAck sent retxScheduled : Bool) : Option SlRttStart :=
  if active then
    slRttStart psfchConfigured feedbackEnabled cast negativeOnly occasions positiveAck sent
      retxScheduled
  else none

/-- In Active time, with PSFCH, HARQ feedback enabled and unicast: the start of the RTT timer
for the four combinations of `sl-NumPSFCH-Occasions` configured and feedback transmitted
(clause 5.28.2). -/
@[req "REQ-38321-5.28.2-019" "REQ-38321-5.28.2-020" "REQ-38321-5.28.2-021" "REQ-38321-5.28.2-022"]
theorem slRttStartOnSci_unicast (neg ack retx : Bool) :
    slRttStartOnSci true true true .unicast neg true ack true retx = some .afterPsfchTx ∧
      slRttStartOnSci true true true .unicast neg true ack false retx = some .afterLastOccasion ∧
      slRttStartOnSci true true true .unicast neg false ack true retx = some .afterPsfchTx ∧
      slRttStartOnSci true true true .unicast neg false ack false retx = some .afterPsfchResource := by
  simp [slRttStartOnSci, slRttStart, slRttStartUnicast]

/-- In Active time, with PSFCH, HARQ feedback enabled, groupcast and positive-negative
acknowledgement (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-023" "REQ-38321-5.28.2-024" "REQ-38321-5.28.2-025"]
theorem slRttStartOnSci_groupPosNeg (ack sent retx : Bool) :
    slRttStartOnSci true true true .groupcast false true ack sent retx = some .afterLastOccasion ∧
      slRttStartOnSci true true true .groupcast false false ack true retx = some .afterPsfchTx ∧
      slRttStartOnSci true true true .groupcast false false ack false retx =
        some .afterPsfchResource := by
  simp [slRttStartOnSci, slRttStart, slRttStartGroupPosNeg]

/-- In Active time, with PSFCH, HARQ feedback enabled, groupcast and negative-only
acknowledgement (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-026" "REQ-38321-5.28.2-027" "REQ-38321-5.28.2-028"]
theorem slRttStartOnSci_groupNegOnly (occ sent retx : Bool) :
    slRttStartOnSci true true true .groupcast true occ false true retx = some .afterPsfchTx ∧
      slRttStartOnSci true true true .groupcast true occ false false retx =
        some .afterPsfchResource ∧
      slRttStartOnSci true true true .groupcast true occ true sent retx =
        some .afterPsfchResource := by
  simp [slRttStartOnSci, slRttStart, slRttStartGroupNegOnly]

/-- In Active time, with PSFCH and HARQ feedback disabled by the SCI (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-029" "REQ-38321-5.28.2-030" "REQ-38321-5.28.2-031"]
theorem slRttStartOnSci_disabled (cast : SlCast) (neg occ ack sent : Bool) :
    slRttStartOnSci true true false cast neg true ack sent false = some .afterLastOccasion ∧
      slRttStartOnSci true true false cast neg false ack sent false = some .afterPsfchResource ∧
      slRttStartOnSci true true false cast neg occ ack sent true = some .afterPssch := by
  simp [slRttStartOnSci, slRttStart, slRttStartDisabled]

/-- In Active time and without PSFCH, the RTT timer starts in the slot following the end of the
PSSCH transmission, whatever the cast type and feedback (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-018"]
theorem slRttStartOnSci_noPsfch (feedbackEnabled : Bool) (cast : SlCast)
    (negativeOnly occasions positiveAck sent retx : Bool) :
    slRttStartOnSci true false feedbackEnabled cast negativeOnly occasions positiveAck sent retx =
      some .afterPssch := by
  simp [slRttStartOnSci, slRttStart]

/-- The `sl-drx-HARQ-RTT-Timer` values configured by upper layers. -/
structure SlRttTimers where
  /-- `sl-drx-HARQ-RTT-Timer1`. -/
  unicast1 : Nat
  /-- `sl-DRX-GC-HARQ-RTT-Timer1`. -/
  groupcast1 : Nat
  /-- `sl-drx-HARQ-RTT-Timer2`. -/
  unicast2 : Nat
  /-- `sl-DRX-GC-HARQ-RTT-Timer2`. -/
  groupcast2 : Nat
  deriving Repr

/-- Duration in slots of the `sl-drx-HARQ-RTT-Timer` for an SCI that indicates an SL transmission.
With a next retransmission opportunity in the SCI (`nextRetxSlot`), derived from its timing;
otherwise 0 without PSFCH, and with PSFCH Timer1 (feedback enabled) or Timer2 (disabled) of the
cast type. `none` for broadcast with PSFCH, for which clause 5.28.2 names no timer. -/
def slRttDuration (t : SlRttTimers) (cast : SlCast) (nextRetxSlot : Option Nat) (nowSlot : Nat)
    (psfchConfigured feedbackEnabled : Bool) : Option Nat :=
  match nextRetxSlot with
  | some retxSlot => some (retxSlot - nowSlot)
  | none =>
    if psfchConfigured then
      match cast with
      | .unicast => some (if feedbackEnabled then t.unicast1 else t.unicast2)
      | .groupcast => some (if feedbackEnabled then t.groupcast1 else t.groupcast2)
      | .broadcast => none
    else some 0

/-- `slRttDuration` under the outer condition of clause 5.28.2: no value is set when the SL DRX
is not in Active time (`active`). -/
def slRttDurationOnSci (active : Bool) (t : SlRttTimers) (cast : SlCast) (nextRetxSlot : Option Nat)
    (nowSlot : Nat) (psfchConfigured feedbackEnabled : Bool) : Option Nat :=
  if active then slRttDuration t cast nextRetxSlot nowSlot psfchConfigured feedbackEnabled else none

/-- In Active time, with a next retransmission opportunity in the SCI, the timer is derived from
its timing (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-015"]
theorem slRttDurationOnSci_nextRetx (t : SlRttTimers) (cast : SlCast) (retxSlot nowSlot : Nat)
    (psfch enabled : Bool) :
    slRttDurationOnSci true t cast (some retxSlot) nowSlot psfch enabled =
      some (retxSlot - nowSlot) := by
  simp [slRttDurationOnSci, slRttDuration]

/-- In Active time, without a next retransmission opportunity and with PSFCH: Timer1 with HARQ
feedback enabled, Timer2 with it disabled, of the cast type of the SCI (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-016"]
theorem slRttDurationOnSci_psfch (t : SlRttTimers) (nowSlot : Nat) :
    slRttDurationOnSci true t .unicast none nowSlot true true = some t.unicast1 ∧
      slRttDurationOnSci true t .groupcast none nowSlot true true = some t.groupcast1 ∧
      slRttDurationOnSci true t .unicast none nowSlot true false = some t.unicast2 ∧
      slRttDurationOnSci true t .groupcast none nowSlot true false = some t.groupcast2 := by
  simp [slRttDurationOnSci, slRttDuration]

/-- In Active time, without a next retransmission opportunity and without PSFCH, the timer is 0
slots (clause 5.28.2). -/
@[req "REQ-38321-5.28.2-017"]
theorem slRttDurationOnSci_noPsfch (t : SlRttTimers) (cast : SlCast) (nowSlot : Nat)
    (enabled : Bool) :
    slRttDurationOnSci true t cast none nowSlot false enabled = some 0 := by
  simp [slRttDurationOnSci, slRttDuration]

/-! ## The SL DRX machine of one destination -/

abbrev SlDrxHarqId := Fin 16

inductive SlDrxTimer where
  | onDuration
  /-- The delay `sl-drx-SlotOffset` before the on-duration timer starts. -/
  | slotOffset
  | inactivity
  /-- The delay to the first slot after an SCI reception, where the inactivity timer starts. -/
  | inactivityDelay
  | rtt (h : SlDrxHarqId)
  | retx (h : SlDrxHarqId)
  deriving Repr, DecidableEq

instance : Inhabited SlDrxTimer := ⟨.onDuration⟩

instance : Enum SlDrxTimer where
  all := [.onDuration, .slotOffset, .inactivity, .inactivityDelay] ++ (List.finRange 16).map .rtt
    ++ (List.finRange 16).map .retx
  complete t := by
    cases t <;> simp [List.mem_append, List.mem_map, List.mem_finRange]
  nodup := by
    set_option maxRecDepth 20000 in decide

/-- Parameters of the SL DRX of a destination (timers in slots, cycle in ms). -/
structure SlDrxConfig where
  onDurationTicks : Nat
  inactivityTicks : Nat
  retxTicks : Nat
  cycleMs : Nat
  startOffset : Nat
  /-- `sl-drx-SlotOffset` in slots. -/
  slotOffsetTicks : Nat := 0
  deriving Repr

/-! ## SL Active time (5.28.2, 5.28.3) -/

/-- Conditions of the SL Active time that do not come from the timers of the machine. -/
structure SlActiveFlags where
  /-- Period of `sl-LatencyBoundCSI-Report` while the SL-CSI reporting MAC CE has not been received,
  or the time between the SL-CSI request and the reception of the MAC CE. -/
  csiPending : Bool := false
  /-- Slot(s) associated with the announced periodic transmission(s) by the UE transmitting SL-SCH
  data. -/
  announcedPeriodic : Bool := false
  /-- Between the Direct Link Establishment Request (or ProSe Direct Link Establishment Request)
  and the `RRCReconfigurationSidelink` with the initial DRX configuration or the abort of the
  link establishment. -/
  linkEstablishment : Bool := false
  /-- Between the `RRCReconfigurationSidelink` with the initial DRX configuration and the
  `RRCReconfigurationCompleteSidelink` or `RRCReconfigurationFailureSidelink`. -/
  reconfigurationPending : Bool := false
  deriving Repr

def anySlRetx (ts : Timers SlDrxTimer) : Bool :=
  (List.finRange 16).any fun h => ts.isRunning (.retx h)

/-- The SL DRX is in Active time: the on-duration or inactivity timer runs, or a retransmission timer
runs, or one of the other conditions of 5.28.2 holds. -/
def slActiveTime (ts : Timers SlDrxTimer) (f : SlActiveFlags) : Bool :=
  ts.isRunning .onDuration || ts.isRunning .inactivity || anySlRetx ts || f.csiPending
    || f.announcedPeriodic || f.linkEstablishment || f.reconfigurationPending

/-- The destinations of the machine: processes whose last data was not decoded or whose NACK was not
transmitted due to UL/SL prioritization. -/
structure SlDrxState where
  pendingRetx : List SlDrxHarqId := []
  deriving Repr

inductive SlDrxInput where
  /-- Beginning of a subframe. -/
  | subframe (dfn sub : Nat)
  /-- A received SCI that indicates a new SL transmission, with the intended Source and
  Destination Layer-2 IDs of the machine and the Active time conditions that do not come from its
  timers. -/
  | sciNewTx (intendedSrc intendedDst : Nat) (sci : SlSciRx) (f : SlActiveFlags)
  /-- An SCI that indicates an SL transmission for Sidelink process `h`: the RTT timer starts after
  `delay` slots with the value `rtt` (so it expires `delay + rtt` slots from now); the
  retransmission timer of the process is stopped. -/
  | sciTx (h : SlDrxHarqId) (delay rtt : Nat) (f : SlActiveFlags)
  /-- The data of process `h` was decoded (`ok`) or not; or the NACK was not transmitted because
  of UL/SL prioritization (unicast). -/
  | decoded (h : SlDrxHarqId) (ok : Bool)
  | nackNotTransmitted (h : SlDrxHarqId)
  /-- An SL DRX Command MAC CE for the pair of a unicast. -/
  | drxCommand
  deriving Repr

/-- Whether an SCI for a new transmission starts or restarts the inactivity timer of the intended
pair (unicast) or destination (groupcast): its Layer-1 IDs and cast type match them. -/
def slSciStartsInactivity (intendedSrc intendedDst : Nat) (sci : SlSciRx) : Bool :=
  match sci.cast with
  | .unicast => sci.srcId == slL1Src intendedDst && sci.dstId == slL1Dst intendedSrc
  | .groupcast => sci.dstId == slL1Dst intendedDst
  | .broadcast => false

inductive SlDrxOutput where
  | onDurationStarted
  deriving Repr, DecidableEq

/-- The SL DRX timers of one destination: the on-duration timer starts `sl-drx-SlotOffset` after
the beginning of a subframe where the cycle starts; the inactivity timer starts or restarts in the
first slot after an SCI that indicates a new transmission; an SCI only starts the inactivity or the
HARQ RTT timer while in Active time; the retransmission timer starts when the
HARQ RTT timer of a process with pending data expires. -/
@[req "REQ-38321-5.28.2-009" "REQ-38321-5.28.2-011" "REQ-38321-5.28.2-013"
  "REQ-38321-5.28.2-014"]
def slDrxHandle (c : SlDrxConfig) (ctx : TCtx SlDrxTimer) (s : SlDrxState) :
    TEvent SlDrxInput SlDrxTimer → SlDrxState × List (TimerCmd SlDrxTimer) × List SlDrxOutput
  | .input (.subframe dfn sub) =>
    if slCycleStart c.cycleMs c.startOffset dfn sub then
      if c.slotOffsetTicks = 0 then (s, [.start .onDuration c.onDurationTicks], [.onDurationStarted])
      else (s, [.start .slotOffset c.slotOffsetTicks], [])
    else (s, [], [])
  | .input (.sciNewTx src dst sci f) =>
    if slActiveTime ctx.timers f && slSciStartsInactivity src dst sci then
      (s, [.start .inactivityDelay 1], [])
    else (s, [], [])
  | .input (.sciTx h delay rtt f) =>
    if slActiveTime ctx.timers f then (s, [.start (.rtt h) (delay + rtt), .stop (.retx h)], [])
    else (s, [], [])
  | .input (.decoded h ok) =>
    ({ s with pendingRetx := if ok then s.pendingRetx.filter (· ≠ h)
                              else if h ∈ s.pendingRetx then s.pendingRetx else h :: s.pendingRetx },
      [], [])
  | .input (.nackNotTransmitted h) =>
    ({ s with pendingRetx := if h ∈ s.pendingRetx then s.pendingRetx else h :: s.pendingRetx }, [], [])
  | .input .drxCommand => (s, [.stop .onDuration, .stop .inactivity], [])
  | .expiry .slotOffset => (s, [.start .onDuration c.onDurationTicks], [.onDurationStarted])
  | .expiry .inactivityDelay => (s, [.start .inactivity c.inactivityTicks], [])
  | .expiry (.rtt h) =>
    (s, if h ∈ s.pendingRetx then [.start (.retx h) c.retxTicks] else [], [])
  | .expiry _ => (s, [], [])

/-- One destination's SL DRX as a timed machine. -/
def SlDrxMachine (c : SlDrxConfig) : TimedMachine SlDrxState SlDrxInput SlDrxOutput SlDrxTimer where
  init := {}
  handle := slDrxHandle c

/-- When the RTT timer of a process expires and its data was not decoded (or its NACK was not
transmitted), the retransmission timer starts. -/
theorem slRtt_expiry_retx (c : SlDrxConfig) (ctx : TCtx SlDrxTimer) (s : SlDrxState) (h : SlDrxHarqId)
    (hp : h ∈ s.pendingRetx) :
    (slDrxHandle c ctx s (.expiry (.rtt h))).2.1 = [.start (.retx h) c.retxTicks] := by
  simp [slDrxHandle, hp]

/-- An SL DRX Command MAC CE stops the on-duration and inactivity timers. -/
theorem slDrxCommand_stops (c : SlDrxConfig) (ctx : TCtx SlDrxTimer) (s : SlDrxState) :
    (slDrxHandle c ctx s (.input .drxCommand)).2.1 = [.stop .onDuration, .stop .inactivity] := rfl

/-- In Active time, an SCI that indicates a new transmission for the destination starts the
inactivity timer in the next slot. -/
theorem slSciNewTx_starts_inactivity (c : SlDrxConfig) (ctx : TCtx SlDrxTimer) (s : SlDrxState)
    (src dst : Nat) (sci : SlSciRx) (f : SlActiveFlags) (ha : slActiveTime ctx.timers f = true)
    (hm : slSciStartsInactivity src dst sci = true) :
    (slDrxHandle c ctx s (.input (.sciNewTx src dst sci f))).2.1 = [.start .inactivityDelay 1] ∧
      (slDrxHandle c ctx s (.expiry .inactivityDelay)).2.1 =
        [.start .inactivity c.inactivityTicks] := by
  simp [slDrxHandle, ha, hm]

/-- The SL DRX is in Active time whenever the on-duration, inactivity or a retransmission timer
runs. -/
theorem slActive_of_timers (ts : Timers SlDrxTimer) (f : SlActiveFlags) :
    (ts.isRunning .onDuration = true ∨ ts.isRunning .inactivity = true ∨ anySlRetx ts = true) →
      slActiveTime ts f = true := by
  intro h
  unfold slActiveTime
  rcases h with h | h | h <;> simp [h]

theorem slActive_retx (ts : Timers SlDrxTimer) (f : SlActiveFlags) (h : SlDrxHarqId)
    (hr : ts.isRunning (.retx h) = true) : slActiveTime ts f = true := by
  apply slActive_of_timers
  right; right
  unfold anySlRetx
  simp only [List.any_eq_true]
  exact ⟨h, List.mem_finRange h, hr⟩

/-- Without a running timer and without the other conditions the destination is not in Active time. -/
theorem slActive_idle (ts : Timers SlDrxTimer) (h1 : ts.isRunning .onDuration = false)
    (h2 : ts.isRunning .inactivity = false) (h3 : anySlRetx ts = false) :
    slActiveTime ts {} = false := by
  simp [slActiveTime, h1, h2, h3]

/-- In Active time the MAC entity monitors the SCI (1st stage and 2nd stage); with SL DRX it also
monitors it where the requirements of other clauses ask for it (`otherClauses`), outside Active
time too. -/
@[req "REQ-38321-5.28.1-002" "REQ-38321-5.28.2-012"]
def slMonitorSci (ts : Timers SlDrxTimer) (f : SlActiveFlags) (otherClauses : Bool := false) : Bool :=
  slActiveTime ts f || otherClauses

/-- In Active time the SCI is monitored. -/
theorem slMonitorSci_active (ts : Timers SlDrxTimer) (f : SlActiveFlags) (o : Bool)
    (h : slActiveTime ts f = true) : slMonitorSci ts f o = true := by
  simp [slMonitorSci, h]

/-- The UE transmitting SL-SCH data determines the destination's Active time from the timers that run
or will run at the receiving UE (`future`): its resources are chosen in it. A resource for a
retransmission may be assumed in Active time if the initial transmission starts the retransmission
timer at the receiver. -/
@[req "REQ-38321-5.28.3-001"]
def slTxActive (ts : Timers SlDrxTimer) (f : SlActiveFlags) (future : Bool) : Bool :=
  slActiveTime ts f || future

/-- A resource for the initial transmission of a groupcast may be selected in the time when the
on-duration or the inactivity timer of the destination is running (clause 5.28.3). -/
@[req "REQ-38321-5.28.3-002"]
def slGroupcastInitialTxAllowed (cast : SlCast) (ts : Timers SlDrxTimer) : Bool :=
  cast == .groupcast && (ts.isRunning .onDuration || ts.isRunning .inactivity)

/-- The transmitting UE of a groupcast new transmission starts or restarts `sl-DRX-GC-InactivityTimer`
for the Destination Layer-2 ID in the first slot after the SCI transmission. -/
@[req "REQ-38321-5.28.3-004"]
def slGroupcastTxInactivity (newTx : Bool) (cast : SlCast) : List (TimerCmd SlDrxTimer) :=
  if newTx && cast == .groupcast then [.start .inactivityDelay 1] else []

/-- Sidelink DRX and the UE procedure on the Dedicated SL-PRS resource pool are not applied at the same
time. -/
def slDrxApplicable (dedicatedPrsPool : Bool) : Bool := !dedicatedPrsPool

/-! ## Uu DRX timers of the sidelink (clause 5.7) -/

/-- Start of `drx-HARQ-RTT-TimerSL` for an SL transmission (configured sidelink grant or PDCCH):
with a PUCCH resource: after the end of the PUCCH transmission carrying the SL HARQ feedback, or of
the PUCCH resource when it is not transmitted; without: after the end of the PDCCH occasion (PDCCH
case). In both cases `drx-RetransmissionTimerSL` of the process is stopped. -/
inductive UuSlRttStart where
  | afterPucchTx
  | afterPucchResource
  | afterPdcchOccasion
  deriving Repr, DecidableEq

def uuSlRttStart (pucchResourceConfigured pucchTransmitted : Bool) : UuSlRttStart :=
  if pucchResourceConfigured then (if pucchTransmitted then .afterPucchTx else .afterPucchResource)
  else .afterPdcchOccasion

/-- On the expiry of `drx-HARQ-RTT-TimerSL`: the retransmission timer starts if a HARQ NACK was
transmitted on PUCCH, or generated but not transmitted, or the PUCCH resource is not configured for
the SL grant. -/
def uuSlOnRttExpiry (nackTransmitted nackNotTransmitted pucchNotConfigured : Bool) : Bool :=
  nackTransmitted || nackNotTransmitted || pucchNotConfigured

end FiveGLean.TS38321
