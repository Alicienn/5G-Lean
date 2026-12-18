/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 clauses 5.4.1 and 5.4.2: uplink grant reception and the UL HARQ entity

In plain words: an uplink grant tells the UE when and how to transmit on the
UL-SCH. It arrives on the PDCCH, in a Random Access Response, in the MSGA
payload, or comes from a configured grant. The MAC layer decides what each
grant means: a new transmission (a fresh MAC PDU is built and stored in the
HARQ buffer of the process) or a retransmission (the stored PDU is sent
again). The decision rests on the New Data Indicator (NDI): if it toggled
compared to the last transmission of that HARQ process, it is a new
transmission. Several HARQ timers (`configuredGrantTimer`,
`cg-RetransmissionTimer`, ...) are started and stopped around the
transmissions of configured grants, and when two grants overlap the
logical-channel-based prioritization decides which one is sent.

The module has: the HARQ process ID formulas of configured grants
(`cgHarqProcessId`); the prioritization of overlapping grants
(`prioritizedGrant`); the new/retransmission decision of the HARQ entity
(`isNewTx`, `retxIgnored`); and a timed machine `UlHarqMachine` for one HARQ
entity with its per-process state (buffer, pending flag, last NDI) and four
timers per process.

Theorems: `ndi_toggle_new_tx`, `rar_is_new_tx`, `ignored_retx_not_delivered`
(an ignored grant changes nothing), `cg_timer_stopped_by_ack`,
`cgTimer_expiry_stops_retx_timers`, `pending_only_with_lbt_failure`,
`harq_id_lt` (the configured-grant HARQ process ID is below
`nrofHARQ-Processes` plus offset).

Modelling choices (AMB-9706): the MAC PDU source (Msg3 buffer, MSGA buffer,
Multiplexing and Assembly) is an output decision from input flags; the
"transmission is performed" moment is the input `transmitted`; the
sidelink-related conditions of "generate a transmission" and the NR sidelink
prioritization are not modelled (they depend on SL, outside 5.4).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## HARQ process ID of a configured grant (5.4.1) -/

/-- `CURRENT_symbol = SFN x slotsPerFrame x symbolsPerSlot + slot x
symbolsPerSlot + symbol` (without `cg-SDT-PeriodicityExt`). -/
@[req "REQ-38321-5.4.1-011"]
def currentSymbol (slotsPerFrame symbolsPerSlot sfn slot symbol : Nat) : Nat :=
  sfn * slotsPerFrame * symbolsPerSlot + slot * symbolsPerSlot + symbol

/-- With `cg-SDT-PeriodicityExt`: `(H-SFN x numberOfSFNperH-SFN + SFN) x ...`. -/
def currentSymbolSdt (sfnPerHsfn slotsPerFrame symbolsPerSlot hsfn sfn slot symbol : Nat) : Nat :=
  (hsfn * sfnPerHsfn + sfn) * slotsPerFrame * symbolsPerSlot + slot * symbolsPerSlot + symbol

/-- Parameters of the HARQ process ID derivation. -/
structure CgHarqParams where
  periodicity : Nat
  nrofHarqProcesses : Nat
  /-- `harq-ProcID-Offset2`, if configured. -/
  offset2 : Option Nat := none
  /-- `nrofSlotsInCG-Period` for a multi-PUSCH configured grant. -/
  multiPusch : Option Nat := none
  deriving Repr

/-- HARQ Process ID associated with the first symbol of a configured grant
transmission (not for `cg-RetransmissionTimer`, where the UE picks), with
`ID_OFFSET` the index of the valid grant inside a multi-PUSCH period. -/
@[req "REQ-38321-5.4.1-011"]
def cgHarqProcessId (p : CgHarqParams) (currentSymbol idOffset : Nat) : Nat :=
  let base :=
    match p.multiPusch with
    | none => (currentSymbol / p.periodicity) % p.nrofHarqProcesses
    | some n => (n * (currentSymbol / p.periodicity) + idOffset) % p.nrofHarqProcesses
  base + p.offset2.getD 0

/-- The process ID lies in the range of the configuration. -/
theorem harq_id_lt (p : CgHarqParams) (cur off : Nat) (h : 0 < p.nrofHarqProcesses) :
    cgHarqProcessId p cur off < p.nrofHarqProcesses + p.offset2.getD 0 := by
  unfold cgHarqProcessId
  cases hm : p.multiPusch with
  | none => have := Nat.mod_lt (cur / p.periodicity) h; simp; omega
  | some n => have := Nat.mod_lt (n * (cur / p.periodicity) + off) h; simp; omega

/-! ## Grants -/

/-- Whom an uplink grant is addressed to or where it comes from. -/
inductive GrantAddr where
  | cRnti
  | tempCRnti
  | csRnti
  /-- Random Access Response (MAC RAR or fallbackRAR). -/
  | rar
  /-- MSGA payload (5.1.2a). -/
  | msgA
  /-- A configured uplink grant. -/
  | configured
  deriving Repr, DecidableEq

/-- Where the MAC PDU of a new transmission comes from. -/
inductive PduSource where
  | msgaBuffer
  | msg3Buffer
  | muxAssembly
  | alreadyObtained
  deriving Repr, DecidableEq

/-- What a grant is used for, for the timer rules. -/
inductive GrantKind where
  | normal
  /-- Initial transmission of CG-SDT with CCCH message (or its retransmission). -/
  | sdtInitial
  /-- First PUSCH transmission of RACH-less handover or LTM cell switch. -/
  | rachless
  deriving Repr, DecidableEq

/-- An uplink grant delivered by 5.4.1 to the HARQ entity, with the context
the HARQ entity needs. -/
structure UlGrantIn where
  addr : GrantAddr
  harq : Fin 32
  /-- NDI of the received HARQ information (PDCCH grants). -/
  ndi : Bool := false
  kind : GrantKind := .normal
  /-- `autonomousTx` configured for the configured grant. -/
  autonomousTx : Bool := false
  /-- Outcome of the prioritization when `lch-basedPrioritization` is configured. -/
  prioritized : Bool := true
  /-- Grant on PDCCH for the C-RNTI that completed the Random Access for beam
  failure recovery in `ra-ResponseWindow`. -/
  bfrRaCompleted : Bool := false
  /-- The grant is part of a bundle of a configured grant that may be used for
  initial transmission and no MAC PDU has been obtained for the bundle. -/
  bundleInitialNoPdu : Bool := false
  /-- The grant is part of a bundle of a configured grant. -/
  partOfBundle : Bool := false
  /-- Overlaps with a grant in RAR / MSGA payload. -/
  overlapsRarOrMsgA : Bool := false
  /-- Overlaps with another grant received on the PDCCH (same
  `coresetPoolIndex` when `sTx-2Panel`). -/
  overlapsPdcchGrant : Bool := false
  /-- The previous uplink grant for this HARQ process was for the CS-RNTI or
  configured. -/
  prevWasCsOrConfigured : Bool := false
  /-- A MAC PDU is in the Msg3 / MSGA buffer; the Multiplexing and Assembly
  entity can produce a PDU. -/
  msg3Pdu : Bool := false
  msgaPdu : Bool := false
  muxPdu : Bool := false
  /-- Uplink grant size matches the buffered Msg3 PDU, and the Random Access
  completed with this grant. -/
  msg3SizeMismatchRaDone : Bool := false
  deriving Repr

/-- RRC parameters of the entity. Timer values in ticks; `none` = not
configured. -/
structure UlHarqConfig where
  lchBasedPrioritization : Bool := false
  configuredGrantTimer : Option Nat := none
  cgRetransmissionTimer : Option Nat := none
  cgSdtRetransmissionTimer : Option Nat := none
  cgRrcRetransmissionTimer : Option Nat := none
  /-- The HARQ process is configured for a configured grant (per process). -/
  cgProcess : Fin 32 → Bool := fun _ => false
  deriving Inhabited

/-! ## Grant reception (5.4.1) -/

/-- What the reception of a grant makes the MAC entity do before delivering it
to the HARQ entity. -/
inductive GrantAction where
  | considerNdiToggled
  | considerNdiNotToggled
  | startCgTimer
  | stopCgTimer
  | stopCgRetxTimer
  | stopSdtRetxTimer
  | stopRrcRetxTimer
  | rachlessHoCompleted
  | ltmCellSwitchCompleted
  | deliverToHarq
  | triggerPdcpDuplicationActivation
  | triggerCgConfirmation
  | storeAsConfigured
  | initialiseConfigured
  deriving Repr, DecidableEq

/-- Context of a grant on the PDCCH for the C-RNTI / Temporary C-RNTI, or in a
Random Access Response. -/
structure CRntiGrantCtx where
  forCRnti : Bool
  /-- The previous grant for the HARQ process was for the CS-RNTI or configured. -/
  prevCsOrConfigured : Bool
  /-- The identified HARQ process is configured for a configured grant. -/
  procCg : Bool
  /-- A first PUSCH transmission already happened and this grant is a new
  transmission on the same HARQ process. -/
  afterFirstPusch : Bool
  ongoingRachlessHo : Bool
  ongoingRachlessLtm : Bool

/-- Actions for a grant for the C-RNTI, Temporary C-RNTI or in an RAR (5.4.1). -/
@[req "REQ-38321-5.4.1-002" "REQ-38321-5.4.1-003" "REQ-38321-5.4.1-004" "REQ-38321-5.4.1-005"
  "REQ-38321-5.4.1-006" "REQ-38321-5.4.1-007" "REQ-38321-5.4.1-008" "REQ-38321-5.4.1-009"]
def cRntiGrantActions (x : CRntiGrantCtx) : List GrantAction :=
  (if x.forCRnti && x.prevCsOrConfigured then [.considerNdiToggled] else [])
  ++ (if x.forCRnti && x.procCg then [.startCgTimer, .stopCgRetxTimer] else [])
  ++ [.stopSdtRetxTimer, .stopRrcRetxTimer]
  ++ (if x.afterFirstPusch then
        (if x.ongoingRachlessHo then [.rachlessHoCompleted]
         else if x.ongoingRachlessLtm then [.ltmCellSwitchCompleted] else [])
      else [])
  ++ [.deliverToHarq]

/-- Actions for a grant addressed to the CS-RNTI (5.4.1): NDI 1 is a dynamic
grant (not a toggle), NDI 0 an activation or deactivation of a Type 2
configured grant. -/
def csRntiGrantActions (ndi activation deactivation survivalMuxed : Bool) : List GrantAction :=
  if ndi then
    [.considerNdiNotToggled, .startCgTimer, .stopCgRetxTimer, .stopSdtRetxTimer,
     .stopRrcRetxTimer, .deliverToHarq]
    ++ (if survivalMuxed then [.triggerPdcpDuplicationActivation] else [])
  else if deactivation then [.triggerCgConfirmation]
  else if activation then
    [.triggerCgConfirmation, .storeAsConfigured, .initialiseConfigured, .stopCgTimer,
     .stopCgRetxTimer]
  else []

/-- A configured uplink grant delivered to the HARQ entity, with its NDI
treatment (5.4.1): `some true` = delivered with NDI toggled, `some false` =
delivered with NDI not toggled, `none` = not delivered. -/
structure CgDeliveryCtx where
  cgTimerRunning : Bool
  cgRetxConfigured : Bool
  sdtOrRrcRetxConfigured : Bool
  procPending : Bool
  prevDeliveredWasCg : Bool
  /-- No ongoing CG-SDT, RACH-less handover or RACH-less LTM; or the grant is
  the first one of one of them (new transmission conditions). -/
  newTxAllowed : Bool
  /-- Retransmission conditions of the SDT / RRC variants hold. -/
  sdtRrcRetx : Bool
  /-- New transmission conditions of the SDT / RRC variants hold. -/
  sdtRrcNew : Bool

@[req "REQ-38321-5.4.1-010" "REQ-38321-5.4.1-011" "REQ-38321-5.4.1-012" "REQ-38321-5.4.1-013"
  "REQ-38321-5.4.1-014" "REQ-38321-5.4.1-015" "REQ-38321-5.4.1-016" "REQ-38321-5.4.1-017"
  "REQ-38321-5.4.1-018" "REQ-38321-5.4.1-019" "REQ-38321-5.4.1-020"]
def cgGrantDelivery (x : CgDeliveryCtx) : Option Bool :=
  if !x.cgRetxConfigured && !x.sdtOrRrcRetxConfigured && !x.cgTimerRunning then
    -- new transmission, no retransmission timer configured
    if x.newTxAllowed then some true else none
  else if x.cgRetxConfigured then
    if !x.cgTimerRunning && !x.procPending then some true
    else if x.prevDeliveredWasCg then some false else none
  else if x.sdtOrRrcRetxConfigured then
    if x.sdtRrcNew then some true
    else if x.sdtRrcRetx then some false else none
  else none

/-! ## Prioritization of overlapping grants (5.4.1, `lch-basedPrioritization`) -/

/-- A dynamic grant (C-RNTI or CS-RNTI with NDI 1) is prioritized when no
overlapping configured grant of higher priority and no higher-priority SR
overrides it (5.4.1); an RAR / Temporary C-RNTI / MSGA grant always is. The
inputs are the outcomes of the overlap checks, which depend on lower-layer
timing. A configured grant additionally yields to an overlapping dynamic
grant of higher or equal priority. -/
@[req "REQ-38321-5.4.1-029" "REQ-38321-5.4.1-030" "REQ-38321-5.4.1-031" "REQ-38321-5.4.1-036"]
def prioritizedGrant (addr : GrantAddr) (noHigherConfigured noHigherOrEqualDynamic
    noHigherSr : Bool) : Bool :=
  match addr with
  | .rar | .tempCRnti | .msgA => true
  | .cRnti | .csRnti => noHigherConfigured && noHigherSr
  | .configured => noHigherConfigured && noHigherOrEqualDynamic && noHigherSr

/-- A grant with no data multiplexed or multiplexable has lower priority than
a grant with data or the channel that triggered an SR; compare priorities as
values where lower is higher; `none` is the lowest. -/
@[req "REQ-38321-5.4.1-026"]
def grantPriorityBetter (a b : Option Nat) : Bool :=
  match a, b with
  | some x, some y => decide (x < y)
  | some _, none => true
  | none, _ => false

/-- Priority of a grant: the highest priority among the logical channels in
the PDU. -/
@[req "REQ-38321-5.4.1-026"]
def grantPriority (lchPriorities : List Nat) : Option Nat := lchPriorities.min?

/-- HARQ process selection among those available to a configured grant with
`cg-RetransmissionTimer`: with `intraCG-Prioritization` the highest priority
wins, ties go to retransmissions; a process with data beats an empty one;
without it retransmissions come first. A candidate is
`(priority, isRetx)`. -/
@[req "REQ-38321-5.4.1-021" "REQ-38321-5.4.1-023" "REQ-38321-5.4.1-024"]
def cgProcessBetter (intraCg : Bool) (a b : Option Nat × Bool) : Bool :=
  if intraCg then
    grantPriorityBetter a.1 b.1 || (a.1 == b.1 && a.2 && !b.2)
  else a.2 && !b.2

/-- NDI in the CG-UCI: toggled for new transmissions, not for retransmissions. -/
@[req "REQ-38321-5.4.1-025"]
def cgUciNdi (prev : Bool) (isRetx : Bool) : Bool := if isRetx then prev else !prev

/-! ## The HARQ entity -/

/-- State of one UL HARQ process. -/
structure ProcState where
  bufferEmpty : Bool := true
  pending : Bool := false
  /-- NDI of the previous transmission of the TB. -/
  prevNdi : Bool := false
  deriving Repr, DecidableEq

/-- State of the HARQ entity. -/
structure UlHarqState where
  procs : Fin 32 → ProcState := fun _ => {}
  /-- Per process: the kind and address of the stored grant (for timers). -/
  stored : Fin 32 → Option (GrantAddr × GrantKind) := fun _ => none

def UlHarqState.setProc (s : UlHarqState) (h : Fin 32) (p : ProcState) : UlHarqState :=
  { s with procs := fun i => if i = h then p else s.procs i }

def UlHarqState.setStored (s : UlHarqState) (h : Fin 32) (v : Option (GrantAddr × GrantKind)) :
    UlHarqState :=
  { s with stored := fun i => if i = h then v else s.stored i }

/-- The timers of each HARQ process. -/
inductive HarqTimer where
  | configuredGrant (h : Fin 32)
  | cgRetransmission (h : Fin 32)
  | cgSdtRetransmission (h : Fin 32)
  | cgRrcRetransmission (h : Fin 32)
  deriving Repr, DecidableEq

instance : Inhabited HarqTimer := ⟨.configuredGrant 0⟩

instance : Enum HarqTimer where
  all := (List.finRange 32).map .configuredGrant ++ (List.finRange 32).map .cgRetransmission
    ++ (List.finRange 32).map .cgSdtRetransmission ++ (List.finRange 32).map .cgRrcRetransmission
  complete t := by
    cases t <;> simp [List.mem_append, List.mem_map, List.mem_finRange]
  nodup := by
    set_option maxRecDepth 20000 in decide

/-- The NDI has toggled compared to the previous transmission of the TB; the
NDI of grants for the Temporary C-RNTI is ignored, and a C-RNTI grant after a
CS-RNTI or configured grant counts as toggled whatever its NDI (5.4.1). -/
@[req "REQ-38321-5.4.1-003" "REQ-38321-5.4.2.1-028"]
def ndiToggled (g : UlGrantIn) (prevNdi : Bool) : Bool :=
  g.addr != .tempCRnti && (g.ndi != prevNdi || (g.addr == .cRnti && g.prevWasCsOrConfigured))

/-- The HARQ entity treats the grant as a new transmission (5.4.2.1). -/
@[req "REQ-38321-5.4.2.1-001" "REQ-38321-5.4.2.1-002"]
def isNewTx (g : UlGrantIn) (p : ProcState) : Bool :=
  ndiToggled g p.prevNdi
  || (g.addr == .cRnti && p.bufferEmpty)
  || g.addr == .rar || g.addr == .msgA
  || (g.addr == .cRnti && g.bfrRaCompleted)
  || (g.addr == .configured && g.bundleInitialNoPdu)

/-- Retransmission grants that the HARQ entity ignores (5.4.2.1). -/
@[req "REQ-38321-5.4.2.1-019"]
def retxIgnored (c : UlHarqConfig) (g : UlGrantIn) (p : ProcState) : Bool :=
  (g.addr == .csRnti && p.bufferEmpty)
  || (g.partOfBundle && g.bundleInitialNoPdu)
  || (g.partOfBundle && g.addr == .configured && g.overlapsRarOrMsgA)
  || (!c.lchBasedPrioritization && g.partOfBundle && g.addr == .configured
      && g.overlapsPdcchGrant)
  || (c.lchBasedPrioritization && !g.prioritized)

/-- Where the MAC PDU of a new transmission is obtained (5.4.2.1); `none` if
no PDU is obtained and the buffer is flushed. -/
@[req "REQ-38321-5.4.2.1-003" "REQ-38321-5.4.2.1-004" "REQ-38321-5.4.2.1-005"
  "REQ-38321-5.4.2.1-007" "REQ-38321-5.4.2.1-008" "REQ-38321-5.4.2.1-009"]
def pduSource (c : UlHarqConfig) (g : UlGrantIn) (alreadyObtainedAuto : Bool) :
    Option PduSource :=
  if g.msgaPdu && (g.addr == .msgA || g.addr == .rar) then some .msgaBuffer
  else if g.msg3Pdu && (g.addr == .rar || g.addr == .cRnti) then some .msg3Buffer
  else if g.autonomousTx && alreadyObtainedAuto then some .alreadyObtained
  else if (!c.lchBasedPrioritization || g.prioritized) && g.muxPdu then some .muxAssembly
  else none

/-- Inputs of the HARQ entity. -/
inductive UlHarqInput where
  /-- An uplink grant (PDCCH, RAR, MSGA, configured) for a HARQ process. -/
  | grant (g : UlGrantIn) (autoObtained : Bool)
  /-- The PUSCH transmission of a HARQ process is performed; lower layers
  indicate an LBT failure or not. -/
  | transmitted (h : Fin 32) (lbtFailure : Bool)
  /-- Downlink feedback information for a HARQ process (acknowledgement or not). -/
  | feedback (h : Fin 32) (ack : Bool)
  /-- A PDCCH for the C-RNTI was received after the initial CG-SDT transmission. -/
  | sdtPdcchReceived
  deriving Repr

/-- Outputs towards other entities. -/
inductive UlHarqOutput where
  /-- Deliver a MAC PDU (new transmission) to the HARQ process. -/
  | newTx (h : Fin 32) (src : PduSource)
  | retx (h : Fin 32)
  | flush (h : Fin 32)
  | ignored
  | sdtFailure
  deriving Repr, DecidableEq

/-- State plus whether a C-RNTI PDCCH has been seen after the initial SDT
transmission. -/
structure UlHarqSt where
  harq : UlHarqState := {}
  sdtPdcch : Bool := false

/-- Timer start commands when the transmission of a process is performed
(5.4.2.1): `configuredGrantTimer` and `cg-RetransmissionTimer` for configured
grants (and `configuredGrantTimer` for C-RNTI grants on a CG process), the
SDT and RRC retransmission timers for their grants; none on LBT failure
for the first two. -/
@[req "REQ-38321-5.4.2.1-012" "REQ-38321-5.4.2.1-013" "REQ-38321-5.4.2.1-014" "REQ-38321-5.4.2.1-015" "REQ-38321-5.4.2.1-016" "REQ-38321-5.4.2.1-022" "REQ-38321-5.4.2.1-023" "REQ-38321-5.4.2.1-024" "REQ-38321-5.4.2.1-025" "REQ-38321-5.4.2.1-026" "REQ-38321-5.4.2.1-029"]
def txTimerCmds (c : UlHarqConfig) (h : Fin 32) (a : GrantAddr) (k : GrantKind)
    (lbt : Bool) : List (TimerCmd HarqTimer) :=
  (if !lbt && (a == .configured || (a == .cRnti && c.cgProcess h)) then
      (match c.configuredGrantTimer with | some v => [.start (.configuredGrant h) v] | none => [])
    else [])
  ++ (if !lbt && a == .configured then
      (match c.cgRetransmissionTimer with | some v => [.start (.cgRetransmission h) v] | none => [])
    else [])
  ++ (if a == .configured && k == .sdtInitial then
      (match c.cgSdtRetransmissionTimer with
       | some v => [.start (.cgSdtRetransmission h) v] | none => [])
    else [])
  ++ (if a == .configured && k == .rachless then
      (match c.cgRrcRetransmissionTimer with
       | some v => [.start (.cgRrcRetransmission h) v] | none => [])
    else [])

/-- Timers stopped when a grant for the process is received (5.4.1). -/
@[req "REQ-38321-5.4.1-005" "REQ-38321-5.4.1-006" "REQ-38321-5.4.1-007"]
def grantStopCmds (c : UlHarqConfig) (g : UlGrantIn) : List (TimerCmd HarqTimer) :=
  if g.addr == .cRnti || g.addr == .csRnti then
    [.stop (.cgRetransmission g.harq), .stop (.cgSdtRetransmission g.harq),
     .stop (.cgRrcRetransmission g.harq)]
  else []

/-- The handler of the HARQ entity. -/
@[req "REQ-38321-5.4.2.1-010" "REQ-38321-5.4.2.1-011" "REQ-38321-5.4.2.1-017" "REQ-38321-5.4.2.1-018" "REQ-38321-5.4.2.1-019" "REQ-38321-5.4.2.1-020" "REQ-38321-5.4.2.1-021" "REQ-38321-5.4.2.1-027" "REQ-38321-5.4.2.2-004" "REQ-38321-5.4.2.2-005" "REQ-38321-5.4.2.2-006" "REQ-38321-5.4.2.2-008" "REQ-38321-5.4.2.2-009" "REQ-38321-5.4.2.2-011"]
def harqHandle (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt) :
    TEvent UlHarqInput HarqTimer → UlHarqSt × List (TimerCmd HarqTimer) × List UlHarqOutput
  | .input (.grant g autoObtained) =>
    let s := st.harq
    let p := s.procs g.harq
    if isNewTx g p then
      match pduSource c g autoObtained with
      | some src =>
        let p' := { p with bufferEmpty := false, prevNdi := if g.addr == .tempCRnti then p.prevNdi else g.ndi }
        ({ st with harq := (s.setProc g.harq p').setStored g.harq (some (g.addr, g.kind)) },
          grantStopCmds c g, [.newTx g.harq src])
      | none =>
        ({ st with harq := s.setProc g.harq { p with bufferEmpty := true, pending := false } },
          [], [.flush g.harq])
    else if retxIgnored c g p then (st, [], [.ignored])
    else
      ({ st with harq := s.setStored g.harq (some (g.addr, g.kind)) }, grantStopCmds c g,
        [.retx g.harq])
  | .input (.transmitted h lbt) =>
    let s := st.harq
    let p := s.procs h
    match s.stored h with
    | none => (st, [], [])
    | some (a, k) =>
      let p' := if c.cgRetransmissionTimer.isSome && a == .configured then
          { p with pending := lbt } else p
      ({ st with harq := s.setProc h p' }, txTimerCmds c h a k lbt, [])
  | .input (.feedback h ack) =>
    (st, [.stop (.cgRetransmission h)] ++ (if ack then [.stop (.configuredGrant h)] else []), [])
  | .input .sdtPdcchReceived => ({ st with sdtPdcch := true }, [], [])
  | .expiry (.configuredGrant h) =>
    (st, [.stop (.cgRetransmission h), .stop (.cgSdtRetransmission h),
          .stop (.cgRrcRetransmission h)],
      if (st.harq.stored h).map (·.2) == some .sdtInitial && !st.sdtPdcch then [.sdtFailure] else [])
  | .expiry _ => (st, [], [])

/-- The UL HARQ entity as a timed machine. -/
@[req "REQ-38321-5.4.1-001" "REQ-38321-5.4.2.1-001" "REQ-38321-5.4.2.2-003"
  "REQ-38321-5.4.2.2-007" "REQ-38321-5.4.2.2-010" "REQ-38321-5.4.2.2-012"
  "REQ-38321-5.4.2.2-015"]
def UlHarqMachine (c : UlHarqConfig) : TimedMachine UlHarqSt UlHarqInput UlHarqOutput HarqTimer where
  init := {}
  handle := harqHandle c

/-- A toggled NDI (grant not for the Temporary C-RNTI) is a new transmission. -/
@[req "REQ-38321-5.4.2.1-001"]
theorem ndi_toggle_new_tx (g : UlGrantIn) (p : ProcState) (hn : g.addr ≠ .tempCRnti)
    (ht : g.ndi ≠ p.prevNdi) : isNewTx g p = true := by
  unfold isNewTx ndiToggled
  cases ha : g.addr <;> simp_all

/-- A grant in a Random Access Response is always a new transmission. -/
@[req "REQ-38321-5.4.2.1-001"]
theorem rar_is_new_tx (g : UlGrantIn) (p : ProcState) (h : g.addr = .rar) :
    isNewTx g p = true := by
  simp [isNewTx, h]

/-- NDI values of grants for the Temporary C-RNTI are ignored. -/
@[req "REQ-38321-5.4.2.1-028"]
theorem tempCRnti_ndi_ignored (g : UlGrantIn) (prev : Bool) (h : g.addr = .tempCRnti) :
    ndiToggled g prev = false := by simp [ndiToggled, h]

/-- An ignored grant changes nothing. -/
@[req "REQ-38321-5.4.2.1-019"]
theorem ignored_retx_not_delivered (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool) (hn : isNewTx g (st.harq.procs g.harq) = false)
    (hi : retxIgnored c g (st.harq.procs g.harq) = true) :
    harqHandle c ctx st (.input (.grant g a)) = (st, [], [.ignored]) := by
  simp [harqHandle, hn, hi]

/-- An acknowledgement stops `configuredGrantTimer` and the feedback stops
`cg-RetransmissionTimer`. -/
@[req "REQ-38321-5.4.2.2-012" "REQ-38321-5.4.2.2-013" "REQ-38321-5.4.2.2-014"]
theorem cg_timer_stopped_by_ack (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (h : Fin 32) :
    (harqHandle c ctx st (.input (.feedback h true))).2.1 =
      [.stop (.cgRetransmission h), .stop (.configuredGrant h)] := rfl

/-- Expiry of `configuredGrantTimer` stops the other three timers of the process. -/
@[req "REQ-38321-5.4.2.2-015" "REQ-38321-5.4.2.2-016" "REQ-38321-5.4.2.2-017"
  "REQ-38321-5.4.2.2-018"]
theorem cgTimer_expiry_stops_retx_timers (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) :
    (harqHandle c ctx st (.expiry (.configuredGrant h))).2.1 =
      [.stop (.cgRetransmission h), .stop (.cgSdtRetransmission h),
       .stop (.cgRrcRetransmission h)] := rfl

/-- A process is marked pending only when `cg-RetransmissionTimer` is
configured and an LBT failure was indicated. -/
@[req "REQ-38321-5.4.2.2-001"]
theorem pending_only_with_lbt_failure (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (h h' : Fin 32) (lbt : Bool) (hp : (st.harq.procs h').pending = false)
    (hq : ((harqHandle c ctx st (.input (.transmitted h lbt))).1.harq.procs h').pending = true) :
    lbt = true := by
  simp only [harqHandle] at hq
  split at hq
  · simp_all
  · next a k =>
    simp only [UlHarqState.setProc] at hq
    by_cases hh : h' = h
    · subst hh
      simp at hq
      split at hq
      · simpa using hq
      · simp_all
    · simp [hh] at hq; simp_all

end FiveGLean.TS38321
