/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon
import FiveGLean.TS38321.Lcp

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
(an ignored grant only triggers the timer actions of its reception),
`cg_delivery_blocked_while_retx_timer_runs`, `cg_timer_stopped_by_ack`,
`cgTimer_expiry_stops_retx_timers`, `pending_only_with_lbt_failure`,
`harq_id_lt` (the configured-grant HARQ process ID is below
`nrofHARQ-Processes` plus offset).

Modelling choices (AMB-9706): the MAC PDU source (Msg3 buffer, MSGA buffer,
Multiplexing and Assembly) is an output decision from input flags; the
"transmission is performed" moment is the input `transmitted`; the
"generate a transmission" guard of 5.4.2.2 (measurement gap, collision with a
Msg3 / MSGA transmission, NR sidelink prioritization) is not modelled, and
neither is the retransmission of a process on another configured grant
configuration with the same TBS.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## HARQ process ID of a configured grant (5.4.1) -/

/-- `CURRENT_symbol = SFN x slotsPerFrame x symbolsPerSlot + slot x
symbolsPerSlot + symbol` (without `cg-SDT-PeriodicityExt`). -/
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
  /-- The Msg3 PDU, then (grant size mismatch, Random Access completed) a new
  PDU from Multiplexing and Assembly that includes the Msg3 MAC subPDU(s). -/
  | msg3ThenMux
  | alreadyObtained
  deriving Repr, DecidableEq

/-- What a grant is used for, for the timer rules. -/
inductive GrantKind where
  | normal
  /-- Initial transmission of CG-SDT with CCCH message (or its retransmission). -/
  | sdtInitial
  /-- First PUSCH transmission of RACH-less handover or LTM cell switch (or its
  retransmission). -/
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
  /-- The grant is part of a bundle. -/
  partOfBundle : Bool := false
  /-- The grant of the bundle may be used for initial transmission according to
  clause 6.1.2.3 of TS 38.214. -/
  bundleMayBeInitial : Bool := false
  /-- No MAC PDU has been obtained for the bundle. -/
  bundleNoPdu : Bool := false
  /-- Overlaps with a grant in RAR / MSGA payload. -/
  overlapsRarOrMsgA : Bool := false
  /-- Overlaps with another grant received on the PDCCH. -/
  overlapsPdcchGrant : Bool := false
  /-- That PDCCH grant is associated with the same `coresetPoolIndex` as the
  `srs-ResourceSetId` of this grant. -/
  overlapSameCoresetPool : Bool := false
  /-- The previous uplink grant for this HARQ process was for the CS-RNTI or
  configured. -/
  prevWasCsOrConfigured : Bool := false
  /-- A MAC PDU is in the Msg3 / MSGA buffer; the Multiplexing and Assembly
  entity can produce a PDU. -/
  msg3Pdu : Bool := false
  msgaPdu : Bool := false
  muxPdu : Bool := false
  /-- The grant in a Random Access Response is a fallbackRAR. -/
  fallbackRar : Bool := false
  /-- The Random Access procedure was successfully completed upon receiving
  this grant (fallbackRAR for the MSGA buffer; Msg3 size mismatch rule). -/
  raCompleted : Bool := false
  /-- The uplink grant size does not match the size of the Msg3 PDU. -/
  grantSizeMismatch : Bool := false
  /-- CS-RNTI grant with NDI = 0 whose PDCCH indicates configured grant Type 2
  deactivation (otherwise it indicates activation). -/
  cgDeactivation : Bool := false
  deriving Repr

/-- RRC parameters of the entity. Timer values in ticks; `none` = not
configured. -/
structure UlHarqConfig where
  lchBasedPrioritization : Bool := false
  /-- The BWP is configured with `sTx-2Panel`. -/
  sTx2Panel : Bool := false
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
  /-- The grant is received on the PDCCH after the first PUSCH transmission to the Serving
  Cell. -/
  afterFirstPusch : Bool
  /-- The grant is for a new transmission on the HARQ process used for the first PUSCH
  transmission. -/
  newTxOnFirstPuschProcess : Bool := false
  ongoingRachlessHo : Bool
  ongoingRachlessLtm : Bool

/-- Timer actions for a C-RNTI, Temporary C-RNTI or RAR grant (clause 5.4.1): start/restart
`configuredGrantTimer` and stop `cg-RetransmissionTimer` on a C-RNTI grant for a configured-grant
process; stop `cg-SDT-RetransmissionTimer` and `cg-RRC-RetransmissionTimer`. -/
def cRntiCgTimerActions (x : CRntiGrantCtx) : List GrantAction :=
  (if x.forCRnti && x.procCg then [.startCgTimer, .stopCgRetxTimer] else [])
  ++ [.stopSdtRetxTimer, .stopRrcRetxTimer]

/-- Completion actions for a C-RNTI grant after the first PUSCH transmission (clause 5.4.1):
complete an ongoing RACH-less handover or LTM cell switch. -/
def cRntiCompletionActions (x : CRntiGrantCtx) : List GrantAction :=
  if x.forCRnti && x.afterFirstPusch && x.newTxOnFirstPuschProcess then
    (if x.ongoingRachlessHo then [.rachlessHoCompleted]
     else if x.ongoingRachlessLtm then [.ltmCellSwitchCompleted] else [])
  else []

/-- Actions for a grant for the C-RNTI, Temporary C-RNTI or in an RAR (5.4.1). -/
def cRntiGrantActions (x : CRntiGrantCtx) : List GrantAction :=
  (if x.forCRnti && x.prevCsOrConfigured then [.considerNdiToggled] else [])
  ++ cRntiCgTimerActions x
  ++ cRntiCompletionActions x
  ++ [.deliverToHarq]

/-- Reception of a grant for the C-RNTI, Temporary C-RNTI or in an RAR: it is processed only for
a Serving Cell that belongs to a TAG with a running `timeAlignmentTimer` or
`cg-SDT-TimeAlignmentTimer` (5.4.1). -/
def cRntiGrantReception (tatRunning cgSdtTatRunning : Bool) (x : CRntiGrantCtx) :
    List GrantAction :=
  if tatRunning || cgSdtTatRunning then cRntiGrantActions x else []

/-- On a time aligned Serving Cell a C-RNTI grant for a configured-grant process starts
`configuredGrantTimer` and stops `cg-RetransmissionTimer`, and every such grant stops
`cg-SDT-RetransmissionTimer` and `cg-RRC-RetransmissionTimer`. -/
@[req "REQ-38321-5.4.1-004" "REQ-38321-5.4.1-005" "REQ-38321-5.4.1-006" "REQ-38321-5.4.1-007"]
theorem cRntiGrantReception_timers (tatRunning cgSdtTatRunning : Bool) (x : CRntiGrantCtx)
    (ht : tatRunning = true ∨ cgSdtTatRunning = true) :
    let out := cRntiGrantReception tatRunning cgSdtTatRunning x
    (x.forCRnti = true → x.procCg = true →
        GrantAction.startCgTimer ∈ out ∧ GrantAction.stopCgRetxTimer ∈ out) ∧
      GrantAction.stopSdtRetxTimer ∈ out ∧ GrantAction.stopRrcRetxTimer ∈ out := by
  have h : (tatRunning || cgSdtTatRunning) = true := by simpa using ht
  refine ⟨fun hc hp => ?_, ?_, ?_⟩
  · simp [cRntiGrantReception, h, cRntiGrantActions, cRntiCgTimerActions, hc, hp]
  · simp [cRntiGrantReception, h, cRntiGrantActions, cRntiCgTimerActions]
  · simp [cRntiGrantReception, h, cRntiGrantActions, cRntiCgTimerActions]

/-- On a time aligned Serving Cell, the NDI is considered toggled after a CS-RNTI or configured
grant; a C-RNTI grant for a new transmission on the process of the first PUSCH transmission
completes an ongoing RACH-less handover, else an ongoing RACH-less LTM cell switch. -/
@[req "REQ-38321-5.4.1-003" "REQ-38321-5.4.1-008" "REQ-38321-5.4.1-009"]
theorem cRntiGrantReception_completion (tatRunning cgSdtTatRunning : Bool) (x : CRntiGrantCtx)
    (ht : tatRunning = true ∨ cgSdtTatRunning = true) (hc : x.forCRnti = true) :
    let out := cRntiGrantReception tatRunning cgSdtTatRunning x
    (x.prevCsOrConfigured = true → GrantAction.considerNdiToggled ∈ out) ∧
      (x.afterFirstPusch = true → x.newTxOnFirstPuschProcess = true →
        x.ongoingRachlessHo = true → GrantAction.rachlessHoCompleted ∈ out) ∧
      (x.afterFirstPusch = true → x.newTxOnFirstPuschProcess = true →
        x.ongoingRachlessHo = false → x.ongoingRachlessLtm = true →
        GrantAction.ltmCellSwitchCompleted ∈ out) := by
  have h : (tatRunning || cgSdtTatRunning) = true := by simpa using ht
  refine ⟨fun hp => ?_, fun ha hn hr => ?_, fun ha hn hr hl => ?_⟩
  · simp [cRntiGrantReception, h, cRntiGrantActions, hc, hp]
  · simp [cRntiGrantReception, h, cRntiGrantActions, cRntiCompletionActions, hc, ha, hn, hr]
  · simp [cRntiGrantReception, h, cRntiGrantActions, cRntiCompletionActions, hc, ha, hn, hr, hl]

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
treatment (5.4.1): the state of the timers of the HARQ process and the
conditions of the clause. -/
structure CgDeliveryCtx where
  /-- `configuredGrantTimer` of the process is running. -/
  cgTimerRunning : Bool := false
  cgRetxConfigured : Bool := false
  /-- `cg-RetransmissionTimer` of the process is running. -/
  cgRetxRunning : Bool := false
  sdtRetxConfigured : Bool := false
  sdtRetxRunning : Bool := false
  rrcRetxConfigured : Bool := false
  rrcRetxRunning : Bool := false
  procPending : Bool := false
  prevDeliveredWasCg : Bool := false
  /-- `lch-basedPrioritization` is configured. -/
  lchBased : Bool := false
  /-- The PUSCH duration of the configured grant overlaps with the one of a grant received in a
  Random Access Response, addressed to the Temporary C-RNTI, of a MSGA payload, or received on
  the PDCCH. -/
  overlapsRar : Bool := false
  overlapsTempCRnti : Bool := false
  overlapsMsgA : Bool := false
  overlapsPdcch : Bool := false
  /-- The grant is for the initial transmission of the CG-SDT with CCCH message. -/
  sdtInitialCcch : Bool := false
  sdtOngoing : Bool := false
  /-- A PDCCH for the C-RNTI arrived after the initial CG-SDT transmission with CCCH message. -/
  sdtPdcchReceived : Bool := false
  /-- The grant is for the first PUSCH transmission at a RACH-less LTM cell switch / handover. -/
  firstPuschLtm : Bool := false
  firstPuschHo : Bool := false
  /-- A RACH-less LTM cell switch is ongoing; a RACH-less handover is not successfully
  completed. -/
  ltmOngoing : Bool := false
  hoOngoing : Bool := false
  /-- The previous grant delivered for the process was a configured grant for the initial
  CG-SDT transmission with CCCH message, the first PUSCH of the RACH-less handover or of the
  RACH-less LTM cell switch, or a retransmission of it. -/
  prevWasSdtInitial : Bool := false
  prevWasHoFirst : Bool := false
  prevWasLtmFirst : Bool := false
  /-- The configured uplink grant is configured and activated. -/
  grantConfiguredAndActivated : Bool := true
  /-- The configured uplink grant is available for use (clause 5.8.2). -/
  availableForUse : Bool := true

/-- A configured uplink grant and the associated HARQ information delivered to the HARQ
entity. -/
structure CgHarqEntityDelivery where
  /-- The NDI bit of the HARQ process is considered toggled. -/
  ndiToggled : Bool
  deriving Repr, DecidableEq

/-- The HARQ Process ID set for a configured grant. -/
structure CgHarqSelection where
  harqProcessId : Nat
  deriving Repr, DecidableEq

/-- A configured, activated and available grant whose PUSCH duration leaves it to be handled: with
`lch-basedPrioritization` no overlap with a RAR grant, a Temporary C-RNTI grant or a MSGA payload;
without it no overlap with a PDCCH or RAR grant or a MSGA payload. -/
def cgOccasionUsable (x : CgDeliveryCtx) : Bool :=
  x.grantConfiguredAndActivated && x.availableForUse &&
    (if x.lchBased then !(x.overlapsRar || x.overlapsTempCRnti || x.overlapsMsgA)
     else !(x.overlapsPdcch || x.overlapsRar || x.overlapsMsgA))

/-- Set the HARQ Process ID of a usable configured grant to the one associated with its PUSCH
duration. -/
@[req "REQ-38321-5.4.1-011"]
def cgSetHarqProcessId (x : CgDeliveryCtx) (p : CgHarqParams) (currentSymbol idOffset : Nat) :
    Option CgHarqSelection :=
  if cgOccasionUsable x then some { harqProcessId := cgHarqProcessId p currentSymbol idOffset }
  else none

/-- Configured-grant delivery when `configuredGrantTimer` is not running and no retransmission
timer is configured (a new transmission): consider NDI toggled and deliver for the initial CG-SDT
transmission, a CG-SDT procedure with a PDCCH received, the first PUSCH of a RACH-less LTM cell
switch or handover, or when none of those procedures is ongoing. -/
@[req "REQ-38321-5.4.1-012" "REQ-38321-5.4.1-013"]
def cgNoRetxDelivery (x : CgDeliveryCtx) : Option CgHarqEntityDelivery :=
  if cgOccasionUsable x && !x.cgTimerRunning && !x.cgRetxConfigured && !x.sdtRetxConfigured
      && !x.rrcRetxConfigured
      && (x.sdtInitialCcch || (x.sdtOngoing && x.sdtPdcchReceived) || x.firstPuschLtm
        || x.firstPuschHo || (!x.sdtOngoing && !x.ltmOngoing && !x.hoOngoing))
  then some { ndiToggled := true } else none

/-- Configured-grant delivery when `cg-RetransmissionTimer` is configured and not running
(clause 5.4.1): toggle NDI and deliver for a new transmission; deliver without toggling for a
retransmission when the previous grant was a configured grant. -/
@[req "REQ-38321-5.4.1-014" "REQ-38321-5.4.1-015" "REQ-38321-5.4.1-016"]
def cgRetxTimerDelivery (x : CgDeliveryCtx) : Option CgHarqEntityDelivery :=
  if cgOccasionUsable x && x.cgRetxConfigured && !x.cgRetxRunning then
    if !x.cgTimerRunning && !x.procPending then some { ndiToggled := true }
    else if x.prevDeliveredWasCg then some { ndiToggled := false } else none
  else none

/-- Configured-grant delivery when `cg-SDT-RetransmissionTimer` or `cg-RRC-RetransmissionTimer`
is configured and not running (clause 5.4.1): toggle NDI and deliver for a new transmission, or
consider NDI not toggled and deliver for a retransmission. -/
def cgSdtRrcDelivery (x : CgDeliveryCtx) : Option CgHarqEntityDelivery :=
  if cgOccasionUsable x
      && ((x.sdtRetxConfigured && !x.sdtRetxRunning) || (x.rrcRetxConfigured && !x.rrcRetxRunning))
  then
    if x.firstPuschLtm || x.firstPuschHo || x.sdtInitialCcch
        || (!x.cgTimerRunning && x.sdtPdcchReceived) then some { ndiToggled := true }
    else if (!x.sdtPdcchReceived && x.prevWasSdtInitial) || (x.hoOngoing && x.prevWasHoFirst)
        || (x.ltmOngoing && x.prevWasLtmFirst) then some { ndiToggled := false }
    else none
  else none

/-- Delivery of a configured grant to the HARQ entity, with its NDI treatment; `none` = not
delivered. A retransmission timer branch is entered only when its timer is
configured and not running. -/
@[req "REQ-38321-5.4.1-017" "REQ-38321-5.4.1-018" "REQ-38321-5.4.1-019" "REQ-38321-5.4.1-020"]
def cgGrantDelivery (x : CgDeliveryCtx) : Option CgHarqEntityDelivery :=
  if !x.cgTimerRunning && !x.cgRetxConfigured && !x.sdtRetxConfigured && !x.rrcRetxConfigured then
    cgNoRetxDelivery x
  else if x.cgRetxConfigured && !x.cgRetxRunning then
    cgRetxTimerDelivery x
  else if (x.sdtRetxConfigured && !x.sdtRetxRunning) || (x.rrcRetxConfigured && !x.rrcRetxRunning)
  then
    cgSdtRrcDelivery x
  else none

/-- A configured grant is not delivered while the `cg-RetransmissionTimer` of
its process runs and no SDT / RRC retransmission timer is configured. -/
theorem cg_delivery_blocked_while_retx_timer_runs (x : CgDeliveryCtx)
    (h1 : x.cgRetxConfigured = true) (h2 : x.cgRetxRunning = true)
    (h3 : x.sdtRetxConfigured = false) (h4 : x.rrcRetxConfigured = false) :
    cgGrantDelivery x = none := by
  simp [cgGrantDelivery, h1, h2, h3, h4]

/-! ## Prioritization of overlapping grants (5.4.1, `lch-basedPrioritization`) -/

/-- A dynamic grant (C-RNTI or CS-RNTI with NDI 1) is prioritized when no
overlapping configured grant of higher priority and no higher-priority SR
overrides it (5.4.1); an RAR / Temporary C-RNTI / MSGA grant always is. The
inputs are the outcomes of the overlap checks, which depend on lower-layer
timing. A configured grant additionally yields to an overlapping dynamic
grant of higher or equal priority. -/
def prioritizedGrant (addr : GrantAddr) (noHigherConfigured noHigherOrEqualDynamic
    noHigherSr : Bool) : Bool :=
  match addr with
  | .rar | .tempCRnti | .msgA => true
  | .cRnti | .csRnti => noHigherConfigured && noHigherSr
  | .configured => noHigherConfigured && noHigherOrEqualDynamic && noHigherSr

/-- A grant with no data multiplexed or multiplexable has lower priority than
a grant with data or the channel that triggered an SR; compare priorities as
values where lower is higher; `none` is the lowest. -/
def grantPriorityBetter (a b : Option Nat) : Bool :=
  match a, b with
  | some x, some y => decide (x < y)
  | some _, none => true
  | none, _ => false

/-- What is known about the logical channel in the MAC PDU of a grant or HARQ
process: the PDU is not built yet (and whether a priority adjustable PDCP SDU is
buffered for the channel, i.e. whether `additionalPriority` can be applied), or the
priority that has been applied for the channel in the LCP procedure. -/
inductive PduPrio where
  | notBuilt (adjustableBuffered : Bool)
  | applied (adjusted : Bool)
  deriving Repr, DecidableEq

/-- Priority value a channel counts with in the priority of a grant or HARQ
process (5.4.1): without `priorityAdjustmentThreshold` its `priority`; with it,
the highest priority (lowest value) that can be applied for the MAC PDU (the PDU
is not built yet: `additionalPriority` counts only if a priority adjustable PDCP
SDU is buffered for the channel) or has been applied (`applied true`: the adjusted
`additionalPriority` was applied, `applied false`: the normal one). -/
@[req "REQ-38321-5.4.1-026" "REQ-38321-5.4.1-022"]
def LcpChannel.grantPrio (c : LcpChannel) (st : PduPrio) : Nat :=
  match c.priorityAdjustmentThreshold, c.additionalPriority with
  | some _, some p =>
    match st with
    | .notBuilt buffered => if buffered then min c.priority p else c.priority
    | .applied true => p
    | .applied false => c.priority
  | _, _ => c.priority

/-- Priority of a grant: the highest priority among the logical channels in
the PDU (`none` if there are none), each with its `grantPrio`. -/
@[req "REQ-38321-5.4.1-026"]
def grantPriority (chs : List (LcpChannel × PduPrio)) : Option Nat :=
  (chs.map fun x => x.1.grantPrio x.2).min?

/-- A HARQ process that can be selected for a configured grant: its priority (`none`: no data)
and whether it would carry a retransmission. -/
structure HarqCandidate where
  priority : Option Nat
  isRetx : Bool
  deriving Repr, DecidableEq

/-- HARQ process selection among those available to a configured grant with
`cg-RetransmissionTimer`: with `intraCG-Prioritization` the highest priority
wins, ties go to retransmissions; a process with data beats an empty one;
without it retransmissions come first. -/
@[req "REQ-38321-5.4.1-023" "REQ-38321-5.4.1-024"]
def cgProcessBetter (intraCg : Bool) (a b : HarqCandidate) : Bool :=
  if intraCg then
    grantPriorityBetter a.priority b.priority ||
      (a.priority == b.priority && a.isRetx && !b.isRetx)
  else a.isRetx && !b.isRetx

/-- The NDI field of a CG-UCI. -/
structure CgUci where
  ndi : Bool
  deriving Repr, DecidableEq

/-- NDI in the CG-UCI: toggled for new transmissions, not for retransmissions. -/
@[req "REQ-38321-5.4.1-025"]
def cgUciNdi (previous : CgUci) (isRetx : Bool) : CgUci :=
  { ndi := if isRetx then previous.ndi else !previous.ndi }

/-! ## The HARQ entity -/

/-- State of one UL HARQ process. -/
structure ProcState where
  bufferEmpty : Bool := true
  pending : Bool := false
  /-- NDI of the previous transmission of the TB. -/
  prevNdi : Bool := false
  /-- The last grant delivered to the process was a retransmission. -/
  isRetx : Bool := false
  /-- The stored grant is configured with `autonomousTx`. -/
  autonomousTx : Bool := false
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
NDI of grants for the Temporary C-RNTI is ignored, a C-RNTI grant after a
CS-RNTI or configured grant counts as toggled whatever its NDI, and a CS-RNTI
grant with NDI 1 counts as not toggled (5.4.1). -/
def ndiToggled (g : UlGrantIn) (prevNdi : Bool) : Bool :=
  g.addr != .tempCRnti && g.addr != .csRnti && (g.ndi != prevNdi || (g.addr == .cRnti && g.prevWasCsOrConfigured))

/-- The HARQ entity treats the grant as a new transmission (5.4.2.1). -/
@[req "REQ-38321-5.4.2.1-002"]
def isNewTx (g : UlGrantIn) (p : ProcState) : Bool :=
  ndiToggled g p.prevNdi
  || (g.addr == .cRnti && p.bufferEmpty)
  || g.addr == .rar || g.addr == .msgA
  || (g.addr == .cRnti && g.bfrRaCompleted)
  || (g.addr == .configured && g.partOfBundle && g.bundleMayBeInitial && g.bundleNoPdu)

/-- Retransmission grants that the HARQ entity ignores (5.4.2.1). -/
def retxIgnored (c : UlHarqConfig) (g : UlGrantIn) (p : ProcState) : Bool :=
  (g.addr == .csRnti && p.bufferEmpty)
  || (g.partOfBundle && g.bundleNoPdu)
  || (g.partOfBundle && g.addr == .configured && g.overlapsRarOrMsgA)
  || (!c.lchBasedPrioritization && g.partOfBundle && g.addr == .configured
      && g.overlapsPdcchGrant && (!c.sTx2Panel || g.overlapSameCoresetPool))
  || (c.lchBasedPrioritization && !g.prioritized)

/-- Random Access PDU source cases (clause 5.4.2.1): MSGA buffer, fallbackRAR Msg3 buffer,
MAC RAR / BFR C-RNTI Msg3 buffer, and Multiplexing and Assembly on size mismatch. -/
@[req "REQ-38321-5.4.2.1-003" "REQ-38321-5.4.2.1-004" "REQ-38321-5.4.2.1-005" "REQ-38321-5.4.2.1-007"]
def pduSourceRa (g : UlGrantIn) : Option PduSource :=
  if g.msgaPdu && (g.addr == .msgA || (g.addr == .rar && g.fallbackRar && g.raCompleted))
  then some .msgaBuffer
  else if g.msg3Pdu && g.addr == .rar && g.fallbackRar then some .msg3Buffer
  else if g.msg3Pdu && ((g.addr == .rar && !g.fallbackRar) || (g.addr == .cRnti && g.bfrRaCompleted))
  then
    if g.grantSizeMismatch && g.raCompleted && g.muxPdu then some .msg3ThenMux
    else some .msg3Buffer
  else none

/-- Non-RA PDU source cases (clause 5.4.2.1): reuse an already obtained `autonomousTx` PDU, or
obtain a PDU from Multiplexing and Assembly when allowed by prioritization. -/
def pduSourceAutoOrMux (c : UlHarqConfig) (g : UlGrantIn) (alreadyObtainedAuto : Bool) :
    Option PduSource :=
  if g.autonomousTx && alreadyObtainedAuto then some .alreadyObtained
  else if (!c.lchBasedPrioritization || g.prioritized) && g.muxPdu then some .muxAssembly
  else none

/-- Where the MAC PDU of a new transmission is obtained (5.4.2.1); `none` if
no PDU is obtained and the buffer is flushed. The MSGA buffer serves an MSGA
payload grant or a fallbackRAR that completed the Random Access procedure; the
Msg3 buffer a RAR grant or a C-RNTI grant that completed a beam failure
recovery Random Access. Only for a MAC RAR (not a fallbackRAR) or the C-RNTI
grant, with a size mismatch and a completed procedure, are the Msg3 subPDUs
included in a PDU from Multiplexing and Assembly (the PDU of a fallbackRAR is
just obtained from the Msg3 buffer); if the Multiplexing and Assembly entity
cannot produce a PDU (`muxPdu` false) the Msg3 PDU is used as is. A PDU
already obtained for an `autonomousTx` configured grant is reused. -/
def pduSource (c : UlHarqConfig) (g : UlGrantIn) (alreadyObtainedAuto : Bool) :
    Option PduSource :=
  if g.msgaPdu && (g.addr == .msgA || (g.addr == .rar && g.fallbackRar && g.raCompleted))
  then some .msgaBuffer
  else if g.msg3Pdu && g.addr == .rar && g.fallbackRar then some .msg3Buffer
  else if g.msg3Pdu && ((g.addr == .rar && !g.fallbackRar) || (g.addr == .cRnti && g.bfrRaCompleted))
  then
    if g.grantSizeMismatch && g.raCompleted && g.muxPdu then some .msg3ThenMux
    else some .msg3Buffer
  else if g.autonomousTx && alreadyObtainedAuto then some .alreadyObtained
  else if (!c.lchBasedPrioritization || g.prioritized) && g.muxPdu then some .muxAssembly
  else none

/-- `pduSource` agrees with the split helpers `pduSourceRa` and `pduSourceAutoOrMux`. -/
theorem pduSource_eq_split (c : UlHarqConfig) (g : UlGrantIn) (alreadyObtainedAuto : Bool) :
    pduSource c g alreadyObtainedAuto =
      match pduSourceRa g with
      | some src => some src
      | none => pduSourceAutoOrMux c g alreadyObtainedAuto := by
  unfold pduSource pduSourceRa pduSourceAutoOrMux
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

/-- A MAC PDU obtained for a new transmission is delivered to the HARQ process
unless the grant is a de-prioritized `autonomousTx` configured grant (5.4.2.1). -/
def newTxDelivered (g : UlGrantIn) : Bool := !g.autonomousTx || g.prioritized

/-- What cancels the PUSCH transmission of a configured grant (5.4.1). -/
inductive CgCancelCause where
  /-- Cancelled by CI-RNTI (clause 11.2A of TS 38.213). -/
  | ciRnti
  /-- Cancelled by a high PHY-priority PUCCH transmission (clause 9 of TS 38.213). -/
  | highPriorityPucch
  deriving Repr, DecidableEq

/-- With `lch-basedPrioritization`, a configured grant whose PUSCH is cancelled is a
de-prioritized uplink grant; with `autonomousTx` its `configuredGrantTimer` and
`cg-RetransmissionTimer` are stopped if running. -/
def cancelledCgCmds (autonomousTx : Bool) (ts : Timers HarqTimer) (h : Fin 32) :
    List (TimerCmd HarqTimer) :=
  (if autonomousTx && ts.isRunning (.configuredGrant h) then [.stop (.configuredGrant h)] else [])
  ++ (if autonomousTx && ts.isRunning (.cgRetransmission h) then [.stop (.cgRetransmission h)]
      else [])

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
  /-- The PUSCH transmission of the configured grant of a HARQ process is cancelled
  (by CI-RNTI or by a high PHY-priority PUCCH transmission). -/
  | cgCancelled (h : Fin 32) (cause : CgCancelCause)
  deriving Repr

/-- Outputs towards other entities. -/
inductive UlHarqOutput where
  /-- Deliver a MAC PDU (new transmission) to the HARQ process. -/
  | newTx (h : Fin 32) (src : PduSource)
  | retx (h : Fin 32)
  | flush (h : Fin 32)
  /-- A PDU was obtained for a de-prioritized `autonomousTx` grant: not delivered. -/
  | notDelivered
  /-- The configured grant of the process was de-prioritized (its PUSCH cancelled). -/
  | deprioritized (h : Fin 32)
  | ignored
  | sdtFailure
  deriving Repr, DecidableEq

/-- State plus whether a C-RNTI PDCCH has been seen after the (latest) initial
CG-SDT transmission: performing an initial CG-SDT transmission clears it. -/
structure UlHarqSt where
  harq : UlHarqState := {}
  sdtPdcch : Bool := false

/-- Command to start/restart `configuredGrantTimer` when a transmission is performed without an
LBT failure indication (clause 5.4.2.1). -/
def txCgTimerCmd (c : UlHarqConfig) (h : Fin 32) (a : GrantAddr)
    (lbt isRetx wasPending : Bool) : List (TimerCmd HarqTimer) :=
  let startCg : Bool :=
    if isRetx then a == .csRnti || (a == .cRnti && c.cgProcess h) || (a == .configured && wasPending)
    else a == .configured || (a == .cRnti && c.cgProcess h)
  if !lbt && startCg then
    (match c.configuredGrantTimer with | some v => [.start (.configuredGrant h) v] | none => [])
  else []

/-- Command to start/restart `cg-RetransmissionTimer` when a configured-grant transmission is
performed without an LBT failure indication (clause 5.4.2.1). -/
def txCgRetxTimerCmd (c : UlHarqConfig) (h : Fin 32) (a : GrantAddr) (lbt : Bool) :
    List (TimerCmd HarqTimer) :=
  if !lbt && a == .configured then
    (match c.cgRetransmissionTimer with | some v => [.start (.cgRetransmission h) v] | none => [])
  else []

/-- Commands to start/restart `cg-SDT-RetransmissionTimer` and `cg-RRC-RetransmissionTimer` when
their configured-grant transmissions are performed (clause 5.4.2.1). -/
def txSdtRrcTimerCmds (c : UlHarqConfig) (h : Fin 32) (a : GrantAddr) (k : GrantKind) :
    List (TimerCmd HarqTimer) :=
  (if a == .configured && k == .sdtInitial then
      (match c.cgSdtRetransmissionTimer with
       | some v => [.start (.cgSdtRetransmission h) v] | none => [])
    else [])
  ++ (if a == .configured && k == .rachless then
      (match c.cgRrcRetransmissionTimer with
       | some v => [.start (.cgRrcRetransmission h) v] | none => [])
    else [])

/-- Timer start commands when the transmission of a process is performed
(5.4.2.1). New transmission: `configuredGrantTimer` and `cg-RetransmissionTimer`
for configured grants (and `configuredGrantTimer` for C-RNTI grants on a
configured-grant process). Retransmission: `configuredGrantTimer` for CS-RNTI
grants, C-RNTI grants on a configured-grant process and configured grants of a
pending process; `cg-RetransmissionTimer` for configured grants. The SDT and RRC
retransmission timers start for their grants in both cases. Nothing starts the
first two timers on an LBT failure. -/
def txTimerCmds (c : UlHarqConfig) (h : Fin 32) (a : GrantAddr) (k : GrantKind)
    (lbt isRetx wasPending : Bool) : List (TimerCmd HarqTimer) :=
  txCgTimerCmd c h a lbt isRetx wasPending
  ++ txCgRetxTimerCmd c h a lbt
  ++ txSdtRrcTimerCmds c h a k

/-- Timer actions at the reception of a grant (5.4.1). Grant for the C-RNTI,
Temporary C-RNTI or in a RAR: the SDT and RRC retransmission timers stop; for
the C-RNTI and a configured-grant process `configuredGrantTimer` restarts and
`cg-RetransmissionTimer` stops. CS-RNTI with NDI 1: `configuredGrantTimer`
restarts and the three retransmission timers stop. CS-RNTI with NDI 0 is a
configured grant activation: `configuredGrantTimer` and `cg-RetransmissionTimer`
stop. -/
def grantRxCmds (c : UlHarqConfig) (g : UlGrantIn) : List (TimerCmd HarqTimer) :=
  let h := g.harq
  let startCg : List (TimerCmd HarqTimer) :=
    match c.configuredGrantTimer with | some v => [.start (.configuredGrant h) v] | none => []
  match g.addr with
  | .cRnti | .tempCRnti | .rar =>
    (if g.addr == .cRnti && c.cgProcess h then startCg ++ [.stop (.cgRetransmission h)] else [])
    ++ [.stop (.cgSdtRetransmission h), .stop (.cgRrcRetransmission h)]
  | .csRnti =>
    if g.ndi then
      startCg ++ [.stop (.cgRetransmission h), .stop (.cgSdtRetransmission h),
        .stop (.cgRrcRetransmission h)]
    else if g.cgDeactivation then []
    else [.stop (.configuredGrant h), .stop (.cgRetransmission h)]
  | .msgA | .configured => []

/-- Deliver a new transmission to the HARQ process: store the MAC PDU (`bufferEmpty := false`),
store the grant, and trigger a new transmission (clauses 5.4.2.1 and 5.4.2.2). -/
def harqNewTxStep (st : UlHarqSt) (g : UlGrantIn) (p : ProcState) (src : PduSource)
    (rx : List (TimerCmd HarqTimer)) :
    UlHarqSt × List (TimerCmd HarqTimer) × List UlHarqOutput :=
  let p' := { p with bufferEmpty := false, isRetx := false, autonomousTx := g.autonomousTx,
                     prevNdi := if g.addr == .tempCRnti then p.prevNdi else g.ndi }
  ({ st with harq := (st.harq.setProc g.harq p').setStored g.harq (some (g.addr, g.kind)) },
    rx, [.newTx g.harq src])

/-- Flush the HARQ buffer when no MAC PDU is obtained for a new transmission (clause 5.4.2.1). -/
def harqFlushStep (st : UlHarqSt) (g : UlGrantIn) (p : ProcState)
    (rx : List (TimerCmd HarqTimer)) :
    UlHarqSt × List (TimerCmd HarqTimer) × List UlHarqOutput :=
  ({ st with harq := st.harq.setProc g.harq { p with bufferEmpty := true, pending := false } },
    rx, [.flush g.harq])

/-- Deliver a retransmission grant to the HARQ process: store the grant and trigger a
retransmission (clauses 5.4.2.1 and 5.4.2.2). -/
def harqRetxStep (st : UlHarqSt) (g : UlGrantIn) (p : ProcState)
    (rx : List (TimerCmd HarqTimer)) :
    UlHarqSt × List (TimerCmd HarqTimer) × List UlHarqOutput :=
  let s' := (st.harq.setProc g.harq { p with isRetx := true, autonomousTx := g.autonomousTx }).setStored g.harq
    (some (g.addr, g.kind))
  ({ st with harq := s' }, rx, [.retx g.harq])

/-- Update the pending flag of a HARQ process when a transmission is performed: mark pending on
a new transmission with LBT failure, clear pending on a retransmission without LBT failure
(clause 5.4.2.1). -/
def harqUpdatePending (c : UlHarqConfig) (h : Fin 32) (a : GrantAddr) (p : ProcState)
    (lbt : Bool) : ProcState :=
  if p.isRetx then (if p.pending && !lbt then { p with pending := false } else p)
  else if c.cgRetransmissionTimer.isSome && (a == .configured || c.cgProcess h) then
    { p with pending := lbt }
  else p

/-- Outputs on expiry of `configuredGrantTimer`: indicate SDT failure if the process carried an
initial CG-SDT transmission and no C-RNTI PDCCH was received after it (clause 5.4.2.2). -/
def harqCgExpiryOutputs (st : UlHarqSt) (h : Fin 32) : List UlHarqOutput :=
  if (st.harq.stored h).map (·.2) == some .sdtInitial && !st.sdtPdcch then [.sdtFailure] else []

/-- Downlink feedback for a HARQ process: `cg-RetransmissionTimer` stops, and on an
acknowledgement `configuredGrantTimer` stops too. -/
def harqFeedbackCmds (h : Fin 32) (ack : Bool) : List (TimerCmd HarqTimer) :=
  [.stop (.cgRetransmission h)] ++ (if ack then [.stop (.configuredGrant h)] else [])

/-- Expiry of `configuredGrantTimer` of a HARQ process stops its retransmission timers. -/
def harqCgExpiryCmds (h : Fin 32) : List (TimerCmd HarqTimer) :=
  [.stop (.cgRetransmission h), .stop (.cgSdtRetransmission h), .stop (.cgRrcRetransmission h)]

/-- The handler of the HARQ entity. A grant that is not a new transmission is a
retransmission, ignored in the cases of `retxIgnored` (clause 5.4.2.1). A cancelled
configured grant is de-prioritized only with `lch-basedPrioritization` (clause 5.4.1). -/
@[req "REQ-38321-5.4.1-027" "REQ-38321-5.4.1-028"]
def harqHandle (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt) :
    TEvent UlHarqInput HarqTimer → UlHarqSt × List (TimerCmd HarqTimer) × List UlHarqOutput
  | .input (.grant g autoObtained) =>
    let p := st.harq.procs g.harq
    let rx := grantRxCmds c g
    -- CS-RNTI with NDI = 0 activates or deactivates a configured grant (clause 5.4.1): no TB
    -- is (re)transmitted for it here.
    if g.addr == .csRnti && !g.ndi then (st, rx, [])
    else if isNewTx g p then
      match pduSource c g autoObtained with
      | some src =>
        if newTxDelivered g then harqNewTxStep st g p src rx
        else (st, rx, [.notDelivered])
      | none => harqFlushStep st g p rx
    else if retxIgnored c g p then (st, rx, [.ignored])
    else harqRetxStep st g p rx
  | .input (.transmitted h lbt) =>
    let s := st.harq
    let p := s.procs h
    match s.stored h with
    | none => (st, [], [])
    | some (a, k) =>
      let p' := harqUpdatePending c h a p lbt
      -- a C-RNTI PDCCH only counts when received after the initial CG-SDT transmission:
      -- performing that transmission restarts the observation
      ({ st with harq := s.setProc h p',
                 sdtPdcch := if k == .sdtInitial && !p.isRetx && !lbt then false else st.sdtPdcch },
        txTimerCmds c h a k lbt p.isRetx p.pending, [])
  | .input (.feedback h ack) =>
    (st, harqFeedbackCmds h ack, [])
  | .input .sdtPdcchReceived => ({ st with sdtPdcch := true }, [], [])
  | .input (.cgCancelled h _) =>
    -- the trigger concerns a configured grant (stored for the process) and needs
    -- `lch-basedPrioritization`
    match st.harq.stored h with
    | some (.configured, _) =>
      if c.lchBasedPrioritization then
        (st, cancelledCgCmds (st.harq.procs h).autonomousTx ctx.timers h, [.deprioritized h])
      else (st, [], [])
    | _ => (st, [], [])
  | .expiry (.configuredGrant h) =>
    (st, harqCgExpiryCmds h, harqCgExpiryOutputs st h)
  | .expiry _ => (st, [], [])

/-- The cancellation of a configured grant stops no timer without `autonomousTx`. -/
theorem cancelledCgCmds_needs_autonomousTx (ts : Timers HarqTimer) (h : Fin 32) :
    cancelledCgCmds false ts h = [] := by
  simp [cancelledCgCmds]

/-- A timer that does not run is not stopped. -/
theorem cancelledCgCmds_only_running (ts : Timers HarqTimer) (h : Fin 32)
    (h1 : ts.isRunning (.configuredGrant h) = false) (h2 : ts.isRunning (.cgRetransmission h) = false) :
    cancelledCgCmds true ts h = [] := by
  simp [cancelledCgCmds, h1, h2]

/-- Without `lch-basedPrioritization` the cancellation has no MAC effect. -/
theorem cgCancelled_needs_lchBased (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (h : Fin 32) (cause : CgCancelCause) (hc : c.lchBasedPrioritization = false) :
    harqHandle c ctx st (.input (.cgCancelled h cause)) = (st, [], []) := by
  unfold harqHandle
  simp only
  split <;> simp [hc]

/-- The UL HARQ entity as a timed machine. -/
def UlHarqMachine (c : UlHarqConfig) : TimedMachine UlHarqSt UlHarqInput UlHarqOutput HarqTimer where
  init := {}
  handle := harqHandle c

/-- When a new transmission request obtains a PDU and is delivered, the HARQ process stores the
PDU and grant and emits `.newTx` to generate a transmission. -/
@[req "REQ-38321-5.4.2.1-010" "REQ-38321-5.4.2.1-011" "REQ-38321-5.4.2.2-006"]
theorem harqHandle_newTx_generates (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool) (src : PduSource)
    (hn : isNewTx g (st.harq.procs g.harq) = true)
    (hs : pduSource c g a = some src) (hd : newTxDelivered g = true) :
    let res := harqHandle c ctx st (.input (.grant g a))
    (res.1.harq.procs g.harq).bufferEmpty = false ∧
      res.1.harq.stored g.harq = some (g.addr, g.kind) ∧
      res.2.2 = [.newTx g.harq src] := by
  have hc : g.addr ≠ .csRnti := by
    intro h
    simp [isNewTx, ndiToggled, h] at hn
  simp [harqHandle, hc, hn, hs, hd, harqNewTxStep, UlHarqState.setProc, UlHarqState.setStored]

/-- When a retransmission request is not ignored, the HARQ process stores the grant and emits
`.retx` to generate a retransmission. -/
@[req "REQ-38321-5.4.2.1-020" "REQ-38321-5.4.2.1-021" "REQ-38321-5.4.2.2-008"
  "REQ-38321-5.4.2.2-009"]
theorem harqHandle_retx_generates (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool)
    (hcs : ¬(g.addr = .csRnti ∧ g.ndi = false))
    (hn : isNewTx g (st.harq.procs g.harq) = false)
    (hi : retxIgnored c g (st.harq.procs g.harq) = false) :
    let res := harqHandle c ctx st (.input (.grant g a))
    res.1.harq.stored g.harq = some (g.addr, g.kind) ∧ res.2.2 = [.retx g.harq] := by
  simp [harqHandle, hcs, hn, hi, harqRetxStep, UlHarqState.setProc, UlHarqState.setStored]

/-- When the HARQ entity requests a new transmission, the HARQ process stores the MAC PDU in
its HARQ buffer and stores the uplink grant. -/
@[req "REQ-38321-5.4.2.2-004" "REQ-38321-5.4.2.2-005"]
theorem harqHandle_newTx_stores (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool) (src : PduSource)
    (hn : isNewTx g (st.harq.procs g.harq) = true)
    (hs : pduSource c g a = some src) (hd : newTxDelivered g = true) :
    let res := harqHandle c ctx st (.input (.grant g a))
    (res.1.harq.procs g.harq).bufferEmpty = false ∧
      res.1.harq.stored g.harq = some (g.addr, g.kind) := by
  have h := harqHandle_newTx_generates c ctx st g a src hn hs hd
  exact ⟨h.1, h.2.1⟩

/-- A new transmission for which no MAC PDU is obtained flushes the HARQ buffer. -/
@[req "REQ-38321-5.4.2.1-018"]
theorem harqHandle_newTx_flushes (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool) (hn : isNewTx g (st.harq.procs g.harq) = true)
    (hs : pduSource c g a = none) :
    let res := harqHandle c ctx st (.input (.grant g a))
    (res.1.harq.procs g.harq).bufferEmpty = true ∧ res.2.2 = [.flush g.harq] := by
  have hc : g.addr ≠ .csRnti := by
    intro h
    simp [isNewTx, ndiToggled, h] at hn
  simp [harqHandle, hc, hn, hs, harqFlushStep, UlHarqState.setProc]

/-- A new transmission with no Random Access or reused PDU, without
`lch-basedPrioritization` or with a prioritized grant, takes the PDU of the Multiplexing and
Assembly entity, if any. -/
@[req "REQ-38321-5.4.2.1-009"]
theorem harqHandle_newTx_from_mux (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool) (hn : isNewTx g (st.harq.procs g.harq) = true)
    (hra : pduSourceRa g = none) (hauto : g.autonomousTx = false ∨ a = false)
    (hp : c.lchBasedPrioritization = false ∨ g.prioritized = true) (hm : g.muxPdu = true)
    (hd : newTxDelivered g = true) :
    (harqHandle c ctx st (.input (.grant g a))).2.2 = [.newTx g.harq .muxAssembly] := by
  have hs : pduSource c g a = some .muxAssembly := by
    rw [pduSource_eq_split, hra]
    unfold pduSourceAutoOrMux
    have h1 : (g.autonomousTx && a) = false := by
      rcases hauto with h | h <;> simp [h]
    have h2 : (!c.lchBasedPrioritization || g.prioritized) = true := by
      rcases hp with h | h <;> simp [h]
    simp [h1, h2, hm]
  exact (harqHandle_newTx_generates c ctx st g a _ hn hs hd).2.2

/-- A toggled NDI (grant not for the Temporary C-RNTI or CS-RNTI) is a new transmission. -/
theorem ndi_toggle_new_tx (g : UlGrantIn) (p : ProcState) (hn : g.addr ≠ .tempCRnti)
    (hc : g.addr ≠ .csRnti) (ht : g.ndi ≠ p.prevNdi) : isNewTx g p = true := by
  unfold isNewTx ndiToggled
  cases ha : g.addr <;> simp_all

/-- A grant in a Random Access Response is always a new transmission. -/
theorem rar_is_new_tx (g : UlGrantIn) (p : ProcState) (h : g.addr = .rar) :
    isNewTx g p = true := by
  simp [isNewTx, h]

/-- NDI values of grants for the Temporary C-RNTI are ignored. -/
theorem tempCRnti_ndi_ignored (g : UlGrantIn) (prev : Bool) (h : g.addr = .tempCRnti) :
    ndiToggled g prev = false := by simp [ndiToggled, h]

/-- An ignored grant changes nothing but the timer actions of its reception. -/
@[req "REQ-38321-5.4.2.1-019"]
theorem ignored_retx_not_delivered (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (a : Bool) (hcs : ¬(g.addr = .csRnti ∧ g.ndi = false))
    (hn : isNewTx g (st.harq.procs g.harq) = false)
    (hi : retxIgnored c g (st.harq.procs g.harq) = true) :
    harqHandle c ctx st (.input (.grant g a)) = (st, grantRxCmds c g, [.ignored]) := by
  simp [harqHandle, hcs, hn, hi]

/-- Any downlink feedback information for a HARQ process stops its `cg-RetransmissionTimer`. -/
@[req "REQ-38321-5.4.2.2-013"]
theorem feedback_stops_cgRetxTimer (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (h : Fin 32) (ack : Bool) :
    TimerCmd.stop (HarqTimer.cgRetransmission h) ∈
      (harqHandle c ctx st (.input (.feedback h ack))).2.1 := by
  simp [harqHandle, harqFeedbackCmds]

/-- An acknowledgement stops `configuredGrantTimer` and the feedback stops
`cg-RetransmissionTimer`. -/
@[req "REQ-38321-5.4.2.2-014"]
theorem cg_timer_stopped_by_ack (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (h : Fin 32) :
    (harqHandle c ctx st (.input (.feedback h true))).2.1 =
      [.stop (.cgRetransmission h), .stop (.configuredGrant h)] := rfl

/-- Expiry of `configuredGrantTimer` stops the other three timers of the process. -/
@[req "REQ-38321-5.4.2.2-016" "REQ-38321-5.4.2.2-017" "REQ-38321-5.4.2.2-018"]
theorem cgTimer_expiry_stops_retx_timers (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) :
    (harqHandle c ctx st (.expiry (.configuredGrant h))).2.1 =
      [.stop (.cgRetransmission h), .stop (.cgSdtRetransmission h),
       .stop (.cgRrcRetransmission h)] := rfl

/-- On expiry of `configuredGrantTimer` of a process that carried an initial CG-SDT
transmission, without a C-RNTI PDCCH received after it, SDT failure is indicated. -/
@[req "REQ-38321-5.4.2.2-019"]
theorem cgTimer_expiry_indicates_sdtFailure (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (a : GrantAddr)
    (hs : st.harq.stored h = some (a, .sdtInitial)) (hp : st.sdtPdcch = false) :
    (harqHandle c ctx st (.expiry (.configuredGrant h))).2.2 = [.sdtFailure] := by
  simp [harqHandle, harqCgExpiryOutputs, hs, hp]

/-- A process is marked pending only when an LBT failure was indicated. -/
theorem pending_only_with_lbt_failure (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (h h' : Fin 32) (lbt : Bool) (hp : (st.harq.procs h').pending = false)
    (hq : ((harqHandle c ctx st (.input (.transmitted h lbt))).1.harq.procs h').pending = true) :
    lbt = true := by
  simp only [harqHandle] at hq
  split at hq
  · simp_all
  · next a k =>
    simp only [UlHarqState.setProc, harqUpdatePending] at hq
    by_cases hh : h' = h
    · subst hh
      simp at hq
      split at hq
      · split at hq
        · simp at hq
        · simp_all
      · split at hq
        · simpa using hq
        · simp_all
    · simp [hh] at hq; simp_all

/-! ## Timers and the pending flag when a transmission is performed (5.4.2.1) -/

/-- A new transmission is performed without an LBT failure indication, for a configured grant or
a C-RNTI grant on a configured-grant process: `configuredGrantTimer`, if configured, starts. -/
@[req "REQ-38321-5.4.2.1-012" "REQ-38321-5.4.2.1-016"]
theorem transmitted_newTx_starts_cgTimer (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (a : GrantAddr) (k : GrantKind) (v : Nat)
    (hs : st.harq.stored h = some (a, k)) (hr : (st.harq.procs h).isRetx = false)
    (hv : c.configuredGrantTimer = some v)
    (ha : a = .configured ∨ (a = .cRnti ∧ c.cgProcess h = true)) :
    TimerCmd.start (.configuredGrant h) v ∈
      (harqHandle c ctx st (.input (.transmitted h false))).2.1 := by
  rcases ha with ha | ⟨ha, hc⟩ <;>
    simp [harqHandle, txTimerCmds, txCgTimerCmd, *]

/-- A retransmission is performed without an LBT failure indication, for a CS-RNTI grant, a
C-RNTI grant on a configured-grant process or a configured grant of a pending process:
`configuredGrantTimer`, if configured, starts. -/
@[req "REQ-38321-5.4.2.1-022" "REQ-38321-5.4.2.1-023"]
theorem transmitted_retx_starts_cgTimer (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (a : GrantAddr) (k : GrantKind) (v : Nat)
    (hs : st.harq.stored h = some (a, k)) (hr : (st.harq.procs h).isRetx = true)
    (hv : c.configuredGrantTimer = some v)
    (ha : a = .csRnti ∨ (a = .cRnti ∧ c.cgProcess h = true) ∨
      (a = .configured ∧ (st.harq.procs h).pending = true)) :
    TimerCmd.start (.configuredGrant h) v ∈
      (harqHandle c ctx st (.input (.transmitted h false))).2.1 := by
  rcases ha with ha | ⟨ha, hc⟩ | ⟨ha, hp⟩ <;>
    simp [harqHandle, txTimerCmds, txCgTimerCmd, *]

/-- A configured grant transmission is performed without an LBT failure indication:
`cg-RetransmissionTimer`, if configured, starts. -/
@[req "REQ-38321-5.4.2.1-013" "REQ-38321-5.4.2.1-024"]
theorem transmitted_starts_cgRetxTimer (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (k : GrantKind) (v : Nat)
    (hs : st.harq.stored h = some (.configured, k)) (hv : c.cgRetransmissionTimer = some v) :
    TimerCmd.start (.cgRetransmission h) v ∈
      (harqHandle c ctx st (.input (.transmitted h false))).2.1 := by
  simp [harqHandle, hs, txTimerCmds, txCgRetxTimerCmd, hv]

/-- The initial CG-SDT transmission with CCCH message, or its retransmission, is performed:
`cg-SDT-RetransmissionTimer`, if configured, starts. -/
@[req "REQ-38321-5.4.2.1-014" "REQ-38321-5.4.2.1-025"]
theorem transmitted_starts_cgSdtRetxTimer (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (lbt : Bool) (v : Nat)
    (hs : st.harq.stored h = some (.configured, .sdtInitial))
    (hv : c.cgSdtRetransmissionTimer = some v) :
    TimerCmd.start (.cgSdtRetransmission h) v ∈
      (harqHandle c ctx st (.input (.transmitted h lbt))).2.1 := by
  simp [harqHandle, hs, txTimerCmds, txSdtRrcTimerCmds, hv]

/-- The first PUSCH transmission of RACH-less handover or LTM cell switch, or its
retransmission, is performed: `cg-RRC-RetransmissionTimer`, if configured, starts. -/
@[req "REQ-38321-5.4.2.1-015" "REQ-38321-5.4.2.1-026"]
theorem transmitted_starts_cgRrcRetxTimer (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (lbt : Bool) (v : Nat)
    (hs : st.harq.stored h = some (.configured, .rachless))
    (hv : c.cgRrcRetransmissionTimer = some v) :
    TimerCmd.start (.cgRrcRetransmission h) v ∈
      (harqHandle c ctx st (.input (.transmitted h lbt))).2.1 := by
  simp [harqHandle, hs, txTimerCmds, txSdtRrcTimerCmds, hv]

/-- A new transmission of a configured-grant process with `cg-RetransmissionTimer` configured is
performed with an LBT failure indication: the process is pending. -/
@[req "REQ-38321-5.4.2.1-017"]
theorem transmitted_lbtFailure_pending (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (a : GrantAddr) (k : GrantKind)
    (hs : st.harq.stored h = some (a, k)) (hr : (st.harq.procs h).isRetx = false)
    (hc : c.cgRetransmissionTimer.isSome = true)
    (ha : a = .configured ∨ c.cgProcess h = true) :
    ((harqHandle c ctx st (.input (.transmitted h true))).1.harq.procs h).pending = true := by
  rcases ha with ha | ha <;>
    simp [harqHandle, hs, harqUpdatePending, UlHarqState.setProc, hr, hc, ha]

/-- A retransmission of a pending process is performed without an LBT failure indication: the
process is not pending. -/
@[req "REQ-38321-5.4.2.1-027"]
theorem transmitted_retx_not_pending (c : UlHarqConfig) (ctx : TCtx HarqTimer)
    (st : UlHarqSt) (h : Fin 32) (a : GrantAddr) (k : GrantKind)
    (hs : st.harq.stored h = some (a, k)) (hr : (st.harq.procs h).isRetx = true)
    (hp : (st.harq.procs h).pending = true) :
    ((harqHandle c ctx st (.input (.transmitted h false))).1.harq.procs h).pending = false := by
  simp [harqHandle, hs, harqUpdatePending, UlHarqState.setProc, hr, hp]

/-- A grant for the Temporary C-RNTI leaves the NDI of the previous transmission unchanged, so
that its NDI is ignored in later toggling decisions. -/
@[req "REQ-38321-5.4.2.1-028"]
theorem grant_tempCRnti_keeps_prevNdi (c : UlHarqConfig) (ctx : TCtx HarqTimer) (st : UlHarqSt)
    (g : UlGrantIn) (au : Bool) (ht : g.addr = .tempCRnti) :
    ((harqHandle c ctx st (.input (.grant g au))).1.harq.procs g.harq).prevNdi =
      (st.harq.procs g.harq).prevNdi := by
  unfold harqHandle
  simp only [ht]
  split
  · simp_all
  · split
    · split
      · split
        · simp [harqNewTxStep, UlHarqState.setProc, UlHarqState.setStored, ht]
        · rfl
      · simp [harqFlushStep, UlHarqState.setProc]
    · split
      · rfl
      · simp [harqRetxStep, UlHarqState.setProc, UlHarqState.setStored]

end FiveGLean.TS38321
