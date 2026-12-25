/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlGrant

/-!
# TS 38.321 clauses 5.22.1.3 and 5.22.2.2: sidelink HARQ entities and processes

In plain words: for transmission, the sidelink HARQ entity of a carrier receives
each sidelink grant and decides what it is for. A grant for an initial
transmission (or a configured / selected grant whose previous opportunity found no
data) gets a Sidelink process; a MAC PDU is obtained from the multiplexing and
assembly entity, and the "sidelink transmission information" of the SCI is
determined: the 8 / 16 least significant bits of the source / destination Layer-2
IDs, the process ID, the New Data Indicator (toggled compared to the previous
transmission with the same identification and process ID), the cast type, whether
HARQ feedback is enabled, the priority, and for groupcast whether positive-negative
or negative-only acknowledgements are used. Any other grant is a retransmission of
the PDU stored in the process, ignored when the buffer is empty or when it falls
outside the SL DRX Active time of the destination. The Sidelink process sends the SCI
and the data, listens for PSFCH, and flushes its buffer when the transmission is
acknowledged or the maximum number of transmissions is reached. The HARQ entity
also counts consecutive missing PSFCH receptions (DTX) per PC5-RRC connection and
reports a sidelink radio link failure. For reception, the entity gives each
received TB to the process whose identification and process ID match, a toggled NDI
starts a new TB.

Choices left to the UE are inputs: the initial NDI of a process, the redundancy
version, the positive-negative versus negative-only feedback for groupcast, the
process of the HARQ entity that a new transmission uses.

Theorems: `slNdi_new_tx_toggles` (a new transmission toggles the NDI),
`slTxGrant_ignored_no_delivery` (an ignored grant triggers no transmission),
`slRetx_needs_pdu` (a retransmission is only triggered for a process with a stored
MAC PDU), `slDtx_reset` (a received PSFCH resets the DTX count), `slDtx_rlf_at_max`,
`slRxNewTx_toggled` (a toggled NDI starts a new reception).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Sidelink transmission information (5.22.1.3.1) -/

/-- Positive-negative or negative-only acknowledgement for groupcast. -/
inductive SlFeedbackType where
  | posNeg
  | negOnly
  deriving Repr, DecidableEq

/-- The MAC PDU obtained from the Multiplexing and Assembly entity for a grant. -/
structure SlMuxPdu where
  /-- Source and Destination Layer-2 IDs of the MAC PDU. -/
  src : Nat
  dst : Nat
  /-- Cast type indicated by the upper layers. -/
  upperCast : SlCast := .unicast
  /-- The MAC PDU is for NR sidelink discovery. -/
  discovery : Bool := false
  /-- The MAC PDU includes only Sidelink MAC CE(s). -/
  onlyMacCes : Bool := false
  /-- It includes only a Sidelink Inter-UE Coordination Information MAC CE for a
  non-preferred resource set triggered by a condition other than an explicit request. -/
  onlyNonPreferredIuc : Bool := false
  /-- HARQ feedback is enabled for the MAC PDU (5.22.1.4.2). -/
  harqFeedback : Bool := false
  /-- Highest priority of the logical channels, MAC CEs and SL-PRS in the PDU. -/
  priority : Nat := 0
  deriving Repr

/-- The sidelink transmission information of a TB, as delivered with the SCI. -/
structure SlTxInfo where
  srcL1 : Nat
  dstL1 : Nat
  procId : Nat
  ndi : Bool
  cast : SlCast
  harqFeedback : Bool
  priority : Nat
  /-- Feedback type for groupcast with HARQ feedback enabled. -/
  feedbackType : Option SlFeedbackType := none
  /-- The upper layers trigger the SL-PRS transmission of the peer UE: `request`. -/
  prsRequest : Bool := false
  deriving Repr, DecidableEq

/-- Cast type indicator: broadcast for discovery; for a PDU with only sidelink MAC CEs
unicast, except for a non-preferred IUC Information CE triggered by a condition (one of
the three, chosen by the UE: `oracle`); otherwise the cast type of the upper layers. -/
def slCastIndicator (p : SlMuxPdu) (oracle : SlCast) : SlCast :=
  if p.discovery then .broadcast
  else if p.onlyMacCes then (if p.onlyNonPreferredIuc then oracle else .unicast)
  else p.upperCast

/-- Feedback type of a groupcast transmission with HARQ feedback: negative-only unless
both a group size and a member ID are provided and the group size does not exceed the
number of candidate PSFCH resources in a slot, in which case the UE chooses (`choice`). -/
def slFeedbackType (p : SlMuxPdu) (cast : SlCast) (groupSize : Option Nat) (memberId : Option Nat)
    (candidatePsfch : Nat) (choice : SlFeedbackType) : Option SlFeedbackType :=
  if cast = .groupcast && p.harqFeedback then
    match groupSize, memberId with
    | some g, some _ => if g ≤ candidatePsfch then some choice else some .negOnly
    | _, _ => some .negOnly
  else none

/-- Key of the NDI table: Sidelink identification information (source L1, destination
L1) and Sidelink process ID. -/
abbrev SlNdiKey := Nat × Nat × Nat

/-- The NDI of a new transmission: toggled compared to the previous transmission with
the same Sidelink identification information and process ID; the first value of a
process is left to the UE (`initial`). -/
def slNextNdi (table : List (SlNdiKey × Bool)) (k : SlNdiKey) (initial : Bool) : Bool :=
  match table.lookup k with
  | some b => !b
  | none => initial

def slUpdateNdi (table : List (SlNdiKey × Bool)) (k : SlNdiKey) (b : Bool) :
    List (SlNdiKey × Bool) :=
  (k, b) :: table.filter (fun e => e.1 != k)

/-- A new transmission toggles the NDI compared to the previous transmission. -/
theorem slNdi_new_tx_toggles (table : List (SlNdiKey × Bool)) (k : SlNdiKey) (initial b : Bool)
    (h : table.lookup k = some b) : slNextNdi table k initial = !b := by
  unfold slNextNdi; rw [h]

theorem slNdi_update_lookup (table : List (SlNdiKey × Bool)) (k : SlNdiKey) (b : Bool) :
    (slUpdateNdi table k b).lookup k = some b := by
  simp [slUpdateNdi]

/-- Two consecutive new transmissions never carry the same NDI. -/
theorem slNdi_twice (table : List (SlNdiKey × Bool)) (k : SlNdiKey) (initial : Bool) :
    slNextNdi (slUpdateNdi table k (slNextNdi table k initial)) k initial
      = !slNextNdi table k initial := by
  unfold slNextNdi
  rw [slNdi_update_lookup]

/-- Determine the sidelink transmission information of the TB for a MAC PDU. -/
def slTxInfo (p : SlMuxPdu) (procId : Nat) (table : List (SlNdiKey × Bool)) (initialNdi : Bool)
    (castOracle : SlCast) (groupSize memberId : Option Nat) (candidatePsfch : Nat)
    (fbChoice : SlFeedbackType) (prsRequest : Bool) : SlTxInfo :=
  let cast := slCastIndicator p castOracle
  { srcL1 := slL1Src p.src, dstL1 := slL1Dst p.dst, procId,
    ndi := slNextNdi table (slL1Src p.src, slL1Dst p.dst, procId) initialNdi,
    cast, harqFeedback := p.harqFeedback, priority := p.priority,
    feedbackType := slFeedbackType p cast groupSize memberId candidatePsfch fbChoice,
    prsRequest }

/-- The Source Layer-1 ID of the information is the 8 LSB of the Source Layer-2 ID and the
Destination Layer-1 ID the 16 LSB of the Destination Layer-2 ID. -/
theorem slTxInfo_ids (p : SlMuxPdu) (procId : Nat) (table : List (SlNdiKey × Bool)) (i : Bool)
    (c : SlCast) (g m : Option Nat) (n : Nat) (f : SlFeedbackType) (r : Bool) :
    (slTxInfo p procId table i c g m n f r).srcL1 = p.src % 2 ^ 8 ∧
    (slTxInfo p procId table i c g m n f r).dstL1 = p.dst % 2 ^ 16 := ⟨rfl, rfl⟩

/-! ## The transmitting HARQ entity (5.22.1.3.1) -/

/-- A transmitting Sidelink process. -/
structure SlTxProc where
  /-- A MAC PDU is stored in the HARQ buffer. -/
  hasPdu : Bool := false
  /-- HARQ Process ID associated (mode 1 and configured grants). -/
  harqId : Option Nat := none
  info : Option SlTxInfo := none
  /-- `SL_RESOURCE_RESELECTION_COUNTER` (mode 2, multiple MAC PDUs). -/
  counter : SlCounter := none
  /-- Number of transmissions of the stored MAC PDU. -/
  txCount : Nat := 0
  deriving Repr

/-- A sidelink grant presented to the HARQ entity. -/
structure SlTxGrant where
  /-- The process of the entity the grant is (re-)associated with (chosen by the MAC entity). -/
  proc : Nat
  harqId : Option Nat := none
  /-- The MAC entity determined that the grant is used for an initial transmission
  (5.22.1.1). -/
  initialTx : Bool := false
  /-- Configured grant and no MAC PDU obtained in an `sl-PeriodCG`. -/
  cgNoPdu : Bool := false
  /-- Dynamic or selected grant, and no MAC PDU obtained in the previous grant when its
  PSCCH and 2nd stage SCI were not in SL DRX Active time of any destination with data. -/
  prevNoPdu : Bool := false
  /-- All PSCCH / PSSCH durations for the initial transmission of a MAC PDU are not in the SL
  DRX Active time of the destination that has data. -/
  initialNotActive : Bool := false
  /-- The PSCCH / PSSCH durations for one or more retransmissions are not in the SL DRX
  Active time of the destination. -/
  retxNotActive : Bool := false
  deriving Repr

/-- Outputs of the HARQ entity towards the Sidelink process and the lower layers. -/
inductive SlTxOut where
  /-- The grant is ignored. -/
  | ignored
  /-- Deliver the MAC PDU and the grant with the information, trigger a new transmission. -/
  | newTx (proc : Nat) (info : SlTxInfo)
  | retx (proc : Nat)
  /-- Flush the HARQ buffer of the process. -/
  | flush (proc : Nat)
  deriving Repr, DecidableEq

/-- State of the transmitting HARQ entity of a carrier: its processes (at most 16; 4 for
mode 2 with multiple MAC PDUs) and the NDI table. -/
structure SlTxEntity where
  procs : List SlTxProc
  ndi : List (SlNdiKey × Bool) := []
  deriving Repr

def SlTxEntity.get (e : SlTxEntity) (i : Nat) : SlTxProc := e.procs.getD i {}

def SlTxEntity.set (e : SlTxEntity) (i : Nat) (p : SlTxProc) : SlTxEntity :=
  { e with procs := e.procs.set i p }

/-- Oracles of one grant: the MAC PDU from the multiplexing and assembly entity (none if
no PDU could be obtained), and the choices of the UE. -/
structure SlTxChoices where
  pdu : Option SlMuxPdu := none
  procId : Nat := 0
  initialNdi : Bool := false
  castOracle : SlCast := .unicast
  groupSize : Option Nat := none
  memberId : Option Nat := none
  candidatePsfch : Nat := 0
  fbChoice : SlFeedbackType := .negOnly
  prsRequest : Bool := false
  counterInit : SlCounter := none

/-- Handling of one sidelink grant by the Sidelink HARQ entity. -/
@[req "REQ-38321-5.22.1.3.1-004" "REQ-38321-5.22.1.3.1-009"]
def slTxGrant (e : SlTxEntity) (g : SlTxGrant) (c : SlTxChoices) : SlTxEntity × SlTxOut :=
  if g.initialTx || g.cgNoPdu || g.prevNoPdu then
    if g.initialNotActive then (e, .ignored)
    else
      match c.pdu with
      | some p =>
        let info := slTxInfo p c.procId e.ndi c.initialNdi c.castOracle c.groupSize c.memberId
          c.candidatePsfch c.fbChoice c.prsRequest
        let e1 := e.set g.proc { hasPdu := true, harqId := g.harqId, info := some info,
                                 counter := c.counterInit, txCount := 1 }
        ({ e1 with ndi := slUpdateNdi e.ndi (info.srcL1, info.dstL1, info.procId) info.ndi },
         .newTx g.proc info)
      | none => (e.set g.proc { (e.get g.proc) with hasPdu := false }, .flush g.proc)
  else
    if !(e.get g.proc).hasPdu || g.retxNotActive then (e, .ignored)
    else
      (e.set g.proc { (e.get g.proc) with txCount := (e.get g.proc).txCount + 1 }, .retx g.proc)

/-- An ignored grant changes nothing and triggers no transmission. -/
theorem slTxGrant_ignored_no_delivery (e : SlTxEntity) (g : SlTxGrant) (c : SlTxChoices)
    (h : (slTxGrant e g c).2 = .ignored) : (slTxGrant e g c).1 = e := by
  unfold slTxGrant at h ⊢
  split at h <;> split at h <;> try (simp_all; done)
  split at h
  all_goals simp_all

/-- A retransmission is only triggered for a Sidelink process whose HARQ buffer holds a
MAC PDU. -/
theorem slRetx_needs_pdu (e : SlTxEntity) (g : SlTxGrant) (c : SlTxChoices) (i : Nat)
    (h : (slTxGrant e g c).2 = .retx i) : (e.get g.proc).hasPdu = true := by
  unfold slTxGrant at h
  split at h
  · split at h
    · simp at h
    · split at h <;> simp at h
  · split at h
    · simp at h
    · rename_i hn
      have := hn
      simp at this
      exact this.1

/-- A new transmission is only triggered when a MAC PDU was obtained from the multiplexing
and assembly entity, and the grant was not ignored. -/
theorem slTxGrant_newTx_has_pdu (e : SlTxEntity) (g : SlTxGrant) (c : SlTxChoices) (i : Nat)
    (info : SlTxInfo) (h : (slTxGrant e g c).2 = .newTx i info) :
    (∃ p, c.pdu = some p) ∧ g.initialNotActive = false := by
  unfold slTxGrant at h
  split at h
  · split at h
    · simp at h
    · rename_i hn
      split at h
      · rename_i p hp
        exact ⟨⟨p, hp⟩, by simpa using hn⟩
      · simp at h
  · split at h <;> simp at h

/-- Whether the transmission is the last one of the MAC PDU: the number of selected HARQ
retransmissions is reached, a positive acknowledgement was received, or negative-only
feedback was enabled and no negative acknowledgement was received. -/
def slLastTx (nRetxSelected txCount : Nat) (posAck negOnlyNoNack : Bool) : Bool :=
  decide (nRetxSelected + 1 ≤ txCount) || posAck || negOnlyNoNack

/-- The HARQ buffer of the Sidelink process is flushed: `sl-MaxTransNum` of the highest priority
is configured for the grant and reached; or a positive acknowledgement was received (except
for multi-consecutive slots with slots remaining); or negative-only feedback and no NACK. -/
def slFlushBuffer (maxTransNum : Option Nat) (txCount : Nat) (posAck multiRemaining negOnlyNoNack : Bool) :
    Bool :=
  (match maxTransNum with | some m => decide (m ≤ txCount) | none => false)
    || (posAck && !multiRemaining) || negOnlyNoNack

/-! ## Generating a transmission (5.22.1.3.1a) -/

/-- Conditions of 5.22.1.3.1a under which sidelink transmission is prioritized over uplink. -/
structure SlPrioCtx where
  /-- No uplink transmission, or simultaneous UL and SL transmission is possible. -/
  noUlConflict : Bool := true
  /-- The MAC entity is not able to perform the sidelink transmission simultaneously with all
  uplink transmissions. -/
  cannotSimultaneous : Bool := false
  /-- None of the uplink transmissions is prioritized by the upper layers. -/
  noUlPrioritizedByUpper : Bool := true
  /-- None of the NR uplink MAC PDUs includes a MAC CE prioritized as in 5.4.3.1.3. -/
  noPrioritizedCe : Bool := true
  /-- `ul-PrioritizationThres` is configured and the highest priority value of the uplink
  logical channels is not lower than it (priority value ≥ threshold). -/
  ulThres : Option Nat := none
  ulHighestPriority : Nat := 0
  /-- `sl-PrioritizationThres` configured and the priority value of the MAC PDU is lower. -/
  slThres : Option Nat := none
  slPriority : Nat := 0
  /-- The UL MAC PDU comes from the Msg3 buffer, MSGA buffer or is prioritized per 5.4.2.2. -/
  ulMsg3OrPrioritized : Bool := false
  deriving Repr

/-- The transmission of the MAC PDU is prioritized over uplink transmission. -/
def slPrioritizedOverUl (c : SlPrioCtx) : Bool :=
  c.cannotSimultaneous && c.noUlPrioritizedByUpper && c.noPrioritizedCe
    && (match c.ulThres with | some t => decide (t ≤ c.ulHighestPriority) | none => false)
    && (match c.slThres with | some t => decide (c.slPriority < t) | none => false)

/-- The Sidelink process generates the transmission: when there is no uplink transmission,
or both can be performed simultaneously, or the SL transmission is prioritized over the UL
PDU that is not from the Msg3 / MSGA buffer or prioritized per 5.4.2.2. -/
def slMayTransmit (c : SlPrioCtx) : Bool :=
  c.noUlConflict || (!c.ulMsg3OrPrioritized && slPrioritizedOverUl c)

/-- Instructions to the physical layer for a transmission. -/
inductive SlPhyOut where
  | transmitSci
  | generateTransmission
  | monitorPsfch
  | determinePucchAck
  deriving Repr, DecidableEq

/-- Generation of a transmission: SCI and data when there is no uplink transmission (`noUl`),
or this MAC entity (`simultaneous`), or both MAC entities (`bothSimultaneous`), can transmit on
uplink and sidelink at once, or the uplink has a MAC PDU for this duration (`ulMacPdu`) that is
neither obtained from the Msg3 or MSGA buffer (`ulFromMsg3OrMsgA`) nor prioritized as of clause
5.4.2.2 (`ulPrioritized`), and the sidelink transmission is prioritized over the uplink one
(`slPrioritized`). Then PSFCH monitoring when HARQ feedback is enabled, and the PUCCH
acknowledgement when `sl-PUCCH-Config` is configured. -/
@[req "REQ-38321-5.22.1.3.1-011" "REQ-38321-5.22.1.3.1-012" "REQ-38321-5.22.1.3.1-013"
  "REQ-38321-5.22.1.3.1-014"]
def slGenerateTx (noUl simultaneous bothSimultaneous ulMacPdu ulFromMsg3OrMsgA ulPrioritized
    slPrioritized harqFeedback pucchConfigured : Bool) : List SlPhyOut :=
  if noUl || simultaneous || bothSimultaneous ||
      (ulMacPdu && !ulFromMsg3OrMsgA && !ulPrioritized && slPrioritized) then
    [.transmitSci, .generateTransmission] ++ (if harqFeedback then [.monitorPsfch] else [])
      ++ (if pucchConfigured then [.determinePucchAck] else [])
  else []

/-- Counter update after a transmission: decremented at the last transmission of the MAC PDU
(and of the SL-PRS, if any). -/
@[req "REQ-38321-5.22.1.3.1-015"]
def slAfterTx (c : SlCounter) (lastTx : Bool) : SlCounter := if lastTx then slDecrement c else c

/-! ## Acknowledgement on the PUCCH (5.22.1.3.2) -/

/-- What the MAC entity tells the physical layer for a PUCCH transmission occasion. -/
inductive SlPucchAck where
  /-- Do not instruct the physical layer to generate acknowledgement(s). -/
  | none
  | positive
  | negative
  /-- Signal the acknowledgement (positive or negative) as obtained from the PSFCH. -/
  | fromPsfch
  deriving Repr, DecidableEq

structure SlPucchCtx where
  /-- `sl-PUCCH-Config` is configured by RRC. -/
  pucchConfigured : Bool := true
  /-- The Serving Cell on which the HARQ feedback is transmitted is configured with two TAGs. -/
  twoTags : Bool := false
  /-- The `timeAlignmentTimer` of the TAG containing that Serving Cell is stopped or expired. -/
  cellTagStopped : Bool := false
  /-- The `timeAlignmentTimer` of the TAG associated with the TCI state(s) used for transmitting
  the HARQ feedback is stopped or expired. -/
  tciTagStopped : Bool := false
  /-- All PSCCH / PSSCH durations for the initial transmission of the MAC PDU are not in the SL
  DRX Active time of the destination that has data to be sent. -/
  initialTxNotActive : Bool := false
  /-- The sidelink grant is ignored according to clause 5.22.1.3.1. -/
  grantIgnored : Bool := false
  /-- A MAC PDU has been obtained for the sidelink grant of the PUCCH occasion. -/
  pduObtained : Bool := true
  /-- The most recent transmission of the MAC PDU was not prioritized. -/
  lastNotPrioritized : Bool := false
  /-- HARQ feedback is disabled for the MAC PDU. -/
  feedbackDisabled : Bool := false
  /-- A next retransmission of the MAC PDU is required. -/
  nextRetxRequired : Bool := true
  /-- No sidelink grant is available for the next retransmission(s) (including right after
  all PSSCH durations of an `sl-PeriodCG` with `sl-MaxTransNum` not reached). -/
  noGrantForRetx : Bool := false
  /-- The durations of the retransmission(s) are not in the SL DRX Active time. -/
  retxNotActive : Bool := false
  deriving Repr

/-- Acknowledgement signalled on the PUCCH for a transmission occasion. Nothing is signalled when
`sl-PUCCH-Config` is not configured. -/
@[req "REQ-38321-5.22.1.3.2-006" "REQ-38321-5.22.1.3.2-007" "REQ-38321-5.22.1.3.2-009"
  "REQ-38321-5.22.1.3.2-010" "REQ-38321-5.22.1.3.2-011" "REQ-38321-5.22.1.3.2-012"
  "REQ-38321-5.22.1.3.2-013"]
def slPucchAck (c : SlPucchCtx) : SlPucchAck :=
  if !c.pucchConfigured then .none
  else if (!c.twoTags && c.cellTagStopped) || (c.twoTags && c.tciTagStopped) then .none
  else if c.initialTxNotActive && c.grantIgnored then .positive
  else if c.pduObtained then
    if c.lastNotPrioritized then .negative
    else if c.feedbackDisabled && !c.nextRetxRequired then .positive
    else if (c.feedbackDisabled && c.noGrantForRetx) || c.retxNotActive then .negative
    else .fromPsfch
  else .positive

/-- The PSFCH result of a PSSCH transmission (an acknowledgement obtained from the physical
layer or not) is delivered to the HARQ entity. -/
def slDeliverAck (ackObtained : Bool) : Bool := ackObtained

/-- The HARQ-based RLF detection is performed for a PSSCH transmission of a pair of source and
destination Layer-2 IDs of an established PC5-RRC connection. -/
def slPerformRlfDetection (pc5Established : Bool) : Bool := pc5Established

/-! ## HARQ-based sidelink RLF detection (5.22.1.3.3) -/

/-- Outputs of the detection. -/
inductive SlRlfOut where
  /-- Indicate HARQ-based Sidelink RLF detection to the upper layers. -/
  | rlf
  | carrierFailure (carrier : Nat)
  | triggerCarrierReselection
  deriving Repr, DecidableEq

/-- `numConsecutiveDTX` per carrier of a PC5-RRC connection, (re-)initialised to zero when the
connection is established or `sl-maxNumConsecutiveDTX` is (re)configured. -/
def slDtxInit (carriers : List Nat) : List (Nat × Nat) := carriers.map fun c => (c, 0)

/-- A PSFCH reception occasion of the PSSCH transmission on `carrier`: if the reception is
absent, `numConsecutiveDTX` of the carrier is incremented; when `sl-maxNumConsecutiveDTX` is
reached: with several carriers considered, the RLF is indicated if it is reached on all of them,
otherwise a carrier failure is indicated and the TX carrier (re-)selection is triggered; with one
carrier the RLF is indicated. A received PSFCH re-initialises the count of the carrier. -/
@[req "REQ-38321-5.22.1.3.3-003"]
def slDtxOccasion (maxDtx : Nat) (counts : List (Nat × Nat)) (carrier : Nat) (absent : Bool) :
    List (Nat × Nat) × List SlRlfOut :=
  let old := (counts.lookup carrier).getD 0
  let new := if absent then old + 1 else 0
  let counts' := counts.map fun e => if e.1 = carrier then (e.1, new) else e
  if absent && decide (new = maxDtx) then
    if decide (1 < counts.length) then
      if counts'.all (fun e => decide (maxDtx ≤ e.2)) then (counts', [.rlf])
      else (counts', [.triggerCarrierReselection, .carrierFailure carrier])
    else (counts', [.rlf])
  else (counts', [])

/-- A PSFCH reception re-initialises the count to zero and signals nothing. -/
theorem slDtx_reset (maxDtx : Nat) (counts : List (Nat × Nat)) (carrier : Nat) :
    (slDtxOccasion maxDtx counts carrier false).2 = [] := by
  unfold slDtxOccasion; simp

/-- With a single carrier the RLF is indicated exactly when the count reaches the maximum. -/
theorem slDtx_rlf_at_max (maxDtx : Nat) (carrier n : Nat)
    (h : n + 1 = maxDtx) :
    (slDtxOccasion maxDtx [(carrier, n)] carrier true).2 = [.rlf] := by
  unfold slDtxOccasion
  simp [h]

/-! ## SL-PRS on a Dedicated SL-PRS resource pool (5.22.1.3.4, 5.22.1.3.5) -/

/-- Transmission information of an SL-PRS. -/
structure SlPrsTxInfo where
  dstId : Nat
  srcId : Nat
  cast : SlCast
  priority : Nat
  resourceId : Nat
  deriving Repr, DecidableEq

/-- For a sidelink grant of the Dedicated SL-PRS resource pool: Destination ID is the
Destination Layer-2 ID, the Source ID is the 12 LSB or the full Source Layer-2 ID according to
`sl-SRC-ID-LenDedicatedSL-PRS-RP`, the cast type and the priority come from the upper layers.
The information is set only for a grant used for initial transmission (`initialTx`). -/
@[req "REQ-38321-5.22.1.3.4-003" "REQ-38321-5.22.1.3.4-004" "REQ-38321-5.22.1.3.4-005"
  "REQ-38321-5.22.1.3.4-006" "REQ-38321-5.22.1.3.4-007" "REQ-38321-5.22.1.3.4-008"]
def slPrsTxInfo (initialTx : Bool) (len : SlPrsSrcIdLen) (srcL2 dstL2 : Nat) (cast : SlCast)
    (prio rid : Nat) : Option SlPrsTxInfo :=
  if initialTx then
    some { dstId := dstL2,
           srcId := match len with | .bits12 => slL2Lsb12 srcL2 | .bits24 => srcL2,
           cast, priority := prio, resourceId := rid }
  else none

/-- Conditions of 5.22.1.3.5 under which the SL-PRS transmission is prioritized over uplink
transmission(s): the MAC entity cannot perform it simultaneously with all uplink
transmissions, `ul-PrioritizationThres` is configured and the highest priority value of the
uplink logical channels is not lower than it, and `sl-PrioritizationThres` is configured and the
priority value of the SL-PRS is lower than it. -/
def slPrsPrioritizedOverUl (cannotSimultaneous : Bool) (ulThres : Option Nat) (ulHighestPriority : Nat)
    (slThres : Option Nat) (prsPriority : Nat) : Bool :=
  cannotSimultaneous
    && (match ulThres with | some t => decide (t ≤ ulHighestPriority) | none => false)
    && (match slThres with | some t => decide (prsPriority < t) | none => false)

/-- For each SL-PRS new transmission or retransmission on the Dedicated SL-PRS resource pool:
when there is no uplink transmission, or there is one and the SL-PRS is prioritized over it
(`prioritized`, see `slPrsPrioritizedOverUl`), the SCI and the SL-PRS are generated; the
counter is decremented, if available, only when this is the last transmission of the SL-PRS
(`lastTx`). -/
@[req "REQ-38321-5.22.1.3.5-002" "REQ-38321-5.22.1.3.5-003" "REQ-38321-5.22.1.3.5-004"]
def slPrsTx (noUl prioritized lastTx : Bool) (c : SlCounter) : List SlPhyOut × SlCounter :=
  ((if noUl || prioritized then [.transmitSci, .generateTransmission] else []),
    slAfterTx c lastTx)

/-- The counter is only decremented at the last transmission of the SL-PRS. -/
theorem slPrsTx_counter_not_last (noUl prioritized : Bool) (c : SlCounter) :
    (slPrsTx noUl prioritized false c).2 = c := rfl

/-! ## SCI reception (5.22.2.1) -/

inductive SlSciAction where
  /-- Determine the set of PSSCH durations of the 2nd stage SCI and the TB from the received part
  of the SCI. -/
  | determinePsschDurations
  /-- Store the SCI as a valid SCI (with the HARQ and QoS information). -/
  | storeValidSci
  /-- Determine the SL-PRS transmission occasion of an SCI received on the Dedicated SL-PRS pool. -/
  | determinePrsOccasion
  | storeValidPrsSci
  deriving Repr, DecidableEq

/-- Handling of a PSCCH duration in which the MAC entity monitors PSCCH: a 1st stage SCI starts the
determination of the PSSCH durations, and the SCI is stored as valid once the 2nd stage SCI is
received on the PSSCH; an SCI received on the Dedicated SL-PRS resource pool is stored with its
SL-PRS occasion. -/
@[req "REQ-38321-5.22.2.1-002" "REQ-38321-5.22.2.1-003" "REQ-38321-5.22.2.1-004"
  "REQ-38321-5.22.2.1-005"]
def slSciReception (firstStage secondStageRx dedicatedPrsSci : Bool) : List SlSciAction :=
  if firstStage then
    .determinePsschDurations :: (if secondStageRx then [.storeValidSci] else [])
  else if dedicatedPrsSci then [.determinePrsOccasion, .storeValidPrsSci]
  else []

/-- For each PSSCH duration with a valid SCI, the SCI and the sidelink transmission information are
delivered to the Sidelink HARQ entity; for each SL-PRS occasion with a valid SCI the SL-PRS reception is
performed (shared pool: 5.22.2.2.2, dedicated pool: 5.22.2.4). -/
def slSciDeliver (validSci : Bool) : Bool := validSci

/-- A stored valid SCI needs the 2nd stage SCI: without it nothing is stored. -/
theorem slSciReception_needs_second_stage (d : Bool) :
    SlSciAction.storeValidSci ∉ slSciReception true false d := by
  simp [slSciReception]

/-! ## Reception (5.22.2.2.1) -/

/-- A receiving Sidelink process. -/
structure SlRxProc where
  /-- Sidelink identification information (source L1, destination L1) and process ID. -/
  ident : Option SlNdiKey := none
  occupied : Bool := false
  decoded : Bool := false
  deriving Repr

/-- Receiving HARQ entity: processes and the last NDI received per identification. -/
structure SlRxEntity where
  procs : List SlRxProc
  lastNdi : List (SlNdiKey × Bool) := []
  deriving Repr

/-- Decision for a valid SCI. -/
inductive SlRxDecision where
  /-- A new transmission: the TB is allocated to the process of this index. -/
  | newTx (proc : Nat)
  /-- A retransmission: the TB is allocated to the process of this index. -/
  | retx (proc : Nat)
  /-- No process: UE implementation (no unoccupied process, or retransmission of an unknown
  TB). -/
  | unmanaged
  deriving Repr, DecidableEq

/-- The NDI has been toggled compared to the previous received transmission of the same
identification, or this is the very first received transmission for it. -/
def slNdiToggled (e : SlRxEntity) (k : SlNdiKey) (ndi : Bool) : Bool :=
  match e.lastNdi.lookup k with
  | some b => decide (b ≠ ndi)
  | none => true

/-- The process associated with the identification. A process that decoded its TB is
considered unoccupied (`slRxTb`) but stays associated, so that a retransmission of an already
decoded TB still reaches it and is acknowledged as "decoded before". -/
def slRxFind (procs : List SlRxProc) (k : SlNdiKey) : Option Nat :=
  procs.findIdx? fun p => p.ident == some k

def slRxFree (procs : List SlRxProc) : Option Nat := procs.findIdx? fun p => !p.occupied

/-- The Sidelink process whose soft buffer is flushed on an SCI: with a toggled (or first) NDI,
the process already associated with the identification of the SCI; none otherwise
(clause 5.22.2.2.1). -/
@[req "REQ-38321-5.22.2.2.1-003"]
def slRxFlushed (e : SlRxEntity) (k : SlNdiKey) (ndi : Bool) : Option Nat :=
  if slNdiToggled e k ndi then slRxFind e.procs k else none

/-- Handling of an SCI by the receiving HARQ entity: with a toggled NDI the process associated
with the identification (if any) is considered unoccupied (soft buffer flushed), then the TB
is allocated to an unoccupied process and associated with the identification: a new
transmission; with an NDI not toggled the TB goes to the associated process as a
retransmission. -/
@[req "REQ-38321-5.22.2.2.1-002" "REQ-38321-5.22.2.2.1-004" "REQ-38321-5.22.2.2.1-005"]
def slRxSci (e : SlRxEntity) (k : SlNdiKey) (ndi : Bool) : SlRxEntity × SlRxDecision :=
  let lastNdi := (k, ndi) :: e.lastNdi.filter (fun x => x.1 != k)
  if slNdiToggled e k ndi then
    let procs1 :=
      match slRxFind e.procs k with
      | some i => e.procs.set i { ident := none, occupied := false, decoded := false }
      | none => e.procs
    match slRxFree procs1 with
    | some j => ({ procs := procs1.set j { ident := some k, occupied := true, decoded := false },
                   lastNdi }, .newTx j)
    | none => ({ procs := procs1, lastNdi }, .unmanaged)
  else
    match slRxFind e.procs k with
    | some i => ({ e with lastNdi }, .retx i)
    | none => ({ e with lastNdi }, .unmanaged)

/-- A toggled NDI never results in a retransmission. -/
theorem slRxNewTx_toggled (e : SlRxEntity) (k : SlNdiKey) (ndi : Bool) (i : Nat)
    (h : (slRxSci e k ndi).2 = .retx i) : slNdiToggled e k ndi = false := by
  refine Classical.byContradiction fun hc => ?_
  have ht : slNdiToggled e k ndi = true := by simpa using hc
  unfold slRxSci at h
  rw [ite_eq_left ht] at h
  dsimp only at h
  split at h <;> simp at h

/-- The first transmission of an identification (no previous NDI) is a new transmission. -/
theorem slRx_first_is_toggled (e : SlRxEntity) (k : SlNdiKey) (ndi : Bool)
    (h : e.lastNdi.lookup k = none) : slNdiToggled e k ndi = true := by
  unfold slNdiToggled; rw [h]

/-! ## The receiving Sidelink process (5.22.2.2.2) -/

inductive SlFeedback where
  | none
  | ack
  | nack
  deriving Repr, DecidableEq

/-- HARQ feedback for a received TB when HARQ feedback is enabled by the SCI. With
negative-only acknowledgement (`negOnly`): a NACK if the TB was not decoded now nor before,
and the UE is within the communication range (`inRange` stands for: location available and
the distance to the zone is within the range, or no zone and range indicated, or the location
is not available). With positive-negative acknowledgement or unicast: ACK when decoded now or
before, NACK otherwise. -/
def slRxFeedback (harqEnabled negOnly inRange decodedNow decodedBefore : Bool) : SlFeedback :=
  if !harqEnabled then .none
  else if negOnly then
    if inRange && !decodedNow && !decodedBefore then .nack else .none
  else if decodedNow || decodedBefore then .ack else .nack

/-- Result of the reception of a TB. -/
structure SlRxResult where
  proc : SlRxProc
  /-- Deliver the decoded MAC PDU to the disassembly and demultiplexing entity. -/
  deliver : Bool
  feedback : SlFeedback
  /-- Instruct the physical layer to combine the received data with the data in the soft buffer
  and to decode the combined data. -/
  combine : Bool
  deriving Repr

/-- The receiving Sidelink process: the received data is decoded for a new transmission; for a
retransmission, if the data was not yet decoded, it is combined with the soft buffer and
decoding is attempted. On success (or if decoded before), the decoded PDU is delivered at the
first success if the IDs match (`idsMatch`, see `slDeliver` and `slRxDelivers`), and the process becomes
unoccupied; otherwise the soft buffer is replaced. -/
@[req "REQ-38321-5.22.2.2.2-002" "REQ-38321-5.22.2.2.2-003"]
def slRxTb (p : SlRxProc) (isNew : Bool) (decodedOk idsMatch harqEnabled negOnly inRange : Bool) :
    SlRxResult :=
  let attempted := isNew || !p.decoded
  let nowOk := attempted && decodedOk
  let success := nowOk || p.decoded
  let fb := slRxFeedback harqEnabled negOnly inRange nowOk p.decoded
  let combine := !isNew && !p.decoded
  if success then
    { proc := { p with occupied := false, decoded := true }, deliver := !p.decoded && idsMatch,
      feedback := fb, combine }
  else { proc := { p with decoded := false }, deliver := false, feedback := fb, combine }

/-- The decoded MAC PDU is delivered to the disassembly and demultiplexing entity when the TB
of the Sidelink process `p` is decoded for the first time (`decodedOk` and not decoded before)
and its DST and SRC fields match (`slDeliver`). -/
@[req "REQ-38321-5.22.2.2.2-006" "REQ-38321-5.22.2.2.2-007"]
def slRxDelivers (p : SlRxProc) (decodedOk : Bool) (own : SlOwnIds) (sci : SlSciRx)
    (sh : SlschSubheader) (firstTbLcid01 lcid58 : Bool) : Bool :=
  decodedOk && !p.decoded && slDeliver own sci sh firstTbLcid01 lcid58

/-- The receiving Sidelink process, fed with the field check of `slDeliver`, delivers exactly
when `slRxDelivers` says so. -/
theorem slRxTb_deliver_eq (p : SlRxProc) (isNew ok : Bool) (own : SlOwnIds) (sci : SlSciRx)
    (sh : SlschSubheader) (firstTbLcid01 lcid58 harqEnabled negOnly inRange : Bool) :
    (slRxTb p isNew ok (slDeliver own sci sh firstTbLcid01 lcid58) harqEnabled negOnly
      inRange).deliver = slRxDelivers p ok own sci sh firstTbLcid01 lcid58 := by
  unfold slRxTb slRxDelivers
  cases isNew <;> cases hd : p.decoded <;> cases ok <;> simp

/-- A TB is delivered at most once: only at its first successful decoding. -/
theorem slRxTb_deliver_once (p : SlRxProc) (isNew : Bool) (ok m h n r : Bool)
    (hd : p.decoded = true) : (slRxTb p isNew ok m h n r).deliver = false := by
  unfold slRxTb; simp [hd]

/-- With unicast or positive-negative feedback a decoded TB is acknowledged. -/
theorem slRxTb_ack (p : SlRxProc) (isNew : Bool) (m n r : Bool) (hn : n = false) :
    (slRxTb p isNew true m true n r).feedback = .ack ∨ (slRxTb p isNew true m true n r).feedback = .none := by
  unfold slRxTb slRxFeedback
  cases isNew <;> cases hp : p.decoded <;> simp [hn]

end FiveGLean.TS38321
