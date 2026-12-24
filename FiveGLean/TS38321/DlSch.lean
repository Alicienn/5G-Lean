/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.TimingAdvance
import FiveGLean.TS38321.PduRar

/-!
# TS 38.321 clauses 5.3, 5.5, 5.6 and 5.13: downlink reception

In plain words: the gNB announces each downlink transmission on the PDCCH
(a downlink assignment) and says which HARQ process it belongs to and, with
a New Data Indicator (NDI), whether it is new data or a retransmission. The
HARQ entity hands the received transport block (TB) to that process. A
process decides "new or retransmission" by comparing the NDI with the
previous one: if it changed (toggled) it is new data; otherwise the soft
buffer is combined with the new copy. A TB is passed up (to disassembly) the
first time it is decoded, never again. Paging (PCH) and broadcast (BCH) TBs
are just decoded and handed up. A MAC PDU with an unknown or reserved logical
channel ID is partly discarded.

Modelling choices:

* Whether a (combined) decoding attempt succeeds is an input (the physical
  layer is an oracle). The soft buffer content is abstract.
* Per-process state is the previous NDI of the TB and whether the TB was
  already decoded. One TB per process (the second TB for spatial
  multiplexing is the same logic on a second `DlHarqProc`).
* Whether HARQ feedback is generated depends on a record of facts
  (`FeedbackCtx`), as listed in clause 5.3.2.2.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Downlink assignments (clause 5.3.1) -/

/-- Where a downlink assignment came from. -/
inductive DlSource where
  | cRnti
  | tempCRnti
  | csRnti
  | gRntiMulticast
  | gCsRnti
  | otherGRnti
  | configured
  deriving Repr, DecidableEq, Inhabited

/-- A downlink assignment received on the PDCCH. -/
structure DlAssignIn where
  source : DlSource
  ndi : Bool
  harqId : Nat
  /-- First downlink assignment for this Temporary C-RNTI. -/
  firstForTempCRnti : Bool := false
  /-- The source of the previous assignment indicated to the same HARQ
  process (`none` if there was none). -/
  prevSource : Option DlSource := none
  /-- PDCCH contents of a CS-RNTI / G-CS-RNTI assignment with NDI 0. -/
  spsDeactivation : Bool := false
  spsActivation : Bool := false
  /-- The `timeAlignmentTimer` condition for the SPS deactivation
  acknowledgement holds. -/
  tatAllowsAck : Bool := true
  /-- The assignment is for the C-RNTI and follows the first PUSCH
  transmission to the Serving Cell. -/
  afterFirstPusch : Bool := false
  rachLessHandoverOngoing : Bool := false
  rachLessLtmOngoing : Bool := false
  /-- The corresponding HARQ process is used for an initial transmission with
  CCCH message. -/
  ccchInitialOnProcess : Bool := false
  /-- The corresponding HARQ process is used for the first PUSCH transmission of
  a RACH-less handover or RACH-less LTM cell switch. -/
  rachLessFirstPuschOnProcess : Bool := false
  deriving Repr, Inhabited

/-- How the NDI is to be interpreted for the HARQ entity. -/
inductive NdiMode where
  /-- Use the NDI value of the assignment. -/
  | asReceived
  /-- Consider the NDI to have been toggled regardless of its value. -/
  | forcedToggled
  /-- Consider the NDI not to have been toggled. -/
  | forcedNotToggled
  deriving Repr, DecidableEq, Inhabited

/-- Actions of the MAC entity on a downlink assignment. -/
inductive DlAssignAction where
  /-- Indicate the assignment and deliver the HARQ information to the HARQ
  entity. -/
  | deliver (harqId : Nat) (mode : NdiMode)
  | clearConfiguredAssignment
  | ackSpsDeactivation
  | storeConfiguredAssignment
  /-- Stop `cg-SDT-RetransmissionTimer` of the HARQ process. -/
  | stopCgSdtRetransmissionTimer (harqId : Nat)
  /-- Stop `cg-RRC-RetransmissionTimer` of the HARQ process. -/
  | stopCgRrcRetransmissionTimer (harqId : Nat)
  /-- Stop `configuredGrantTimer` of the HARQ process. -/
  | stopConfiguredGrantTimer (harqId : Nat)
  | rachLessHandoverCompleted
  | rachLessLtmCompleted
  deriving Repr, DecidableEq

/-- Previous source implies a forced toggle for a C-RNTI assignment: the
previous assignment of the process was a CS-RNTI / G-CS-RNTI assignment or a
configured assignment (clause 5.3.1). -/
def cRntiForcesToggle (prev : Option DlSource) : Bool :=
  match prev with
  | some .csRnti | some .gCsRnti | some .configured => true
  | _ => false

/-- Same for a G-RNTI configured for multicast MTCH. -/
def gRntiForcesToggle (prev : Option DlSource) : Bool :=
  match prev with
  | some .csRnti | some .gCsRnti | some .otherGRnti | some .cRnti | some .configured => true
  | _ => false

/-- Handling of a downlink assignment received for this PDCCH occasion and
Serving Cell (clause 5.3.1). -/
@[req "REQ-38321-5.3.1-002" "REQ-38321-5.3.1-003" "REQ-38321-5.3.1-004" "REQ-38321-5.3.1-005"
  "REQ-38321-5.3.1-006" "REQ-38321-5.3.1-007" "REQ-38321-5.3.1-008"]
def onDlAssignment (a : DlAssignIn) : List DlAssignAction :=
  match a.source with
  | .cRnti | .tempCRnti | .gRntiMulticast =>
    let mode :=
      if a.source == .tempCRnti && a.firstForTempCRnti then NdiMode.forcedToggled
      else if (a.source == .cRnti && cRntiForcesToggle a.prevSource) ||
              (a.source == .gRntiMulticast && gRntiForcesToggle a.prevSource) then
        NdiMode.forcedToggled
      else NdiMode.asReceived
    (if a.ccchInitialOnProcess then [.stopCgSdtRetransmissionTimer a.harqId] else []) ++
    (if a.rachLessFirstPuschOnProcess then [.stopCgRrcRetransmissionTimer a.harqId] else []) ++
    (if a.ccchInitialOnProcess then [.stopConfiguredGrantTimer a.harqId] else []) ++
    (if a.source == .cRnti && a.afterFirstPusch then
       if a.rachLessHandoverOngoing then [DlAssignAction.rachLessHandoverCompleted]
       else if a.rachLessLtmOngoing then [.rachLessLtmCompleted] else []
     else []) ++
    [.deliver a.harqId mode]
  | .csRnti | .gCsRnti =>
    if a.ndi then [.deliver a.harqId .forcedNotToggled]
    else if a.spsDeactivation then
      [.clearConfiguredAssignment] ++ (if a.tatAllowsAck then [DlAssignAction.ackSpsDeactivation] else [])
    else if a.spsActivation then [.storeConfiguredAssignment]
    else []
  | _ => []

/-- Actions of the MAC entity on a configured downlink assignment. -/
inductive ConfiguredDlAction where
  /-- Instruct the physical layer to receive, in this PDSCH duration, the
  transport block on the DL-SCH according to the configured downlink
  assignment and to deliver it to the HARQ entity. -/
  | receiveTransportBlock
  /-- Indicate the presence of a configured downlink assignment and deliver the
  stored HARQ information to the HARQ entity. -/
  | deliver (harqId : Nat) (mode : NdiMode)
  deriving Repr, DecidableEq

/-- HARQ Process ID of a configured downlink assignment (clause 5.3.1):
`floor(CURRENT_slot * 10 / (numberOfSlotsPerFrame * periodicity))
 mod nrofHARQ-Processes`, plus `harq-ProcID-Offset` when configured. `periodicity` is in ms;
it is a rational number because `periodicityExt` configures periodicities that are fractions
of a millisecond (TS 38.331). -/
def configuredHarqId (currentSlot slotsPerFrame : Nat) (periodicity : Rat)
    (nrofHarq offset : Nat) : Nat :=
  ((currentSlot : Rat) * 10 / ((slotsPerFrame : Rat) * periodicity)).floor.toNat % nrofHarq
    + offset

/-- A configured downlink assignment that is configured and activated, and whose
PDSCH duration does not overlap a dynamic assignment, is received on the DL-SCH
and delivered to the HARQ process associated with the PDSCH duration, with the
NDI considered toggled (clause 5.3.1). -/
@[req "REQ-38321-5.3.1-010" "REQ-38321-5.3.1-011" "REQ-38321-5.3.1-012"
  "REQ-38321-5.3.1-013"]
def onConfiguredAssignment (configured activated overlapsDynamic : Bool)
    (currentSlot slotsPerFrame : Nat) (periodicity : Rat) (nrofHarq offset : Nat) :
    List ConfiguredDlAction :=
  if configured && activated && !overlapsDynamic then
    [.receiveTransportBlock,
     .deliver (configuredHarqId currentSlot slotsPerFrame periodicity nrofHarq offset)
       .forcedToggled]
  else []

theorem configuredHarqId_lt (cs spf : Nat) (per : Rat) (n off : Nat) (hn : 0 < n) :
    configuredHarqId cs spf per n off < n + off := by
  unfold configuredHarqId
  have := Nat.mod_lt ((cs : Rat) * 10 / ((spf : Rat) * per)).floor.toNat hn
  omega

/-- CURRENT_slot = SFN * numberOfSlotsPerFrame + slot number in the frame. -/
def currentSlot (sfn slotsPerFrame slotInFrame : Nat) : Nat := sfn * slotsPerFrame + slotInFrame

/-! ## HARQ process (clause 5.3.2.2) -/

/-- One DL HARQ process for one TB. -/
structure DlHarqProc where
  /-- NDI of the previous received transmission of this TB. -/
  prevNdi : Option Bool := none
  /-- The data of this TB was successfully decoded. -/
  decoded : Bool := false
  /-- The source of the last assignment indicated to the process. -/
  lastSource : Option DlSource := none
  deriving Repr, DecidableEq, Inhabited

/-- How an MBS transmission associated with a HARQ process is indicated. -/
inductive DlMbsKind where
  /-- With a MCCH-RNTI, for MBS broadcast. -/
  | mcchBroadcast
  /-- With a Multicast MCCH-RNTI, for MBS multicast. -/
  | multicastMcch
  /-- With a G-RNTI for MBS broadcast. -/
  | gRntiBroadcast
  deriving Repr, DecidableEq, Inhabited

/-- A received TB with its HARQ information. -/
structure TbInfo where
  /-- NDI, when provided. -/
  ndi : Option Bool := none
  mode : NdiMode := .asReceived
  source : DlSource := .cRnti
  /-- The process is the broadcast process. -/
  isBroadcastProcess : Bool := false
  /-- Kind of MBS transmission indicated for the HARQ process, if any. -/
  mbs : Option DlMbsKind := none
  /-- The UE is in RRC_INACTIVE. -/
  rrcInactive : Bool := false
  /-- First received transmission for the TB according to the system
  information schedule indicated by RRC. -/
  firstInSiSchedule : Bool := false
  /-- First received transmission for the TB according to the broadcast MCCH
  schedule indicated by RRC. -/
  firstInMcchSchedule : Bool := false
  /-- First received transmission for the TB according to the multicast MCCH
  schedule indicated by RRC. -/
  firstInMulticastMcchSchedule : Bool := false
  /-- First received transmission for the TB according to the MTCH schedule
  indicated by RRC or according to the scheduling indicated by DCI. -/
  firstInMtchSchedule : Bool := false
  /-- Result of the decoding attempt of the received data (for a
  retransmission, of the combination with the soft buffer). -/
  decodeOk : Bool := false
  deriving Repr, Inhabited

/-- Whether the NDI has been toggled compared to the previous transmission of
the TB (clause 5.3.2.2, first bullet), taking the forced modes of clause 5.3.1
into account. -/
def dlNdiToggled (p : DlHarqProc) (t : TbInfo) : Bool :=
  match t.mode with
  | .forcedToggled => true
  | .forcedNotToggled => false
  | .asReceived =>
    match t.ndi, p.prevNdi with
    | some n, some o => n != o
    | _, _ => false

/-- The transmission is a new transmission (clause 5.3.2.2): NDI toggled, or
the first reception of a broadcast / MCCH / MTCH TB in its schedule, or the
very first reception of the TB (no previous NDI). -/
@[req "REQ-38321-5.3.2.2-002" "REQ-38321-5.3.2.2-003"]
def dlIsNewTx (p : DlHarqProc) (t : TbInfo) : Bool :=
  dlNdiToggled p t ||
    (t.isBroadcastProcess && t.firstInSiSchedule) ||
    (t.mbs == some .mcchBroadcast && t.firstInMcchSchedule) ||
    (t.mbs == some .multicastMcch && t.rrcInactive && t.firstInMulticastMcchSchedule) ||
    (t.mbs == some .gRntiBroadcast && t.firstInMtchSchedule) ||
    p.prevNdi.isNone

/-- What the HARQ process asks the physical layer / other entities to do. -/
inductive DlHarqAction where
  | attemptDecode
  | combineAndDecode
  | deliverToUpperLayers
  | deliverToDisassembly
  | replaceSoftBuffer
  deriving Repr, DecidableEq

/-- Result of receiving a TB in a HARQ process. -/
structure DlHarqResult where
  proc : DlHarqProc
  newTx : Bool
  actions : List DlHarqAction
  deriving Repr

/-- Reception of a TB by a HARQ process (clause 5.3.2.2). A new transmission
is decoded; a retransmission of data not yet decoded is combined with the soft
buffer and decoded; a TB decoded successfully (now or before) is delivered the
first time only (to upper layers for the broadcast process); otherwise the
soft buffer is replaced with the data just tried. The previous NDI is not
updated by assignments for the Temporary C-RNTI (their NDI is ignored when
determining toggling for the C-RNTI). -/
@[req "REQ-38321-5.3.2.2-005" "REQ-38321-5.3.2.2-006" "REQ-38321-5.3.2.2-007"
  "REQ-38321-5.3.2.2-008" "REQ-38321-5.3.2.2-009" "REQ-38321-5.3.2.2-014"]
def harqReceive (p : DlHarqProc) (t : TbInfo) : DlHarqResult :=
  let new := dlIsNewTx p t
  let before := if new then false else p.decoded
  let attempt : List DlHarqAction :=
    if new then [.attemptDecode] else if before then [] else [.combineAndDecode]
  let ok := (new || !before) && t.decodeOk
  let success := ok || before
  let deliver : List DlHarqAction :=
    if success then
      if t.isBroadcastProcess then [.deliverToUpperLayers]
      else if !before then [.deliverToDisassembly] else []
    else [.replaceSoftBuffer]
  { proc := { prevNdi := if t.source == .tempCRnti then p.prevNdi
                          else (match t.ndi with | some n => some n | none => p.prevNdi),
              decoded := success, lastSource := some t.source },
    newTx := new, actions := attempt ++ deliver }

/-- An NDI toggle means a new transmission. -/
theorem newTx_of_toggled (p : DlHarqProc) (t : TbInfo) (h : dlNdiToggled p t = true) :
    (harqReceive p t).newTx = true := by
  simp [harqReceive, dlIsNewTx, h]

/-- A unicast transmission (not the broadcast process, no MBS indication) with
the same NDI as the previous one is a retransmission. -/
theorem retx_of_same_ndi (p : DlHarqProc) (t : TbInfo) (n : Bool) (hm : t.mode = .asReceived)
    (hn : t.ndi = some n) (hp : p.prevNdi = some n) (hb : t.isBroadcastProcess = false)
    (hmbs : t.mbs = none) :
    (harqReceive p t).newTx = false := by
  simp [harqReceive, dlIsNewTx, dlNdiToggled, hm, hn, hp, hb, hmbs]

/-- A TB already decoded and received again as a retransmission is not
delivered a second time. -/
theorem no_redelivery (p : DlHarqProc) (t : TbInfo) (hnew : dlIsNewTx p t = false)
    (hd : p.decoded = true) :
    DlHarqAction.deliverToDisassembly ∉ (harqReceive p t).actions := by
  simp [harqReceive, hnew, hd]

/-- The first successful decoding of the TB delivers it to the disassembly and
demultiplexing entity (non-broadcast process). -/
theorem first_success_delivers (p : DlHarqProc) (t : TbInfo) (hnew : dlIsNewTx p t = true)
    (hb : t.isBroadcastProcess = false) (hok : t.decodeOk = true) :
    DlHarqAction.deliverToDisassembly ∈ (harqReceive p t).actions := by
  simp [harqReceive, hnew, hb, hok]

/-- Facts that decide whether HARQ feedback is generated (clause 5.3.2.2). -/
structure FeedbackCtx where
  /-- Transmission indicated with a Temporary C-RNTI and contention
  resolution is not yet successful. -/
  tempCRntiPendingCr : Bool := false
  /-- Transmission indicated with the MSGB-RNTI and the Random Access
  procedure is not yet completed. -/
  msgbPendingRa : Bool := false
  /-- The HARQ process is the broadcast process. -/
  broadcastProcess : Bool := false
  /-- Transmission indicated with a MCCH-RNTI or a G-RNTI for MBS broadcast. -/
  mbsBroadcast : Bool := false
  /-- Transmission indicated with a Multicast MCCH-RNTI for MBS multicast. -/
  multicastMcch : Bool := false
  /-- Transmission indicated with a G-RNTI or a G-CS-RNTI or a configured
  downlink assignment for MBS multicast. -/
  mbsMulticast : Bool := false
  /-- HARQ feedback is disabled for this G-RNTI or G-CS-RNTI or the
  corresponding G-CS-RNTI. -/
  multicastFeedbackDisabled : Bool := false
  /-- NACK only HARQ feedback is used for this G-RNTI or G-CS-RNTI or the
  corresponding G-CS-RNTI. -/
  nackOnly : Bool := false
  /-- The data for this TB is successfully decoded. -/
  dataDecoded : Bool := false
  /-- The first transmission of PDSCH where the configured downlink assignment
  was (re-)initialised. -/
  firstAfterInitialisation : Bool := false
  /-- The Serving Cell on which the HARQ feedback is to be transmitted is
  configured with two TAGs. -/
  twoTags : Bool := false
  /-- The `timeAlignmentTimer` of the TAG containing that Serving Cell is
  stopped or expired. -/
  tatStopped : Bool := false
  /-- The `cg-SDT-TimeAlignmentTimer` is configured and running. -/
  cgSdtTatRunning : Bool := false
  /-- The `timeAlignmentTimer` of the TAG associated with the TCI state(s) used
  for transmitting the HARQ feedback is stopped or expired. -/
  tciTagTatStopped : Bool := false
  /-- The HARQ process is configured with disabled HARQ feedback. -/
  feedbackDisabled : Bool := false
  /-- `harq-FeedbackEnablingforSPSactive` is configured with value true. -/
  spsActiveEnabling : Bool := false
  /-- The transmission is the first one on the configured downlink assignment
  after its activation. -/
  firstAfterActivation : Bool := false
  deriving Repr, Inhabited

/-- Whether the MAC entity instructs the physical layer to generate
acknowledgement(s) of the data in the TB (clause 5.3.2.2). -/
@[req "REQ-38321-5.3.2.2-010" "REQ-38321-5.3.2.2-011" "REQ-38321-5.3.2.2-012"
  "REQ-38321-5.3.2.2-013"]
def generateFeedback (c : FeedbackCtx) : Bool :=
  if c.tempCRntiPendingCr || c.msgbPendingRa || c.broadcastProcess || c.mbsBroadcast ||
     c.multicastMcch then false
  else if c.mbsMulticast && c.multicastFeedbackDisabled then false
  else if c.mbsMulticast && c.nackOnly && c.dataDecoded && !c.firstAfterInitialisation then false
  else if c.tatStopped && !c.twoTags && !c.cgSdtTatRunning then false
  else if c.twoTags && c.tciTagTatStopped then false
  else if c.feedbackDisabled && !c.mbsMulticast then
    c.spsActiveEnabling && c.firstAfterActivation
  else true

/-- No acknowledgement is generated while contention resolution is pending for
a Temporary C-RNTI transmission. -/
theorem no_feedback_pending_cr (c : FeedbackCtx) (h : c.tempCRntiPendingCr = true) :
    generateFeedback c = false := by
  simp [generateFeedback, h]

/-! ## HARQ entity (clause 5.3.2.1) -/

/-- A HARQ entity: the parallel HARQ processes of a Serving Cell and the
dedicated broadcast process. -/
structure DlHarqEntity where
  procs : List DlHarqProc
  broadcast : DlHarqProc := {}
  deriving Repr

/-- A HARQ entity with `n` processes. -/
def DlHarqEntity.create (n : Nat) : DlHarqEntity := { procs := List.replicate n {} }

/-- Allocate a received TB to the HARQ process indicated by the HARQ
information, or to the broadcast process (clause 5.3.2.1). Returns the new
entity, the result, and `none` result if the process id is out of range. -/
@[req "REQ-38321-5.3.2.1-002" "REQ-38321-5.3.2.1-003"]
def DlHarqEntity.receive (e : DlHarqEntity) (harqId : Nat) (t : TbInfo) :
    DlHarqEntity × Option DlHarqResult :=
  if t.isBroadcastProcess then
    let r := harqReceive e.broadcast t
    ({ e with broadcast := r.proc }, some r)
  else
    match e.procs[harqId]? with
    | some p =>
      let r := harqReceive p t
      ({ e with procs := e.procs.set harqId r.proc }, some r)
    | none => (e, none)

/-- Flush the soft buffers of all processes and consider the next received
transmission of each TB as the very first (clause 5.12, MAC reset; clause 5.9
for a deactivated SCell flushes its HARQ buffers). -/
def DlHarqEntity.flush (e : DlHarqEntity) (keepBroadcast : Bool := false) : DlHarqEntity :=
  { procs := e.procs.map (fun _ => {}), broadcast := if keepBroadcast then e.broadcast else {} }

theorem DlHarqEntity.flush_next_is_new (e : DlHarqEntity) (i : Nat) (p : DlHarqProc)
    (h : (e.flush).procs[i]? = some p) (t : TbInfo) : dlIsNewTx p t = true := by
  simp [DlHarqEntity.flush, List.getElem?_map] at h
  obtain ⟨_, _, rfl⟩ := h
  simp [dlIsNewTx]

/-! ## PCH and BCH (clauses 5.5 and 5.6) -/

/-- What the MAC entity does with the PCH or the BCH. -/
inductive PchBchAction where
  /-- Attempt to decode the TB on the PCH as indicated by the PDCCH information (an opaque
  token). -/
  | attemptDecodePch (pdcchInformation : Nat)
  /-- Receive and attempt to decode the BCH. -/
  | receiveAndAttemptDecodeBch
  /-- Deliver the decoded MAC PDU to upper layers. -/
  | deliverToUpperLayers
  deriving Repr, DecidableEq

/-- PCH reception: a PCH assignment on the PDCCH for the P-RNTI starts a decoding
attempt as indicated by the PDCCH information; a successfully decoded MAC PDU is
delivered to upper layers (clause 5.5). -/
@[req "REQ-38321-5.5-002" "REQ-38321-5.5-003"]
def pchReceive (pRntiAssignment : Option Nat) (decoded : Bool) : List PchBchAction :=
  match pRntiAssignment with
  | some pdcchInformation =>
    .attemptDecodePch pdcchInformation :: (if decoded then [.deliverToUpperLayers] else [])
  | none => []

/-- BCH reception, when the MAC entity needs it: receive and attempt to decode; a
decoded MAC PDU is delivered to upper layers (clause 5.6). -/
@[req "REQ-38321-5.6-002" "REQ-38321-5.6-003"]
def bchReceive (decoded : Bool) : List PchBchAction :=
  .receiveAndAttemptDecodeBch :: (if decoded then [.deliverToUpperLayers] else [])

theorem pchReceive_delivers_iff (a : Option Nat) (d : Bool) :
    PchBchAction.deliverToUpperLayers ∈ pchReceive a d ↔ a.isSome = true ∧ d = true := by
  cases a <;> cases d <;> simp [pchReceive]

/-! ## Broadcast downlink assignments (clause 5.3.1) -/

/-- The broadcast logical channels whose downlink assignments the MAC entity may
read based on the scheduling information from RRC. -/
inductive BroadcastChannel where
  /-- BCCH, assignment on the SI-RNTI. -/
  | bcch
  /-- MCCH, assignment on the MCCH-RNTI or Multicast MCCH-RNTI. -/
  | mcch
  /-- Broadcast MTCH, assignment on the G-RNTI configured for broadcast MTCH. -/
  | mtch
  deriving Repr, DecidableEq, Inhabited

/-- The RNTI a broadcast downlink assignment was received for on the PDCCH. -/
inductive BroadcastRnti where
  | siRnti
  | mcchRnti
  | multicastMcchRnti
  /-- The G-RNTI configured for broadcast MTCH. -/
  | gRntiBroadcastMtch
  deriving Repr, DecidableEq, Inhabited

/-- Actions of the MAC entity on a broadcast downlink assignment. -/
inductive BroadcastAction where
  /-- Indicate a downlink assignment and redundancy version for the dedicated
  broadcast HARQ process to the HARQ entity. -/
  | dedicatedBroadcastHarq (harqId : Nat) (rv : Nat)
  /-- Indicate a downlink assignment and redundancy version for the selected HARQ
  process to the HARQ entity. -/
  | selectedHarq (harqId : Nat) (rv : Nat)
  /-- Indicate the presence of a downlink assignment and deliver the associated HARQ
  information for the selected HARQ process to the HARQ entity. -/
  | presenceAndHarqInfo (harqId : Nat)
  deriving Repr, DecidableEq

/-- Reading of a broadcast channel (clause 5.3.1). The MAC entity "may", when it
needs to read the channel, indicate the assignment received for this PDCCH occasion:
`needsRead` is the choice (from the scheduling information of RRC); without it
nothing is indicated even if an assignment was received. `assignment` is the RNTI
of the assignment received for this PDCCH occasion, if any: it must be the one of
the channel. -/
@[req "REQ-38321-5.3.1-015" "REQ-38321-5.3.1-017" "REQ-38321-5.3.1-019"]
def onBroadcastAssignment (ch : BroadcastChannel) (needsRead : Bool)
    (assignment : Option BroadcastRnti) (harqId rv : Nat) : List BroadcastAction :=
  if needsRead then
    match ch, assignment with
    | .bcch, some .siRnti => [.dedicatedBroadcastHarq harqId rv]
    | .mcch, some .mcchRnti => [.selectedHarq harqId rv]
    | .mcch, some .multicastMcchRnti => [.selectedHarq harqId rv]
    | .mtch, some .gRntiBroadcastMtch => [.presenceAndHarqInfo harqId]
    | _, _ => []
  else []

/-! ## Handling of unknown, unforeseen and erroneous data (clauses 5.3.3, 5.13) -/

/-- How a subPDU's LCID or eLCID is classified when the MAC entity receives a
MAC PDU. -/
inductive SubPduClass where
  | ok
  | reserved
  | unsupported
  | notConfigured
  | suspendedRb
  deriving Repr, DecidableEq, Inhabited

/-- Disassembly of a MAC PDU received for the C-RNTI, CS-RNTI, G-RNTI,
G-CS-RNTI or by a configured downlink assignment (clause 5.13): a subPDU with
a reserved or unsupported LCID is discarded together with all the remaining
subPDUs; a subPDU with an LCID that is not configured or belongs to a
suspended RB is discarded alone. Returns, for each subPDU, whether it is
kept. -/
def disassembleKeep : List SubPduClass → List Bool
  | [] => []
  | .ok :: r => true :: disassembleKeep r
  | .notConfigured :: r => false :: disassembleKeep r
  | .suspendedRb :: r => false :: disassembleKeep r
  | .reserved :: r => false :: r.map (fun _ => false)
  | .unsupported :: r => false :: r.map (fun _ => false)

theorem disassembleKeep_length (l : List SubPduClass) : (disassembleKeep l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c r ih => cases c <;> simp [disassembleKeep, ih]

/-- After a reserved LCID nothing is kept. -/
theorem disassembleKeep_reserved (pre post : List SubPduClass) (hpre : ∀ c ∈ pre, c = .ok) :
    ∀ b ∈ (disassembleKeep (pre ++ .reserved :: post)).drop pre.length, b = false := by
  induction pre with
  | nil => intro b hb; simp [disassembleKeep] at hb; rcases hb with rfl | ⟨_, _, rfl⟩ <;> rfl
  | cons c r ih =>
    have hc : c = .ok := hpre c (by simp)
    subst hc
    simpa [disassembleKeep] using ih (fun x hx => hpre x (by simp [hx]))

/-- Disassembly of a MAC PDU received on SL-SCH (clause 5.13). A subPDU with an
LCID that is not configured is discarded alone, for every cast type. A subPDU
with a reserved LCID is discarded alone for broadcast and groupcast, and
together with all the remaining subPDUs for unicast. The qualifier "for
broadcast or groupcast" is read as covering the reserved LCID only (AMB-9621).
Returns, for each subPDU, whether it is kept. -/
def slDisassembleKeep (unicast : Bool) : List SubPduClass → List Bool
  | [] => []
  | .reserved :: r =>
    false :: (if unicast then r.map (fun _ => false) else slDisassembleKeep unicast r)
  | .notConfigured :: r => false :: slDisassembleKeep unicast r
  | _ :: r => true :: slDisassembleKeep unicast r

theorem slDisassembleKeep_length (u : Bool) (l : List SubPduClass) :
    (slDisassembleKeep u l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c r ih => cases c <;> cases u <;> simp [slDisassembleKeep, ih]

/-! ## Disassembly and demultiplexing of a DL MAC PDU (clauses 5.3.3, 6.1.2, 6.1.5a) -/

/-- What the MAC entity knows about the logical channels when it demultiplexes: which
LCIDs are configured, which belong to a suspended RB, and which MAC CEs it supports. -/
structure DlDemuxCfg where
  configured : Nat → Bool := fun _ => true
  suspended : Nat → Bool := fun _ => false
  supported : CeKind → Bool := fun _ => true

/-- A subPDU after demultiplexing: a MAC SDU for the RLC entity of its logical channel
(identity of the logical channel, payload), a MAC CE to be processed by the MAC entity,
or padding (ignored). -/
inductive Demuxed where
  | sdu (lcid : Nat) (payload : Bytes)
  | ce (kind : CeKind) (payload : Bytes)
  | padding
  deriving Repr, DecidableEq

/-- The identity of the logical channel of a MAC SDU subPDU: the 6-bit LCID, or
320 + the two-octet eLCID (table 6.2.1-1a). -/
def sduLcid : LcidField → Option Nat
  | .lcid n => some n
  | .elcid2 e => some (e + 320)
  | _ => none

/-- Classification of a received DL subPDU by its LCID or eLCID (clause 5.13): padding
is fine; a MAC SDU is fine when its logical channel is configured, not configured, or
belongs to a suspended RB; a MAC CE is fine when supported, else unsupported; the other
codepoints are reserved. -/
def classifyDl (cfg : DlDemuxCfg) (s : SubPdu) : SubPduClass :=
  match kindOf .dl s.lcid with
  | .padding => .ok
  | .sdu =>
    match sduLcid s.lcid with
    | some n =>
      if cfg.suspended n then .suspendedRb else if cfg.configured n then .ok else .notConfigured
    | none => .reserved
  | .ce =>
    match s.ceKind? .dl with
    | some k => if cfg.supported k then .ok else .unsupported
    | none => .reserved
  | .other => .reserved

/-- Demultiplexing of one kept subPDU: MAC SDUs to their logical channel, MAC CEs to the
MAC entity, padding ignored. -/
def demuxOne (s : SubPdu) : Option Demuxed :=
  match kindOf .dl s.lcid with
  | .padding => some .padding
  | .sdu => (sduLcid s.lcid).map fun n => .sdu n s.payload
  | .ce => (s.ceKind? .dl).map fun k => .ce k s.payload
  | .other => none

/-- Demultiplexing of the subPDUs of a DL MAC PDU: the subPDUs kept by `disassembleKeep`
(clause 5.13) are demultiplexed, the others are discarded. -/
def demuxDl (cfg : DlDemuxCfg) (ss : List SubPdu) : List Demuxed :=
  let keep := disassembleKeep (ss.map (classifyDl cfg))
  (ss.zip keep).filterMap fun (s, k) => if k then demuxOne s else none

/-- The MAC entity disassembles and demultiplexes a DL-SCH MAC PDU (clause 6.1.2,
reusing the PDU decoder of clause 6): the PDU is cut into subPDUs, those kept by the
error rules of clause 5.13 are demultiplexed. -/
def disassembleDlPdu (cfg : DlDemuxCfg) (bs : Bytes) : Except DecodeError (List Demuxed) :=
  (decodePdu .dl bs).map (demuxDl cfg)

/-- Result of the disassembly of a MSGB PDU (clause 6.1.5a): the subPDUs for backoff
indicator, fallbackRAR and successRAR, and the demultiplexed MAC SDU and padding
subPDUs that follow. -/
structure MsgbDemux where
  rars : List MsgbSub
  rest : List Demuxed
  deriving Repr, DecidableEq

/-- The MAC entity disassembles and demultiplexes a MSGB MAC PDU (clause 6.1.5a). -/
def disassembleMsgbPdu (cfg : DlDemuxCfg) (bs : Bytes) : Except DecodeError MsgbDemux :=
  (decodeMsgb bs).map fun p => { rars := p.subs, rest := demuxDl cfg p.tail }

/-- The MAC entity disassembles and demultiplexes a received MAC PDU, as a DL-SCH MAC PDU
(clause 6.1.2) or as a MSGB MAC PDU (clause 6.1.5a). -/
@[req "REQ-38321-5.3.3-001"]
def disassembleMacPdu (cfg : DlDemuxCfg) (isMsgb : Bool) (bs : Bytes) :
    Except DecodeError (List Demuxed ⊕ MsgbDemux) :=
  if isMsgb then (disassembleMsgbPdu cfg bs).map .inr else (disassembleDlPdu cfg bs).map .inl

/-- In a MAC PDU received for a G-RNTI or G-CS-RNTI, or by a configured downlink assignment for
MBS multicast, a subPDU with a logical channel that is not configured is discarded. -/
@[req "REQ-38321-5.3.3-003"]
theorem disassembleKeep_multicast_notConfigured (source : DlSource)
    (_h : source = .gRntiMulticast ∨ source = .gCsRnti ∨ source = .configured)
    (cs : List SubPduClass) (i : Nat) (hi : cs[i]? = some .notConfigured) :
    (disassembleKeep cs)[i]? = some false := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c r ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [disassembleKeep]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      cases c <;> simp [disassembleKeep, ih j hi, hi]

/-- Disassembling the encoding of a valid DL MAC PDU demultiplexes exactly its subPDUs. -/
theorem disassembleDlPdu_encodePdu (cfg : DlDemuxCfg) (ss : List SubPdu)
    (h : PduValid .dl ss) : disassembleDlPdu cfg (encodePdu .dl ss) = .ok (demuxDl cfg ss) := by
  simp only [disassembleDlPdu, decodePdu_encodePdu_valid .dl ss h]
  rfl

/-- Demultiplexing never produces more items than there are subPDUs. -/
theorem demuxDl_length_le (cfg : DlDemuxCfg) (ss : List SubPdu) :
    (demuxDl cfg ss).length ≤ ss.length := by
  unfold demuxDl
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  simp [List.length_zip, disassembleKeep_length]

/-- How a MAC PDU on DL-SCH is received by the MAC entity: the RNTI it is addressed to, or
the configured downlink assignment. -/
inductive DlPduAddressing where
  | cRnti
  | csRnti
  | gRnti
  | gCsRnti
  | configuredDownlinkAssignment
  deriving Repr, DecidableEq

/-- A received MAC PDU, as the classification of the LCID of each of its subPDUs. -/
structure ReceivedDlMacPdu where
  addressedTo : DlPduAddressing
  subPdus : List SubPduClass
  deriving Repr, DecidableEq

/-- Which subPDUs of a MAC PDU received for one of the RNTIs of the MAC entity, or by the
configured downlink assignment, are kept: a reserved or unsupported LCID discards its subPDU
and all the remaining ones, a not configured or suspended one only its subPDU. -/
@[req "REQ-38321-5.13-002" "REQ-38321-5.13-004"]
def keptSubPdusOfDlMacPdu (receivedDlMacPdu : ReceivedDlMacPdu) : List Bool :=
  disassembleKeep receivedDlMacPdu.subPdus

/-- A MAC PDU received on SL-SCH. -/
structure ReceivedSlSchMacPdu where
  unicast : Bool
  subPdus : List SubPduClass
  deriving Repr, DecidableEq

/-- Which subPDUs of a MAC PDU received on SL-SCH are kept: a reserved LCID discards the
remaining subPDUs too for unicast only. -/
@[req "REQ-38321-5.13-006" "REQ-38321-5.13-008"]
def keptSubPdusOfSlSchMacPdu (receivedOnSlSch : ReceivedSlSchMacPdu) : List Bool :=
  slDisassembleKeep receivedOnSlSch.unicast receivedOnSlSch.subPdus

end FiveGLean.TS38321
