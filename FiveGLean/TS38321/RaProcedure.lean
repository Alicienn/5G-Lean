/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RandomAccess
import FiveGLean.TS38321.RaResources
import FiveGLean.Core.Timer

/-!
# TS 38.321 clauses 5.1.3 to 5.1.6: the Random Access procedure

In plain words: this is the state machine of one Random Access procedure. It
selects resources, sends the preamble (or MSGA), starts a response window,
reads the answer (RAR or MSGB), sends Msg3 and waits for contention
resolution, and on every failure counts the attempt, backs off and tries
again until the preamble counter reaches `preambleTransMax + 1`, at which
point a Random Access problem is reported to upper layers.

The entity is a `TimedMachine` (docs/LTS.md). One tick is 1 ms. Timers:
`ra-ResponseWindow`, `msgB-ResponseWindow`, `ra-ContentionResolutionTimer` and
the backoff wait. Lower-layer events (preamble sent, LBT failure, PDCCH
reception, decoded RAR or MSGB contents) are inputs; the measurements and
random draws that resource selection needs are in `RaSelFacts` and are
supplied by the `facts` input (the environment is an oracle).

Main theorems:

* `ctrIncrement_problem_iff`: a Random Access problem is indicated exactly
  when the preamble transmission counter reaches `preambleTransMax + 1`
  (on the SpCell).
* `crDecide_success_ccch`: contention resolution through the Temporary C-RNTI
  succeeds only when the received identity matches the CCCH SDU.
* `backoffTicks_draw_le`: the backoff wait never exceeds PREAMBLE_BACKOFF.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Interface -/

/-- Timers of the procedure (clause 5.1). -/
inductive RaTimer where
  | raResponseWindow
  | msgBResponseWindow
  | raContentionResolutionTimer
  | backoffWait
  deriving Repr, DecidableEq, Inhabited

instance : Enum RaTimer where
  all := [.raResponseWindow, .msgBResponseWindow, .raContentionResolutionTimer, .backoffWait]
  complete t := by cases t <;> simp
  nodup := by simp

/-- Contents of a successfully decoded RAR (clause 5.1.4) that matter to the
MAC entity. -/
structure RarInfo where
  /-- BI field of a MAC subPDU with Backoff Indicator, if present. -/
  backoffIndicator : Option Nat := none
  /-- A MAC subPDU has a RAPID corresponding to the transmitted PREAMBLE_INDEX. -/
  rapidMatches : Bool := false
  /-- That subPDU carries only the RAPID. -/
  rapidOnly : Bool := false
  tempCRnti : Nat := 0
  taCommand : Nat := 0
  /-- The Random Access procedure is for an SCell on an uplink carrier where
  `pusch-Config` is not configured. -/
  puschNotConfigured : Bool := false
  /-- The received UL grant indicates a PUSCH transmission in SBFD symbols
  (clause 11.1 of TS 38.213). -/
  ulGrantInSbfd : Bool := false
  deriving Repr, Inhabited

/-- A fallbackRAR or successRAR in a MSGB (clause 5.1.4a). -/
structure MsgBInfo where
  backoffIndicator : Option Nat := none
  /-- A fallbackRAR subPDU with a RAPID matching PREAMBLE_INDEX. -/
  fallbackMatches : Bool := false
  fallbackTempCRnti : Nat := 0
  fallbackTaCommand : Nat := 0
  /-- A successRAR subPDU is present, with its UE Contention Resolution
  Identity matching the CCCH SDU included in the MSGA. -/
  successRarPresent : Bool := false
  successIdMatches : Bool := false
  successCRnti : Nat := 0
  successTaCommand : Nat := 0
  deriving Repr, Inhabited

/-- A PDCCH transmission addressed to the C-RNTI while a MSGB is awaited
(clause 5.1.4a). -/
structure MsgBCRntiInfo where
  addressedToCRnti : Bool := false
  ulGrantNewTx : Bool := false
  /-- `timeAlignmentTimer` of at least one PTAG is running. -/
  tatRunning : Bool := false
  /-- A CG-SDT procedure is ongoing and `cg-SDT-TimeAlignmentTimer` is running. -/
  cgSdtTatRunning : Bool := false
  /-- A downlink assignment for the C-RNTI was received and its TB decoded. -/
  dlAssignmentDecoded : Bool := false
  absoluteTaCe : Bool := false
  taCommand : Nat := 0
  deriving Repr, Inhabited

/-- A PDCCH transmission of the SpCell while contention resolution is pending
(clause 5.1.5). -/
structure CrPdcchInfo where
  addressedToCRnti : Bool := false
  addressedToTempCRnti : Bool := false
  ulGrantNewTx : Bool := false
  macPduDecoded : Bool := false
  hasContResIdCe : Bool := false
  contResIdMatches : Bool := false
  /-- eRedCap UE: the lower layer detected that the PDSCH scheduled by the PDCCH has a
  larger bandwidth than the UE can receive or process per slot (clause 5.1.5). -/
  pdschTooWide : Bool := false
  deriving Repr, Inhabited

/-- Inputs of a Random Access entity. -/
inductive RaInput where
  /-- Initiate a procedure on a Serving Cell (`onSpCell` is false for an
  SCell). -/
  | initiate (trig : RaTrigger) (onSpCell : Bool) (init : RaInitFacts) (facts : RaSelFacts)
      (occ : OccFacts := {})
  /-- New measurements and random draws for the next selection. -/
  | facts (f : RaSelFacts)
  /-- Lower layers: the PRACH occasions currently available. In the phase
  `awaitOccasion` this retries the resource selection. -/
  | occasions (o : OccFacts)
  /-- Lower layers: the preamble (or MSGA) has been transmitted. -/
  | preambleTransmitted
  /-- Lower layers: LBT failure for the last preamble transmission. -/
  | lbtFailure
  /-- Lower layers: suspend the power ramping counter. -/
  | suspendPowerRamping
  /-- PDCCH on `recoverySearchSpaceId`, addressed (or not) to the C-RNTI. -/
  | bfrPdcch (addressedToCRnti : Bool)
  | rar (r : RarInfo)
  | msgB (m : MsgBInfo)
  | msgBCRnti (p : MsgBCRntiInfo)
  /-- Msg3 has been transmitted. -/
  | msg3Transmitted
  | crPdcch (p : CrPdcchInfo)
  /-- Stop the procedure (MAC reset, BWP switching, SCell deactivation, new
  `beamFailureRecoveryConfig`, ...). -/
  | abort
  deriving Repr, Inhabited

/-- Outputs: indications to other MAC functions, upper layers and lower
layers. -/
inductive RaOutput where
  | rejected
  | flushMsg3Buffer
  | flushMsgABuffer
  | txPreamble (index : Nat) (occ : RaOccasion) (raRnti : Option Nat) (targetPower : Int)
      (ssb : Option Nat)
  | txMsgA (index : Nat) (occ : RaOccasion) (raRnti msgbRnti : Nat) (targetPower : Int)
      (rampingApplied : Int) (ssb : Option Nat)
  | cancelMsgAPayload
  /-- The UL grant and the associated HARQ information of the MSGA payload,
  delivered to the HARQ entity (clause 5.1.2a). -/
  | deliverMsgAGrant (grant : MsgAGrant)
  /-- Start of `ra-ResponseWindow`: where it starts and what is monitored (clause 5.1.4). -/
  | monitorRaResponse (plan : WindowPlan)
  /-- Start of `msgB-ResponseWindow` (clause 5.1.4a). -/
  | monitorMsgB (plan : WindowPlan)
  /-- Start of `ra-ContentionResolutionTimer` (clause 5.1.5). -/
  | monitorContentionResolution (plan : CrTimerPlan)
  | includeCRntiCe
  | includeBfrCe (enhanced : Bool)
  | storeMsgABuffer
  | setTempCRnti (value : Nat)
  | finishDisassembly
  | discardDecodedPdu
  | discardCfra2Step
  | storeMsg3Buffer
  | moveMsgAToMsg3Buffer
  | startBeamFailureRecoveryTimer
  | raProblem
  | completed (success : Bool)
  | ackSiRequest
  | ackSib1Request
  | processTimingAdvance (cmd : Nat)
  | indicatePowerRamping (amount : Int)
  /-- `preambleReceivedTargetPower` indicated to lower layers with the RAR / MSGB. -/
  | indicateTargetPower (power : Int)
  | ulGrant (ignored : Bool)
  | setCRnti (value : Nat)
  | discardTempCRnti
  | deliverSuccessRarFields
  | contentionResolutionSuccess
  | contentionResolutionFailure
  | flushHarqMsg3
  | flushHarqMsgA
  | discardCfraResources (keepBfr : Bool)
  | switchTo4Step
  /-- Successful completion of a Random Access procedure initiated for DAPS handover,
  indicated to the upper layers (clause 5.1.6). -/
  | dapsHandoverSuccess
  /-- Successful completion of the LTM cell switch, indicated to the upper layers
  (clause 5.1.6). -/
  | ltmCellSwitchSuccess
  deriving Repr, DecidableEq

/-- Phase of the procedure. -/
inductive RaPhase where
  | idle
  | preambleTx
  | awaitMsg2
  | awaitMsgB
  | awaitMsg3Tx
  | awaitContentionResolution
  | backoff
  /-- No PRACH occasion is available yet: the selection is repeated when the
  lower layers report new occasions. -/
  | awaitOccasion
  /-- SCell without `pusch-Config`: the next transmission waits for a PDCCH order with the
  same preamble (clause 5.1.4). -/
  | awaitPdcchOrder
  | done (success : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- State of a Random Access entity. -/
structure RaState where
  phase : RaPhase := .idle
  trig : RaTrigger := .other
  onSpCell : Bool := true
  v : RaVars := {}
  facts : RaSelFacts := {}
  init : RaInitFacts := {}
  sel : Option RaSelection := none
  /-- The group selected during the current procedure. -/
  group : Option RaGroup := none
  /-- SSB / CSI-RS of the last preamble transmission. -/
  lastRs : Option (Option Nat × Option Nat) := none
  suspendPowerRamping : Bool := false
  lastLbtFailure : Bool := false
  msg3Empty : Bool := true
  msgAEmpty : Bool := true
  switched : Bool := false
  cRntiCeIncluded : Bool := false
  firstRarDone : Bool := false
  firstMsgADone : Bool := false
  /-- The PRACH occasions the lower layers offer. -/
  occ : OccFacts := {}
  /-- Contention-free Random Access Resources (or, for SI and SIB1 requests, the
  dedicated Random Access Resources) were provided for this procedure. -/
  cfraProvided : Bool := false
  deriving Repr, Inhabited

/-! ## Failure counting -/

/-- Increment PREAMBLE_TRANSMISSION_COUNTER by 1 after a failed attempt and
tell whether a Random Access problem is to be indicated: on the SpCell, when
the counter equals `preambleTransMax + 1` (clauses 5.1.3, 5.1.3a, 5.1.4,
5.1.4a, 5.1.5). -/
def ctrIncrement (v : RaVars) (onSpCell : Bool) : RaVars × Bool :=
  let v' := { v with preambleTransmissionCounter := v.preambleTransmissionCounter + 1 }
  (v', onSpCell && decide (v'.preambleTransmissionCounter = v.transMax + 1))

/-- A Random Access problem is indicated exactly when the incremented counter
equals `preambleTransMax + 1` on the SpCell (clause 5.1.5). -/
theorem ctrIncrement_problem_iff (v : RaVars) (sp : Bool) :
    (ctrIncrement v sp).2 = true ↔
      sp = true ∧ v.preambleTransmissionCounter + 1 = v.transMax + 1 := by
  simp [ctrIncrement]

/-- The counter is increased by exactly one. -/
theorem ctrIncrement_counter (v : RaVars) (sp : Bool) :
    (ctrIncrement v sp).1.preambleTransmissionCounter = v.preambleTransmissionCounter + 1 := rfl

/-- With a counter that starts at 1 and is incremented by one, the problem is
indicated for the first time after exactly `preambleTransMax` failed attempts
(counter `preambleTransMax + 1`) and never before. -/
theorem ctrIncrement_no_early_problem (v : RaVars) (sp : Bool)
    (h : v.preambleTransmissionCounter + 1 < v.transMax + 1) :
    (ctrIncrement v sp).2 = false := by
  simp only [ctrIncrement]
  cases sp <;> simp; omega

/-! ## Contention resolution decision (clause 5.1.5) -/

/-- Outcome of a PDCCH reception while the contention resolution timer runs. -/
inductive CrResult where
  /-- Success; `viaCRnti` tells whether it was by the C-RNTI MAC CE path. -/
  | success (viaCRnti : Bool)
  | failure
  | pending
  deriving Repr, DecidableEq

/-- Contention resolution decision when a C-RNTI MAC CE was included in Msg3: beam failure
recovery (SpCell, both BFD-RS sets, SDT) and PDCCH order require PDCCH addressed to C-RNTI; other
triggers also require a new-transmission UL grant (clause 5.1.5). -/
def crDecideCRnti (trig : RaTrigger) (p : CrPdcchInfo) : CrResult :=
  let viaC :=
    match trig with
    | .spCellBfr | .bfrBothSets | .sdtBfr => p.addressedToCRnti
    | .pdcchOrder _ => p.addressedToCRnti
    | _ => p.addressedToCRnti && p.ulGrantNewTx
  if viaC then .success true else .pending

/-- Contention resolution failure when an eRedCap UE cannot receive a PDSCH wider than its
capability (clause 5.1.5). -/
def crDecideCcchTooWide (pdschTooWide : Bool) : CrResult :=
  if pdschTooWide then .failure else .pending

/-- Contention resolution decision when a CCCH SDU was included in Msg3 and the PDCCH is
addressed to the Temporary C-RNTI (clause 5.1.5). -/
def crDecideCcch (p : CrPdcchInfo) : CrResult :=
  if p.macPduDecoded then
    if p.hasContResIdCe && p.contResIdMatches then .success false else .failure
  else crDecideCcchTooWide p.pdschTooWide

/-- The contention resolution decision of clause 5.1.5. With a C-RNTI MAC CE
in Msg3: success when the PDCCH is addressed to the C-RNTI and the trigger
allows it (beam failure recovery, PDCCH order) or, for procedures initiated
by the MAC sublayer or RRC, when it also carries a UL grant for a new
transmission. With a CCCH SDU in Msg3: a PDCCH addressed to the Temporary
C-RNTI with a decoded MAC PDU succeeds only if it carries a UE Contention
Resolution Identity MAC CE that matches the CCCH SDU, else it fails. -/
@[req "REQ-38321-5.1.5-007" "REQ-38321-5.1.5-021"]
def crDecide (trig : RaTrigger) (cRntiCeIncluded ccchIncluded : Bool) (p : CrPdcchInfo) :
    CrResult :=
  if cRntiCeIncluded then crDecideCRnti trig p
  else if ccchIncluded && p.addressedToTempCRnti then crDecideCcch p
  else .pending

/-- Contention resolution through the Temporary C-RNTI succeeds only when the
received UE Contention Resolution Identity matches the CCCH SDU. -/
theorem crDecide_success_ccch (trig : RaTrigger) (c d : Bool) (p : CrPdcchInfo)
    (h : crDecide trig c d p = .success false) :
    c = false ∧ d = true ∧ p.addressedToTempCRnti = true ∧ p.macPduDecoded = true ∧
      p.hasContResIdCe = true ∧ p.contResIdMatches = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := p
  revert h
  cases trig <;> cases c <;> cases d <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases a5 <;> cases a6 <;> cases a7 <;>
    simp [crDecide, crDecideCRnti, crDecideCcch, crDecideCcchTooWide]

/-- Success through the C-RNTI path needs a PDCCH addressed to the C-RNTI. -/
theorem crDecide_success_crnti (trig : RaTrigger) (c d : Bool) (p : CrPdcchInfo)
    (h : crDecide trig c d p = .success true) : c = true ∧ p.addressedToCRnti = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := p
  revert h
  cases trig <;> cases c <;> cases d <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases a5 <;> cases a6 <;> cases a7 <;>
    simp [crDecide, crDecideCRnti, crDecideCcch, crDecideCcchTooWide]

/-! ## The handler -/

/-- Result of a handler step. -/
abbrev RaStep := RaState × List (TimerCmd RaTimer) × List RaOutput

/-- Stop every timer of the procedure. -/
def stopAll : List (TimerCmd RaTimer) :=
  [.stop .raResponseWindow, .stop .msgBResponseWindow, .stop .raContentionResolutionTimer,
   .stop .backoffWait]

/-- Upper-layer success indications emitted upon successful completion of a Random Access
procedure for DAPS handover or LTM cell switch (clause 5.1.6). -/
@[req "REQ-38321-5.1.6-005" "REQ-38321-5.1.6-007"]
def completeSuccessIndications (ok : Bool) (trig : RaTrigger) : List RaOutput :=
  if ok && trig == .dapsHandover then [RaOutput.dapsHandoverSuccess]
  else if ok && trig == .ltmCellSwitch then [.ltmCellSwitchSuccess]
  else []

/-- Completion of the procedure (clause 5.1.6): discard explicitly signalled
contention-free resources except those for beam failure recovery, and flush the
HARQ buffers of the Msg3 and MSGA buffers. -/
@[req "REQ-38321-5.1.6-002" "REQ-38321-5.1.6-003"]
def complete (s : RaState) (ok : Bool) : RaStep :=
  ({ s with phase := .done ok, msg3Empty := true, msgAEmpty := true },
   stopAll,
   [.discardCfraResources true, .flushHarqMsg3, .flushHarqMsgA, .completed ok] ++
   completeSuccessIndications ok s.trig)

/-- Selection facts with the entity's own knowledge of the procedure. -/
def effFacts (s : RaState) : RaSelFacts :=
  { s.facts with
    siResources := s.init.siResources
    sib1Resources := s.init.sib1Resources
    switchedFrom2Step := s.switched
    groupSelectedBefore := s.group
    msg3BufferEmpty := s.msg3Empty
    firstMsg3Group := s.group.getD .a }

/-- Whether the MAC entity indicates a C-RNTI MAC CE or BFR MAC CE for the
first Msg3 / MSGA (clauses 5.1.3a and 5.1.4). -/
def firstTxIndications (cfg : RaConfig) (s : RaState) : List RaOutput :=
  (if !s.facts.ccchInitiated then [.includeCRntiCe] else []) ++
  (if s.trig == .spCellBfr && cfg.spCellBfrCbra then [.includeBfrCe s.init.anyCellTwoBfdSets]
   else if s.trig == .bfrBothSets then [.includeBfrCe true] else [])

/-- Whether `PREAMBLE_POWER_RAMPING_COUNTER` is incremented for a 4-step RA preamble: ordinary
retry without suspension/LBT failure on the same RS (and not an LTM candidate order), or an
LTM candidate re-transmission for the same cell and SSB (clause 5.1.3). -/
def powerRampingInc4 (s : RaState) (rs : Option Nat × Option Nat) : Bool :=
  let f := effFacts s
  let isLtmOrder := match s.trig with | .ltmCandidatePdcchOrder _ _ => true | _ => false
  let isLtmRetx := match s.trig with | .ltmCandidatePdcchOrder r _ => r | _ => false
  (decide (s.v.preambleTransmissionCounter > 1) && !s.suspendPowerRamping &&
    !s.lastLbtFailure && (s.lastRs == some rs) && !isLtmOrder) ||
  (isLtmRetx && f.sameLtmCellAndSsb)

/-- `PREAMBLE_POWER_RAMPING_COUNTER` of the preamble being transmitted: incremented by 1 when
`powerRampingInc4` holds. -/
@[req "REQ-38321-5.1.3-002" "REQ-38321-5.1.3-003"]
def powerRampingCounterNext (s : RaState) (rs : Option Nat × Option Nat) : Nat :=
  if powerRampingInc4 s rs then s.v.powerRampingCounter + 1 else s.v.powerRampingCounter

/-- `DELTA_PREAMBLE` in force: the clause 7.3 value of the configured preamble format. -/
def RaConfig.delta (cfg : RaConfig) : Int :=
  (cfg.preambleFormat.bind selectDeltaPreamble).getD cfg.deltaPreamble

/-- Whether `PREAMBLE_POWER_RAMPING_COUNTER` is incremented for an MSGA: a retry on the
same SSB without a suspension of the ramping counter notified by lower layers and without
an LBT failure for the last MSGA preamble (clause 5.1.3a). -/
def powerRampingInc2 (s : RaState) (rs : Option Nat × Option Nat) : Bool :=
  decide (s.v.preambleTransmissionCounter > 1) && !s.suspendPowerRamping && !s.lastLbtFailure &&
    (s.lastRs == some rs)

/-- PREAMBLE_RECEIVED_TARGET_POWER of a Random Access Preamble (clause 5.1.3): the target power
in force for the RO type and configuration (`targetPower4`) in the formula of
`receivedTargetPower`. -/
@[req "REQ-38321-5.1.3-005" "REQ-38321-5.1.3-006" "REQ-38321-5.1.3-007"]
def preambleTargetPower (cfg : RaConfig) (v : RaVars) : RaVars :=
  { v with receivedTargetPower := (receivedTargetPower (targetPower4 cfg v) cfg.delta
      v.powerRampingCounter v.powerRampingStep v.powerOffset2Step v.powerOffsetRoType) }

/-- 4-step RA preamble transmission: compute target power (using `DELTA_PREAMBLE`), RA-RNTI
(except BFR CFRA and LTM candidate orders), emit `txPreamble`, and complete immediately for
an LTM candidate PDCCH order (clause 5.1.3). -/
@[req "REQ-38321-5.1.3-008" "REQ-38321-5.1.3-009" "REQ-38321-5.1.3-010"]
def transmit4Step (cfg : RaConfig) (s : RaState) (sel : RaSelection) (o : RaOccasion) : RaStep :=
  let rs := (sel.ssb, sel.csiRs)
  let isLtmOrder := match s.trig with | .ltmCandidatePdcchOrder _ _ => true | _ => false
  let v1 := { s.v with
    powerRampingCounter := powerRampingCounterNext s rs
    preambleIndex := sel.preamble }
  let grp := match sel.kind with | .contentionBased g => some g | _ => s.group
  let rnti := raRnti o.sId o.tId o.fId v1.carrier.id
  let v2 := preambleTargetPower cfg v1
  let p := v2.receivedTargetPower
  let useRnti := if isLtmOrder then none else
    match sel.kind with | .bfrCfra => none | _ => some rnti
  let s2 : RaState :=
    { s with v := v2, sel := some sel, group := grp, lastRs := some rs,
             suspendPowerRamping := false, lastLbtFailure := false, phase := .preambleTx }
  if isLtmOrder then
    let c := complete s2 true
    (c.1, c.2.1, [.txPreamble sel.preamble o useRnti p sel.ssb] ++ c.2.2)
  else
    (s2, [], [.txPreamble sel.preamble o useRnti p sel.ssb])

/-- 2-step RA MSGA power calculation: increment `PREAMBLE_POWER_RAMPING_COUNTER` when
appropriate, select `DELTA_PREAMBLE`, and compute `PREAMBLE_RECEIVED_TARGET_POWER`
(clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-018" "REQ-38321-5.1.3-020"]
def transmit2StepPower (cfg : RaConfig) (s : RaState) (sel : RaSelection) : RaVars × Int :=
  let rs := (sel.ssb, sel.csiRs)
  let v1 := { s.v with
    powerRampingCounter :=
      if powerRampingInc2 s rs then s.v.powerRampingCounter + 1 else s.v.powerRampingCounter
    preambleIndex := sel.preamble }
  let p := msgAReceivedTargetPower cfg.msgAPreambleReceivedTargetPower cfg.delta
    v1.powerRampingCounter v1.powerRampingStep
  ({ v1 with receivedTargetPower := p }, p)

/-- What is delivered to the HARQ entity: the UL grant and the associated HARQ information. -/
structure HarqEntityDelivery where
  grant : MsgAGrant
  deriving Repr, DecidableEq

/-- The UL grant and HARQ information of the MSGA payload are delivered to the HARQ entity when
they are determined (clause 5.1.2a). -/
@[req "REQ-38321-5.1.2-055" "REQ-38321-5.1.2-058"]
def msgAGrantDelivery (f : MsgAPuschFacts) (contentionBased : Bool) (group : RaGroup)
    (preamble prachSlot : Nat) : Option HarqEntityDelivery :=
  (msgAGrant f contentionBased group preamble prachSlot).map HarqEntityDelivery.mk

/-- The MSGA buffer after a transmission: on the first MSGA transmission of the procedure, the
MAC PDU obtained from the Multiplexing and assembly entity according to the HARQ information
determined for the MSGA payload (clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-025"]
def storeMsgAPdu (firstMsgATransmission : Bool) (grant : MsgAGrant)
    (multiplexingAndAssembly : Nat → List UInt8) (msgABuffer : Option (List UInt8)) :
    Option (List UInt8) :=
  if firstMsgATransmission then some (multiplexingAndAssembly grant.harqProcessId) else msgABuffer

/-- 2-step RA MSGA transmission: store the MAC PDU in the MSGA buffer on the first MSGA
transmission of the procedure, compute RA-RNTI and MSGB-RNTI,
deliver the UL grant for the MSGA payload, and instruct lower layers to transmit MSGA
(clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-026"]
def transmit2Step (cfg : RaConfig) (s : RaState) (sel : RaSelection) (o : RaOccasion)
    (slot : Nat) : RaStep :=
  let f := effFacts s
  let rs := (sel.ssb, sel.csiRs)
  let grp := match sel.kind with | .contentionBased g => some g | _ => s.group
  let (v2, p) := transmit2StepPower cfg s sel
  let rnti := raRnti o.sId o.tId o.fId v2.carrier.id
  let first := !s.firstMsgADone
  let ind := if first then firstTxIndications cfg s else []
  ({ s with v := v2, sel := some sel, group := grp, lastRs := some rs,
            suspendPowerRamping := false, lastLbtFailure := false, phase := .preambleTx,
            firstMsgADone := true, msgAEmpty := false,
            cRntiCeIncluded := s.cRntiCeIncluded || (first && !f.ccchInitiated) },
   [], ind ++ (if first then [.storeMsgABuffer] else []) ++
     ((msgAGrantDelivery f.msgAPusch sel.kind.isContentionBased
       (match sel.kind with | .contentionBased g => g | _ => .a) sel.preamble slot).toList.map
         fun d => .deliverMsgAGrant d.grant)
     ++ [.txMsgA sel.preamble o rnti
       (msgbRnti o.sId o.tId o.fId v2.carrier.id) p
       (rampingApplied v2.powerRampingCounter v2.powerRampingStep 0 0) sel.ssb])

/-- What the MAC entity hands to the physical layer for a MSGA transmission (clause 5.1.3a). -/
structure MsgATxInstruction where
  preambleIndex : Nat
  prachOccasion : RaOccasion
  /-- The associated PUSCH resource, present only when the preamble and the PRACH occasion are
  mapped to a valid PUSCH occasion. -/
  puschResource : Option MsgAGrant
  raRnti : Nat
  msgbRnti : Nat
  preambleReceivedTargetPower : Int
  msgAPreambleReceivedTargetPower : Int
  rampingApplied : Int

/-- The indications to the Multiplexing and assembly entity are emitted with the first MSGA
transmission of the procedure. -/
theorem transmit2Step_first (cfg : RaConfig) (s : RaState) (sel : RaSelection) (o : RaOccasion)
    (slot : Nat) (h : s.firstMsgADone = false) {x : RaOutput}
    (hx : x ∈ firstTxIndications cfg s) : x ∈ (transmit2Step cfg s sel o slot).2.2 := by
  simp [transmit2Step, h, hx]

/-- First MSGA transmission not made for the CCCH logical channel: include a C-RNTI MAC CE. -/
@[req "REQ-38321-5.1.3-021"]
theorem transmit2Step_first_crnti (cfg : RaConfig) (s : RaState) (sel : RaSelection)
    (o : RaOccasion) (slot : Nat) (h : s.firstMsgADone = false)
    (hc : s.facts.ccchInitiated = false) :
    RaOutput.includeCRntiCe ∈ (transmit2Step cfg s sel o slot).2.2 :=
  transmit2Step_first cfg s sel o slot h (by simp [firstTxIndications, hc])

/-- First MSGA of an SpCell beam failure recovery with `spCell-BFR-CBRA`: include the Enhanced
BFR MAC CE when a Serving Cell has two BFD-RS sets, else the BFR MAC CE. -/
@[req "REQ-38321-5.1.3-022" "REQ-38321-5.1.3-023"]
theorem transmit2Step_first_bfr (cfg : RaConfig) (s : RaState) (sel : RaSelection)
    (o : RaOccasion) (slot : Nat) (h : s.firstMsgADone = false) (ht : s.trig = .spCellBfr)
    (hc : cfg.spCellBfrCbra = true) :
    RaOutput.includeBfrCe s.init.anyCellTwoBfdSets ∈ (transmit2Step cfg s sel o slot).2.2 :=
  transmit2Step_first cfg s sel o slot h (by simp [firstTxIndications, ht, hc])

/-- First MSGA of a beam failure recovery of both BFD-RS sets: include the Enhanced BFR MAC CE. -/
@[req "REQ-38321-5.1.3-024"]
theorem transmit2Step_first_bfr_both (cfg : RaConfig) (s : RaState) (sel : RaSelection)
    (o : RaOccasion) (slot : Nat) (h : s.firstMsgADone = false) (ht : s.trig = .bfrBothSets) :
    RaOutput.includeBfrCe true ∈ (transmit2Step cfg s sel o slot).2.2 :=
  transmit2Step_first cfg s sel o slot h (by simp [firstTxIndications, ht])

/-- The instruction to transmit the MSGA: the selected PRACH occasion, the associated PUSCH
resource, RA-RNTI, MSGB-RNTI, `PREAMBLE_INDEX`, `PREAMBLE_RECEIVED_TARGET_POWER`,
`msgA-PreambleReceivedTargetPower` and the power ramping applied to this MSGA preamble
(clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-027"]
def msgATxInstruction (cfg : RaConfig) (s : RaState) (sel : RaSelection) (o : RaOccasion)
    (slot : Nat) : MsgATxInstruction :=
  let v := (transmit2StepPower cfg s sel).1
  { preambleIndex := sel.preamble
    prachOccasion := o
    puschResource := msgAGrant (effFacts s).msgAPusch sel.kind.isContentionBased
      (match sel.kind with | .contentionBased g => g | _ => .a) sel.preamble slot
    raRnti := raRnti o.sId o.tId o.fId v.carrier.id
    msgbRnti := msgbRnti o.sId o.tId o.fId v.carrier.id
    preambleReceivedTargetPower := (transmit2StepPower cfg s sel).2
    msgAPreambleReceivedTargetPower := cfg.msgAPreambleReceivedTargetPower
    rampingApplied := rampingApplied v.powerRampingCounter v.powerRampingStep 0 0 }

/-- `transmit2Step` sends the MSGA with the values of `msgATxInstruction`. -/
theorem transmit2Step_sends_instruction (cfg : RaConfig) (s : RaState) (sel : RaSelection)
    (o : RaOccasion) (slot : Nat) :
    let i := msgATxInstruction cfg s sel o slot
    RaOutput.txMsgA i.preambleIndex i.prachOccasion i.raRnti i.msgbRnti
      i.preambleReceivedTargetPower i.rampingApplied sel.ssb
      ∈ (transmit2Step cfg s sel o slot).2.2 := by
  simp [msgATxInstruction, transmit2Step]

/-- The transmission of the preamble (or MSGA) once the resource and the PRACH
occasion `o` (in slot `slot`) are selected (clauses 5.1.3, 5.1.3a). -/
def transmitAt (cfg : RaConfig) (s : RaState) (sel : RaSelection) (o : RaOccasion)
    (slot : Nat) : RaStep :=
  match s.v.raType with
  | .fourStep => transmit4Step cfg s sel o
  | .twoStep => transmit2Step cfg s sel o slot

/-- 4-step RA resource selection and preamble transmission (clauses 5.1.2, 5.1.3). -/
@[req "REQ-38321-5.1.2-038" "REQ-38321-5.1.2-034" "REQ-38321-5.1.2-035" "REQ-38321-5.1.2-036"]
def startSelection4Step (cfg : RaConfig) (s : RaState) : RaStep :=
  let f := effFacts s
  let sel := select4 cfg s.v s.trig f
  let curSet := s.v.setId.bind fun i => cfg.sets.find? (·.id == i)
  let setRep := if s.v.msg1Rep.applicable then curSet.bind (·.msg1RepNum) else none
  let chosen : Option (RaOccasion × Nat) :=
    if s.occ.supplied then
      (chooseOccasion s.trig s.v.roType s.v.msg1Rep setRep sel.ssb sel.csiRs s.occ).map
        fun p => (p.ra, p.time)
    else some (f.occasion, f.occasion.tId)
  match chosen with
  | none => ({ s with phase := .awaitOccasion }, [], [])
  | some (o, _) => transmit4Step cfg s sel o

/-- 2-step RA resource selection and MSGA transmission (clauses 5.1.2a, 5.1.3a). -/
@[req "REQ-38321-5.1.2-059" "REQ-38321-5.1.2-052"]
def startSelection2Step (cfg : RaConfig) (s : RaState) : RaStep :=
  let f := effFacts s
  let sel := select2 cfg s.v f
  let chosen : Option (RaOccasion × Nat) :=
    if s.occ.supplied then
      (chooseOccasion s.trig s.v.roType s.v.msg1Rep none sel.ssb sel.csiRs s.occ).map
        fun p => (p.ra, p.time)
    else some (f.occasion, f.occasion.tId)
  match chosen with
  | none => ({ s with phase := .awaitOccasion }, [], [])
  | some (o, slot) => transmit2Step cfg s sel o slot

/-- Resource selection followed by the preamble / MSGA transmission
procedure (clauses 5.1.2, 5.1.2a, 5.1.3, 5.1.3a): select the resource, determine
the next available PRACH occasion permitted by the restrictions (the occasions
of `rach-ConfigAdapt` only where applicable, a set of occasions when a set
associated with Msg1 repetition is selected), and transmit. Without an available
occasion the procedure waits for new ones. When the lower layers supply no list
of occasions the occasion in `RaSelFacts.occasion` is taken as their choice. -/
def startSelection (cfg : RaConfig) (s : RaState) : RaStep :=
  -- The values of the selected set of Random Access resources replace the common
  -- ones, for the first transmission and for every retransmission (clause 5.1.1).
  let cfgS := cfg.forSet s.v.setId
  match s.v.raType with
  | .fourStep => startSelection4Step cfgS s
  | .twoStep => startSelection2Step cfgS s

/-- Variable update for falling back from 2-step to 4-step RA: set `RA_TYPE` to `4-stepRA`
and re-initialize type-specific variables (clauses 5.1.3a, 5.1.5). -/
def fallbackVars (cfg : RaConfig) (s : RaState) : RaVars :=
  initTypeVars cfg { s.v with raType := .fourStep, msgAPowerRampingStep := s.v.powerRampingStep }
    s.trig true cfg.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery)

/-- Buffer move and HARQ flush outputs when falling back from 2-step to 4-step RA: move MSGA
PDU to Msg3 buffer if empty and flush the MSGA HARQ buffer (clauses 5.1.3a, 5.1.5). -/
def fallbackMoveAndFlush (msg3Empty : Bool) : List RaOutput :=
  [.switchTo4Step] ++ (if msg3Empty then [.moveMsgAToMsg3Buffer] else []) ++ [.flushHarqMsgA]

/-- Discard explicitly signalled 2-step RA contention-free resources when falling back to
4-step RA (clauses 5.1.3a, 5.1.5). -/
def fallbackDiscardCfra : List RaOutput :=
  [.discardCfra2Step]

/-- Buffer and CFRA cleanup outputs when falling back from 2-step to 4-step RA. -/
def fallbackCleanupOutputs (msg3Empty : Bool) : List RaOutput :=
  fallbackMoveAndFlush msg3Empty ++ fallbackDiscardCfra

/-- Fall back from 2-step to 4-step (clauses 5.1.3a, 5.1.4a, 5.1.5): set
RA_TYPE, re-initialize the type specific variables, move the MSGA PDU to the
Msg3 buffer if empty, flush the MSGA HARQ buffer, discard 2-step contention
free resources and select resources again. -/
def fallbackTo4Step (cfg : RaConfig) (s : RaState) : RaStep :=
  let v := fallbackVars cfg s
  let s1 := { s with v := v, switched := true, msg3Empty := false, msgAEmpty := true,
                     firstMsgADone := false }
  let r := startSelection cfg s1
  (r.1, r.2.1, fallbackCleanupOutputs s.msg3Empty ++
    (if s.trig == .spCellBfr && cfg.bfrParams.isSome && cfg.beamFailureRecoveryTimer.isSome
     then [.startBeamFailureRecoveryTimer] else []) ++ r.2.2)

/-- Whether contention-free Random Access Resources (or, for an SI or SIB1 request,
the Random Access Resources for it) were provided for the procedure: by the PDCCH
order, the (Enhanced) LTM Cell Switch Command MAC CE, `rach-ConfigDedicated`, the
beam failure recovery configuration or the reconfiguration (clause 5.1.5). It is a
property of the procedure, not of the last preamble selected. -/
def cfraProvidedOf (trig : RaTrigger) (init : RaInitFacts) (f : RaSelFacts) : Bool :=
  (match trig with
   | .pdcchOrder i => decide (i ≠ 0)
   | .ltmCandidatePdcchOrder _ i => decide (i ≠ 0)
   | .siRequest => init.siResources
   | .sib1Request => init.sib1Resources
   | _ => false) ||
  f.dedicatedSsb.isSome || f.dedicatedCsi.isSome || f.ltmCfra.isSome ||
  (trig == .spCellBfr && f.bfrCfraAvailable) ||
  (trig.isBfr && init.bfrCfra4) || init.reconfCfra4 || init.reconfCfra2

/-- The switch of the RO type and of the Msg1 repetition number after a failed
attempt (clause 5.1.5): `roSwitch` then `repSwitch` on the sets of the BWP; the
repetition switch compares with the set in force after the RO type switch. A
newly selected set initializes the partition parameters from its values. -/
@[req "REQ-38321-5.1.5-043" "REQ-38321-5.1.5-030" "REQ-38321-5.1.5-036" "REQ-38321-5.1.5-042"]
def switchSets (cfg : RaConfig) (s : RaState) : RaState :=
  let cur := s.v.setId.bind fun i => cfg.sets.find? (·.id == i)
  let cfraOrSi := s.cfraProvided
  let withRep := s.v.msg1Rep.applicable
  match cur with
  | none => s
  | some c =>
    if s.v.raType != .fourStep then s
    else
      let avail := availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets
      let ded := raDedicatedInit s.trig s.init.ltmRecovery
      let s1 :=
        match roSwitch cfg.preambleTransMaxRoType s.v.preambleTransmissionCounter s.v.roType
            cfraOrSi c avail withRep with
        | some sw => { s with v := applyRoSwitch cfg s.v sw s.trig cfg.bfrParams.isSome ded }
        | none => s
      let c2 := (s1.v.setId.bind fun i => cfg.sets.find? (·.id == i)).getD c
      match repSwitch cfg.preambleTransMaxMsg1Repetition s.v.preambleTransmissionCounter
          cfraOrSi withRep c2 avail with
      | some n =>
        let part := ((cfg.setParams.lookup n.id).map (·.partition)).getD s1.v.partition
        { s1 with v := { s1.v with setId := some n.id, partition := part } }
      | none => s1

private theorem applyPrio4_setId (src : RaPrioSources) (v : RaVars) (a b : Bool) :
    (applyPrio4 src v a b).setId = v.setId := by
  unfold applyPrio4 prio4Bfr prio4Dedicated prio4BothSlicing prio4BothAi prio4SlicingOnly
    prio4AiOnly
  cases src.bfr <;> cases src.dedicated <;> cases src.slicing <;> cases src.accessIdentity <;>
    cases a <;> cases b <;> cases src.enableSlicing <;> rfl

private theorem initTypeVars_setId (cfg : RaConfig) (v : RaVars) (trig : RaTrigger)
    (b d : Bool) (ht : v.raType = .fourStep) :
    (initTypeVars cfg v trig false b d).setId = v.setId := by
  simp only [initTypeVars, ht, applyPrio4_setId, Bool.false_eq_true, ite_false]
  unfold initFourStepBfr initFourStepBase
  split <;> rfl

/-- When the RO type switch fires in a 4-step procedure and no repetition switch is configured,
the set of Random Access resources is the one of the switch. -/
@[req "REQ-38321-5.1.5-031" "REQ-38321-5.1.5-037"]
theorem switchSets_roSwitch_set (cfg : RaConfig) (s : RaState) (c : RaSet) (sw : RoSwitch)
    (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (h : roSwitch cfg.preambleTransMaxRoType s.v.preambleTransmissionCounter s.v.roType
      s.cfraProvided c (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets)
      s.v.msg1Rep.applicable = some sw)
    (hrep : cfg.preambleTransMaxMsg1Repetition = none) :
    (switchSets cfg s).v.setId = some sw.newSet.id := by
  unfold switchSets
  simp only [hc, ht, h, hrep, repSwitch, applyRoSwitch]
  cases sw.newRo <;> simp only [applyRoSwitchToFirst, applyRoSwitchToSecond, bne_self_eq_false,
    Bool.false_eq_true, ite_false] <;> split <;> first | rfl | exact initTypeVars_setId _ _ _ _ _ ht

/-- An RO type switch with `sbfd-RACH-DualConfig` records the previous ramping step and sets
`POWER_OFFSET_RO_TYPE` from it and the new step. -/
@[req "REQ-38321-5.1.5-032" "REQ-38321-5.1.5-035" "REQ-38321-5.1.5-038" "REQ-38321-5.1.5-041"]
theorem switchSets_roSwitch_offset (cfg : RaConfig) (s : RaState) (c : RaSet) (sw : RoSwitch)
    (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (h : roSwitch cfg.preambleTransMaxRoType s.v.preambleTransmissionCounter s.v.roType
      s.cfraProvided c (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets)
      s.v.msg1Rep.applicable = some sw)
    (hd : cfg.sbfdDualConfigured = true) :
    (switchSets cfg s).v.previousRoTypePowerRampingStep = s.v.powerRampingStep ∧
    (switchSets cfg s).v.powerOffsetRoType = ((s.v.powerRampingCounter : Int) - 1) *
      (s.v.powerRampingStep - (switchSets cfg s).v.powerRampingStep) := by
  unfold switchSets
  simp only [hc, ht, h, applyRoSwitch, bne_self_eq_false, Bool.false_eq_true, ite_false]
  split <;> cases sw.newRo <;> simp [applyRoSwitchToFirst, applyRoSwitchToSecond, hd]

/-- An RO type switch with `sbfd-RACH-DualConfig` re-initializes the ramping step and
`SCALING_FACTOR_BI` from the values configured for the selected set. -/
@[req "REQ-38321-5.1.5-033" "REQ-38321-5.1.5-034" "REQ-38321-5.1.5-039" "REQ-38321-5.1.5-040"]
theorem switchSets_roSwitch_reinit (cfg : RaConfig) (s : RaState) (c : RaSet) (sw : RoSwitch)
    (ht : s.v.raType = .fourStep)
    (hc : (s.v.setId.bind fun i => cfg.sets.find? (·.id == i)) = some c)
    (h : roSwitch cfg.preambleTransMaxRoType s.v.preambleTransmissionCounter s.v.roType
      s.cfraProvided c (availableSets (featureCtxOf s.trig s.init.setSel s.v.roType) cfg.sets)
      s.v.msg1Rep.applicable = some sw)
    (hd : cfg.sbfdDualConfigured = true) :
    let w := initTypeVars (cfg.forSet (some sw.newSet.id))
      { s.v with roType := sw.newRo, setId := some sw.newSet.id } s.trig false
      cfg.bfrParams.isSome (raDedicatedInit s.trig s.init.ltmRecovery)
    (switchSets cfg s).v.powerRampingStep = w.powerRampingStep ∧
    (switchSets cfg s).v.scalingFactorBi = w.scalingFactorBi := by
  unfold switchSets
  simp only [hc, ht, h, applyRoSwitch, bne_self_eq_false, Bool.false_eq_true, ite_false]
  split <;> cases hr : sw.newRo <;>
    simp only [applyRoSwitchToFirst, applyRoSwitchToSecond, hd, ite_true] <;> first | exact ⟨rfl, rfl⟩ | simp only [ht, and_self]

/-- What to do after a failed attempt, once the counter was incremented and
the procedure is not completed: fall back to 4-step when `msgA-TransMax` is
reached, else wait for the random backoff (if `useBackoff`) then select
resources again, or select at once. On an SCell whose uplink carrier has no `pusch-Config`,
the next transmission is delayed until a PDCCH order, unless the contention-free criteria
are met (clause 5.1.4). -/
@[req "REQ-38321-5.1.5-044" "REQ-38321-5.1.5-048" "REQ-38321-5.1.5-051"]
def afterFailureCore (cfg : RaConfig) (s : RaState) (useBackoff : Bool) : RaStep :=
  let fallback := s.v.raType == .twoStep &&
    (match s.v.msgATransMaxApplied with
     | some m => decide (s.v.preambleTransmissionCounter = m + 1)
     | none => false)
  if fallback then fallbackTo4Step cfg s
  else if useBackoff && !s.facts.cfraCriteriaMet && !s.onSpCell && s.init.uplinkWithoutPusch then
    ({ s with phase := .awaitPdcchOrder }, [], [])
  else if useBackoff && !s.facts.cfraCriteriaMet then
    let d := backoffTicks (randomBackoff s.v.backoff s.facts.backoffDraw)
    ({ s with phase := .backoff }, [.start .backoffWait d], [])
  else startSelection cfg s

/-- A 2-step RA attempt that does not fall back to 4-step waits for a random
backoff between 0 and `PREAMBLE_BACKOFF`, unless the contention-free criteria
are met (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-052"]
theorem afterFailureCore_twoStep_backoff (cfg : RaConfig) (s : RaState)
    (ht : s.v.raType = .twoStep)
    (hf : ∀ m, s.v.msgATransMaxApplied = some m → s.v.preambleTransmissionCounter ≠ m + 1)
    (hc : s.facts.cfraCriteriaMet = false)
    (hu : (s.onSpCell || !s.init.uplinkWithoutPusch) = true) :
    (afterFailureCore cfg s true).2.1 =
      [.start .backoffWait (backoffTicks (randomBackoff s.v.backoff s.facts.backoffDraw))] := by
  have h1 : (match s.v.msgATransMaxApplied with
      | some m => decide (s.v.preambleTransmissionCounter = m + 1)
      | none => false) = false := by
    cases hm : s.v.msgATransMaxApplied with
    | none => rfl
    | some m => simpa using hf m hm
  have h2 : (!s.onSpCell && s.init.uplinkWithoutPusch) = false := by
    revert hu
    cases s.onSpCell <;> cases s.init.uplinkWithoutPusch <;> simp
  simp [afterFailureCore, ht, h1, hc, h2]

def afterFailure (cfg : RaConfig) (s : RaState) (useBackoff : Bool) : RaStep :=
  afterFailureCore (cfg.forSet (switchSets cfg s).v.setId) (switchSets cfg s) useBackoff

/-- A failed attempt: increment the counter, indicate the problem when the
counter reaches `preambleTransMax + 1`, end the procedure where the
specification says so (`endOnSi`: SI request; `endOnSib1`: also SIB1 request;
an SCell always ends), else continue with `afterFailure`. -/
def onFailure (cfg : RaConfig) (s : RaState) (endOnSib1 useBackoff : Bool) : RaStep :=
  let r := ctrIncrement s.v s.onSpCell
  let s1 := { s with v := r.1 }
  let hit := r.1.preambleTransmissionCounter = s.v.transMax + 1
  let isSi := s.trig == .siRequest || (endOnSib1 && s.trig == .sib1Request)
  let prob := if r.2 then [RaOutput.raProblem] else []
  if hit && (isSi || !s.onSpCell) then
    let c := complete s1 false
    (c.1, c.2.1, prob ++ c.2.2)
  else
    let a := afterFailure cfg s1 useBackoff
    (a.1, a.2.1, prob ++ a.2.2)

/-- Initialization of a procedure (clause 5.1.1) followed by resource
selection. -/
@[req "REQ-38321-5.1.1-008" "REQ-38321-5.1.1-009" "REQ-38321-5.1.1-043"]
def initiateRa (cfg : RaConfig) (s : RaState) (trig : RaTrigger) (sp : Bool)
    (init : RaInitFacts) (f : RaSelFacts) (occ : OccFacts := {}) : RaStep :=
  let v0 := initVars cfg trig init
  -- Selection of the set of Random Access resources and initialization of the
  -- parameters from its values (clauses 5.1.1 and 5.1.1b).
  let set := selectSet cfg.sets trig init v0.roType
  let cfgS := cfg.forSet (set.map (·.id))
  let v1 : RaVars :=
    initRampingCounter trig init.sameLtmCell
      { initVars cfgS trig init with
        setId := set.map (·.id)
        partition := (set.bind fun x => (cfg.setParams.lookup x.id).map (·.partition)).getD {}
        msg1Rep := msg1RepOf trig init.setSel v0.roType
        powerRampingCounter := s.v.powerRampingCounter }
  let s0 : RaState :=
    { onSpCell := sp, trig := trig, init := init, facts := f, occ := occ,
      cfraProvided := cfraProvidedOf trig init f,
      v := v1, msg3Empty := true, msgAEmpty := true }
  let r := startSelection cfgS s0
  (r.1, stopAll ++ r.2.1,
   [.flushMsg3Buffer, .flushMsgABuffer] ++
   (if trig == .spCellBfr && (initVars cfg trig init).raType == .fourStep &&
        cfg.bfrParams.isSome then
      match cfg.beamFailureRecoveryTimer with
      | some _ => [.startBeamFailureRecoveryTimer]
      | none => []
    else []) ++ r.2.2)

/-- Backoff Indicator handling for a RAR (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-012" "REQ-38321-5.1.4-013" "REQ-38321-5.1.4-014"]
def rarBackoff (s : RaState) (bi : Option Nat) : RaVars :=
  { s.v with backoff :=
      if s.trig == .sib1Request then 0
      else match bi with
        | some i => (backoffFromBi i s.v.scalingFactorBi).getD 0
        | none => 0 }

/-- RAPID-only RAR subPDU: reception successful, procedure completed, and acknowledge SIB1 or
SI request when triggered for it (clause 5.1.4). -/
def onRarRapidOnly (s1 : RaState) : RaStep :=
  let c := complete s1 true
  (c.1, [.stop .raResponseWindow] ++ c.2.1,
   (if s1.trig == .sib1Request then [RaOutput.ackSib1Request]
    else if s1.trig == .siRequest then [.ackSiRequest] else []) ++ c.2.2)

/-- The target power and the amount of power ramping of the latest preamble, indicated to lower
layers with a RAR (clause 5.1.4). -/
def rarPowerIndications (cfg : RaConfig) (s : RaState) (r : RarInfo) : List RaOutput :=
  [.indicateTargetPower (indicatedTargetPower4 (cfg.forSet s.v.setId) s.v r.ulGrantInSbfd),
   .indicatePowerRamping (rampingApplied s.v.powerRampingCounter s.v.powerRampingStep
     s.v.powerOffset2Step s.v.powerOffsetRoType)]

/-- Timing Advance and UL grant indications from a RAR carrying a grant (clause 5.1.4): process
TA command, ignore the UL grant on an SCell without `pusch-Config`, else process it. -/
def onRarDataIndications (cfg : RaConfig) (s : RaState) (r : RarInfo) : List RaOutput :=
  [RaOutput.processTimingAdvance r.taCommand] ++ rarPowerIndications cfg s r ++
   [.ulGrant (!s.onSpCell && r.puschNotConfigured)]

/-- Non-contention-based RAR reception: stop `ra-ResponseWindow` and complete the procedure
successfully (clause 5.1.4). -/
def onRarNonCb (s1 : RaState) (ind : List RaOutput) : RaStep :=
  let c := complete s1 true
  (c.1, [.stop .raResponseWindow] ++ c.2.1, ind ++ c.2.2)

/-- Reception of a PDCCH addressed to C-RNTI on `recoverySearchSpaceId` for contention-free
beam failure recovery: stop `ra-ResponseWindow` and consider the procedure successfully
completed (clause 5.1.4). -/
def onBfrPdcch (s : RaState) : RaStep :=
  let c := complete s true
  (c.1, [.stop .raResponseWindow] ++ c.2.1, c.2.2)

/-- Set `TEMPORARY_C-RNTI` and indicate C-RNTI MAC CE inclusion on the first contention-based
RAR (clause 5.1.4). -/
def onRarCbTempCRnti (s : RaState) (tempCRnti : Nat) : List RaOutput :=
  [.setTempCRnti tempCRnti] ++ (if !s.facts.ccchInitiated then [.includeCRntiCe] else [])

/-- Indicate (Enhanced) BFR MAC CE inclusion on the first contention-based RAR for SpCell beam
failure recovery (clause 5.1.4). -/
def onRarCbBfrCe (cfg : RaConfig) (s : RaState) : List RaOutput :=
  if s.trig == .spCellBfr && cfg.spCellBfrCbra then [.includeBfrCe s.init.anyCellTwoBfdSets]
  else if s.trig == .bfrBothSets then [.includeBfrCe true] else []

/-- First contention-based RAR handling: set `TEMPORARY_C-RNTI` and emit C-RNTI / BFR MAC CE
inclusion indications (clause 5.1.4). -/
def onRarCbFirstTx (cfg : RaConfig) (s : RaState) (tempCRnti : Nat) : List RaOutput :=
  onRarCbTempCRnti s tempCRnti ++ onRarCbBfrCe cfg s

/-- Store the Msg3 MAC PDU (and stop `ra-ResponseWindow`) on the first contention-based RAR
(clause 5.1.4). -/
def onRarCbStoreAndWindow (first : Bool) : List (TimerCmd RaTimer) × List RaOutput :=
  ([.stop .raResponseWindow], if first then [.storeMsg3Buffer] else [])

/-- A Random Access Response reception is successful when the response contains a MAC subPDU
with a Random Access Preamble identifier corresponding to the transmitted `PREAMBLE_INDEX`
(clause 5.1.4). -/
@[req "REQ-38321-5.1.4-015"]
def rarReceptionSuccessful (r : RarInfo) : Bool := r.rapidMatches

/-- Reception of a RAR on the RA-RNTI (clause 5.1.4): a RAR with a matching RAPID is
successfully received. -/
@[req "REQ-38321-5.1.4-016" "REQ-38321-5.1.4-017" "REQ-38321-5.1.4-018"]
def onRar (cfg : RaConfig) (s : RaState) (r : RarInfo) : RaStep :=
  let s1 := { s with v := rarBackoff s r.backoffIndicator }
  if !r.rapidMatches then (s1, [], [])
  else if r.rapidOnly then onRarRapidOnly s1
  else
    let ind := onRarDataIndications cfg s r
    let cb := (s.sel.map (·.kind.isContentionBased)).getD true
    if !cb then onRarNonCb s1 ind
    else
      let first := !s.firstRarDone
      let s2 := { s1 with v := { s1.v with tempCRnti := some r.tempCRnti }, firstRarDone := true,
                          msg3Empty := false, phase := .awaitMsg3Tx,
                          cRntiCeIncluded := s1.cRntiCeIncluded || (first && !s.facts.ccchInitiated) }
      let (tmr, storeOut) := onRarCbStoreAndWindow first
      (s2, tmr,
       ind ++ (if first then onRarCbFirstTx cfg s r.tempCRnti else [.setTempCRnti r.tempCRnti]) ++
       storeOut)

/-- A successful response with a UL grant processes the Timing Advance Command, and ignores the
grant on an SCell whose uplink carrier has no `pusch-Config`, else processes it. -/
@[req "REQ-38321-5.1.4-019" "REQ-38321-5.1.4-024" "REQ-38321-5.1.4-025"]
theorem onRar_grant (cfg : RaConfig) (s : RaState) (r : RarInfo) (hm : r.rapidMatches = true)
    (ho : r.rapidOnly = false) :
    RaOutput.processTimingAdvance r.taCommand ∈ (onRar cfg s r).2.2 ∧
      RaOutput.ulGrant (!s.onSpCell && r.puschNotConfigured) ∈ (onRar cfg s r).2.2 := by
  cases hcb : (s.sel.map (·.kind.isContentionBased)).getD true <;>
    simp [onRar, onRarNonCb, onRarDataIndications, hm, ho, hcb]

/-- With such a response, the target power for the SBFD or non-SBFD grant and the applied power
ramping are indicated to lower layers. -/
@[req "REQ-38321-5.1.4-020" "REQ-38321-5.1.4-021" "REQ-38321-5.1.4-022"
  "REQ-38321-5.1.4-023"]
theorem onRar_power (cfg : RaConfig) (s : RaState) (r : RarInfo) (hm : r.rapidMatches = true)
    (ho : r.rapidOnly = false) :
    RaOutput.indicateTargetPower
        (indicatedTargetPower4 (cfg.forSet s.v.setId) s.v r.ulGrantInSbfd) ∈ (onRar cfg s r).2.2 ∧
      RaOutput.indicatePowerRamping (rampingApplied s.v.powerRampingCounter s.v.powerRampingStep
        s.v.powerOffset2Step s.v.powerOffsetRoType) ∈ (onRar cfg s r).2.2 := by
  cases hcb : (s.sel.map (·.kind.isContentionBased)).getD true <;>
    simp [onRar, onRarNonCb, onRarDataIndications, rarPowerIndications, hm, ho, hcb]

/-- A response to a contention-free preamble completes the procedure successfully. -/
@[req "REQ-38321-5.1.4-026"]
theorem onRar_contention_free (cfg : RaConfig) (s : RaState) (r : RarInfo)
    (hm : r.rapidMatches = true) (ho : r.rapidOnly = false)
    (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = false) :
    (onRar cfg s r).1.phase = .done true := by
  simp [onRar, onRarNonCb, complete, hm, ho, hcb]

/-- A response to a contention-based preamble sets `TEMPORARY_C-RNTI`, and the first one of the
procedure, not made for the CCCH, includes a C-RNTI MAC CE. -/
@[req "REQ-38321-5.1.4-027" "REQ-38321-5.1.4-028"]
theorem onRar_temp_crnti (cfg : RaConfig) (s : RaState) (r : RarInfo)
    (hm : r.rapidMatches = true) (ho : r.rapidOnly = false)
    (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = true) :
    RaOutput.setTempCRnti r.tempCRnti ∈ (onRar cfg s r).2.2 ∧
      (s.firstRarDone = false → s.facts.ccchInitiated = false →
        RaOutput.includeCRntiCe ∈ (onRar cfg s r).2.2) := by
  refine ⟨?_, fun hf hc => ?_⟩
  · cases hf : s.firstRarDone <;>
      simp [onRar, onRarCbStoreAndWindow, onRarCbFirstTx, onRarCbTempCRnti, hm, ho, hcb, hf]
  · simp [onRar, onRarCbStoreAndWindow, onRarCbFirstTx, onRarCbTempCRnti, hm, ho, hcb, hf, hc]

/-- The first such response of a beam failure recovery includes a BFR MAC CE: for SpCell BFR with
`spCell-BFR-CBRA` the enhanced one when a Serving Cell has two BFD-RS sets, and for both sets the
enhanced one. -/
@[req "REQ-38321-5.1.4-029" "REQ-38321-5.1.4-030" "REQ-38321-5.1.4-031"]
theorem onRar_bfr_ce (cfg : RaConfig) (s : RaState) (r : RarInfo) (hm : r.rapidMatches = true)
    (ho : r.rapidOnly = false) (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = true)
    (hf : s.firstRarDone = false) :
    (s.trig = .spCellBfr → cfg.spCellBfrCbra = true →
        RaOutput.includeBfrCe s.init.anyCellTwoBfdSets ∈ (onRar cfg s r).2.2) ∧
      (s.trig = .bfrBothSets → RaOutput.includeBfrCe true ∈ (onRar cfg s r).2.2) := by
  refine ⟨fun ht hc => ?_, fun ht => ?_⟩
  · simp [onRar, onRarCbStoreAndWindow, onRarCbFirstTx, onRarCbBfrCe, hm, ho, hcb, hf, ht, hc]
  · simp [onRar, onRarCbStoreAndWindow, onRarCbFirstTx, onRarCbBfrCe, hm, ho, hcb, hf, ht]

/-- The first such response stores the Msg3 MAC PDU. -/
@[req "REQ-38321-5.1.4-032"]
theorem onRar_stores_msg3 (cfg : RaConfig) (s : RaState) (r : RarInfo)
    (hm : r.rapidMatches = true) (ho : r.rapidOnly = false)
    (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = true)
    (hf : s.firstRarDone = false) : RaOutput.storeMsg3Buffer ∈ (onRar cfg s r).2.2 := by
  simp [onRar, onRarCbStoreAndWindow, hm, ho, hcb, hf]

/-- `ra-ResponseWindow` is stopped after a response with the matching RAPID. -/
@[req "REQ-38321-5.1.4-033"]
theorem onRar_stops_window (cfg : RaConfig) (s : RaState) (r : RarInfo)
    (hm : r.rapidMatches = true) : TimerCmd.stop RaTimer.raResponseWindow ∈ (onRar cfg s r).2.1 := by
  cases ho : r.rapidOnly <;>
    cases hcb : (s.sel.map (·.kind.isContentionBased)).getD true <;>
      simp [onRar, onRarRapidOnly, onRarNonCb, onRarCbStoreAndWindow, hm, ho, hcb]

/-- MSGB C-RNTI reception for SpCell BFR: reception successful, stop `msgB-ResponseWindow`,
and complete the procedure (clause 5.1.4a). -/
def onMsgBCRntiBfr (s : RaState) : RaStep :=
  let c := complete s true
  (c.1, [.stop .msgBResponseWindow] ++ c.2.1, c.2.2)

/-- MSGB C-RNTI reception while a PTAG `timeAlignmentTimer` is running and a new-tx UL grant
is received: reception successful, stop `msgB-ResponseWindow`, and complete (clause 5.1.4a). -/
def onMsgBCRntiTat (s : RaState) : RaStep :=
  let c := complete s true
  (c.1, [.stop .msgBResponseWindow] ++ c.2.1, c.2.2)

/-- MSGB C-RNTI reception with an absolute Timing Advance MAC CE when no PTAG TAT is running:
process TA command, reception successful, stop `msgB-ResponseWindow`, and complete
(clause 5.1.4a). -/
def onMsgBCRntiAbsTa (s : RaState) (taCommand : Nat) : RaStep :=
  let c := complete s true
  (c.1, [.stop .msgBResponseWindow] ++ c.2.1,
   [.processTimingAdvance taCommand, .finishDisassembly] ++ c.2.2)

/-- Reception on the MSGB-RNTI or the C-RNTI after a MSGA (clause 5.1.4a). -/
@[req "REQ-38321-5.1.4-038" "REQ-38321-5.1.4-039" "REQ-38321-5.1.4-040"]
def onMsgBCRnti (s : RaState) (p : MsgBCRntiInfo) : RaStep :=
  if !s.cRntiCeIncluded then (s, [], [])
  else if (s.trig == .spCellBfr || s.trig == .bfrBothSets || s.trig == .sdtBfr)
      && p.addressedToCRnti then
    onMsgBCRntiBfr s
  else if p.tatRunning || p.cgSdtTatRunning then
    if p.addressedToCRnti && p.ulGrantNewTx then onMsgBCRntiTat s else (s, [], [])
  else if p.dlAssignmentDecoded && p.absoluteTaCe then
    onMsgBCRntiAbsTa s p.taCommand
  else (s, [], [])

/-- Backoff Indicator handling for a MSGB (clause 5.1.4a). -/
@[req "REQ-38321-5.1.4-048" "REQ-38321-5.1.4-049"]
def msgBBackoff (s : RaState) (bi : Option Nat) : RaVars :=
  { s.v with backoff :=
      match bi with
      | some i => (backoffFromBi i s.v.scalingFactorBi).getD 0
      | none => 0 }

/-- Non-contention-based fallbackRAR handling: process UL grant and complete (clause 5.1.4a). -/
def onMsgBFallbackNonCb (s1 : RaState) (taCommand : Nat) (power : List RaOutput) : RaStep :=
  let c := complete s1 true
  (c.1, c.2.1, [.processTimingAdvance taCommand] ++ power ++ [.ulGrant false] ++ c.2.2)

/-- Contention-based fallbackRAR handling: set `TEMPORARY_C-RNTI`, move MSGA to Msg3 buffer if
empty, process UL grant, and optionally stop `msgB-ResponseWindow` (clause 5.1.4a). -/
def onMsgBFallbackCb (cfg : RaConfig) (s1 : RaState) (msg3Empty : Bool)
    (tempCRnti taCommand : Nat) (power : List RaOutput) : RaStep :=
  ({ s1 with v := { s1.v with tempCRnti := some tempCRnti },
             msg3Empty := false, phase := .awaitMsg3Tx },
   (if cfg.stopMsgBWindowOnFallback then [.stop .msgBResponseWindow] else []),
   [.processTimingAdvance taCommand] ++ power ++
     (if msg3Empty then [.moveMsgAToMsg3Buffer] else []) ++ [.ulGrant false])

/-- fallbackRAR handling in a MSGB with a matching RAPID: the reception is successful and the
Timing Advance Command is processed; with a contention-free preamble the procedure is
successfully completed, else Msg3 follows (clause 5.1.4a). -/
def onMsgBFallback (cfg : RaConfig) (s s1 : RaState) (m : MsgBInfo) (power : List RaOutput) :
    RaStep :=
  let cb := (s.sel.map (·.kind.isContentionBased)).getD true
  if !cb then onMsgBFallbackNonCb s1 m.fallbackTaCommand power
  else onMsgBFallbackCb cfg s1 s.msg3Empty m.fallbackTempCRnti m.fallbackTaCommand power

/-- The `msgA-PreambleReceivedTargetPower` and the amount of power ramping of the latest
preamble, indicated to lower layers with a MSGB (clause 5.1.4a). -/
def msgBPowerIndications (cfg : RaConfig) (s : RaState) : List RaOutput :=
  [.indicateTargetPower (indicatedTargetPower2 (cfg.forSet s.v.setId)),
   .indicatePowerRamping (rampingApplied s.v.powerRampingCounter s.v.powerRampingStep 0 0)]

/-- successRAR handling in a MSGB: reception successful, process TA command, indicate target
power and power ramping, deliver successRAR fields, stop `msgB-ResponseWindow`, complete,
and finish the disassembly of the MAC PDU (clause 5.1.4a). -/
def onMsgBSuccessRar (s1 : RaState) (m : MsgBInfo) (power : List RaOutput) : RaStep :=
  let c := complete s1 true
  (c.1, [.stop .msgBResponseWindow] ++ c.2.1,
    (if s1.trig == .siRequest then [RaOutput.ackSiRequest]
     else [.setCRnti m.successCRnti, .processTimingAdvance m.successTaCommand] ++ power) ++
    [.deliverSuccessRarFields, .finishDisassembly] ++ c.2.2)

/-- After a MSGA with a C-RNTI MAC CE, outside the beam failure recovery case, a new-transmission
UL grant addressed to the C-RNTI while a PTAG or CG-SDT timing advance timer runs: the
reception is successful, `msgB-ResponseWindow` stopped and the procedure completed. -/
@[req "REQ-38321-5.1.4-041" "REQ-38321-5.1.4-042" "REQ-38321-5.1.4-043"]
theorem onMsgBCRnti_timing_advance (s : RaState) (p : MsgBCRntiInfo)
    (hc : s.cRntiCeIncluded = true)
    (hb : (s.trig == .spCellBfr || s.trig == .bfrBothSets || s.trig == .sdtBfr) = false)
    (ht : p.tatRunning = true ∨ p.cgSdtTatRunning = true)
    (ha : p.addressedToCRnti = true) (hg : p.ulGrantNewTx = true) :
    TimerCmd.stop RaTimer.msgBResponseWindow ∈ (onMsgBCRnti s p).2.1 ∧
      (onMsgBCRnti s p).1.phase = .done true := by
  have ht' : (p.tatRunning || p.cgSdtTatRunning) = true := by simpa using ht
  simp [onMsgBCRnti, onMsgBCRntiTat, complete, hc, hb, ht', ha, hg]

/-- With no timing advance timer running, a decoded downlink assignment for the C-RNTI carrying
the Absolute Timing Advance Command MAC CE: process the command, stop
`msgB-ResponseWindow`, complete the procedure and finish the disassembly. -/
@[req "REQ-38321-5.1.4-044" "REQ-38321-5.1.4-045" "REQ-38321-5.1.4-046"
  "REQ-38321-5.1.4-047"]
theorem onMsgBCRnti_absolute_ta (s : RaState) (p : MsgBCRntiInfo)
    (hc : s.cRntiCeIncluded = true)
    (hb : (s.trig == .spCellBfr || s.trig == .bfrBothSets || s.trig == .sdtBfr) = false)
    (ht : p.tatRunning = false) (hs : p.cgSdtTatRunning = false)
    (hd : p.dlAssignmentDecoded = true) (ha : p.absoluteTaCe = true) :
    RaOutput.processTimingAdvance p.taCommand ∈ (onMsgBCRnti s p).2.2 ∧
      TimerCmd.stop RaTimer.msgBResponseWindow ∈ (onMsgBCRnti s p).2.1 ∧
      (onMsgBCRnti s p).1.phase = .done true ∧
      RaOutput.finishDisassembly ∈ (onMsgBCRnti s p).2.2 := by
  simp [onMsgBCRnti, onMsgBCRntiAbsTa, complete, hc, hb, ht, hs, hd, ha]

/-- Reception of a MSGB (clause 5.1.4a): backoff, fallbackRAR, successRAR. -/
def onMsgB (cfg : RaConfig) (s : RaState) (m : MsgBInfo) : RaStep :=
  let s1 := { s with v := msgBBackoff s m.backoffIndicator }
  let power := msgBPowerIndications cfg s
  if m.fallbackMatches then onMsgBFallback cfg s s1 m power
  else if m.successRarPresent && s.facts.ccchInitiated && m.successIdMatches then
    onMsgBSuccessRar s1 m power
  else (s1, [], [])

/-- A fallbackRAR with the matching RAPID: the reception is successful, the Timing Advance
Command processed, and the MSGA target power and power ramping indicated to lower layers. -/
@[req "REQ-38321-5.1.4-050" "REQ-38321-5.1.4-051" "REQ-38321-5.1.4-052"]
theorem onMsgB_fallback (cfg : RaConfig) (s : RaState) (m : MsgBInfo)
    (h : m.fallbackMatches = true) :
    RaOutput.processTimingAdvance m.fallbackTaCommand ∈ (onMsgB cfg s m).2.2 ∧
      RaOutput.indicateTargetPower (indicatedTargetPower2 (cfg.forSet s.v.setId))
        ∈ (onMsgB cfg s m).2.2 ∧
      RaOutput.indicatePowerRamping (rampingApplied s.v.powerRampingCounter
        s.v.powerRampingStep 0 0) ∈ (onMsgB cfg s m).2.2 := by
  cases hcb : (s.sel.map (·.kind.isContentionBased)).getD true <;>
    simp [onMsgB, onMsgBFallback, onMsgBFallbackCb, onMsgBFallbackNonCb, msgBPowerIndications,
      h, hcb]

/-- That response to a contention-free preamble completes the procedure and processes the UL
grant. -/
@[req "REQ-38321-5.1.4-053" "REQ-38321-5.1.4-054"]
theorem onMsgB_fallback_contention_free (cfg : RaConfig) (s : RaState) (m : MsgBInfo)
    (h : m.fallbackMatches = true)
    (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = false) :
    (onMsgB cfg s m).1.phase = .done true ∧ RaOutput.ulGrant false ∈ (onMsgB cfg s m).2.2 := by
  simp [onMsgB, onMsgBFallback, onMsgBFallbackNonCb, complete, h, hcb]

/-- With a contention-based preamble it sets `TEMPORARY_C-RNTI`, moves the MSGA PDU to an empty
Msg3 buffer, processes the UL grant and proceeds with Msg3. -/
@[req "REQ-38321-5.1.4-055" "REQ-38321-5.1.4-056" "REQ-38321-5.1.4-057"]
theorem onMsgB_fallback_msg3 (cfg : RaConfig) (s : RaState) (m : MsgBInfo)
    (h : m.fallbackMatches = true)
    (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = true) :
    (onMsgB cfg s m).1.v.tempCRnti = some m.fallbackTempCRnti ∧
      (s.msg3Empty = true → RaOutput.moveMsgAToMsg3Buffer ∈ (onMsgB cfg s m).2.2) ∧
      RaOutput.ulGrant false ∈ (onMsgB cfg s m).2.2 ∧
      (onMsgB cfg s m).1.phase = .awaitMsg3Tx := by
  refine ⟨?_, fun he => ?_, ?_, ?_⟩ <;>
    simp [onMsgB, onMsgBFallback, onMsgBFallbackCb, *]

/-- The UE may stop `msgB-ResponseWindow` on such a response: it does when so chosen. -/
@[req "REQ-38321-5.1.4-058"]
theorem onMsgB_fallback_stops_window (cfg : RaConfig) (s : RaState) (m : MsgBInfo)
    (h : m.fallbackMatches = true)
    (hcb : (s.sel.map (·.kind.isContentionBased)).getD true = true)
    (hs : cfg.stopMsgBWindowOnFallback = true) :
    TimerCmd.stop RaTimer.msgBResponseWindow ∈ (onMsgB cfg s m).2.1 := by
  simp [onMsgB, onMsgBFallback, onMsgBFallbackCb, h, hcb, hs]

/-- Contention resolution succeeded via the C-RNTI MAC CE path: stop
`ra-ContentionResolutionTimer`, discard `TEMPORARY_C-RNTI`, and complete (clause 5.1.5). -/
def onCrSuccessCRnti (s : RaState) : RaStep :=
  let c := complete { s with v := { s.v with tempCRnti := none } } true
  (c.1, [.stop .raContentionResolutionTimer] ++ c.2.1,
   [.contentionResolutionSuccess, .discardTempCRnti] ++ c.2.2)

/-- Finishing outputs of CCCH contention resolution success: discard `TEMPORARY_C-RNTI` and
complete the procedure (clause 5.1.5). -/
def onCrSuccessCcchFinish (s : RaState) (prefixOut : List RaOutput) : RaStep :=
  let c := complete { s with v := { s.v with tempCRnti := none } } true
  (c.1, [.stop .raContentionResolutionTimer] ++ c.2.1,
   prefixOut ++ [.discardTempCRnti] ++ c.2.2)

/-- Contention resolution succeeded via the CCCH SDU / Temporary C-RNTI path: stop timer,
finish disassembly, ack SI request or set C-RNTI to Temporary C-RNTI, then finish
(clause 5.1.5). -/
def onCrSuccessCcch (s : RaState) : RaStep :=
  let pre := [.contentionResolutionSuccess, .finishDisassembly] ++
    (if s.trig == .siRequest then [RaOutput.ackSiRequest]
     else [.setCRnti (s.v.tempCRnti.getD 0)])
  onCrSuccessCcchFinish s pre

/-- Contention resolution failed on PDCCH (identity not matching, or a PDSCH too wide): stop the
timer, discard `TEMPORARY_C-RNTI` and the MAC PDU if one was decoded, flush the Msg3 HARQ buffer
and count the failure (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-026" "REQ-38321-5.1.5-027" "REQ-38321-5.1.5-028"]
def onCrFailurePdcch (cfg : RaConfig) (s : RaState) (decoded : Bool) : RaStep :=
  let s1 := { s with v := { s.v with tempCRnti := none } }
  let r := onFailure cfg s1 false true
  (r.1, [.stop .raContentionResolutionTimer] ++ r.2.1,
   [.discardTempCRnti, .contentionResolutionFailure, .flushHarqMsg3] ++
   (if decoded then [.discardDecodedPdu] else []) ++ r.2.2)

/-- Contention resolution on a PDCCH reception (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-008" "REQ-38321-5.1.5-009" "REQ-38321-5.1.5-010"]
def onCrPdcch (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo) : RaStep :=
  match crDecide s.trig s.cRntiCeIncluded s.facts.ccchInitiated p with
  | .success true => onCrSuccessCRnti s
  | .success false => onCrSuccessCcch s
  | .failure => onCrFailurePdcch cfg s p.macPduDecoded
  | .pending => (s, [], [])

/-- With the CCCH SDU in Msg3, a PDCCH addressed to the Temporary C-RNTI and a decoded MAC PDU
whose Contention Resolution Identity matches: the timer is stopped, `TEMPORARY_C-RNTI`
discarded and the procedure successfully completed. -/
@[req "REQ-38321-5.1.5-015" "REQ-38321-5.1.5-016"]
theorem onCrPdcch_ccch_success (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = true)
    (hce : p.hasContResIdCe = true) (hm : p.contResIdMatches = true) :
    TimerCmd.stop RaTimer.raContentionResolutionTimer ∈ (onCrPdcch cfg s p).2.1 ∧
      RaOutput.discardTempCRnti ∈ (onCrPdcch cfg s p).2.2 ∧
      (onCrPdcch cfg s p).1.phase = .done true := by
  simp [onCrPdcch, crDecide, crDecideCcch, onCrSuccessCcch, onCrSuccessCcchFinish, complete,
    hc, hi, ht, hd, hce, hm]

/-- With the CCCH SDU in Msg3, a PDCCH addressed to the Temporary C-RNTI and a decoded MAC PDU,
`ra-ContentionResolutionTimer` is stopped. -/
@[req "REQ-38321-5.1.5-011"]
theorem onCrPdcch_ccch_decoded (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = true) :
    TimerCmd.stop RaTimer.raContentionResolutionTimer ∈ (onCrPdcch cfg s p).2.1 := by
  cases hce : p.hasContResIdCe <;> cases hm : p.contResIdMatches <;>
    simp [onCrPdcch, crDecide, crDecideCcch, onCrSuccessCcch, onCrSuccessCcchFinish,
      onCrFailurePdcch, complete, hc, hi, ht, hd, hce, hm]

/-- That MAC PDU with a matching UE Contention Resolution Identity is disassembled, and either
the SI request is acknowledged to upper layers or the C-RNTI is set to the Temporary C-RNTI. -/
@[req "REQ-38321-5.1.5-012" "REQ-38321-5.1.5-013" "REQ-38321-5.1.5-014"]
theorem onCrPdcch_ccch_identity (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = true)
    (hce : p.hasContResIdCe = true) (hm : p.contResIdMatches = true) :
    RaOutput.finishDisassembly ∈ (onCrPdcch cfg s p).2.2 ∧
      (s.trig = .siRequest → RaOutput.ackSiRequest ∈ (onCrPdcch cfg s p).2.2) ∧
      (s.trig ≠ .siRequest →
        RaOutput.setCRnti (s.v.tempCRnti.getD 0) ∈ (onCrPdcch cfg s p).2.2) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [onCrPdcch, crDecide, crDecideCcch, onCrSuccessCcch, onCrSuccessCcchFinish, *]

/-- A decoded MAC PDU without a matching UE Contention Resolution Identity: `TEMPORARY_C-RNTI`
is discarded, the Contention Resolution is not successful and the MAC PDU is discarded. -/
@[req "REQ-38321-5.1.5-017" "REQ-38321-5.1.5-018"]
theorem onCrPdcch_ccch_mismatch (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = true)
    (hn : ¬ (p.hasContResIdCe = true ∧ p.contResIdMatches = true)) :
    RaOutput.discardTempCRnti ∈ (onCrPdcch cfg s p).2.2 ∧
      RaOutput.contentionResolutionFailure ∈ (onCrPdcch cfg s p).2.2 ∧
      RaOutput.discardDecodedPdu ∈ (onCrPdcch cfg s p).2.2 := by
  cases hce : p.hasContResIdCe <;> cases hm : p.contResIdMatches <;>
    simp [onCrPdcch, crDecide, crDecideCcch, onCrFailurePdcch, hc, hi, ht, hd, hce, hm] <;>
    exact absurd ⟨hce, hm⟩ hn

/-- An eRedCap UE that cannot receive the scheduled PDSCH stops the timer and discards
`TEMPORARY_C-RNTI`. -/
@[req "REQ-38321-5.1.5-019" "REQ-38321-5.1.5-020"]
theorem onCrPdcch_ccch_too_wide (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = false)
    (hw : p.pdschTooWide = true) :
    TimerCmd.stop RaTimer.raContentionResolutionTimer ∈ (onCrPdcch cfg s p).2.1 ∧
      RaOutput.discardTempCRnti ∈ (onCrPdcch cfg s p).2.2 := by
  simp [onCrPdcch, crDecide, crDecideCcch, crDecideCcchTooWide, onCrFailurePdcch, hc, hi, ht,
    hd, hw]

/-- LBT failure indication for a 4-step RA preamble transmission: re-select resources with
`lbt-FailureRecoveryConfig`, else count the failure (clause 5.1.3). -/
@[req "REQ-38321-5.1.3-013"]
def onLbtFailure4Step (cfg : RaConfig) (s1 : RaState) : RaStep :=
  if cfg.lbtFailureRecovery then startSelection cfg s1
  else onFailure cfg s1 false false

/-- LBT failure indication for a 2-step RA MSGA transmission: cancel MSGA payload transmission,
and re-select 2-step resources with `lbt-FailureRecoveryConfig` or count the failure
(clause 5.1.3a). -/
def onLbtFailure2Step (cfg : RaConfig) (s1 : RaState) : RaStep :=
  let r := if cfg.lbtFailureRecovery then startSelection cfg s1
           else onFailure cfg s1 false false
  (r.1, r.2.1, [.cancelMsgAPayload] ++ r.2.2)

/-- LBT failure indication for the last preamble / MSGA transmission (clauses 5.1.3 and
5.1.3a): the MSGA payload transmission is cancelled for 2-step RA; with
`lbt-FailureRecoveryConfig` resource selection is performed again (for 2-step RA type
by clause 5.1.2a), else the failure is counted. -/
def onLbtFailure (cfg : RaConfig) (s : RaState) : RaStep :=
  let s1 := { s with lastLbtFailure := true }
  match s.v.raType with
  | .fourStep => onLbtFailure4Step cfg s1
  | .twoStep => onLbtFailure2Step cfg s1

/-- An LBT failure of an MSGA without `lbt-FailureRecoveryConfig` whose count reaches
`preambleTransMax + 1` indicates a Random Access problem. -/
@[req "REQ-38321-5.1.3-031"]
theorem onLbtFailure2Step_problem (cfg : RaConfig) (s : RaState)
    (hr : cfg.lbtFailureRecovery = false) (hs : s.onSpCell = true)
    (hm : s.v.preambleTransmissionCounter + 1 = s.v.transMax + 1) :
    RaOutput.raProblem ∈ (onLbtFailure2Step cfg s).2.2 := by
  have hp : (ctrIncrement s.v s.onSpCell).2 = true := by
    rw [ctrIncrement_problem_iff]
    exact ⟨hs, hm⟩
  simp only [onLbtFailure2Step, onFailure, hr, Bool.false_eq_true, ite_false, hp, ite_true]
  split <;> simp

/-- When `msgA-TransMax` is reached by a 2-step procedure, the fall back is performed. -/
theorem afterFailureCore_fallback (cfg : RaConfig) (s : RaState) (useBackoff : Bool) (m : Nat)
    (h2 : s.v.raType = .twoStep) (hm : s.v.msgATransMaxApplied = some m)
    (hc : s.v.preambleTransmissionCounter = m + 1) :
    afterFailureCore cfg s useBackoff = fallbackTo4Step cfg s := by
  simp [afterFailureCore, h2, hm, hc]

/-- The fall back after `msgA-TransMax` flushes the MSGA HARQ buffer and discards the 2-step RA
contention-free resources. -/
@[req "REQ-38321-5.1.5-049" "REQ-38321-5.1.5-050"]
theorem afterFailureCore_fallback_cleanup (cfg : RaConfig) (s : RaState) (useBackoff : Bool)
    (m : Nat) (h2 : s.v.raType = .twoStep) (hm : s.v.msgATransMaxApplied = some m)
    (hc : s.v.preambleTransmissionCounter = m + 1) :
    RaOutput.flushHarqMsgA ∈ (afterFailureCore cfg s useBackoff).2.2 ∧
      RaOutput.discardCfra2Step ∈ (afterFailureCore cfg s useBackoff).2.2 := by
  rw [afterFailureCore_fallback cfg s useBackoff m h2 hm hc]
  simp [fallbackTo4Step, fallbackCleanupOutputs, fallbackMoveAndFlush, fallbackDiscardCfra]

/-- An LBT failure of a 4-step preamble without `lbt-FailureRecoveryConfig` whose count reaches
`preambleTransMax + 1` ends the procedure unsuccessfully for an SI request on the SpCell and
always on an SCell. -/
@[req "REQ-38321-5.1.3-014" "REQ-38321-5.1.3-015"]
theorem onLbtFailure4Step_ends (cfg : RaConfig) (s : RaState)
    (hr : cfg.lbtFailureRecovery = false)
    (hm : s.v.preambleTransmissionCounter = s.v.transMax)
    (he : s.trig = .siRequest ∨ s.onSpCell = false) :
    (onLbtFailure4Step cfg s).1.phase = .done false := by
  rcases he with he | he <;>
    simp [onLbtFailure4Step, onFailure, ctrIncrement, complete, hr, hm, he]

/-- The same for an MSGA of an SI request. -/
@[req "REQ-38321-5.1.3-032"]
theorem onLbtFailure2Step_si_ends (cfg : RaConfig) (s : RaState)
    (hr : cfg.lbtFailureRecovery = false)
    (hm : s.v.preambleTransmissionCounter = s.v.transMax) (he : s.trig = .siRequest) :
    (onLbtFailure2Step cfg s).1.phase = .done false := by
  simp [onLbtFailure2Step, onFailure, ctrIncrement, complete, hr, hm, he]

/-- An LBT failure of an MSGA without `lbt-FailureRecoveryConfig` whose count reaches
`msgA-TransMax + 1`, the procedure not being completed, applies the fall back to 4-step RA to
the procedure with the incremented counter. -/
theorem onLbtFailure2Step_falls_back (cfg : RaConfig) (s : RaState) (m : Nat)
    (hr : cfg.lbtFailureRecovery = false) (h2 : s.v.raType = .twoStep)
    (hm : s.v.msgATransMaxApplied = some m) (hc : s.v.preambleTransmissionCounter = m)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    let f := fallbackTo4Step (cfg.forSet s.v.setId)
      { s with v := (ctrIncrement s.v s.onSpCell).1 }
    (onLbtFailure2Step cfg s).1 = f.1 ∧ ∀ x ∈ f.2.2, x ∈ (onLbtFailure2Step cfg s).2.2 := by
  intro f
  have hsw : ∀ t : RaState, t.v.raType = .twoStep → switchSets cfg t = t := by
    intro t ht
    unfold switchSets
    cases h : t.v.setId.bind fun i => cfg.sets.find? (·.id == i) with
    | none => rfl
    | some c => simp [ht]
  have ha : afterFailure cfg { s with v := (ctrIncrement s.v s.onSpCell).1 } false = f := by
    unfold afterFailure
    rw [hsw _ (by simpa [ctrIncrement] using h2)]
    exact afterFailureCore_fallback _ _ _ m (by simpa [ctrIncrement] using h2)
      (by simpa [ctrIncrement] using hm) (by simp [ctrIncrement, hc])
  have hh : (decide ((ctrIncrement s.v s.onSpCell).1.preambleTransmissionCounter
        = s.v.transMax + 1) &&
      ((s.trig == .siRequest || (false && s.trig == .sib1Request)) || !s.onSpCell)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp [ctrIncrement] at h
    exact hn h
  have ho : (onFailure cfg s false false).1 = f.1 ∧
      ∀ x ∈ f.2.2, x ∈ (onFailure cfg s false false).2.2 := by
    have h' : ¬ ((ctrIncrement s.v s.onSpCell).1.preambleTransmissionCounter = s.v.transMax + 1 ∧
        ((s.trig == .siRequest || (false && s.trig == .sib1Request)) || !s.onSpCell) = true) := by
      intro h
      simp [ctrIncrement] at h
      exact hn h
    unfold onFailure
    simp only [Bool.and_eq_true, decide_eq_true_eq, h', ite_false, ha]
    exact ⟨trivial, fun x hx => List.mem_append_right _ hx⟩
  refine ⟨by simpa [onLbtFailure2Step, hr] using ho.1, fun x hx => ?_⟩
  simp only [onLbtFailure2Step, hr, Bool.false_eq_true, ite_false]
  exact List.mem_append_right _ (ho.2 x hx)

/-- That fall back sets `RA_TYPE` to 4-step RA (`switchTo4Step`), moves the MSGA PDU to an empty
Msg3 buffer, flushes the MSGA HARQ buffer and discards the 2-step RA contention-free
resources. -/
@[req "REQ-38321-5.1.3-033" "REQ-38321-5.1.3-035" "REQ-38321-5.1.3-036"
  "REQ-38321-5.1.3-037"]
theorem onLbtFailure2Step_fallback_outputs (cfg : RaConfig) (s : RaState) (m : Nat)
    (hr : cfg.lbtFailureRecovery = false) (h2 : s.v.raType = .twoStep)
    (hm : s.v.msgATransMaxApplied = some m) (hc : s.v.preambleTransmissionCounter = m)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    RaOutput.switchTo4Step ∈ (onLbtFailure2Step cfg s).2.2 ∧
      (s.msg3Empty = true → RaOutput.moveMsgAToMsg3Buffer ∈ (onLbtFailure2Step cfg s).2.2) ∧
      RaOutput.flushHarqMsgA ∈ (onLbtFailure2Step cfg s).2.2 ∧
      RaOutput.discardCfra2Step ∈ (onLbtFailure2Step cfg s).2.2 := by
  have h := (onLbtFailure2Step_falls_back cfg s m hr h2 hm hc hn).2
  refine ⟨h _ ?_, fun he => h _ ?_, h _ ?_, h _ ?_⟩ <;>
    simp [fallbackTo4Step, fallbackCleanupOutputs, fallbackMoveAndFlush, fallbackDiscardCfra, *]

/-- The procedure state is then that of the fall back: variables specific to the Random Access
type initialized again and resources selected again. -/
@[req "REQ-38321-5.1.3-034" "REQ-38321-5.1.3-038"]
theorem onLbtFailure2Step_fallback_state (cfg : RaConfig) (s : RaState) (m : Nat)
    (hr : cfg.lbtFailureRecovery = false) (h2 : s.v.raType = .twoStep)
    (hm : s.v.msgATransMaxApplied = some m) (hc : s.v.preambleTransmissionCounter = m)
    (hn : ¬ (s.v.preambleTransmissionCounter = s.v.transMax ∧
      (s.trig = .siRequest ∨ s.onSpCell = false))) :
    (onLbtFailure2Step cfg s).1 =
      (fallbackTo4Step (cfg.forSet s.v.setId)
        { s with v := (ctrIncrement s.v s.onSpCell).1 }).1 :=
  (onLbtFailure2Step_falls_back cfg s m hr h2 hm hc hn).1

/-- Outputs emitted when `ra-ContentionResolutionTimer` expires: discard `TEMPORARY_C-RNTI`,
mark contention resolution unsuccessful, and flush the Msg3 HARQ buffer (clause 5.1.5). -/
def crExpiryOutputs : List RaOutput :=
  [.discardTempCRnti, .contentionResolutionFailure, .flushHarqMsg3]

/-- Expiry of `ra-ContentionResolutionTimer` (clause 5.1.5): the Temporary C-RNTI is
discarded, the Contention Resolution is not successful, the HARQ buffer of the Msg3
MAC PDU is flushed and the failure is counted. On a non-terrestrial network a Msg3
retransmission grant received after the timer started keeps the procedure waiting. -/
@[req "REQ-38321-5.1.5-027" "REQ-38321-5.1.5-028"]
def onCrExpiry (cfg : RaConfig) (s : RaState) : RaStep :=
  if s.phase == .awaitContentionResolution && !(s.facts.ntn && s.facts.msg3RetxGrantReceived) then
    let s1 := { s with v := { s.v with tempCRnti := none } }
    let r := onFailure cfg s1 false true
    (r.1, r.2.1, crExpiryOutputs ++ r.2.2)
  else (s, [], [])

/-- On expiry of the timer while Contention Resolution is awaited, except on a non-terrestrial
network after a Msg3 retransmission grant: `TEMPORARY_C-RNTI` is discarded, the Contention
Resolution is not successful and the Msg3 HARQ buffer is flushed. -/
@[req "REQ-38321-5.1.5-022" "REQ-38321-5.1.5-023" "REQ-38321-5.1.5-026"]
theorem onCrExpiry_outputs (cfg : RaConfig) (s : RaState)
    (hp : s.phase = .awaitContentionResolution)
    (hn : ¬ (s.facts.ntn = true ∧ s.facts.msg3RetxGrantReceived = true)) :
    RaOutput.discardTempCRnti ∈ (onCrExpiry cfg s).2.2 ∧
      RaOutput.contentionResolutionFailure ∈ (onCrExpiry cfg s).2.2 ∧
      RaOutput.flushHarqMsg3 ∈ (onCrExpiry cfg s).2.2 := by
  have h : (s.facts.ntn && s.facts.msg3RetxGrantReceived) = false := by
    rw [Bool.eq_false_iff]
    simpa using hn
  simp [onCrExpiry, hp, h, crExpiryOutputs]

/-- New measurements and random draws. When the criteria to select contention-free
Random Access Resources become met during the backoff time, the resource selection is
performed at once instead of after the backoff (clauses 5.1.4, 5.1.4a and 5.1.5). -/
@[req "REQ-38321-5.1.4-079" "REQ-38321-5.1.4-101" "REQ-38321-5.1.5-045" "REQ-38321-5.1.5-053"]
def onFacts (cfg : RaConfig) (s : RaState) (f : RaSelFacts) : RaStep :=
  let s1 := { s with facts := f }
  if s.phase == .backoff && f.cfraCriteriaMet then
    let r := startSelection cfg s1
    (r.1, [.stop .backoffWait] ++ r.2.1, r.2.2)
  else (s1, [], [])

/-- The handler of the Random Access entity. -/
@[req "REQ-38321-5.1.5-046" "REQ-38321-5.1.5-054"]
def raHandle (cfg : RaConfig) (_ctx : TCtx RaTimer) (s : RaState) :
    TEvent RaInput RaTimer → RaStep
  | .input (.initiate trig sp init f occ) =>
    let busy := match s.phase with | .idle | .done _ => false | _ => true
    let ltmCell := match trig with | .ltmCandidatePdcchOrder _ _ => true | _ => false
    let resumes := s.phase == .awaitPdcchOrder &&
      (match trig, s.trig with | .pdcchOrder i, .pdcchOrder j => i == j | _, _ => false)
    if resumes then startSelection cfg { s with facts := f, occ := occ }
    else if (!sp || ltmCell) && !scellInitiationAllowed trig then (s, [], [.rejected])
    else if busy && !cfg.preferNewProcedure then (s, [], [])
    else initiateRa cfg s trig sp init f occ
  | .input (.facts f) => onFacts cfg s f
  | .input (.occasions o) =>
    if s.phase == .awaitOccasion then startSelection cfg { s with occ := o }
    else ({ s with occ := o }, [], [])
  | .input .preambleTransmitted =>
    if s.phase == .preambleTx then
      match s.v.raType with
      | .fourStep =>
        let bfrCfra := (s.sel.map (·.kind == .bfrCfra)).getD false
        let plan := raResponseWindowPlan bfrCfra s.facts.ntn s.v.msg1Rep.applicable
          (s.trig == .sib1Request)
        let len := match plan.config with
          | .beamFailureRecoveryConfig => cfg.raResponseWindowBfr
          | .rachConfigSib1 => cfg.raResponseWindowSib1
          | .rachConfigCommon => cfg.raResponseWindow
        ({ s with phase := .awaitMsg2 }, [.start .raResponseWindow len],
         [.monitorRaResponse plan])
      | .twoStep =>
        let plan := msgBWindowPlan s.cRntiCeIncluded
        ({ s with phase := .awaitMsgB }, [.start .msgBResponseWindow cfg.msgBResponseWindow],
         [.monitorMsgB plan])
    else (s, [], [])
  | .input .lbtFailure =>
    if s.phase == .preambleTx then onLbtFailure cfg s else (s, [], [])
  | .input .suspendPowerRamping => ({ s with suspendPowerRamping := true }, [], [])
  | .input (.bfrPdcch addr) =>
    let bfrCfra := (s.sel.map (·.kind == .bfrCfra)).getD false
    if s.phase == .awaitMsg2 && bfrCfra && addr then onBfrPdcch s else (s, [], [])
  | .input (.rar r) => if s.phase == .awaitMsg2 then onRar cfg s r else (s, [], [])
  | .input (.msgB m) => if s.phase == .awaitMsgB then onMsgB cfg s m else (s, [], [])
  | .input (.msgBCRnti p) => if s.phase == .awaitMsgB then onMsgBCRnti s p else (s, [], [])
  -- the initial transmission of Msg3, or a HARQ retransmission: (re)start the timer
  | .input .msg3Transmitted =>
    if s.phase == .awaitMsg3Tx || s.phase == .awaitContentionResolution then
      let plan := crTimerStartPlan s.facts.msg3PuschRepTypeA s.facts.ntn
      ({ s with phase := .awaitContentionResolution },
       [.start .raContentionResolutionTimer
         (cfg.raContentionResolutionTimer + plan.delayMs s.facts.ueGnbRtt)],
       [.monitorContentionResolution plan])
    else (s, [], [])
  | .input (.crPdcch p) =>
    if s.phase == .awaitContentionResolution then onCrPdcch cfg s p else (s, [], [])
  -- `abort` is an input of the surrounding MAC (reset, BWP switching, SCell
  -- deactivation: clauses 5.12, 5.15.1, 5.9), not of clause 5.1; no requirement is
  -- linked to it.
  | .input .abort =>
    ({ s with phase := .idle, msg3Empty := true, msgAEmpty := true,
              v := { s.v with tempCRnti := none } },
     stopAll, [.flushMsg3Buffer, .flushMsgABuffer, .discardCfraResources true])
  | .expiry .raResponseWindow =>
    if s.phase == .awaitMsg2 then onFailure cfg s true true else (s, [], [])
  | .expiry .msgBResponseWindow =>
    if s.phase == .awaitMsgB then onFailure cfg s false true else (s, [], [])
  | .expiry .raContentionResolutionTimer => onCrExpiry cfg s
  | .expiry .backoffWait =>
    if s.phase == .backoff then startSelection cfg s else (s, [], [])

/-! ## The procedure seen from its events -/

/-- A new Random Access procedure on an SCell or an LTM candidate cell is initiated only by a
PDCCH order with a `ra-PreambleIndex` different from `0b000000`: any other trigger is rejected
(clause 5.1). -/
@[req "REQ-38321-5.1.1-001"]
theorem raHandle_initiate_scell_ltm (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (trig : RaTrigger) (onSpCell : Bool) (init : RaInitFacts) (f : RaSelFacts) (occ : OccFacts)
    (hnew : s.phase ≠ .awaitPdcchOrder)
    (hcell : onSpCell = false ∨ ∃ r i, trig = .ltmCandidatePdcchOrder r i)
    (horder : ∀ i, i ≠ 0 → trig ≠ .pdcchOrder i ∧ ∀ r, trig ≠ .ltmCandidatePdcchOrder r i) :
    raHandle cfg ctx s (.input (.initiate trig onSpCell init f occ)) = (s, [], [.rejected]) := by
  have hbad : scellInitiationAllowed trig = false := by
    cases trig with
    | pdcchOrder i =>
      by_cases hi : i = 0
      · subst hi; rfl
      · exact absurd rfl (horder i hi).1
    | ltmCandidatePdcchOrder r i =>
      by_cases hi : i = 0
      · subst hi; rfl
      · exact absurd rfl ((horder i hi).2 r)
    | _ => rfl
  have hp : (s.phase == .awaitPdcchOrder) = false := beq_eq_false_iff_ne.mpr hnew
  rcases hcell with h | ⟨r, i, h⟩
  · subst h
    unfold raHandle
    dsimp only
    rw [hp, hbad]
    rfl
  · subst h
    unfold raHandle
    dsimp only
    rw [hp, hbad]
    cases onSpCell <;> rfl

/-- LBT failure indication from lower layers for a 4-step preamble transmission with
`lbt-FailureRecoveryConfig`: the resource selection is performed again (clause 5.1.3). -/
@[req "REQ-38321-5.1.3-011"]
theorem raHandle_lbtFailure_fourStep_recovery (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .fourStep)
    (hr : cfg.lbtFailureRecovery = true) :
    raHandle cfg ctx s (.input .lbtFailure) =
      startSelection cfg { s with lastLbtFailure := true } := by
  simp [raHandle, onLbtFailure, onLbtFailure4Step, hp, ht, hr]

/-- LBT failure indication for a 4-step preamble transmission without
`lbt-FailureRecoveryConfig`: `PREAMBLE_TRANSMISSION_COUNTER` is incremented and, when the
procedure is not completed, the resource selection is performed (`onFailure`, clause 5.1.3). -/
@[req "REQ-38321-5.1.3-012" "REQ-38321-5.1.3-016"]
theorem raHandle_lbtFailure_fourStep (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .fourStep)
    (hr : cfg.lbtFailureRecovery = false) :
    raHandle cfg ctx s (.input .lbtFailure) =
      onFailure cfg { s with lastLbtFailure := true } false false := by
  simp [raHandle, onLbtFailure, onLbtFailure4Step, hp, ht, hr]

/-- LBT failure indication for an MSGA preamble transmission: the physical layer is instructed
to cancel the transmission of the MSGA payload (clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-028"]
theorem raHandle_lbtFailure_twoStep_cancel (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .twoStep) :
    RaOutput.cancelMsgAPayload ∈ (raHandle cfg ctx s (.input .lbtFailure)).2.2 := by
  simp [raHandle, onLbtFailure, onLbtFailure2Step, hp, ht]

/-- LBT failure indication for an MSGA preamble transmission with `lbt-FailureRecoveryConfig`:
the resource selection for 2-step RA type is performed again (clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-029"]
theorem raHandle_lbtFailure_twoStep_recovery (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .twoStep)
    (hr : cfg.lbtFailureRecovery = true) :
    (raHandle cfg ctx s (.input .lbtFailure)).1 =
      (startSelection cfg { s with lastLbtFailure := true }).1 := by
  simp [raHandle, onLbtFailure, onLbtFailure2Step, hp, ht, hr]

/-- LBT failure indication for an MSGA preamble transmission without
`lbt-FailureRecoveryConfig`: `PREAMBLE_TRANSMISSION_COUNTER` is incremented and, when the
procedure is not completed, the 2-step resource selection is performed (`onFailure`,
clause 5.1.3a). -/
@[req "REQ-38321-5.1.3-030" "REQ-38321-5.1.3-039"]
theorem raHandle_lbtFailure_twoStep (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .twoStep)
    (hr : cfg.lbtFailureRecovery = false) :
    (raHandle cfg ctx s (.input .lbtFailure)).1 =
      (onFailure cfg { s with lastLbtFailure := true } false false).1 := by
  simp [raHandle, onLbtFailure, onLbtFailure2Step, hp, ht, hr]

/-- Once the MSGA preamble is transmitted, the `msgB-ResponseWindow` is started at the PDCCH
occasion of clause 8.2A of TS 38.213, and the PDCCH of the SpCell is monitored for the MSGB-RNTI
and, when a C-RNTI MAC CE was included in the MSGA, for the C-RNTI (clause 5.1.4a). -/
@[req "REQ-38321-5.1.4-035" "REQ-38321-5.1.4-036" "REQ-38321-5.1.4-037"]
theorem raHandle_msgA_transmitted (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .preambleTx) (ht : s.v.raType = .twoStep) :
    raHandle cfg ctx s (.input .preambleTransmitted) =
      ({ s with phase := .awaitMsgB }, [.start .msgBResponseWindow cfg.msgBResponseWindow],
       [.monitorMsgB
         { config := .rachConfigCommon, anchor := .pdcchOccasion,
           monitor := [.spCellMsgbRnti] ++
             (if s.cRntiCeIncluded then [.spCellCRnti] else []) }]) := by
  simp [raHandle, msgBWindowPlan, hp, ht]

/-- Once Msg3 is transmitted (initial transmission or HARQ retransmission), the
`ra-ContentionResolutionTimer` is started or restarted after the end of the transmission: after
all its repetitions with PUSCH repetition Type A, plus the UE-gNB RTT on a non-terrestrial
network (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-002" "REQ-38321-5.1.5-003" "REQ-38321-5.1.5-004" "REQ-38321-5.1.5-005"]
theorem raHandle_msg3_transmitted (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .awaitMsg3Tx ∨ s.phase = .awaitContentionResolution) :
    raHandle cfg ctx s (.input .msg3Transmitted) =
      let plan : CrTimerPlan :=
        { afterAllRepetitions := s.facts.msg3PuschRepTypeA, plusRtt := s.facts.ntn }
      ({ s with phase := .awaitContentionResolution },
       [.start .raContentionResolutionTimer
         (cfg.raContentionResolutionTimer + plan.delayMs s.facts.ueGnbRtt)],
       [.monitorContentionResolution plan]) := by
  rcases hp with h | h <;> simp [raHandle, crTimerStartPlan, h]

/-- Expiry of `ra-ContentionResolutionTimer` for a Msg3 not transmitted on a non-terrestrial
network: the `TEMPORARY_C-RNTI` is discarded and the Contention Resolution is not successful
(clause 5.1.5). -/
@[req "REQ-38321-5.1.5-024" "REQ-38321-5.1.5-025"]
theorem raHandle_crExpiry_terrestrial (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (hp : s.phase = .awaitContentionResolution) (hn : s.facts.ntn = false) :
    let r := raHandle cfg ctx s (.expiry .raContentionResolutionTimer)
    RaOutput.discardTempCRnti ∈ r.2.2 ∧ RaOutput.contentionResolutionFailure ∈ r.2.2 := by
  simp [raHandle, onCrExpiry, crExpiryOutputs, hp, hn]

/-- When the Contention Resolution is not successful for a procedure triggered for SI request
and `PREAMBLE_TRANSMISSION_COUNTER` reaches `preambleTransMax + 1`, the procedure is
unsuccessfully completed (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-029"]
theorem onCrFailurePdcch_siRequest (cfg : RaConfig) (s : RaState) (decoded : Bool)
    (ht : s.trig = .siRequest) (hc : s.v.preambleTransmissionCounter + 1 = s.v.transMax + 1) :
    (onCrFailurePdcch cfg s decoded).1.phase = .done false := by
  simp [onCrFailurePdcch, onFailure, ctrIncrement, complete, ht, hc]

/-- When the Contention Resolution is not successful with RA type 2-step, the procedure is not
completed, and `msgA-TransMax` is applied and reached, the RA type is switched to 4-step
(clause 5.1.5). -/
@[req "REQ-38321-5.1.5-047"]
theorem onCrFailurePdcch_fallback (cfg : RaConfig) (s : RaState) (decoded : Bool) (m : Nat)
    (ht : s.v.raType = .twoStep) (hm : s.v.msgATransMaxApplied = some m)
    (hc : s.v.preambleTransmissionCounter + 1 = m + 1)
    (hgo : s.trig ≠ .siRequest ∧ s.onSpCell = true) :
    RaOutput.switchTo4Step ∈ (onCrFailurePdcch cfg s decoded).2.2 := by
  have hsw : ∀ t : RaState, t.v.raType = .twoStep → switchSets cfg t = t := by
    intro t h
    unfold switchSets
    dsimp only
    split
    · rfl
    · simp [h]
  have hsi : (s.trig == RaTrigger.siRequest) = false := by simpa using hgo.1
  simp [onCrFailurePdcch, onFailure, ctrIncrement, hsi, hgo.2, afterFailure, hsw, ht,
    afterFailureCore, hm, hc, fallbackTo4Step, fallbackCleanupOutputs, fallbackMoveAndFlush]

/-- The Random Access entity as a timed machine. -/
def raMachine (cfg : RaConfig) : TimedMachine RaState RaInput RaOutput RaTimer where
  init := {}
  handle := raHandle cfg

/-! ## Properties -/

theorem backoffTicks_draw_le (backoff u : Nat) :
    backoffTicks (randomBackoff backoff u) ≤ backoffTicks backoff := by
  unfold backoffTicks
  have := randomBackoff_le backoff u
  omega

/-- A procedure that completes is not restarted by later attempts: once the
phase is `done`, the handler of any timer expiry or lower-layer input leaves
the state unchanged (except for a new `initiate`, an `abort` or new
`facts`). -/
theorem done_stable_expiry (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState) (ok : Bool)
    (h : s.phase = .done ok) (t : RaTimer) :
    raHandle cfg ctx s (.expiry t) = (s, [], []) := by
  cases t <;> simp [raHandle, onCrExpiry, h]

/-- On a non-terrestrial network, receiving a Msg3 retransmission grant prevents
`ra-ContentionResolutionTimer` expiry from failing contention resolution. -/
theorem onCrExpiry_ntn_retx_waits (cfg : RaConfig) (s : RaState)
    (hntn : s.facts.ntn = true) (hretx : s.facts.msg3RetxGrantReceived = true) :
    onCrExpiry cfg s = (s, [], []) := by
  simp [onCrExpiry, hntn, hretx]

/-- Successful completion of a DAPS handover Random Access procedure indicates success to upper
layers. -/
theorem complete_daps_indicates_success (s : RaState) (h : s.trig = .dapsHandover) :
    RaOutput.dapsHandoverSuccess ∈ (complete s true).2.2 := by
  simp [complete, completeSuccessIndications, h]

/-- Successful completion of an LTM cell switch Random Access procedure indicates success to
upper layers. -/
theorem complete_ltm_indicates_success (s : RaState) (h : s.trig = .ltmCellSwitch) :
    RaOutput.ltmCellSwitchSuccess ∈ (complete s true).2.2 := by
  simp [complete, completeSuccessIndications, h]

/-- An LBT failure during 2-step RA always cancels the MSGA payload transmission. -/
theorem onLbtFailure_twoStep_cancels (cfg : RaConfig) (s : RaState)
    (h : s.v.raType = .twoStep) :
    RaOutput.cancelMsgAPayload ∈ (onLbtFailure cfg s).2.2 := by
  simp [onLbtFailure, onLbtFailure2Step, h]

/-- A PDCCH addressed to the C-RNTI on the recovery search space, while the response to a
contention-free beam failure recovery preamble is awaited, completes the procedure. -/
@[req "REQ-38321-5.1.4-011"]
theorem raHandle_bfr_pdcch (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState)
    (h : s.phase = .awaitMsg2) (hk : (s.sel.map (·.kind == .bfrCfra)).getD false = true) :
    (raHandle cfg ctx s (.input (.bfrPdcch true))).1.phase = .done true := by
  simp [raHandle, h, hk, onBfrPdcch, complete]

end FiveGLean.TS38321
