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
@[req "REQ-38321-5.1.4-026" "REQ-38321-5.1.5-027" "REQ-38321-5.1.5-028"
  "REQ-38321-5.1.3-012" "REQ-38321-5.1.3-013" "REQ-38321-5.1.3-030"
  "REQ-38321-5.1.3-031"]
def ctrIncrement (v : RaVars) (onSpCell : Bool) : RaVars × Bool :=
  let v' := { v with preambleTransmissionCounter := v.preambleTransmissionCounter + 1 }
  (v', onSpCell && decide (v'.preambleTransmissionCounter = v.transMax + 1))

/-- A Random Access problem is indicated exactly when the incremented counter
equals `preambleTransMax + 1` on the SpCell. -/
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

/-- The contention resolution decision of clause 5.1.5. With a C-RNTI MAC CE
in Msg3: success when the PDCCH is addressed to the C-RNTI and the trigger
allows it (beam failure recovery, PDCCH order) or, for procedures initiated
by the MAC sublayer or RRC, when it also carries a UL grant for a new
transmission. With a CCCH SDU in Msg3: a PDCCH addressed to the Temporary
C-RNTI with a decoded MAC PDU succeeds only if it carries a UE Contention
Resolution Identity MAC CE that matches the CCCH SDU, else it fails. -/
@[req "REQ-38321-5.1.5-007" "REQ-38321-5.1.5-012" "REQ-38321-5.1.5-017"
  "REQ-38321-5.1.5-018" "REQ-38321-5.1.5-019" "REQ-38321-5.1.5-020" "REQ-38321-5.1.5-021"]
def crDecide (trig : RaTrigger) (cRntiCeIncluded ccchIncluded : Bool) (p : CrPdcchInfo) :
    CrResult :=
  if cRntiCeIncluded then
    let viaC :=
      match trig with
      | .spCellBfr | .bfrBothSets => p.addressedToCRnti
      | .pdcchOrder _ => p.addressedToCRnti
      | _ => p.addressedToCRnti && p.ulGrantNewTx
    if viaC then .success true else .pending
  else if ccchIncluded && p.addressedToTempCRnti then
    if p.macPduDecoded then
      if p.hasContResIdCe && p.contResIdMatches then .success false else .failure
    else if p.pdschTooWide then .failure
    else .pending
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
    cases a5 <;> cases a6 <;> cases a7 <;> simp [crDecide]

/-- Success through the C-RNTI path needs a PDCCH addressed to the C-RNTI. -/
theorem crDecide_success_crnti (trig : RaTrigger) (c d : Bool) (p : CrPdcchInfo)
    (h : crDecide trig c d p = .success true) : c = true ∧ p.addressedToCRnti = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := p
  revert h
  cases trig <;> cases c <;> cases d <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases a5 <;> cases a6 <;> cases a7 <;> simp [crDecide]

/-! ## The handler -/

/-- Result of a handler step. -/
abbrev RaStep := RaState × List (TimerCmd RaTimer) × List RaOutput

/-- Stop every timer of the procedure. -/
def stopAll : List (TimerCmd RaTimer) :=
  [.stop .raResponseWindow, .stop .msgBResponseWindow, .stop .raContentionResolutionTimer,
   .stop .backoffWait]

/-- Completion of the procedure (clause 5.1.6): discard explicitly signalled
contention-free resources except those for beam failure recovery, and flush the
HARQ buffers of the Msg3 and MSGA buffers. -/
@[req "REQ-38321-5.1.6-001" "REQ-38321-5.1.6-002" "REQ-38321-5.1.6-003"
  "REQ-38321-5.1.6-004" "REQ-38321-5.1.6-005" "REQ-38321-5.1.6-006" "REQ-38321-5.1.6-007"]
def complete (s : RaState) (ok : Bool) : RaStep :=
  ({ s with phase := .done ok, msg3Empty := true, msgAEmpty := true },
   stopAll,
   [.discardCfraResources true, .flushHarqMsg3, .flushHarqMsgA, .completed ok] ++
   (if ok && s.trig == .dapsHandover then [RaOutput.dapsHandoverSuccess]
    else if ok && s.trig == .ltmCellSwitch then [.ltmCellSwitchSuccess] else []))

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

/-- The transmission of the preamble (or MSGA) once the resource and the PRACH
occasion `o` (in slot `slot`) are selected (clauses 5.1.3, 5.1.3a). -/
def transmitAt (cfg : RaConfig) (s : RaState) (sel : RaSelection) (o : RaOccasion)
    (slot : Nat) : RaStep :=
  let f := effFacts s
  let rs := (sel.ssb, sel.csiRs)
  let isLtmOrder := match s.trig with | .ltmCandidatePdcchOrder _ => true | _ => false
  let isLtmRetx := match s.trig with | .ltmCandidatePdcchOrder r => r | _ => false
  -- Not for a PDCCH order for an LTM candidate cell; for the re-transmission of such an
  -- order only when it indicates the same cell and the same SSB (clause 5.1.3).
  let inc :=
    (decide (s.v.preambleTransmissionCounter > 1) && !s.suspendPowerRamping &&
      !s.lastLbtFailure && (s.lastRs == some rs) && !isLtmOrder) ||
    (isLtmRetx && f.sameLtmCellAndSsb)
  let v1 := { s.v with
    powerRampingCounter := if inc then s.v.powerRampingCounter + 1 else s.v.powerRampingCounter
    preambleIndex := sel.preamble }
  let grp := match sel.kind with | .contentionBased g => some g | _ => s.group
  let rnti := raRnti o.sId o.tId o.fId v1.carrier.id
  match v1.raType with
  | .fourStep =>
    let p := receivedTargetPower (targetPower4 cfg v1 s.trig) cfg.deltaPreamble
      v1.powerRampingCounter v1.powerRampingStep v1.powerOffset2Step v1.powerOffsetRoType
    let v2 := { v1 with receivedTargetPower := p }
    let useRnti := if isLtmOrder then none else
      match sel.kind with | .bfrCfra | .ltmCfra => none | _ => some rnti
    let s2 : RaState :=
      { s with v := v2, sel := some sel, group := grp, lastRs := some rs,
               suspendPowerRamping := false, lastLbtFailure := false, phase := .preambleTx }
    -- A procedure triggered by a PDCCH order for an LTM candidate cell is completed
    -- once the preamble is transmitted.
    if isLtmOrder then
      let c := complete s2 true
      (c.1, c.2.1, [.txPreamble sel.preamble o useRnti p sel.ssb] ++ c.2.2)
    else
      (s2, [], [.txPreamble sel.preamble o useRnti p sel.ssb])
  | .twoStep =>
    let p := msgAReceivedTargetPower cfg.msgAPreambleReceivedTargetPower cfg.deltaPreamble
      v1.powerRampingCounter v1.powerRampingStep
    let v2 := { v1 with receivedTargetPower := p }
    let first := !s.firstMsgADone
    let ind := if first then firstTxIndications cfg s else []
    ({ s with v := v2, sel := some sel, group := grp, lastRs := some rs,
              suspendPowerRamping := false, lastLbtFailure := false, phase := .preambleTx,
              firstMsgADone := true, msgAEmpty := false,
              cRntiCeIncluded := s.cRntiCeIncluded || (first && !f.ccchInitiated) },
     [], ind ++ [.storeMsgABuffer] ++
       -- Clause 5.1.2a: deliver the UL grant and HARQ information of the MSGA payload to
       -- the HARQ entity (for a contention-based preamble only when mapped to a PUSCH
       -- occasion), then perform the MSGA transmission.
       (msgAGrant f.msgAPusch sel.kind.isContentionBased
          (match sel.kind with | .contentionBased g => g | _ => .a) sel.preamble slot).toList.map
         RaOutput.deliverMsgAGrant ++ [.txMsgA sel.preamble o rnti
         (msgbRnti o.sId o.tId o.fId v1.carrier.id) p
         (rampingApplied v1.powerRampingCounter v1.powerRampingStep 0 0) sel.ssb])

/-- Resource selection followed by the preamble / MSGA transmission
procedure (clauses 5.1.2, 5.1.2a, 5.1.3, 5.1.3a): select the resource, determine
the next available PRACH occasion permitted by the restrictions (the occasions
of `rach-ConfigAdapt` only where applicable, a set of occasions when a set
associated with Msg1 repetition is selected), and transmit. Without an available
occasion the procedure waits for new ones. When the lower layers supply no list
of occasions the occasion in `RaSelFacts.occasion` is taken as their choice. -/
@[req "REQ-38321-5.1.3-002" "REQ-38321-5.1.3-004"
  "REQ-38321-5.1.3-008" "REQ-38321-5.1.3-009" "REQ-38321-5.1.3-018"
  "REQ-38321-5.1.3-019" "REQ-38321-5.1.3-020" "REQ-38321-5.1.3-021"
  "REQ-38321-5.1.3-022" "REQ-38321-5.1.3-023" "REQ-38321-5.1.3-024"
  "REQ-38321-5.1.3-025" "REQ-38321-5.1.3-026" "REQ-38321-5.1.3-027"
  "REQ-38321-5.1.2-038" "REQ-38321-5.1.2-059" "REQ-38321-5.1.2-001" "REQ-38321-5.1.2-039"
  "REQ-38321-5.1.3-001" "REQ-38321-5.1.3-003" "REQ-38321-5.1.3-010" "REQ-38321-5.1.3-017"]
def startSelection (cfg : RaConfig) (s : RaState) : RaStep :=
  let f := effFacts s
  let sel := if s.v.raType == .fourStep then select4 cfg s.v s.trig f else select2 cfg s.v f
  let curSet := s.v.setId.bind fun i => cfg.sets.find? (·.id == i)
  let setRep := if s.v.raType == .fourStep && s.v.msg1Rep.applicable
    then curSet.bind (·.msg1RepNum) else none
  let chosen : Option (RaOccasion × Nat) :=
    if s.occ.supplied then
      (chooseOccasion s.trig s.v.roType s.v.msg1Rep setRep sel.ssb sel.csiRs s.occ).map
        fun p => (p.ra, p.time)
    else some (f.occasion, f.occasion.tId)
  match chosen with
  | none => ({ s with phase := .awaitOccasion }, [], [])
  | some (o, slot) => transmitAt cfg s sel o slot

/-- Fall back from 2-step to 4-step (clauses 5.1.3a, 5.1.4a, 5.1.5): set
RA_TYPE, re-initialize the type specific variables, move the MSGA PDU to the
Msg3 buffer if empty, flush the MSGA HARQ buffer, discard 2-step contention
free resources and select resources again. -/
@[req "REQ-38321-5.1.3-033" "REQ-38321-5.1.3-034" "REQ-38321-5.1.3-035"
  "REQ-38321-5.1.3-036" "REQ-38321-5.1.3-037" "REQ-38321-5.1.3-038"
  "REQ-38321-5.1.4-044" "REQ-38321-5.1.5-047" "REQ-38321-5.1.5-048"
  "REQ-38321-5.1.5-049" "REQ-38321-5.1.5-050" "REQ-38321-5.1.5-051"]
def fallbackTo4Step (cfg : RaConfig) (s : RaState) : RaStep :=
  let v := initTypeVars cfg { s.v with raType := .fourStep, msgAPowerRampingStep := s.v.powerRampingStep }
    s.trig true cfg.bfrParams.isSome (s.trig == .reconfWithSync || s.trig == .scgActivation)
  let s1 := { s with v := v, switched := true, msg3Empty := false, msgAEmpty := true,
                     firstMsgADone := false }
  let r := startSelection cfg s1
  (r.1, r.2.1, [.switchTo4Step] ++ (if s.msg3Empty then [.moveMsgAToMsg3Buffer] else []) ++
    [.flushHarqMsgA, .discardCfraResources false] ++
    -- Clause 5.1.1a is performed again: the beam failure recovery timer of an
    -- SpCell beam failure recovery with `beamFailureRecoveryConfig` restarts.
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
   | .siRequest => init.siResources
   | .sib1Request => init.sib1Resources
   | _ => false) ||
  f.dedicatedSsb.isSome || f.dedicatedCsi.isSome || f.ltmCfra.isSome ||
  (trig == .spCellBfr && f.bfrCfraAvailable) ||
  (trig.isBfr && init.bfrCfra4) || init.reconfCfra4 || init.reconfCfra2

/-- The switch of the RO type and of the Msg1 repetition number after a failed
attempt (clause 5.1.5): `roSwitch` then `repSwitch` on the sets of the BWP; the
repetition switch compares with the set in force after the RO type switch. -/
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
      let ded := s.trig == .reconfWithSync || s.trig == .scgActivation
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

/-- What to do after a failed attempt, once the counter was incremented and
the procedure is not completed: fall back to 4-step when `msgA-TransMax` is
reached, else wait for the random backoff (if `useBackoff`) then select
resources again, or select at once. -/
def afterFailureCore (cfg : RaConfig) (s : RaState) (useBackoff : Bool) : RaStep :=
  let fallback := s.v.raType == .twoStep &&
    (match s.v.msgATransMaxApplied with
     | some m => decide (s.v.preambleTransmissionCounter = m + 1)
     | none => false)
  if fallback then fallbackTo4Step cfg s
  else if useBackoff && !s.facts.cfraCriteriaMet then
    let d := backoffTicks (randomBackoff s.v.backoff s.facts.backoffDraw)
    ({ s with phase := .backoff }, [.start .backoffWait d], [])
  else startSelection cfg s

@[req "REQ-38321-5.1.5-045" "REQ-38321-5.1.5-046" "REQ-38321-5.1.5-053" "REQ-38321-5.1.5-054"]
def afterFailure (cfg : RaConfig) (s : RaState) (useBackoff : Bool) : RaStep :=
  afterFailureCore (cfg.forSet (switchSets cfg s).v.setId) (switchSets cfg s) useBackoff

/-- A failed attempt: increment the counter, indicate the problem when the
counter reaches `preambleTransMax + 1`, end the procedure where the
specification says so (`endOnSi`: SI request; `endOnSib1`: also SIB1 request;
an SCell always ends), else continue with `afterFailure`. -/
@[req "REQ-38321-5.1.3-014" "REQ-38321-5.1.3-015" "REQ-38321-5.1.3-032" "REQ-38321-5.1.5-029"]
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
@[req "REQ-38321-5.1.1-007" "REQ-38321-5.1.1-008" "REQ-38321-5.1.1-009"
  "REQ-38321-5.1.1-043"]
def initiateRa (cfg : RaConfig) (s : RaState) (trig : RaTrigger) (sp : Bool)
    (init : RaInitFacts) (f : RaSelFacts) (occ : OccFacts := {}) : RaStep :=
  let v0 := initVars cfg trig init
  -- Selection of the set of Random Access resources and initialization of the
  -- parameters from its values (clauses 5.1.1 and 5.1.1b).
  let set := selectSet cfg.sets trig init v0.roType
  let cfgS := cfg.forSet (set.map (·.id))
  let v1 : RaVars :=
    { initVars cfgS trig init with
      setId := set.map (·.id)
      partition := (set.bind fun x => (cfg.setParams.lookup x.id).map (·.partition)).getD {}
      msg1Rep := msg1RepOf trig init.setSel v0.roType }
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
def rarBackoff (s : RaState) (bi : Option Nat) : Nat :=
  if s.trig == .sib1Request then 0
  else match bi with
    | some i => (backoffFromBi i s.v.scalingFactorBi).getD 0
    | none => 0

/-- Reception of a RAR on the RA-RNTI (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-011" "REQ-38321-5.1.4-015" "REQ-38321-5.1.4-016"
  "REQ-38321-5.1.4-017" "REQ-38321-5.1.4-018" "REQ-38321-5.1.4-019"
  "REQ-38321-5.1.4-024" "REQ-38321-5.1.4-025" "REQ-38321-5.1.4-026"
  "REQ-38321-5.1.4-027" "REQ-38321-5.1.4-028" "REQ-38321-5.1.4-029"
  "REQ-38321-5.1.4-030" "REQ-38321-5.1.4-031" "REQ-38321-5.1.4-032"
  "REQ-38321-5.1.4-033"]
def onRar (cfg : RaConfig) (s : RaState) (r : RarInfo) : RaStep :=
  let s1 := { s with v := { s.v with backoff := rarBackoff s r.backoffIndicator } }
  if !r.rapidMatches then (s1, [], [])
  else
    let stopW : List (TimerCmd RaTimer) := [.stop .raResponseWindow]
    if r.rapidOnly then
      let c := complete s1 true
      (c.1, stopW ++ c.2.1,
       (if s.trig == .sib1Request then [RaOutput.ackSib1Request]
        else if s.trig == .siRequest then [.ackSiRequest] else []) ++ c.2.2)
    else
      let ind := [RaOutput.processTimingAdvance r.taCommand,
        .indicateTargetPower (indicatedTargetPower4 cfg s.trig r.ulGrantInSbfd),
        .indicatePowerRamping (rampingApplied s.v.powerRampingCounter s.v.powerRampingStep
          s.v.powerOffset2Step s.v.powerOffsetRoType),
        .ulGrant (!s.onSpCell && r.puschNotConfigured)]
      let cb := (s.sel.map (·.kind.isContentionBased)).getD true
      if !cb then
        let c := complete s1 true
        (c.1, stopW ++ c.2.1, ind ++ c.2.2)
      else
        let first := !s.firstRarDone
        let s2 := { s1 with v := { s1.v with tempCRnti := some r.tempCRnti }, firstRarDone := true,
                            msg3Empty := false, phase := .awaitMsg3Tx,
                            cRntiCeIncluded := s1.cRntiCeIncluded || (first && !s.facts.ccchInitiated) }
        (s2, stopW,
         ind ++ [.setCRnti r.tempCRnti] ++ (if first then firstTxIndications cfg s ++ [.storeMsg3Buffer] else []))

/-- Reception on the MSGB-RNTI or the C-RNTI after a MSGA (clause 5.1.4a). -/
@[req "REQ-38321-5.1.4-038" "REQ-38321-5.1.4-039" "REQ-38321-5.1.4-040"
  "REQ-38321-5.1.4-041" "REQ-38321-5.1.4-042" "REQ-38321-5.1.4-043"
  "REQ-38321-5.1.4-044" "REQ-38321-5.1.4-045" "REQ-38321-5.1.4-046"
  "REQ-38321-5.1.4-047"]
def onMsgBCRnti (s : RaState) (p : MsgBCRntiInfo) : RaStep :=
  let stopW : List (TimerCmd RaTimer) := [.stop .msgBResponseWindow]
  let ok : RaStep := let c := complete s true; (c.1, stopW ++ c.2.1, c.2.2)
  if !s.cRntiCeIncluded then (s, [], [])
  else if (s.trig == .spCellBfr || s.trig == .bfrBothSets) && p.addressedToCRnti then ok
  else if p.tatRunning then
    if p.addressedToCRnti && p.ulGrantNewTx then ok else (s, [], [])
  else if p.dlAssignmentDecoded && p.absoluteTaCe then
    let c := complete s true
    (c.1, stopW ++ c.2.1, [.processTimingAdvance p.taCommand] ++ c.2.2)
  else (s, [], [])

/-- Reception of a MSGB (clause 5.1.4a): backoff, fallbackRAR, successRAR. -/
@[req "REQ-38321-5.1.4-048" "REQ-38321-5.1.4-049" "REQ-38321-5.1.4-050"
  "REQ-38321-5.1.4-051" "REQ-38321-5.1.4-052" "REQ-38321-5.1.4-053"
  "REQ-38321-5.1.4-054" "REQ-38321-5.1.4-055" "REQ-38321-5.1.4-056"
  "REQ-38321-5.1.4-057" "REQ-38321-5.1.4-058"]
def onMsgB (cfg : RaConfig) (s : RaState) (m : MsgBInfo) : RaStep :=
  let bo := match m.backoffIndicator with
    | some i => (backoffFromBi i s.v.scalingFactorBi).getD 0
    | none => 0
  let s1 := { s with v := { s.v with backoff := bo } }
  let power := [RaOutput.indicateTargetPower (indicatedTargetPower2 cfg),
    .indicatePowerRamping (rampingApplied s.v.powerRampingCounter s.v.powerRampingStep 0 0)]
  if m.fallbackMatches then
    let cb := (s.sel.map (·.kind.isContentionBased)).getD true
    if !cb then
      let c := complete s1 true
      (c.1, c.2.1, [.processTimingAdvance m.fallbackTaCommand] ++ power ++ [.ulGrant false] ++ c.2.2)
    else
      ({ s1 with v := { s1.v with tempCRnti := some m.fallbackTempCRnti },
                 msg3Empty := false, phase := .awaitMsg3Tx },
       -- The MAC entity may stop `msgB-ResponseWindow` (a parameter: no effect on the outcome).
       (if cfg.stopMsgBWindowOnFallback then [.stop .msgBResponseWindow] else []),
       [.processTimingAdvance m.fallbackTaCommand] ++ power ++
         (if s.msg3Empty then [.moveMsgAToMsg3Buffer] else []) ++ [.ulGrant false])
  else if m.successRarPresent && s.facts.ccchInitiated && m.successIdMatches then
    let c := complete s1 true
    (c.1, [.stop .msgBResponseWindow] ++ c.2.1,
      (if s.trig == .siRequest then [RaOutput.ackSiRequest]
       else [.setCRnti m.successCRnti, .processTimingAdvance m.successTaCommand] ++ power) ++
      [.deliverSuccessRarFields] ++ c.2.2)
  else (s1, [], [])

/-- Contention resolution on a PDCCH reception (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-007" "REQ-38321-5.1.5-008" "REQ-38321-5.1.5-009"
  "REQ-38321-5.1.5-010" "REQ-38321-5.1.5-011" "REQ-38321-5.1.5-012"
  "REQ-38321-5.1.5-013" "REQ-38321-5.1.5-014" "REQ-38321-5.1.5-015"
  "REQ-38321-5.1.5-016" "REQ-38321-5.1.5-017" "REQ-38321-5.1.5-018"]
def onCrPdcch (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo) : RaStep :=
  let stopT : List (TimerCmd RaTimer) := [.stop .raContentionResolutionTimer]
  match crDecide s.trig s.cRntiCeIncluded s.facts.ccchInitiated p with
  | .success true =>
    let c := complete { s with v := { s.v with tempCRnti := none } } true
    (c.1, stopT ++ c.2.1, [.contentionResolutionSuccess, .discardTempCRnti] ++ c.2.2)
  | .success false =>
    let c := complete { s with v := { s.v with tempCRnti := none } } true
    (c.1, stopT ++ c.2.1,
     [.contentionResolutionSuccess] ++
     (if s.trig == .siRequest then [RaOutput.ackSiRequest]
      else [.setCRnti (s.v.tempCRnti.getD 0)]) ++ [.discardTempCRnti] ++ c.2.2)
  | .failure =>
    let s1 := { s with v := { s.v with tempCRnti := none } }
    let r := onFailure cfg s1 false true
    (r.1, stopT ++ r.2.1, [.discardTempCRnti, .contentionResolutionFailure, .flushHarqMsg3] ++ r.2.2)
  | .pending => (s, [], [])

/-- LBT failure indication for the last preamble / MSGA transmission (clauses 5.1.3 and
5.1.3a): the MSGA payload transmission is cancelled for 2-step RA; with
`lbt-FailureRecoveryConfig` resource selection is performed again (for 2-step RA type
by clause 5.1.2a), else the failure is counted. -/
@[req "REQ-38321-5.1.3-011" "REQ-38321-5.1.3-016" "REQ-38321-5.1.3-028"
  "REQ-38321-5.1.3-029" "REQ-38321-5.1.3-039"]
def onLbtFailure (cfg : RaConfig) (s : RaState) : RaStep :=
  let s1 := { s with lastLbtFailure := true }
  let cancel := if s.v.raType == .twoStep then [RaOutput.cancelMsgAPayload] else []
  if cfg.lbtFailureRecovery then
    let r := startSelection cfg s1
    (r.1, r.2.1, cancel ++ r.2.2)
  else
    let r := onFailure cfg s1 false false
    (r.1, r.2.1, cancel ++ r.2.2)

/-- Expiry of `ra-ContentionResolutionTimer` (clause 5.1.5): the Temporary C-RNTI is
discarded, the Contention Resolution is not successful, the HARQ buffer of the Msg3
MAC PDU is flushed and the failure is counted. On a non-terrestrial network a Msg3
retransmission grant received after the timer started keeps the procedure waiting. -/
@[req "REQ-38321-5.1.5-022" "REQ-38321-5.1.5-023" "REQ-38321-5.1.5-024"
  "REQ-38321-5.1.5-025" "REQ-38321-5.1.5-026"]
def onCrExpiry (cfg : RaConfig) (s : RaState) : RaStep :=
  if s.phase == .awaitContentionResolution && !(s.facts.ntn && s.facts.msg3RetxGrantReceived) then
    let s1 := { s with v := { s.v with tempCRnti := none } }
    let r := onFailure cfg s1 false true
    (r.1, r.2.1, [.discardTempCRnti, .contentionResolutionFailure, .flushHarqMsg3] ++ r.2.2)
  else (s, [], [])

/-- The handler of the Random Access entity. -/
def raHandle (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState) :
    TEvent RaInput RaTimer → RaStep
  | .input (.initiate trig sp init f occ) =>
    let busy := match s.phase with | .idle | .done _ => false | _ => true
    if !sp && !scellInitiationAllowed trig then (s, [], [.rejected])
    else if busy && !cfg.preferNewProcedure then (s, [], [])
    else initiateRa cfg s trig sp init f occ
  | .input (.facts f) => ({ s with facts := f }, [], [])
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
    if s.phase == .awaitMsg2 && bfrCfra && addr then
      let c := complete s true
      (c.1, [.stop .raResponseWindow] ++ c.2.1, c.2.2)
    else (s, [], [])
  | .input (.rar r) => if s.phase == .awaitMsg2 then onRar cfg s r else (s, [], [])
  | .input (.msgB m) => if s.phase == .awaitMsgB then onMsgB cfg s m else (s, [], [])
  | .input (.msgBCRnti p) => if s.phase == .awaitMsgB then onMsgBCRnti s p else (s, [], [])
  | .input .msg3Transmitted =>
    if s.phase == .awaitMsg3Tx then
      let plan := crTimerPlan s.facts.msg3PuschRepTypeA s.facts.ntn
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

end FiveGLean.TS38321
