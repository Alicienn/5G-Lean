/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RandomAccess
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
  deriving Repr, Inhabited

/-- Inputs of a Random Access entity. -/
inductive RaInput where
  /-- Initiate a procedure on a Serving Cell (`onSpCell` is false for an
  SCell). -/
  | initiate (trig : RaTrigger) (onSpCell : Bool) (init : RaInitFacts) (facts : RaSelFacts)
  /-- New measurements and random draws for the next selection. -/
  | facts (f : RaSelFacts)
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
  "REQ-38321-5.1.5-018"]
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
    else .pending
  else .pending

/-- Contention resolution through the Temporary C-RNTI succeeds only when the
received UE Contention Resolution Identity matches the CCCH SDU. -/
theorem crDecide_success_ccch (trig : RaTrigger) (c d : Bool) (p : CrPdcchInfo)
    (h : crDecide trig c d p = .success false) :
    c = false ∧ d = true ∧ p.addressedToTempCRnti = true ∧ p.macPduDecoded = true ∧
      p.hasContResIdCe = true ∧ p.contResIdMatches = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := p
  revert h
  cases trig <;> cases c <;> cases d <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases a5 <;> cases a6 <;> simp [crDecide]

/-- Success through the C-RNTI path needs a PDCCH addressed to the C-RNTI. -/
theorem crDecide_success_crnti (trig : RaTrigger) (c d : Bool) (p : CrPdcchInfo)
    (h : crDecide trig c d p = .success true) : c = true ∧ p.addressedToCRnti = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := p
  revert h
  cases trig <;> cases c <;> cases d <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases a5 <;> cases a6 <;> simp [crDecide]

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
@[req "REQ-38321-5.1.6-001" "REQ-38321-5.1.6-002" "REQ-38321-5.1.6-003"]
def complete (s : RaState) (ok : Bool) : RaStep :=
  ({ s with phase := .done ok, msg3Empty := true, msgAEmpty := true },
   stopAll,
   [.discardCfraResources true, .flushHarqMsg3, .flushHarqMsgA, .completed ok])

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

/-- Resource selection followed by the preamble / MSGA transmission
procedure (clauses 5.1.2, 5.1.2a, 5.1.3, 5.1.3a). -/
@[req "REQ-38321-5.1.3-002" "REQ-38321-5.1.3-004"
  "REQ-38321-5.1.3-008" "REQ-38321-5.1.3-009" "REQ-38321-5.1.3-018"
  "REQ-38321-5.1.3-019" "REQ-38321-5.1.3-020" "REQ-38321-5.1.3-021"
  "REQ-38321-5.1.3-022" "REQ-38321-5.1.3-023" "REQ-38321-5.1.3-024"
  "REQ-38321-5.1.3-025" "REQ-38321-5.1.3-026" "REQ-38321-5.1.3-027"
  "REQ-38321-5.1.2-038" "REQ-38321-5.1.2-059"]
def startSelection (cfg : RaConfig) (s : RaState) : RaStep :=
  let f := effFacts s
  let sel := if s.v.raType == .fourStep then select4 cfg s.v s.trig f else select2 cfg s.v f
  let rs := (sel.ssb, sel.csiRs)
  let inc :=
    decide (s.v.preambleTransmissionCounter > 1) && !s.suspendPowerRamping &&
    !s.lastLbtFailure && (s.lastRs == some rs)
  let v1 := { s.v with
    powerRampingCounter := if inc then s.v.powerRampingCounter + 1 else s.v.powerRampingCounter
    preambleIndex := sel.preamble }
  let grp := match sel.kind with | .contentionBased g => some g | _ => s.group
  let rnti := raRnti f.occasion.sId f.occasion.tId f.occasion.fId v1.carrier.id
  match v1.raType with
  | .fourStep =>
    let p := receivedTargetPower (targetPower4 cfg v1 s.trig) cfg.deltaPreamble
      v1.powerRampingCounter v1.powerRampingStep v1.powerOffset2Step v1.powerOffsetRoType
    let v2 := { v1 with receivedTargetPower := p }
    let useRnti := match sel.kind with | .bfrCfra | .ltmCfra => none | _ => some rnti
    ({ s with v := v2, sel := some sel, group := grp, lastRs := some rs,
              suspendPowerRamping := false, lastLbtFailure := false, phase := .preambleTx },
     [], [.txPreamble sel.preamble f.occasion useRnti p sel.ssb])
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
     [], ind ++ [.storeMsgABuffer,
       .txMsgA sel.preamble f.occasion rnti
         (msgbRnti f.occasion.sId f.occasion.tId f.occasion.fId v1.carrier.id) p
         (rampingApplied v1.powerRampingCounter v1.powerRampingStep 0 0) sel.ssb])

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

/-- What to do after a failed attempt, once the counter was incremented and
the procedure is not completed: fall back to 4-step when `msgA-TransMax` is
reached, else wait for the random backoff (if `useBackoff`) then select
resources again, or select at once. -/
def afterFailure (cfg : RaConfig) (s : RaState) (useBackoff : Bool) : RaStep :=
  let fallback := s.v.raType == .twoStep &&
    (match s.v.msgATransMaxApplied with
     | some m => decide (s.v.preambleTransmissionCounter = m + 1)
     | none => false)
  if fallback then fallbackTo4Step cfg s
  else if useBackoff && !s.facts.cfraCriteriaMet then
    let d := backoffTicks (randomBackoff s.v.backoff s.facts.backoffDraw)
    ({ s with phase := .backoff }, [.start .backoffWait d], [])
  else startSelection cfg s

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
@[req "REQ-38321-5.1.1-007" "REQ-38321-5.1.1-008" "REQ-38321-5.1.1-009"]
def initiateRa (cfg : RaConfig) (s : RaState) (trig : RaTrigger) (sp : Bool)
    (init : RaInitFacts) (f : RaSelFacts) : RaStep :=
  let s0 : RaState :=
    { onSpCell := sp, trig := trig, init := init, facts := f,
      v := initVars cfg trig init, msg3Empty := true, msgAEmpty := true }
  let r := startSelection cfg s0
  (r.1, stopAll ++ r.2.1,
   [.flushMsg3Buffer, .flushMsgABuffer] ++
   (if trig == .spCellBfr && (initVars cfg trig init).raType == .fourStep then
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
  "REQ-38321-5.1.4-057"]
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
       [.stop .msgBResponseWindow],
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

/-- The handler of the Random Access entity. -/
def raHandle (cfg : RaConfig) (ctx : TCtx RaTimer) (s : RaState) :
    TEvent RaInput RaTimer → RaStep
  | .input (.initiate trig sp init f) =>
    let busy := match s.phase with | .idle | .done _ => false | _ => true
    if !sp && !scellInitiationAllowed trig then (s, [], [.rejected])
    else if busy && !cfg.preferNewProcedure then (s, [], [])
    else initiateRa cfg s trig sp init f
  | .input (.facts f) => ({ s with facts := f }, [], [])
  | .input .preambleTransmitted =>
    if s.phase == .preambleTx then
      match s.v.raType with
      | .fourStep =>
        let bfrCfra := (s.sel.map (·.kind == .bfrCfra)).getD false
        ({ s with phase := .awaitMsg2 },
         [.start .raResponseWindow (if bfrCfra then cfg.raResponseWindowBfr
          else if s.trig == .sib1Request then cfg.raResponseWindowSib1 else cfg.raResponseWindow)],
         [])
      | .twoStep => ({ s with phase := .awaitMsgB }, [.start .msgBResponseWindow cfg.msgBResponseWindow], [])
    else (s, [], [])
  | .input .lbtFailure =>
    if s.phase == .preambleTx then
      let s1 := { s with lastLbtFailure := true }
      let cancel := if s.v.raType == .twoStep then [RaOutput.cancelMsgAPayload] else []
      if cfg.lbtFailureRecovery then
        let r := startSelection cfg s1
        (r.1, r.2.1, cancel ++ r.2.2)
      else
        let r := onFailure cfg s1 false false
        (r.1, r.2.1, cancel ++ r.2.2)
    else (s, [], [])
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
      ({ s with phase := .awaitContentionResolution },
       [.start .raContentionResolutionTimer cfg.raContentionResolutionTimer], [])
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
  | .expiry .raContentionResolutionTimer =>
    if s.phase == .awaitContentionResolution then
      let s1 := { s with v := { s.v with tempCRnti := none } }
      let r := onFailure cfg s1 false true
      (r.1, r.2.1, [.discardTempCRnti, .contentionResolutionFailure, .flushHarqMsg3] ++ r.2.2)
    else (s, [], [])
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
  cases t <;> simp [raHandle, h]

end FiveGLean.TS38321
