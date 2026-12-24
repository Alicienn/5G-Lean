/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Bfr
import FiveGLean.TS38321.TimingAdvance
import FiveGLean.TS38321.DlSch

/-!
# TS 38.321 procedure tests

`#guard` runs for the executable models of clauses 5.1 to 5.17: RNTI formulas
and tables, a nominal contention-based 4-step Random Access, failure with
power ramping and the `preambleTransMax + 1` rule, contention resolution
mismatch, the 2-step type and its fallback, SCell Random Access, time
alignment expiry, DL HARQ new transmission and retransmission, BWP inactivity
expiry, SCell deactivation, beam failure counting, MAC reset and measurement
gaps.
-/

namespace FiveGLean.TS38321.Tests

open FiveGLean.Core FiveGLean.TS38321

/-! ## Formulas -/

#guard raRnti 0 0 0 0 == 1
#guard raRnti 13 79 7 1 == 17920
#guard raRnti 2 5 1 0 == 1 + 2 + 14 * 5 + 14 * 80
#guard msgbRnti 0 0 0 0 == 17921
#guard msgbRnti 13 79 7 1 == 35840
#guard backoffTableMs 0 == some 5
#guard backoffTableMs 13 == some 1920
#guard backoffTableMs 14 == none
#guard backoffFromBi 4 100 == some 4000
#guard backoffFromBi 4 50 == some 2000
#guard backoffFromBi 15 100 == none
#guard randomBackoff 4000 9999 == 1997
#guard randomBackoff 4000 120 == 120
#guard backoffTicks 4000 == 40
#guard receivedTargetPower (-100) 0 1 2 0 0 == -100
#guard receivedTargetPower (-100) 0 3 2 0 0 == -96
#guard receivedTargetPower (-100) (-3) 3 2 (-4) 2 == -101
#guard msgAReceivedTargetPower (-90) 3 2 4 == -83
#guard deltaPreambleLong 1 == some (-3)
#guard deltaPreambleShort "A2" 1 == some 8
#guard configuredHarqId 100 20 10 4 0 == 1
#guard configuredHarqId 100 20 10 4 8 == 9
-- periodicityExt = 1 at 30 kHz SCS is 0.5 ms: one assignment per slot.
#guard configuredHarqId 101 20 (1 / 2) 8 0 == 5

/-! ## Initialization -/

def cfgRa : RaConfig := { preambleTransMax := 2, powerRampingStep := 2, raResponseWindow := 10, raContentionResolutionTimer := 64 }

#guard (initVars cfgRa .other {}).raType == .fourStep
#guard (initVars cfgRa .other {}).preambleTransmissionCounter == 1
#guard (initVars cfgRa .other {}).transMax == 2
#guard (initVars cfgRa .other { bwpOnly2Step := true }).raType == .twoStep
#guard (initVars cfgRa (.pdcchOrder 5) { bwpOnly2Step := true }).raType == .fourStep
#guard (initVars cfgRa .other { sulConfigured := true, rsrpBelowSulThreshold := true, pcmaxSul := 20 }).carrier == .sul
#guard (initVars cfgRa .other { sulConfigured := true, rsrpBelowSulThreshold := true, pcmaxSul := 20 }).pcmax == 20
#guard initialRoType (.pdcchOrder 3) { rachOccasionIndicator := true } == .second
#guard initialRoType .other { sbfdConfigured := true, sbfdRoType := some true } == .second
#guard initialRoType .other {} == .first
-- A deactivated SCell: nothing is monitored for it, even by a monitoring scheduling cell.
#guard !scellMonitorsPdcchForScell { activated := false } true
#guard scellMonitorsPdcchForScell { activated := true } true
#guard scellInitiationAllowed (.pdcchOrder 0) == false
#guard scellInitiationAllowed (.pdcchOrder 7) == true
#guard scellInitiationAllowed (.ltmCandidatePdcchOrder false 7) == true
#guard scellInitiationAllowed (.ltmCandidatePdcchOrder false 0) == false
-- The ramping counter is kept only for an LTM re-transmission to the same cell.
#guard (initRampingCounter (.ltmCandidatePdcchOrder true 7) true
  { powerRampingCounter := 4 }).powerRampingCounter == 4
#guard (initRampingCounter (.ltmCandidatePdcchOrder true 7) false
  { powerRampingCounter := 4 }).powerRampingCounter == 1
#guard (initRampingCounter (.ltmCandidatePdcchOrder false 7) true
  { powerRampingCounter := 4 }).powerRampingCounter == 1
-- SDT beam failure recovery needs no UL grant for contention resolution.
#guard crDecideCRnti .sdtBfr { addressedToCRnti := true } == .success true
#guard selectDeltaPreamble (.long 2) == some (-6)
-- Prioritization: BFR first, then dedicated, then slicing/AI.
#guard ({ bfr := some { step := some 6 }, dedicated := some { step := some 4 } } : RaPrioSources).resolve
  true true == { step := some 6 }
#guard ({ slicing := some { step := some 1 }, accessIdentity := some { step := some 5 }, enableSlicing := false } : RaPrioSources).resolve false false == { step := some 5 }

/-! ## Machine helpers -/

def raM (cfg : RaConfig) := (raMachine cfg).toMachine .canonical

def ev (i : RaInput) : TInput RaInput := .input i

def facts1 : RaSelFacts :=
  { ssbAbove := some 1, preamble := 17, ccchInitiated := true, groupAPreambles := [17],
    groupBPreambles := [17], bfrPreambles := [(.ssb 3, 17)] }

def runRa (cfg : RaConfig) (is : List (TInput RaInput)) :=
  let m := raM cfg
  m.run m.init is

def hasOut (r : TState RaState RaTimer × List RaOutput) (o : RaOutput) : Bool := r.2.contains o

def isDone (r : TState RaState RaTimer × List RaOutput) (ok : Bool) : Bool :=
  r.1.st.phase == .done ok

/-! ## Nominal 4-step contention-based Random Access -/

def nominal : List (TInput RaInput) :=
  [ev (.initiate .other true {} facts1), ev .preambleTransmitted,
   ev (.rar { rapidMatches := true, tempCRnti := 0x1234, taCommand := 31 }),
   ev .msg3Transmitted,
   ev (.crPdcch { addressedToTempCRnti := true, macPduDecoded := true, hasContResIdCe := true, contResIdMatches := true })]

#guard isDone (runRa cfgRa nominal) true
#guard hasOut (runRa cfgRa nominal) (.processTimingAdvance 31)
#guard hasOut (runRa cfgRa nominal) (.setCRnti 0x1234)
#guard hasOut (runRa cfgRa nominal) .contentionResolutionSuccess
#guard hasOut (runRa cfgRa nominal) (.completed true)
#guard !hasOut (runRa cfgRa nominal) .raProblem
-- RA-RNTI is computed from the occasion: occasion (s,t,f) = (0,0,0), NUL.
#guard hasOut (runRa cfgRa (nominal.take 1))
  (.txPreamble 17 {} (some 1) (-100) (some 1))
-- No C-RNTI MAC CE with a CCCH SDU; temporary C-RNTI discarded at the end.
#guard !hasOut (runRa cfgRa nominal) .includeCRntiCe
#guard (runRa cfgRa nominal).1.st.v.tempCRnti == none
-- Contention resolution with an identity that does not match fails and a new
-- attempt starts after backoff.
def mismatch : List (TInput RaInput) :=
  (nominal.take 4) ++
  [ev (.crPdcch { addressedToTempCRnti := true, macPduDecoded := true, hasContResIdCe := true, contResIdMatches := false })]
#guard hasOut (runRa cfgRa mismatch) .contentionResolutionFailure
#guard !isDone (runRa cfgRa mismatch) true
#guard (runRa cfgRa mismatch).1.st.v.preambleTransmissionCounter == 2
#guard (runRa cfgRa mismatch).1.st.phase == .backoff
-- A PDCCH for the Temporary C-RNTI without a decoded PDU is ignored.
#guard !hasOut (runRa cfgRa (nominal.take 4 ++ [ev (.crPdcch { addressedToTempCRnti := true })]))
  .contentionResolutionFailure
-- Contention resolution timer expiry fails the resolution.
#guard hasOut (runRa cfgRa (nominal.take 4 ++ TimedMachine.ticks 64)) .contentionResolutionFailure

/-! ## Failure, power ramping and preambleTransMax + 1 -/

/-- One failed attempt: preamble sent, no RAR, window of 10 ms expires,
backoff of 0 ms expires on the next tick. -/
def failedAttempt : List (TInput RaInput) :=
  [ev .preambleTransmitted] ++ TimedMachine.ticks 10 ++ TimedMachine.ticks 1

def failRun (n : Nat) : List (TInput RaInput) :=
  [ev (.initiate .other true {} facts1)] ++ (List.replicate n failedAttempt).flatten

-- After one failure the counter is 2 and the second preamble is 2 dB higher.
#guard (runRa cfgRa (failRun 1)).1.st.v.preambleTransmissionCounter == 2
#guard (runRa cfgRa (failRun 1)).1.st.v.powerRampingCounter == 2
#guard hasOut (runRa cfgRa (failRun 1)) (.txPreamble 17 {} (some 1) (-98) (some 1))
#guard !hasOut (runRa cfgRa (failRun 1)) .raProblem

-- The contention-free criteria becoming met during the backoff time start the
-- selection at once, without waiting for the backoff to expire (clause 5.1.5).
def inBackoff : List (TInput RaInput) :=
  [ev (.initiate .other true {} facts1), ev .preambleTransmitted] ++ TimedMachine.ticks 10
#guard (runRa cfgRa inBackoff).1.st.phase == .backoff
#guard (runRa cfgRa (inBackoff ++ [ev (.facts facts1)])).1.st.phase == .backoff
#guard (runRa cfgRa (inBackoff ++
  [ev (.facts { facts1 with cfraCriteriaMet := true })])).1.st.phase == .preambleTx

-- The values of the selected set of Random Access resources stay in force for a
-- preamble sent after the backoff (clause 5.1.1).
def cfgSet : RaConfig :=
  { cfgRa with sets := [{ id := 1 }],
               setParams := [(1, { preambleReceivedTargetPower := some (-80) })] }
#guard hasOut (runRa cfgSet (failRun 0)) (.txPreamble 17 {} (some 1) (-80) (some 1))
#guard hasOut (runRa cfgSet (failRun 1)) (.txPreamble 17 {} (some 1) (-78) (some 1))
-- With preambleTransMax = 2 the problem is indicated when the counter reaches 3.
#guard hasOut (runRa cfgRa (failRun 2)) .raProblem
#guard (runRa cfgRa (failRun 2)).1.st.v.preambleTransmissionCounter == 3
#guard ((runRa cfgRa (failRun 2)).2.filter (· == RaOutput.raProblem)).length == 1
-- On the SpCell the procedure continues: it is not completed.
#guard !isDone (runRa cfgRa (failRun 2)) false
-- On an SCell (PDCCH order) the procedure ends unsuccessfully.
def scellRun (n : Nat) : List (TInput RaInput) :=
  [ev (.initiate (.pdcchOrder 9) false {} { facts1 with ccchInitiated := false })] ++
  (List.replicate n failedAttempt).flatten
#guard isDone (runRa cfgRa (scellRun 2)) false
#guard !hasOut (runRa cfgRa (scellRun 2)) .raProblem
-- An SCell may not start a procedure except by PDCCH order with index != 0.
#guard hasOut (runRa cfgRa [ev (.initiate .other false {} facts1)]) .rejected
-- SI request: the procedure ends unsuccessfully after the problem.
def siRun : List (TInput RaInput) :=
  [ev (.initiate .siRequest true { siResources := true } facts1)] ++
  (List.replicate 2 failedAttempt).flatten
#guard isDone (runRa cfgRa siRun) false
#guard hasOut (runRa cfgRa siRun) .raProblem
-- The random backoff never exceeds PREAMBLE_BACKOFF.
#guard (runRa cfgRa ([ev (.initiate .other true {} facts1), ev .preambleTransmitted,
  ev (.rar { backoffIndicator := some 4 })] ++ TimedMachine.ticks 10)).1.st.v.backoff == 4000

/-! ## Contention-free and RAR-only completion -/

#guard isDone (runRa cfgRa [ev (.initiate (.pdcchOrder 5) true {} { facts1 with ccchInitiated := false }),
  ev .preambleTransmitted, ev (.rar { rapidMatches := true, tempCRnti := 1, taCommand := 1 })]) true
#guard hasOut (runRa cfgRa [ev (.initiate .siRequest true { siResources := true } facts1),
  ev .preambleTransmitted, ev (.rar { rapidMatches := true, rapidOnly := true })]) .ackSiRequest
#guard hasOut (runRa cfgRa [ev (.initiate .sib1Request true { sib1Resources := true } facts1),
  ev .preambleTransmitted, ev (.rar { rapidMatches := true, rapidOnly := true })]) .ackSib1Request
-- A RAR with another RAPID is ignored; the window keeps running.
#guard (runRa cfgRa [ev (.initiate .other true {} facts1), ev .preambleTransmitted,
  ev (.rar { rapidMatches := false })]).1.st.phase == .awaitMsg2
-- Beam failure recovery with contention-free resources: PDCCH on the C-RNTI completes.
#guard isDone (runRa { cfgRa with bfrParams := some (4, -90, 5) }
  [ev (.initiate .spCellBfr true { bfrCfra4 := true }
      { facts1 with bfrCfraAvailable := true, bfrCandidate := some (.ssb 3), ccchInitiated := false }),
   ev .preambleTransmitted, ev (.bfrPdcch true)]) true
-- BFR parameters apply: power ramping step 4 and target power -90.
#guard hasOut (runRa { cfgRa with bfrParams := some (4, -90, 5) }
  [ev (.initiate .spCellBfr true { bfrCfra4 := true }
      { facts1 with bfrCfraAvailable := true, bfrCandidate := some (.ssb 3), ccchInitiated := false })])
  (.txPreamble 17 {} none (-90) (some 3))

/-! ## 2-step type -/

def facts2 : RaSelFacts :=
  { ssbAbove := some 2, preamble := 40, ccchInitiated := true, groupAPreambles := [40],
    groupBPreambles := [40] }
def init2 : RaInitFacts := { bwpOnly2Step := true }
def cfg2 : RaConfig := { cfgRa with msgATransMax := some 1, preambleTransMaxTwoStep := 5, msgAPreambleReceivedTargetPower := -90, msgAPowerRampingStep := 2 }

#guard (initVars cfg2 .other init2).transMax == 5
-- A second MSGA on the same SSB ramps the power (clause 5.1.3a), unless lower layers notified
-- the suspension of the ramping counter.
#guard (runRa { cfg2 with msgATransMax := none } ([ev (.initiate .other true init2 facts2),
    ev .preambleTransmitted] ++ TimedMachine.ticks 10 ++
    TimedMachine.ticks 1)).1.st.v.powerRampingCounter == 2
#guard (runRa { cfg2 with msgATransMax := none } ([ev (.initiate .other true init2 facts2),
    ev .preambleTransmitted, ev .suspendPowerRamping] ++ TimedMachine.ticks 10 ++
    TimedMachine.ticks 1)).1.st.v.powerRampingCounter == 1
#guard hasOut (runRa cfg2 [ev (.initiate .other true init2 facts2)])
  (.txMsgA 40 {} 1 17921 (-90) 0 (some 2))
-- successRAR with a matching identity completes the procedure.
#guard isDone (runRa cfg2 [ev (.initiate .other true init2 facts2), ev .preambleTransmitted,
  ev (.msgB { successRarPresent := true, successIdMatches := true, successCRnti := 77, successTaCommand := 5 })]) true
#guard hasOut (runRa cfg2 [ev (.initiate .other true init2 facts2), ev .preambleTransmitted,
  ev (.msgB { successRarPresent := true, successIdMatches := true, successCRnti := 77 })])
  (.setCRnti 77)
-- A successRAR whose identity does not match the CCCH SDU is not accepted.
#guard !isDone (runRa cfg2 [ev (.initiate .other true init2 facts2), ev .preambleTransmitted,
  ev (.msgB { successRarPresent := true, successIdMatches := false })]) true
-- fallbackRAR: Msg3 follows, with the temporary C-RNTI.
#guard (runRa cfg2 [ev (.initiate .other true init2 facts2), ev .preambleTransmitted,
  ev (.msgB { fallbackMatches := true, fallbackTempCRnti := 9 })]).1.st.phase == .awaitMsg3Tx
-- msgB-ResponseWindow expiry with msgA-TransMax = 1: counter 2 = msgA-TransMax + 1,
-- so the entity falls back to 4-step.
#guard hasOut (runRa cfg2 ([ev (.initiate .other true init2 facts2), ev .preambleTransmitted] ++
  TimedMachine.ticks 10)) .switchTo4Step
#guard (runRa cfg2 ([ev (.initiate .other true init2 facts2), ev .preambleTransmitted] ++
  TimedMachine.ticks 10)).1.st.v.raType == .fourStep
-- MSGB for the C-RNTI with a UL grant for a new transmission, timer running: success.
def cfgCrnti : RaConfig := cfg2
#guard isDone (runRa cfgCrnti [ev (.initiate .other true init2 { facts2 with ccchInitiated := false }),
  ev .preambleTransmitted, ev (.msgBCRnti { addressedToCRnti := true, ulGrantNewTx := true, tatRunning := true })]) true

/-! ## Time alignment (5.2) -/

def cfgTa : TaConfig := { isPtag := fun g => g == 0, otherTag := fun _ => none, tatValue := fun _ => 500 }
def taM := (taMachine cfgTa).toMachine .canonical
def taRun (is : List (TInput TaInput)) := taM.run taM.init is

#guard (taRun [.input (.tacMacCe 0 12)]).2.contains (.applyTimingAdvance 0 12)
#guard ((taRun [.input (.tacMacCe 0 12)]).1.timers.isRunning (.timeAlignmentTimer 0))
#guard ((taRun ([.input (.tacMacCe 0 12)] ++ TimedMachine.ticks 499)).1.timers.isRunning (.timeAlignmentTimer 0))
#guard !((taRun ([.input (.tacMacCe 0 12)] ++ TimedMachine.ticks 500)).1.timers.isRunning (.timeAlignmentTimer 0))
-- Expiry of the PTAG timer flushes all HARQ buffers and releases PUCCH/SRS.
#guard (taRun ([.input (.tacMacCe 0 12)] ++ TimedMachine.ticks 500)).2.contains .flushAllHarq
#guard (taRun ([.input (.tacMacCe 0 12)] ++ TimedMachine.ticks 500)).2.contains (.notifyRrcReleasePucch true)
#guard (taRun ([.input (.tacMacCe 0 12)] ++ TimedMachine.ticks 500)).2.contains .considerAllTatExpired
-- A command for a TAG without maintained NTA is not applied.
#guard (onTacMacCe cfgTa { ntaMaintained := fun _ => false } 1 3).2.2 == []
-- RAR command, contention-based: applied only if the timer is not running; later stopped if
-- contention resolution fails.
#guard (taRun [.input (.tacInRar 0 7 false)]).2.contains (.applyTimingAdvance 0 7)
#guard !((taRun [.input (.tacInRar 0 7 false), .input .contentionResolutionFailed]).1.timers.isRunning
  (.timeAlignmentTimer 0))
#guard !(taRun [.input (.tacMacCe 0 1), .input (.tacInRar 0 7 false)]).2.contains (.applyTimingAdvance 0 7)
#guard (taRun [.input (.tacMacCe 0 1), .input (.tacInRar 0 7 true)]).2.contains (.applyTimingAdvance 0 7)
-- Uplink transmission rule.
#guard ulAllowed (fun g => g == 0) [0] false false false
#guard !ulAllowed (fun _ => false) [0, 1] false false false
#guard ulAllowed (fun _ => false) [0] true false false
#guard ulAllowed (fun _ => false) [0] false false true

/-! ## DL HARQ (5.3) -/

def tb (ndi : Bool) (ok : Bool) : TbInfo := { ndi := some ndi, decodeOk := ok }

-- Very first reception: new transmission, decoded and delivered.
#guard (harqReceive {} (tb false true)).newTx
#guard (harqReceive {} (tb false true)).actions == [.attemptDecode, .deliverToDisassembly]
-- Same NDI: retransmission, combine; decoded the first time: delivered.
def p1 : DlHarqProc := (harqReceive {} (tb false false)).proc
#guard !(harqReceive p1 (tb false true)).newTx
#guard (harqReceive p1 (tb false true)).actions == [.combineAndDecode, .deliverToDisassembly]
#guard (harqReceive {} (tb false false)).actions == [.attemptDecode, .replaceSoftBuffer]
-- Toggled NDI: new transmission even if the previous one was decoded.
def p2 : DlHarqProc := (harqReceive {} (tb false true)).proc
#guard (harqReceive p2 (tb true true)).newTx
-- Same NDI after success: not delivered again.
#guard !(harqReceive p2 (tb false true)).newTx
#guard (harqReceive p2 (tb false true)).actions == []
-- Forced toggle (previous assignment was a configured one).
#guard (harqReceive p2 { tb false true with mode := .forcedToggled }).newTx
-- Temporary C-RNTI assignments do not update the previous NDI.
#guard (harqReceive p2 { tb true true with source := .tempCRnti }).proc.prevNdi == some false
-- Assignment handling.
#guard onDlAssignment { source := .cRnti, ndi := false, harqId := 3, prevSource := some .csRnti }
  == [.deliver 3 .forcedToggled]
#guard onDlAssignment { source := .cRnti, ndi := false, harqId := 3, ccchInitialOnProcess := true }
  == [.stopCgSdtRetransmissionTimer 3, .stopConfiguredGrantTimer 3, .deliver 3 .asReceived]
#guard onDlAssignment
    { source := .cRnti, ndi := false, harqId := 2, rachLessFirstPuschOnProcess := true }
  == [.stopCgRrcRetransmissionTimer 2, .deliver 2 .asReceived]
#guard onDlAssignment { source := .csRnti, ndi := true, harqId := 1 } == [.deliver 1 .forcedNotToggled]
#guard onDlAssignment { source := .csRnti, ndi := false, harqId := 1, spsDeactivation := true }
  == [.clearConfiguredAssignment, .ackSpsDeactivation]
#guard onDlAssignment { source := .csRnti, ndi := false, harqId := 1, spsActivation := true }
  == [.storeConfiguredAssignment]
#guard onConfiguredAssignment true true false 100 20 10 4 8
  == [.receiveTransportBlock, .deliver 9 .forcedToggled]
#guard onConfiguredAssignment true true true 100 20 10 4 8 == []
#guard onConfiguredAssignment true false false 100 20 10 4 8 == []
#guard onConfiguredAssignment false true false 100 20 10 4 8 == []
-- A first-in-schedule flag only counts for the matching process type.
#guard (harqReceive (harqReceive {} (tb false true)).proc
  { tb false true with isBroadcastProcess := true, firstInSiSchedule := true }).newTx
#guard !(harqReceive (harqReceive {} (tb false true)).proc
  { tb false true with firstInSiSchedule := true }).newTx
-- HARQ entity and flush.
#guard ((DlHarqEntity.create 4).receive 2 (tb false true)).2.isSome
#guard ((DlHarqEntity.create 4).receive 9 (tb false true)).2.isNone
#guard ((((DlHarqEntity.create 4).receive 2 (tb false true)).1.flush).receive 2 (tb false true)).2.map (·.newTx)
  == some true
-- Feedback.
#guard generateFeedback {}
#guard !generateFeedback { tempCRntiPendingCr := true }
#guard !generateFeedback { feedbackDisabled := true }
#guard generateFeedback
  { feedbackDisabled := true, spsActiveEnabling := true, firstAfterActivation := true }
#guard !generateFeedback { feedbackDisabled := true, firstAfterActivation := true }
#guard generateFeedback { mbsMulticast := true, feedbackDisabled := true }
#guard !generateFeedback { tatStopped := true }
#guard generateFeedback { tatStopped := true, cgSdtTatRunning := true }
#guard generateFeedback { tatStopped := true, twoTags := true }
#guard !generateFeedback { twoTags := true, tciTagTatStopped := true }
#guard !generateFeedback { mbsMulticast := true, nackOnly := true, dataDecoded := true }
#guard generateFeedback
  { mbsMulticast := true, nackOnly := true, dataDecoded := true, firstAfterInitialisation := true }
-- PCH, BCH, unknown LCIDs.
#guard pchReceive (some 7) true == [.attemptDecodePch 7, .deliverToUpperLayers]
#guard pchReceive (some 7) false == [.attemptDecodePch 7] && pchReceive none true == []
#guard bchReceive true == [.receiveAndAttemptDecodeBch, .deliverToUpperLayers]
#guard disassembleKeep [.ok, .reserved, .ok, .ok] == [true, false, false, false]
#guard disassembleKeep [.ok, .notConfigured, .ok] == [true, false, true]

/-! ## BWP (5.15) -/

def cfgBwp : BwpConfig := { defaultDl := some 1, initialDl := 0, inactivityTimer := some 100 }
def bwpM (c : BwpConfig) := (bwpMachine c).toMachine .canonical
def bwpRun (c : BwpConfig) (is : List (TInput BwpInput)) := (bwpM c).run (bwpM c).init is

-- Switch by PDCCH to BWP 2 starts the timer; expiry goes back to the default BWP 1.
#guard (bwpRun cfgBwp [.input (.pdcchSwitch 2 false false)]).1.st.activeDl == 2
#guard ((bwpRun cfgBwp [.input (.pdcchSwitch 2 false false)]).1.timers.isRunning .bwpInactivityTimer)
#guard (bwpRun cfgBwp ([.input (.pdcchSwitch 2 false false)] ++ TimedMachine.ticks 100)).1.st.activeDl == 1
-- Activity restarts the timer.
#guard (bwpRun cfgBwp ([.input (.pdcchSwitch 2 false false)] ++ TimedMachine.ticks 60 ++
  [.input (.activity .pdcchAssignmentOrGrant false)] ++ TimedMachine.ticks 60)).1.st.activeDl == 2
-- Without default, the initial BWP.
#guard (bwpRun { cfgBwp with defaultDl := none } ([.input (.pdcchSwitch 2 false false)] ++
  TimedMachine.ticks 100)).1.st.activeDl == 0
-- During RA a PDCCH switch is ignored (implementation choice) or stops the RA.
#guard (bwpRun cfgBwp [.input (.raInitiated true), .input (.pdcchSwitch 2 false false)]).1.st.activeDl == 0
#guard (bwpRun cfgBwp [.input (.raInitiated true), .input (.pdcchSwitch 2 false true)]).2.contains .stopRandomAccess
-- RA on a UL BWP without PRACH goes to the initial BWPs.
#guard (bwpRun { cfgBwp with initialUl := 0 } [.input (.rrcSwitch 2 2), .input (.raInitiated false)]).1.st.activeUl == 0
#guard !(bwpBehavior .dormant true true true).pdcch
#guard (bwpBehavior .active true true true).dlSch
#guard sulSwitchGrantHandling true true == .ignoreUlGrant
#guard sulSwitchGrantHandling false true == .processUlGrant

/-! ## SCell activation (5.9) -/

def cfgSc : ScellConfig := { deactivationTimer := some 80 }
def scM := (scellMachine cfgSc).toMachine .canonical
def scRun (is : List (TInput ScellInput)) := scM.run scM.init is

#guard (scRun [.input (.macCe true false false)]).1.st.activated
#guard ((scRun [.input (.macCe true false false)]).1.timers.isRunning .sCellDeactivationTimer)
#guard (scRun [.input (.macCe true false false)]).2.contains .triggerPhr
#guard !(scRun ([.input (.macCe true false false)] ++ TimedMachine.ticks 80)).1.st.activated
#guard (scRun ([.input (.macCe true false false)] ++ TimedMachine.ticks 80)).2.contains .flushHarq
-- Activity restarts the timer.
#guard (scRun ([.input (.macCe true false false)] ++ TimedMachine.ticks 50 ++ [.input .pdcchIndicatesGrantOrAssignment] ++
  TimedMachine.ticks 50)).1.st.activated
#guard !(scRun [.input (.macCe true false false), .input (.macCe false false false)]).1.st.activated
#guard !(scRun [.input (.macCe true false false), .input .scgDeactivated]).1.st.activated
#guard (scRun [.input (.macCe true false false), .input (.macCe false false false)]).2.contains .abortRandomAccess

/-! ## Beam failure (5.17) -/

def cfgBf : BfrConfig := { beamFailureInstanceMaxCount := 3, beamFailureDetectionTimer := 10 }
def bfM (c : BfrConfig) := (bfrMachine c).toMachine .canonical
def bfRun (c : BfrConfig) (is : List (TInput BfrInput)) := (bfM c).run (bfM c).init is
def bfi : TInput BfrInput := .input (.beamFailureInstance 0)

#guard !(bfRun cfgBf [bfi, bfi]).2.contains (.initiateRandomAccess false)
#guard (bfRun cfgBf [bfi, bfi, bfi]).2.contains (.initiateRandomAccess false)
-- The timer clears the count.
#guard !(bfRun cfgBf ([bfi, bfi] ++ TimedMachine.ticks 10 ++ [bfi])).2.contains (.initiateRandomAccess false)
#guard (bfRun { cfgBf with kind := .scell } [bfi, bfi, bfi]).2.contains (.triggerBfr 0)
#guard (bfRun { cfgBf with kind := .pscellWithDeactivatedScg } [bfi, bfi, bfi, bfi]).2.contains
  .indicatePscellBeamFailure
#guard ((bfRun { cfgBf with kind := .pscellWithDeactivatedScg } [bfi, bfi, bfi, bfi]).2.filter
  (· == BfrOutput.indicatePscellBeamFailure)).length == 1
#guard (bfRun cfgBf [bfi, bfi, bfi, .input .raSuccess]).1.st.u0.counter == 0
-- Two BFD-RS sets: RA only when both sets are triggered.
def cfgBf2 : BfrConfig := { cfgBf with twoSets := true, beamFailureInstanceMaxCount := 1 }
#guard !(bfRun cfgBf2 [.input (.beamFailureInstance 0)]).2.contains (.initiateRandomAccess true)
#guard (bfRun cfgBf2 [.input (.beamFailureInstance 0), .input (.beamFailureInstance 1)]).2.contains
  (.initiateRandomAccess true)
#guard bfrCeDecision false true true true [] == [.bfrCe]
#guard bfrCeDecision false true false true [] == [.truncatedBfrCe]
#guard bfrCeDecision false false false false
    [{ kind := .scell, triggered0 := true, evalCompleted := true, id := 3 },
     { kind := .scell, triggered0 := true, id := 4 }] == [.triggerSrScell [3]]
#guard bfrCeDecision true false false false
    [{ kind := .spCell, triggered1 := true, evalCompleted := true, twoSets := true }] ==
  [.triggerSrBfdSets [(0, 1)], .triggerSrScell []]
#guard bfrCeDecision true true true true [] == [.enhancedBfrCe]

/-! ## Reset, reconfiguration, gaps, duplication -/

#guard (resetActions .other).contains .stopRandomAccess
#guard (resetActions .other).contains .flushMsg3Buffer
#guard (resetActions .rrcResumeOrSetup) ==
  [.stopMbsMulticastDrxTimers, .flushMbsMulticastSoftBuffers, .nextTbIsFirstForMbsMulticast]
#guard !(resetActions (.scgDeactivation true)).contains .resetBfiCounters
#guard (resetActions (.scgDeactivation false)).contains .resetBfiCounters
#guard !(resetActions (.scgDeactivation false)).contains .initBjZero
#guard reconfEffect (.addScell 3) == .initializeHarqEntity 3
#guard reconfEffect .timerValue == .applyAtNextStart
#guard dupIndicate (.dupRlcCe 1 [2] false) == .rlcDuplication 1 [2] false
#guard !(gapBehavior true false {}).pdcch
#guard (gapBehavior true false { raResponseWindow := true }).pdcch
#guard (gapBehavior true false { raContentionResolutionTimer := true }).pdcch
#guard (gapBehavior true false { msgBResponseWindow := true }).dlSch
#guard (gapBehavior true false { rachLessLtmSwitch := true }).pdcch
#guard (gapBehavior true false { rachLessHandover := true }).pdcch
#guard (gapBehavior true true {}).ulSch && !(gapBehavior true false {}).ulSch
#guard (gapBehavior false false {}).pdcch

/-! ## Review fixes (RA) -/

-- SI / SIB1 request without provided resources: contention-based preamble with Msg3.
#guard (select4 cfgRa (initVars cfgRa .siRequest {}) .siRequest
  { facts1 with siResources := true }).kind == .siRequest
#guard (select4 cfgRa (initVars cfgRa .siRequest {}) .siRequest facts1).kind.isContentionBased
#guard (select4 cfgRa (initVars cfgRa .sib1Request {}) .sib1Request
  { facts1 with sib1Resources := true }).kind == .sib1Request
#guard (select4 cfgRa (initVars cfgRa .sib1Request {}) .sib1Request facts1).kind.isContentionBased
-- Through the machine: a RAR leads to Msg3 (no completion) when no SI resources were provided.
#guard (runRa cfgRa [ev (.initiate .siRequest true {} facts1), ev .preambleTransmitted,
  ev (.rar { rapidMatches := true, tempCRnti := 5 })]).1.st.phase == .awaitMsg3Tx
#guard isDone (runRa cfgRa [ev (.initiate .siRequest true { siResources := true } facts1),
  ev .preambleTransmitted, ev (.rar { rapidMatches := true, tempCRnti := 5 })]) true
-- LTM: dedicated resources are not used when the LTM exclusion applies.
#guard (select4 cfgRa {} .other { facts1 with dedicatedSsb := some 4 }).kind == .dedicatedSsb
#guard (select4 cfgRa {} .other
  { facts1 with dedicatedSsb := some 4, ltmExcludesDedicated := true }).kind.isContentionBased
-- The preamble is the `ra-PreambleIndex` of the selected resource; a CSI-RS candidate without one
-- takes that of the quasi-colocated SSB; a contention-based one is drawn from the selected group.
def factsIdx : RaSelFacts :=
  { facts1 with
    dedicatedPreambles := [(.ssb 4, 9), (.csiRs 4, 11)]
    qclSsb := 6
    bfrPreambles := [(.ssb 6, 21), (.csiRs 2, 22)]
    groupAPreambles := [30, 31, 32]
    groupBPreambles := [40, 41] }
#guard (select4DedSsb 4 factsIdx).preamble == 9 && (select4DedCsi 4 factsIdx).preamble == 11
#guard (select4Bfr (.csiRs 2) factsIdx).preamble == 22
#guard (select4Bfr (.csiRs 5) factsIdx).preamble == 21
#guard (select4Bfr (.csiRs 5) factsIdx).ssb == some 6
#guard (List.range 6).map (fun d => drawCbPreamble .a { factsIdx with preambleDraw := d })
  == [30, 31, 32, 30, 31, 32]
#guard drawCbPreamble .b { factsIdx with preambleDraw := 3 } == 41
-- RO_TYPE: contention-free 2-step resources count as provided resources.
#guard initialRoType .reconfWithSync { sbfdConfigured := true, sbfdRoType := some true } == .second
#guard initialRoType .reconfWithSync
  { sbfdConfigured := true, sbfdRoType := some true, reconfCfra2 := true } == .first
-- Msg3 is stored only for the first successfully received RAR.
def rarState (first : Bool) : RaState :=
  { phase := .awaitMsg2, facts := facts1, firstRarDone := !first,
    sel := some { kind := .contentionBased .a, preamble := 17, ssb := some 1 } }
#guard (onRar cfgRa (rarState true) { rapidMatches := true }).2.2.contains .storeMsg3Buffer
#guard !(onRar cfgRa (rarState false) { rapidMatches := true }).2.2.contains .storeMsg3Buffer
-- preambleReceivedTargetPower indicated to lower layers with the RAR.
#guard (onRar cfgRa (rarState true) { rapidMatches := true }).2.2.contains (.indicateTargetPower (-100))
def cfgSbfd : RaConfig :=
  { cfgRa with sbfdSingle := some (some (-95)), preambleReceivedTargetPower := -100 }
#guard indicatedTargetPower4 cfgSbfd {} true == -95
#guard indicatedTargetPower4 cfgSbfd {} false == -100
#guard indicatedTargetPower4 { cfgSbfd with sbfdSingle := some none } {} true == -100
#guard indicatedTargetPower4 { cfgRa with sbfdDual := some (-90) } {} true == -90
#guard indicatedTargetPower4 { cfgRa with sbfdDual := some (-90) } {} false == -100
#guard indicatedTargetPower4 cfgRa { bfrTargetPower := some (-88) } false == -88
-- `ra-Prioritization` of `rach-ConfigDedicated` applies to reconfiguration with sync (DAPS
-- handover included) and SCG activation, not to recovery with an LTM candidate configuration.
def cfgDedPrio : RaConfig := { cfgRa with prio4 := { dedicated := some { step := some 6 } } }
#guard (initVars cfgDedPrio .reconfWithSync {}).powerRampingStep == 6
#guard (initVars cfgDedPrio .dapsHandover {}).powerRampingStep == 6
#guard (initVars cfgDedPrio .scgActivation {}).powerRampingStep == 6
#guard (initVars cfgDedPrio .reconfWithSync { ltmRecovery := true }).powerRampingStep == 2
#guard (initVars cfgRa .dapsHandover { reconfCfra4 := true, bwpOnly2Step := true }).raType ==
  .fourStep
-- The dual SBFD target power applies when the single configuration has no value of its own.
#guard targetPower4 { cfgRa with sbfdSingle := some none, sbfdDual := some (-90) }
  { roType := .second } == -90
#guard (onRar cfgSbfd (rarState true) { rapidMatches := true, ulGrantInSbfd := true }).2.2.contains
  (.indicateTargetPower (-95))
#guard (onMsgB cfg2 { phase := .awaitMsgB, facts := facts2 } { fallbackMatches := true }).2.2.contains
  (.indicateTargetPower (-90))
#guard indicatedTargetPower2 cfg2 == -90
-- Target power precedence: second-RO SBFD value before the beam failure recovery one.
#guard targetPower4 { cfgRa with bfrParams := some (4, -88, 5), sbfdDual := some (-90) }
  { roType := .second, bfrTargetPower := some (-88) } == -90
#guard targetPower4 { cfgRa with bfrParams := some (4, -88, 5), sbfdDual := some (-90) }
  { roType := .first, bfrTargetPower := some (-88) } == -88
-- SIB1 request uses the ra-ResponseWindow of RACH-ConfigSIB1.
#guard ((runRa { cfgRa with raResponseWindow := 10, raResponseWindowSib1 := 3 }
  [ev (.initiate .sib1Request true { sib1Resources := true } facts1), ev .preambleTransmitted])).1.timers.isRunning
  .raResponseWindow
#guard !(runRa { cfgRa with raResponseWindow := 10, raResponseWindowSib1 := 3 }
  ([ev (.initiate .sib1Request true { sib1Resources := true } facts1), ev .preambleTransmitted] ++
    TimedMachine.ticks 3)).1.timers.isRunning .raResponseWindow
-- Fall back from 2-step to 4-step restarts the beam failure recovery timer of an SpCell BFR.
#guard (fallbackTo4Step { cfg2 with bfrParams := some (4, -90, 5), beamFailureRecoveryTimer := some 50 }
  { phase := .awaitMsgB, trig := .spCellBfr, facts := facts2,
    v := { raType := .twoStep, msgATransMaxApplied := some 1 } }).2.2.contains .startBeamFailureRecoveryTimer
#guard !(fallbackTo4Step cfg2
  { phase := .awaitMsgB, trig := .other, facts := facts2,
    v := { raType := .twoStep, msgATransMaxApplied := some 1 } }).2.2.contains .startBeamFailureRecoveryTimer

/-! ## Review fixes (procedures) -/

-- Absolute Timing Advance Command: two TAGs apply the command and start the PTAG timer only.
def cfgTa2 : TaConfig :=
  { cfgTa with otherTag := fun g => if g == 0 then some 1 else if g == 1 then some 0 else none }
#guard (onAbsoluteTac cfgTa2 { cgSdtOngoing := true } 0 9).2.1 == [tatStart cfgTa2 0]
#guard (onAbsoluteTac cfgTa2 { cgSdtOngoing := true } 0 9).2.2 == [.applyTimingAdvance 0 9]
-- Single TAG: CG-SDT timer instead of the timeAlignmentTimer; no NTA-maintained condition.
#guard (onAbsoluteTac cfgTa { cgSdtOngoing := true } 0 9).2.1 ==
  [.start .cgSdtTimeAlignmentTimer cfgTa.cgSdtValue]
#guard (onAbsoluteTac cfgTa { ntaMaintained := fun _ => false } 0 9).2.2 == [.applyTimingAdvance 0 9]
#guard !((onAbsoluteTac cfgTa { ntaMaintained := fun _ => false } 0 9).1.ntaMaintained 0)
-- The NTA restore on contention resolution failure is for cells without two TAGs only.
def taM2 := (taMachine cfgTa2).toMachine .canonical
def taRun2 (is : List (TInput TaInput)) := taM2.run taM2.init is
#guard (taRun [.input (.setCgSdtOngoing true), .input (.tacInRar 0 7 false),
  .input .contentionResolutionFailed]).2.contains (.restoreNtaBeforeCommand 0)
#guard !(taRun2 [.input (.setCgSdtOngoing true), .input (.tacInRar 0 7 false),
  .input .contentionResolutionFailed]).2.contains (.restoreNtaBeforeCommand 0)
#guard !(taRun2 [.input (.tacInRar 0 7 false), .input .contentionResolutionFailed]).1.timers.isRunning
  (.timeAlignmentTimer 0)
-- Stopping the timer after the SI HARQ feedback is for cells without two TAGs only.
#guard !(taRun [.input (.tacInRar 0 7 false), .input .contentionResolutionSiHarqSent]).1.timers.isRunning
  (.timeAlignmentTimer 0)
#guard (taRun2 [.input (.tacInRar 0 7 false), .input .contentionResolutionSiHarqSent]).1.timers.isRunning
  (.timeAlignmentTimer 0)
-- rach-LessHO: the PTAG is the TAG flagged as PTAG; NTA maintained is not forced.
#guard (taRun [.input (.rachLessHandover 44)]).2.contains (.setNta 0 44)
def taM3 := (taMachine { cfgTa with isPtag := fun g => g == 2 }).toMachine .canonical
#guard (taM3.run taM3.init [.input (.rachLessHandover 44)]).2.contains (.setNta 2 44)
-- After the RACH-less CLTM switch falls back to RACH, the flag is cleared.
#guard !((onTatExpiry cfgTa { timers := ⟨fun _ => none⟩, now := 0 } { rachLessCltmSwitch := true } 0).1.rachLessCltmSwitch)

-- SCell: grants and PHR on every activation while the active DL BWP is not dormant.
def scAct (s : ScellState) (macCe : Bool := true) : ScellStep :=
  activate cfgSc s (!s.activated) false macCe
#guard (scAct { activated := true }).2.2.contains .triggerPhr
#guard (scAct { activated := true }).2.2.contains .reinitSuspendedCgType1
#guard !(scAct { activated := true, dlDormant := true }).2.2.contains .triggerPhr
#guard !(activate { cfgSc with firstBwpDormant := true } {} true false true).2.2.contains .triggerPhr
-- Activation indication to upper layers only for a MAC CE.
#guard (activate cfgSc { fastReporting := true } true false true).2.2.contains .indicateActivationToUpperLayers
#guard !(activate cfgSc { fastReporting := true } true false false).2.2.contains .indicateActivationToUpperLayers
#guard !(scRun [.input (.fastActivationReporting true), .input .configuredActivated]).2.contains
  .indicateActivationToUpperLayers
#guard (scRun [.input (.fastActivationReporting true), .input (.macCe true false false)]).2.contains
  .indicateActivationToUpperLayers

-- BWP: entering the dormant BWP and deactivating a BWP have real effects.
def cfgBwpD : BwpConfig := { cfgBwp with dormant := some 3 }
#guard (bwpRun cfgBwpD [.input (.pdcchSwitch 3 false false)]).2.contains
  (.clearConfiguredAssignmentAndType2Grant none)
#guard (bwpRun cfgBwpD [.input (.pdcchSwitch 3 false false)]).2.contains (.suspendCgType1 none)
-- ... and the inactivity timer is stopped, not left running.
#guard !(bwpRun cfgBwpD [.input (.pdcchSwitch 2 false false), .input (.pdcchSwitch 3 false false)]).1.timers.isRunning
  .bwpInactivityTimer
#guard (bwpRun cfgBwpD [.input (.pdcchSwitch 2 false false)]).1.timers.isRunning .bwpInactivityTimer
-- Leaving a BWP deactivates it.
#guard (bwpRun cfgBwpD [.input (.pdcchSwitch 2 false false)]).2.contains
  (.clearConfiguredAssignmentAndType2Grant (some 0))
#guard (bwpRun cfgBwpD [.input (.pdcchSwitch 2 false false)]).2.contains (.suspendCgType1 (some 0))
#guard !(bwpRun cfgBwpD [.input (.pdcchSwitch 2 false false)]).2.contains (.suspendCgType1 none)
-- First active DL BWP dormant at SCell activation.
#guard (bwpRun cfgBwpD [.input (.cellActivated 3 0 true)]).2.contains (.suspendCgType1 none)
-- RRC switch to the dormant BWP stops the timer; no restart otherwise.
#guard !(bwpRun cfgBwpD [.input (.pdcchSwitch 2 false false), .input (.rrcSwitch 3 0)]).1.timers.isRunning
  .bwpInactivityTimer
#guard !(bwpRun cfgBwpD [.input (.rrcSwitch 2 0)]).1.timers.isRunning .bwpInactivityTimer
-- CSI on a dormant BWP: everything but aperiodic and mode-A UE-initiated CSI.
#guard (bwpBehavior .dormant true true true).csi && !(bwpBehavior .dormant true true true).csiAperiodic
#guard (bwpBehavior .active true true true).csi && (bwpBehavior .active true true true).csiAperiodic
#guard !(bwpBehavior .inactive true true true).csi

-- Measurement gap: CSI only for the LTM / reconfiguration with sync MSGA payload exception.
#guard !(gapBehavior true false {}).csi
#guard (gapBehavior true false {} true).csi
#guard !(gapBehavior true false {} true).srs
-- Reset: sidelink grants are cleared between the two groups of cancellations.
#guard (resetActions .other).idxOf .clearConfiguredSidelinkGrants >
  (resetActions .other).idxOf (.cancel .configuredSidelinkGrantConfirmation)
#guard (resetActions .other).idxOf .clearConfiguredSidelinkGrants <
  (resetActions .other).idxOf (.cancel .desiredGuardSymbolQuery)
#guard !(resetActions .other).contains .setSidelinkNdiZero
#guard (resetActions .other true).contains .setSidelinkNdiZero

-- Beam failure of the PSCell can be indicated again after BFD-RS reconfiguration or SCG deactivation.
def cfgPs : BfrConfig := { cfgBf with kind := .pscellWithDeactivatedScg }
#guard ((bfRun cfgPs ([bfi, bfi, bfi, .input (.reconfigured 0 true), bfi, bfi, bfi])).2.filter
  (· == BfrOutput.indicatePscellBeamFailure)).length == 2
#guard ((bfRun cfgPs ([bfi, bfi, bfi, .input .scgDeactivated, bfi, bfi, bfi])).2.filter
  (· == BfrOutput.indicatePscellBeamFailure)).length == 2
-- A reconfiguration without BFD-RS change does not re-arm the indication.
#guard ((bfRun cfgPs ([bfi, bfi, bfi, .input (.reconfigured 0), bfi, bfi, bfi])).2.filter
  (· == BfrOutput.indicatePscellBeamFailure)).length == 1
-- The reconfiguration only resets the counter (no timer command).
#guard (bfRun cfgBf [bfi, .input (.reconfigured 0)]).1.timers.isRunning (.beamFailureDetectionTimer 0)

/-! ## Second pass: repetition, resource sets, LTM, CLTM, restrictions -/

-- Msg3 repetition: below the threshold with both kinds of sets, or only sets with it.
#guard msg3RepApplicable { rsrp := -110, msg3Both := true, rsrpThresholdMsg3 := some (-100) }
#guard !msg3RepApplicable { rsrp := -90, msg3Both := true, rsrpThresholdMsg3 := some (-100) }
#guard msg3RepApplicable { msg3Only := true }
-- Msg1 repetition: the number of the LTM Cell Switch Command MAC CE, then the thresholds.
#guard (msg1RepDecision { ltmCeCfra := true, ltmCeRepNum := 4 } .first).numbers == [4]
def repF1 : RepFacts :=
  { msg1Mixed := true, rsrp := -120, bwpRepNumbers := [2, 4, 8],
    rsrpThr := { n4 := some (-110), n2 := some (-100) } }
def repF2 : RepFacts :=
  { msg1Mixed := true, rsrp := -80, bwpRepNumbers := [2, 4, 8], rsrpThr := { n4 := some (-110) } }
#guard (msg1RepDecision repF1 .first).numbers == [4, 2]
#guard !(msg1RepDecision repF2 .first).applicable
-- RO type switching only without contention-free resources and at preambleTransMaxRO-Type + 1.
def setFirst : RaSet := { id := 1, featureCombination := some 0, roTypes := [.first] }
def setSecond : RaSet := { id := 2, featureCombination := some 0, roTypes := [.second] }
#guard (roSwitch (some 2) 3 .first false setFirst [setFirst, setSecond] false).map (·.newRo) == some .second
#guard (roSwitch (some 2) 2 .first false setFirst [setFirst, setSecond] false).isNone
#guard (roSwitch (some 2) 3 .first true setFirst [setFirst, setSecond] false).isNone
-- NTN: the contention resolution timer starts after the round trip time.
#guard (crTimerStartPlan false true).delayMs 20 == 20
#guard (crTimerStartPlan false false).delayMs 20 == 0
#guard (crTimerStartPlan true false).afterAllRepetitions
-- A PDCCH order for an LTM candidate cell completes the procedure after the preamble.
#guard isDone (runRa cfgRa [ev (.initiate (.ltmCandidatePdcchOrder false 5) false {} facts1)]) true
-- DAPS handover and LTM cell switch completion are indicated to the upper layers.
#guard (complete { trig := .dapsHandover } true).2.2.contains .dapsHandoverSuccess
#guard (complete { trig := .ltmCellSwitch } true).2.2.contains .ltmCellSwitchSuccess
#guard !(complete { trig := .ltmCellSwitch } false).2.2.contains .ltmCellSwitchSuccess
-- eRedCap UE: a PDSCH that is too wide fails the contention resolution.
#guard crDecide .other false true { addressedToTempCRnti := true, pdschTooWide := true } == .failure
-- fallbackRAR: the window stop is a choice.
#guard cfgRa.stopMsgBWindowOnFallback

-- LTM cell switch: TA applied unless FFF; with FFF only when measured.
#guard (taRun [.input (.ltmCellSwitchCe 5 false false)]).2.contains (.applyTimingAdvance 0 5)
#guard (taRun [.input (.ltmCellSwitchCe 0xFFF true true)]).2.contains (.applyMeasuredTimingAdvance 0)
#guard (taRun [.input (.ltmCellSwitchCe 0xFFF true false)]).2 == []
-- CLTM candidate cell: the stored TA value is applied with the remaining time of the timer.
#guard (taRun [.input (.ltmCandidateTac 3 false false 9), .input (.cltmSwitchTriggered 3 false false false)]).2.contains
  (.applyStoredTimingAdvance 0 9)
#guard (taRun [.input (.ltmCandidateTac 3 false false 9), .input (.cltmSwitchTriggered 3 false false false)]).1.timers.isRunning
  (.timeAlignmentTimer 0)
#guard !(taRun [.input (.cltmSwitchTriggered 3 false false false)]).1.timers.isRunning (.timeAlignmentTimer 0)
#guard (taRun [.input (.cltmSwitchTriggered 3 false false true)]).2.contains (.applyMeasuredTimingAdvance 0)
#guard !(taRun [.input (.ltmCandidateTac 3 false false 9), .input (.cltmConfigReleased 3)]).1.timers.isRunning
  (.ltmTimeAlignmentTimer 3 false)
#guard (onCltmTwoTagStored { otherTag := fun _ => some 1 } {} 0 3 true 5).2.2 ==
  [.applyStoredTimingAdvance 1 0]
#guard (onCltmTwoTagStored { otherTag := fun _ => some 1 } {} 0 3 false 5).2.2 ==
  [.applyStoredTimingAdvance 0 0]
-- Uplink restrictions.
#guard !ulAllowedAnyCell [false] false false false true
#guard ulAllowedAnyCell [false] false false true true
#guard !ulAllowedAnyCell [false] false false true false
#guard !ulAllowedCgSdt true false false false false
#guard !ulAllowedByTci [true, false] false
#guard !ueInitiatedReportIndicationAllowed true false
#guard ueInitiatedReportIndicationAllowed false false

-- Broadcast assignments: reading is a choice.
#guard onBroadcastAssignment .bcch true (some .siRnti) 1 2 == [.dedicatedBroadcastHarq 1 2]
#guard onBroadcastAssignment .bcch false (some .siRnti) 1 2 == []
#guard onBroadcastAssignment .bcch true (some .mcchRnti) 1 2 == []
#guard onBroadcastAssignment .mtch true (some .gRntiBroadcastMtch) 1 2 == [.presenceAndHarqInfo 1]
-- SL-SCH disassembly: unicast reserved LCID drops the rest; broadcast drops one subPDU.
#guard slDisassembleKeep true [.ok, .reserved, .ok] == [true, false, false]
#guard slDisassembleKeep false [.ok, .reserved, .ok] == [true, false, true]
#guard slDisassembleKeep false [.notConfigured, .ok] == [false, true]
-- BWP: RedCap idle random access, dormant CSI logging, configuration.
#guard redCapIdleRaBwps 0 0 (some 1) (some 1) false false false false == some (1, 1)
#guard redCapIdleRaBwps 0 0 (some 1) (some 1) false true true true == some (1, 0)
-- An SI request with explicit resources on a normal uplink carrier stays on the RedCap BWP.
#guard redCapIdleRaBwps 0 0 (some 1) (some 1) false true true false == some (1, 1)
#guard redCapIdleRaBwps 0 0 none none true false false false == none
#guard (bwpBehavior .active true true true true true).csiLogging
#guard !(bwpBehavior .dormant true true true true true).csiLogging
#guard uiReportIndications true [true, true] == []
#guard uiReportIndications false [true, true] == [.uiReportIndicationOnPucch]
#guard uiReportIndications true [true, false] == [.uiReportIndicationOnPucch]
#guard ({ bwps := [0, 1], dormant := some 1, isSpCell := false } : BwpConfig).wellFormed 4
#guard !({ bwps := [0, 1], dormant := some 1 } : BwpConfig).wellFormed 4
#guard !({ bwps := [0, 1], dormant := some 2, isSpCell := false } : BwpConfig).wellFormed 4
-- SCell CSI logging and sidelink reset.
#guard (activate { csiLogging := true } {} true false false).2.2.contains .csiLogging
#guard !(activate {} {} true false false).2.2.contains .csiLogging
#guard (slResetActions 7).length == 12
#guard (slResetActions 7).all (·.conn == 7)
-- A scheduling request associated with connections 7 and 8 is not cancelled by the reset
-- of connection 7 ("only associated to"), a CSI reporting associated with both is.
#guard !({ action := .cancelSchedulingRequest, conn := 7 } : SlResetStep).applies [7, 8]
#guard ({ action := .cancelSchedulingRequest, conn := 7 } : SlResetStep).applies [7]
#guard ({ action := .cancelSlCsiReporting, conn := 7 } : SlResetStep).applies [7, 8]
#guard !({ action := .cancelSlCsiReporting, conn := 7 } : SlResetStep).applies [8]
-- Unconfigured BFR ignores beam failure instances.
#guard (bfRun { cfgBf with configured := false } [.input (.beamFailureInstance 0)]).2 == []

/-! ## Pass 2 fixes: occasions, MSGA grant, windows, switching, demultiplexing -/

-- The occasion is the next available one permitted by the restrictions (F2).
def occA : PrachOcc :=
  { time := 5, ssb := some 1, ra := { sId := 2, tId := 3 }, index := 1, cluster := 1 }
def occB : PrachOcc := { time := 3, ssb := some 1, ra := { sId := 1, tId := 1 }, index := 2 }
def occC : PrachOcc := { time := 1, ssb := some 9, ra := { sId := 9, tId := 9 }, index := 1 }
def occs1 : OccFacts := { occasions := [occA, occB, occC], now := 2 }

-- Earliest occasion of SSB 1 not before `now`: occB (RA-RNTI of s=1, t=1).
#guard hasOut (runRa cfgRa [ev (.initiate .other true {} facts1 occs1)])
  (.txPreamble 17 { sId := 1, tId := 1 } (some 16) (-100) (some 1))
-- A mask index 1 allows only the occasion with index 1: occA.
#guard hasOut (runRa cfgRa [ev (.initiate .other true {} facts1
    { occs1 with mask := some (.raSsbOccasionMaskIndex, 1) })])
  (.txPreamble 17 { sId := 2, tId := 3 } (some (raRnti 2 3 0 0)) (-100) (some 1))
-- Without an available occasion nothing is sent; new occasions restart the selection.
#guard (runRa cfgRa [ev (.initiate .other true {} facts1 { occasions := [occC], now := 2 })]).1.st.phase
  == .awaitOccasion
#guard !(runRa cfgRa [ev (.initiate .other true {} facts1 { occasions := [occC], now := 2 })]).2.any
  (fun | .txPreamble .. => true | _ => false)
#guard hasOut (runRa cfgRa [ev (.initiate .other true {} facts1 { occasions := [occC], now := 2 }),
    ev (.occasions occs1)])
  (.txPreamble 17 { sId := 1, tId := 1 } (some 16) (-100) (some 1))
-- Occasions of `rach-ConfigAdapt` are not candidates for an SI request, are for other triggers.
def occAdapt : PrachOcc := { occB with adapt := true }
#guard (chooseOccasion .siRequest .first {} none (some 1) none
    { occasions := [occAdapt], now := 2 }).isNone
#guard (chooseOccasion .other .first {} none (some 1) none
    { occasions := [occAdapt], now := 2 }).isSome
-- ... and not for a set with Msg1 repetition when Msg1 repetition applies.
#guard (chooseOccasion .other .first { applicable := true } none (some 1) none
    { occasions := [{ occAdapt with repSet := true }], now := 2 }).isNone
-- DAPS handover is a reconfiguration with sync (F7).
#guard !adaptOccasionsApplicable .dapsHandover false false occAdapt
-- A set of occasions for the repetition number of the selected set (F2).
def repSet4 : RaSet := { id := 1, msg1Repetitions := true, msg1RepNum := some 4 }
#guard (chooseOccasion .other .first { applicable := true, numbers := [4] } (some 4) (some 1) none
    { occSets := [{ repNum := 4, occs := [occA, { occB with time := 7 }] },
                  { repNum := 4, occs := [{ occB with time := 4 }, occA] },
                  { repNum := 2, occs := [occB] }], now := 2 }).map (·.time) == some 4

-- The MSGA UL grant and HARQ information are delivered (F3).
def occs2 : OccFacts := { occasions := [{ occB with ssb := some 2 }], now := 2 }
def msgAFacts : MsgAPuschFacts :=
  { cbMapping := [(40, 3, { prachSlot := 3, index := 0 })], groupA := some 5, groupB := some 6 }
#guard hasOut (runRa cfg2 [ev (.initiate .other true init2
    { facts2 with msgAPusch := msgAFacts } occs2)])
  (.deliverMsgAGrant { occasion := { prachSlot := 3, index := 0 }, puschConfig := some 5 })
-- A preamble that is not mapped to a PUSCH occasion gets no grant.
#guard !(runRa cfg2 [ev (.initiate .other true init2
    { facts2 with msgAPusch := { msgAFacts with cbMapping := [] } } occs2)]).2.any
  (fun | .deliverMsgAGrant _ => true | _ => false)
-- Contention-free MSGA: the grant comes from `msgA-CFRA-PUSCH`, with no group configuration.
def cfraPusch : MsgAPuschFacts :=
  { cfraOccasions := [{ prachSlot := 3, index := 2 }], cfraResourceIndex := some 2 }
def factsCfra2 : RaSelFacts := { facts2 with dedicatedSsb := some 2, msgAPusch := cfraPusch }
#guard hasOut (runRa cfg2 [ev (.initiate .other true init2 factsCfra2 occs2)])
  (.deliverMsgAGrant { occasion := { prachSlot := 3, index := 2 }, puschConfig := none })

-- `ra-ResponseWindow` of a SIB1 request: RACH-ConfigSIB1 on a terrestrial network without
-- repetitions only (F4, F5).
def cfgSib : RaConfig := { cfgRa with raResponseWindowSib1 := 20 }
#guard (runRa cfgSib ([ev (.initiate .sib1Request true {} facts1), ev .preambleTransmitted] ++
  TimedMachine.ticks 10)).1.st.phase == .awaitMsg2
#guard (runRa cfgSib ([ev (.initiate .sib1Request true {} { facts1 with ntn := true }),
  ev .preambleTransmitted] ++ TimedMachine.ticks 10)).1.st.phase == .backoff
-- The monitoring plan is output with the start of the window.
#guard hasOut (runRa cfgSib [ev (.initiate .sib1Request true {} facts1), ev .preambleTransmitted])
  (.monitorRaResponse (raResponseWindowPlan false false false true))
#guard hasOut (runRa cfgRa [ev (.initiate .other true {} facts1), ev .preambleTransmitted,
    ev (.rar { rapidMatches := true }), ev .msg3Transmitted])
  (.monitorContentionResolution (crTimerStartPlan false false))
#guard hasOut (runRa cfg2 [ev (.initiate .other true init2 facts2), ev .preambleTransmitted])
  (.monitorMsgB (msgBWindowPlan false))

-- `beamFailureRecoveryTimer` starts only with `beamFailureRecoveryConfig` (F6).
def cfgBfrT : RaConfig := { cfgRa with beamFailureRecoveryTimer := some 10 }
#guard !hasOut (runRa cfgBfrT [ev (.initiate .spCellBfr true {} facts1)]) .startBeamFailureRecoveryTimer
#guard hasOut (runRa { cfgBfrT with bfrParams := some (4, -90, 1) }
  [ev (.initiate .spCellBfr true {} facts1)]) .startBeamFailureRecoveryTimer

-- Msg1 repetition on a repetition-only BWP also applies with contention-free resources
-- and no repetition number indicated (F1).
#guard (msg1RepDecision { cfraProvided := true, msg1Only := true, bwpRepNumbers := [4] } .first).applicable
#guard !(msg1RepDecision { cfraProvided := true, msg1Mixed := true, bwpRepNumbers := [4] } .first).applicable

-- Contention-free resources are a property of the procedure (F8).
#guard cfraProvidedOf .other {} { facts1 with dedicatedSsb := some 1 }
#guard !cfraProvidedOf .other {} facts1
#guard cfraProvidedOf .siRequest { siResources := true } facts1
#guard !cfraProvidedOf (.pdcchOrder 0) {} facts1

-- The RRC conditions of the CSI-ReportConfig of a TAG expiry (F10).
#guard csiCg1ToClear [{ id := 1, tag := 2, cg1 := some 7 }] 2 == [7]
#guard csiCg1ToClear [{ id := 1, tag := 2, cg1 := some 7 }, { id := 2, tag := 3, cg1 := some 7 }] 2 == []
#guard csiCg1ToClear [{ id := 1, tag := 2, cg1 := some 7, modeB := false }] 2 == []
#guard csiCg1ToClear [{ id := 1, tag := 2, cg1 := some 7 }] 1 == []
#guard !((onTatExpiry cfgTa { timers := ⟨fun _ => none⟩, now := 0 } {} 1).2.2.contains (.clearCsiReportCg1 7))
def cfgTaCsi : TaConfig := { cfgTa with csiReports := [{ id := 1, tag := 1, cg1 := some 7 }] }
#guard ((onTatExpiry cfgTaCsi
  { timers := ⟨fun _ => none⟩, now := 0 } {} 1).2.2.contains (.clearCsiReportCg1 7))

-- Disassembly and demultiplexing of a DL MAC PDU (F12): LCID 1 SDU, an unknown
-- LCID 5 SDU (not configured), the reserved LCID 40 then another SDU, padding.
def dlCfg : DlDemuxCfg := { configured := fun n => n == 1 || n == 3 }
def sdu (n : Nat) (p : List UInt8) : SubPdu := { lcid := .lcid n, payload := p }
#guard disassembleDlPdu dlCfg (encodePdu .dl [sdu 1 [1, 2], sdu 3 [9], { lcid := .lcid 63, payload := [0] }])
  == .ok [.sdu 1 [1, 2], .sdu 3 [9], .padding]
#guard disassembleDlPdu dlCfg (encodePdu .dl [sdu 1 [1], sdu 5 [2], sdu 3 [3]])
  == .ok [.sdu 1 [1], .sdu 3 [3]]
#guard disassembleDlPdu dlCfg (encodePdu .dl [sdu 1 [1], sdu 41 [2], sdu 3 [3]])
  == .ok [.sdu 1 [1]]
#guard (disassembleDlPdu dlCfg [0x21]).isOk == false
#guard disassembleDlPdu { dlCfg with suspended := fun n => n == 3 } (encodePdu .dl [sdu 3 [1], sdu 1 [1]])
  == .ok [.sdu 1 [1]]
-- A MSGB PDU: the RAR subPDUs, then the demultiplexed SDUs.
#guard disassembleMsgbPdu dlCfg (encodeMsgb { subs := [.backoff 3], tail := [sdu 1 [4]] })
  == .ok { rars := [.backoff 3], rest := [.sdu 1 [4]] }
-- SL-SCH: an LCID that is not configured is discarded alone for every cast type (AMB-9621).
#guard slDisassembleKeep true [.notConfigured, .ok] == [false, true]

-- The RA preamble or MSGA exception covers the SpCell only (F11), SCell feedback (F15).
#guard !harqFeedbackSuppressedByInterruption true true
#guard !harqFeedbackSuppressedByInterruption false false
#guard harqFeedbackSuppressedByInterruption false true

-- The LBT actions of an active BWP are separate (F16).
#guard (bwpBehavior .active true true true false true).lbtTimerStopped
#guard (bwpBehavior .active true true true false true).lbtCounterReset
#guard !(bwpBehavior .active true true true false false).lbtCounterReset

-- BFR configured per BFD-RS set (F20): set 1 unconfigured ignores its instances, set 0 counts.
#guard (bfRun { cfgBf with twoSets := true, configured1 := false } [.input (.beamFailureInstance 1)]).2 == []
#guard (bfRun { cfgBf with twoSets := true, configured1 := false, beamFailureInstanceMaxCount := 1 }
  [.input (.beamFailureInstance 0)]).2 == [.triggerBfr 0]
-- Cleanup events are handled even when unconfigured.
#guard (bfRun { cfgBf with configured := false } [.input .scellDeactivated]).2 ==
  [.recoverySuccessful none, .cancelBfr none]


/-! ## Defects found by the second reading -/

-- One BFD-RS set: a grant on the HARQ process of the BFR MAC CE ends the recovery on an SCell,
-- not on the SpCell, which ends it with Random Access.
#guard (bfRun cfgBf [bfi, bfi, .input (.ceGrantNewTx 0)]).1.st.u0.counter == 2
#guard (bfRun { cfgBf with kind := .scell } [bfi, bfi, .input (.ceGrantNewTx 0)]).1.st.u0.counter == 0
-- An SpCell with one set does not count as "only one BFD-RS set triggered".
#guard !bfrCeTriggered true [{ kind := .spCell, triggered0 := true, evalCompleted := true }]
#guard bfrCeTriggered true
  [{ kind := .spCell, triggered0 := true, evalCompleted := true, twoSets := true }]

-- A HARQ retransmission of Msg3 restarts `ra-ContentionResolutionTimer`.
#guard !hasOut (runRa cfgRa (nominal.take 4 ++ TimedMachine.ticks 60 ++ [ev .msg3Transmitted] ++
  TimedMachine.ticks 60)) .contentionResolutionFailure

-- A successRAR finishes the disassembly of the MAC PDU.
#guard hasOut (runRa cfg2 [ev (.initiate .other true init2 facts2), ev .preambleTransmitted,
  ev (.msgB { successRarPresent := true, successIdMatches := true })]) .finishDisassembly

-- SCell without `pusch-Config`: after a failure the next preamble waits for a PDCCH order.
def noPusch : TInput RaInput :=
  ev (.initiate (.pdcchOrder 9) false { uplinkWithoutPusch := true }
    { facts1 with ccchInitiated := false })
#guard (runRa cfgRa ([noPusch] ++ failedAttempt)).1.st.phase == .awaitPdcchOrder
#guard (runRa cfgRa ([noPusch] ++ failedAttempt ++ [noPusch])).1.st.phase == .preambleTx
#guard (runRa cfgRa ([noPusch] ++ failedAttempt ++ [noPusch])).1.st.v.preambleTransmissionCounter == 2

/-! An uplink grant switches the UL BWP and leaves the DL BWP; on unpaired spectrum both
switch. -/

#guard (bwpRun cfgBwp [.input (.pdcchSwitch 2 false false .uplink)]).1.st.activeUl == 2
#guard (bwpRun cfgBwp [.input (.pdcchSwitch 2 false false .uplink)]).1.st.activeDl ==
  (bwpRun cfgBwp []).1.st.activeDl
#guard (bwpRun cfgBwp [.input (.pdcchSwitch 2 false false .paired)]).1.st.activeDl == 2
#guard (bwpRun cfgBwp [.input (.pdcchSwitch 2 false false .paired)]).1.st.activeUl == 2

-- A dormant BWP carries no CSI report; non-aperiodic CSI is still reported for it.
#guard bwpCsiReporting { dormant := true } false == { onTheBwp := false, forTheBwp := true }
#guard bwpCsiReporting { dormant := true } true == { onTheBwp := false, forTheBwp := false }
#guard bwpCsiReporting {} false == { onTheBwp := true, forTheBwp := true }

end FiveGLean.TS38321.Tests
