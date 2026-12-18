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
#guard randomBackoff 4000 9999 == 4000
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
#guard scellInitiationAllowed (.pdcchOrder 0) == false
#guard scellInitiationAllowed (.pdcchOrder 7) == true
-- Prioritization: BFR first, then dedicated, then slicing/AI.
#guard ({ bfr := some { step := some 6 }, dedicated := some { step := some 4 } } : RaPrioSources).resolve
  true true == { step := some 6 }
#guard ({ slicing := some { step := some 1 }, accessIdentity := some { step := some 5 }, enableSlicing := false } : RaPrioSources).resolve false false == { step := some 5 }

/-! ## Machine helpers -/

def raM (cfg : RaConfig) := (raMachine cfg).toMachine .canonical

def ev (i : RaInput) : TInput RaInput := .input i

def facts1 : RaSelFacts := { ssbAbove := some 1, preamble := 17, ccchInitiated := true }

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

def facts2 : RaSelFacts := { ssbAbove := some 2, preamble := 40, ccchInitiated := true }
def init2 : RaInitFacts := { bwpOnly2Step := true }
def cfg2 : RaConfig := { cfgRa with msgATransMax := some 1, preambleTransMaxTwoStep := 5, msgAPreambleReceivedTargetPower := -90, msgAPowerRampingStep := 2 }

#guard (initVars cfg2 .other init2).transMax == 5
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
#guard ulAllowed (fun g => g == 0) [0] false false
#guard !ulAllowed (fun _ => false) [0, 1] false false
#guard ulAllowed (fun _ => false) [0] true false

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
  == [.stopCgSdtRetransmissionTimer, .stopCgRrcRetransmissionTimer, .stopConfiguredGrantTimer,
      .deliver 3 .forcedToggled]
#guard onDlAssignment { source := .csRnti, ndi := true, harqId := 1 } == [.deliver 1 .forcedNotToggled]
#guard onDlAssignment { source := .csRnti, ndi := false, harqId := 1, spsDeactivation := true }
  == [.clearConfiguredAssignment, .ackSpsDeactivation]
#guard onDlAssignment { source := .csRnti, ndi := false, harqId := 1, spsActivation := true }
  == [.storeConfiguredAssignment]
#guard onConfiguredAssignment false 4 == [.deliver 4 .forcedToggled]
#guard onConfiguredAssignment true 4 == []
-- HARQ entity and flush.
#guard ((DlHarqEntity.create 4).receive 2 (tb false true)).2.isSome
#guard ((DlHarqEntity.create 4).receive 9 (tb false true)).2.isNone
#guard ((((DlHarqEntity.create 4).receive 2 (tb false true)).1.flush).receive 2 (tb false true)).2.map (·.newTx)
  == some true
-- Feedback.
#guard generateFeedback {}
#guard !generateFeedback { tempCRntiPendingCr := true }
#guard !generateFeedback { feedbackDisabled := true }
#guard generateFeedback { feedbackDisabled := true, spsFirstAfterActivation := true }
-- PCH, BCH, unknown LCIDs.
#guard pchDeliver true true && !pchDeliver true false && bchDeliver true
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
#guard sulSwitchGrantIgnored true true && !sulSwitchGrantIgnored false true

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
#guard (scRun ([.input (.macCe true false false)] ++ TimedMachine.ticks 50 ++ [.input .activity] ++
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
#guard bfrCeDecision false true true true == [.bfrCe]
#guard bfrCeDecision false true false true == [.truncatedBfrCe]
#guard bfrCeDecision false false false false == [.triggerSrScell]
#guard bfrCeDecision true true true true == [.enhancedBfrCe]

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
#guard !(gapBehavior true false false).pdcch
#guard (gapBehavior true false true).pdcch
#guard (gapBehavior true true false).ulSch && !(gapBehavior true false false).ulSch
#guard (gapBehavior false false false).pdcch

end FiveGLean.TS38321.Tests
