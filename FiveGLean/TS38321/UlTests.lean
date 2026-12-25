/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Lcp
import FiveGLean.TS38321.Sr
import FiveGLean.TS38321.Bsr
import FiveGLean.TS38321.UlReports
import FiveGLean.TS38321.Phr
import FiveGLean.TS38321.Drx
import FiveGLean.TS38321.Cg
import FiveGLean.TS38321.UlHarq
import FiveGLean.TS38321.UlOverlap
import FiveGLean.TS38321.DrxMbs
import FiveGLean.TS38321.LcpRules

/-!
# TS 38.321 UL-SCH procedures: executable examples

`#guard` runs of the machines and functions of clauses 5.4, 5.7 and 5.8:
logical channel prioritization with token buckets and mapping restrictions,
scheduling request with `SR_COUNTER` fallback, BSR triggers, formats and index
tables, PHR, DRX cycles and timers, configured grant formulas, and the UL HARQ
entity.
-/

namespace FiveGLean.TS38321.Tests

open FiveGLean.Core FiveGLean.TS38321

/-! ## LCP -/

def chA : LcpChannel := { id := 1, priority := 1, pbr := .finite 10, bsd := 10 }
def chB : LcpChannel := { id := 2, priority := 2, pbr := .finite 10, bsd := 10 }
def chInf : LcpChannel := { id := 3, priority := 3, pbr := .infinity }
def g0 : LcpGrant := { scs := 0, puschDuration := 14, cell := 0 }

def lcpM := LcpMachine [chA, chB]

-- Five ticks fill both buckets with 50 bytes; a 200-byte grant (2-byte subheaders)
-- serves A 50 and B 50 in round one (104 bytes), the rest (96) goes to A.
#guard (lcpM.run lcpM.init
    (List.replicate 5 .tick ++ [.grant 200 2 g0 [(1, 1000, 0), (2, 1000, 0)]])).2
  == [.served 1 146, .served 2 50, .leftover 0]

-- The bucket is capped at PBR x BSD = 100, however long the channel waited.
#guard (refill chA 0 1000 == 100)
#guard (refill chA 0 3 == 30)
#guard (refill chInf 7 100 == 7)

-- A small grant is entirely used by the higher-priority channel.
#guard (lcpM.run lcpM.init
    (List.replicate 5 .tick ++ [.grant 30 2 g0 [(1, 1000, 0), (2, 1000, 0)]])).2
  == [.served 1 28, .leftover 0]

-- Mapping restrictions: B only allows SCS index 1, the grant uses SCS 0.
def chB1 : LcpChannel := { chB with allowedScsList := some [1] }
#guard (chB1.allowedOn g0 == false)
#guard (chB1.allowedOn { g0 with scs := 1 } == true)

-- DAPS handover: before the Random Access completes, the target MAC entity
-- leaves out non-DAPS DRB channels only; SRB channels stay selectable.
#guard dapsTargetSelectable true true true == false
#guard dapsTargetSelectable false true true == true
#guard dapsTargetSelectable true false true == true
#guard dapsTargetSelectable true true false == true
-- The source MAC entity keeps only DAPS DRB channels during the handover.
#guard dapsSourceSelectable true false == false
#guard dapsSourceSelectable true true == true
#guard dapsSourceSelectable false false == true
def lcpM1 := LcpMachine [chA, chB1]
#guard (lcpM1.run lcpM1.init
    (List.replicate 5 .tick ++ [.grant 200 2 g0 [(1, 20, 0), (2, 1000, 0)]])).2
  == [.served 1 20, .leftover 178]

-- A configured grant Type 1 is excluded when `configuredGrantType1Allowed` is false.
#guard (({ chA with configuredGrantType1Allowed := some false } : LcpChannel).allowedOn
    { g0 with isCgType1 := true } == false)
#guard ((chA : LcpChannel).allowedOn { g0 with isCgType1 := true } == true)

-- Infinite PBR: the channel is served completely before a lower-priority
-- finite-PBR channel gets its Bj.
def lcpMI := LcpMachine [chInf, { chA with priority := 4 }]
#guard (lcpMI.run lcpMI.init
    (List.replicate 5 .tick ++ [.grant 100 2 g0 [(3, 60, 0), (1, 1000, 0)]])).2
  == [.served 3 60, .served 1 36, .leftover 0]

-- Priority adjustment: additionalPriority is applied while an adjustable SDU is left.
def chAdj : LcpChannel :=
  { id := 5, priority := 9, additionalPriority := some 0, priorityAdjustmentThreshold := some 20,
    pbr := .finite 10, bsd := 10 }
#guard (isPriorityAdjustable chAdj true 99 10 == true)
#guard (isPriorityAdjustable chAdj true 99 30 == false)
#guard (isPriorityAdjustable { chAdj with pduSetDiscard := true } true 10 99 == true)
#guard (isPriorityAdjustable { chAdj with pduSetDiscard := true } true 30 10 == false)
#guard (isPriorityAdjustable chAdj false 99 10 == false)
def lcpMAdj := LcpMachine [chA, chAdj]
#guard (lcpMAdj.run lcpMAdj.init
    (List.replicate 5 .tick ++ [.grant 54 2 g0 [(1, 1000, 0), (5, 1000, 50)]])).2
  == [.served 5 52, .leftover 0]

-- MAC CE order.
#guard (UlItem.cRntiCeOrUlCcchData.rank < UlItem.bsrCeNotPadding.rank)
#guard (UlItem.paddingBsrCe.rank > UlItem.dataAnyLogicalChannelExceptUlCcch.rank)
#guard (UlItem.phrCe.versusNrSidelink == .prioritizedOverNrSidelink)

/-! ## Scheduling request -/

def srCfg : SrConfig := { prohibitTicks := 3, transMax := 2 }
def sr := SrMachine.exec srCfg
def occ : TInput SrInput := .input (.occasion {})

#guard (sr.run sr.init [.input .trigger, occ]).2 == [.signalSr]
-- Prohibit timer: a second occasion right after is silent.
#guard (sr.run sr.init [.input .trigger, occ, occ]).2 == [.signalSr]
-- After 3 ticks the next occasion signals again (SR_COUNTER = 2), then fallback.
#guard (sr.run sr.init [.input .trigger, occ, .tick, .tick, .tick, occ, .tick, .tick, .tick, occ]).2
  == [.signalSr, .signalSr, .releasePucch, .releaseSrs, .clearGrantsAndAssignments,
      .clearSpCsiResources, .initiateRandomAccessOnSpCell, .cancelAllSrs]
#guard ((sr.run sr.init [.input .trigger, occ, .tick, .tick, .tick, occ]).1.st.counter == 2)
-- No valid PUCCH resource: Random Access right away.
#guard (sr.run sr.init [.input .trigger, .input (.check false false false)]).2 == [.initiateRandomAccessOnSpCell]
#guard (sr.run sr.init [.input .trigger, .input (.check false true false)]).2 == []
#guard (sr.run sr.init [.input .trigger, .input (.check false false true)]).2 == []
#guard !mayStopRaForBsr { ulGrantsFitAllData := true }
def raStop : SrRaStopFacts := { raOngoing := true, srWithoutValidPucch := true }
#guard mayStopRaForBsr { raStop with ulGrantsFitAllData := true, raInitiatedPriorToAssembly := true }
#guard !mayStopRaForBsr
  { raStop with ulGrantsFitAllData := true, raInitiatedPriorToAssembly := true, raOngoing := false }
#guard mayStopRandomAccessFor .slCsi { raStop with slGrantFitsCsiCe := true }
#guard mayStopRandomAccessFor .posGapRequest { raStop with posGapCeCancelled := true }
-- Cancellation stops the procedure.
#guard (sr.run sr.init [.input .trigger, .input .cancel, occ]).2 == []

/-! ## BSR -/

#guard (bsIndex5 0 == 0) && (bsIndex5 10 == 1) && (bsIndex5 11 == 2) && (bsIndex5 150000 == 30)
  && (bsIndex5 150001 == 31)
#guard (bsIndex8 0 == 0) && (bsIndex8 10 == 1) && (bsIndex8 81338368 == 253)
  && (bsIndex8 81338369 == 254)
#guard (bsIndexRefined 5000 == 0) && (bsIndexRefined 5099 == 1) && (bsIndexRefined 750000 == 255)
#guard (inRefinedRange 4751 == false) && (inRefinedRange 4752 == true)

#guard (chooseRegular [{ id := 0, bytes := 10 }] == .short)
#guard (chooseRegular [{ id := 0, bytes := 10 }, { id := 3, bytes := 40 }] == .long)
#guard (chooseRegular [{ id := 0, bytes := 6000, additionalTable := true }] == .refinedLong)
#guard (chooseRegular [{ id := 0, bytes := 900000, additionalTable := true }] == .long)
#guard (chooseRegularIab [{ id := 0, bytes := 10 }] 7 == .extendedShort)
#guard (chooseRegularIab [{ id := 0, bytes := 10 }, { id := 1, bytes := 1 }] 200 == .extendedLong)

def lcg2 : List LcgData := [{ id := 0, bytes := 10 }, { id := 1, bytes := 20 }]
-- Padding: exactly the size of a Short BSR -> Short Truncated; between Short and
-- Long -> Long Truncated; enough for Long -> Long; too small -> none.
#guard (choosePadding BsrSizes.default 16 lcg2 == some .shortTruncated)
#guard (choosePadding BsrSizes.default 24 lcg2 == some .longTruncated)
#guard (choosePadding BsrSizes.default 48 lcg2 == some .long)
#guard (choosePadding BsrSizes.default 8 lcg2 == none)
#guard (truncatedOrder [(3, 5), (1, 5), (2, 1)] == [(2, 1), (1, 5), (3, 5)])
#guard (paddingReport BsrSizes.default false 24
  [{ id := 1, priority := 5, lcg := some 1, data := 10 },
   { id := 2, priority := 1, lcg := some 2 },
   { id := 3, priority := 8, lcg := some 2, data := 10 }] == some (.longTruncated, [2, 1]))
#guard (paddingReport BsrSizes.default false 16
  [{ id := 1, priority := 5, lcg := some 1, data := 10 },
   { id := 2, priority := 1, lcg := some 2 },
   { id := 3, priority := 8, lcg := some 2, data := 10 }] == some (.shortTruncated, [1]))

def bsrChs : List BsrLch :=
  [{ id := 1, priority := 5, lcg := some 1 }, { id := 2, priority := 2, lcg := some 2 },
   { id := 3, priority := 1, lcg := none }]
def bsrCfg : BsrConfig := { periodicTicks := some 10, retxTicks := 20 }
def bsr := (BsrMachine bsrCfg bsrChs).toMachine .canonical

-- Data for the low-priority channel triggers a regular BSR; with no resource, an SR.
#guard (bsr.run bsr.init [.input (.setData 1 100), .input (.evaluate false false false true)]).2
  == [.triggerSr]
-- With resources that accommodate the CE: a Short BSR, no SR.
#guard (bsr.run bsr.init [.input (.setData 1 100), .input (.evaluate true true false true)]).2
  == [.instructMultiplexingAssembly .short]
-- Higher-priority data while lower-priority data is buffered: another regular BSR;
-- lower-priority data arriving afterwards does not trigger one.
#guard ((bsr.run bsr.init [.input (.setData 1 100), .input .pduWithBsrTransmitted,
    .input (.setData 2 5)]).1.st.regular == true)
#guard ((bsr.run bsr.init [.input (.setData 2 100), .input .pduWithBsrTransmitted,
    .input (.setData 1 5)]).1.st.regular == false)
-- Data on a channel outside any LCG never triggers a BSR.
#guard ((bsr.run bsr.init [.input (.setData 3 100)]).1.st.regular == false)
-- A BSR in a MAC PDU cancels the triggers and the SR.
#guard (bsr.run bsr.init [.input (.setData 1 100), .input .pduWithBsrTransmitted]).2 == [.cancelSr]
-- A BSR triggered after the assembly of that PDU stays triggered.
#guard ((bsr.run bsr.init [.input (.setData 1 100),
    .input (.pduWithBsrTransmitted .short true { regular := true })]).1.st.regular == true)
-- retxBSR-Timer expiry with data buffered triggers a regular BSR (20 ticks).
#guard ((bsr.run bsr.init ([.input (.setData 1 100), .input .pduWithBsrTransmitted, .input (.newDataGrant)]
    ++ List.replicate 20 .tick)).1.st.regular == true)

/-! ## Pre-emptive BSR, TAR, DSR -/

#guard (preemptiveBsrAction true true true true == .generatePreemptiveBsrCe .extendedPreemptive)
#guard (preemptiveBsrAction true true true false == .generatePreemptiveBsrCe .preemptive)
#guard (preemptiveBsrAction true false true false == .triggerSr)
#guard (tarAction true false false false == .nothing)
#guard (tarAction true false false true == .triggerSr)
#guard (tarTrigger false false (some 10) true 25 (some 10) == some .triggerTimingAdvanceReport)
#guard (tarTrigger false false (some 10) true 15 (some 10) == none)
#guard (tarTrigger false false (some 10) false 25 none == none)
#guard (dsrTrigger 3 true (some 5) 10 false == some (.triggerDsr 3))
#guard (dsrAction true true true true false false == .generateMultipleEntryCe)
#guard (dsrAction true true false false true false == .generateSingleEntryCe)
#guard (dsrAction true false false false false false == .triggerSr)

/-! ## PHR -/

def phrCfg : PhrConfig := { periodicTicks := some 100, prohibitTicks := 10, txPowerFactorChange := 3 }
def phr := (PhrMachine phrCfg).toMachine .canonical
-- The first UL resource starts the periodic timer; a configuration triggers a PHR.
#guard (phr.run phr.init [.input (.event .configured), .input (.ulResources true false false)]).2
  == [.generate .single]
-- Path loss change within the threshold, or during the prohibit timer: nothing.
#guard ((phr.run phr.init [.input (.pathlossChange 3 true)]).1.st.triggered == false)
#guard ((phr.run phr.init [.input (.pathlossChange 4 true)]).1.st.triggered == true)
#guard ((phr.run phr.init [.input (.event .configured), .input (.ulResources true false false),
    .input (.pathlossChange 4 true)]).1.st.triggered == false)
-- After 10 ticks (prohibit expired) it triggers.
#guard ((phr.run phr.init ([.input (.event .configured), .input (.ulResources true false false)]
    ++ List.replicate 10 .tick ++ [.input (.pathlossChange 4 true)])).1.st.triggered == true)
-- A change seen during the prohibit timer is reported at the first UL resource after it.
#guard (phr.run phr.init ([.input (.event .configured), .input (.ulResources true false false),
    .input (.pathlossChange 4 true)] ++ List.replicate 10 .tick
    ++ [.input (.ulResources true false false)])).2 == [.generate .single, .generate .single]
#guard (phr.run phr.init ([.input (.event .configured), .input (.ulResources true false false),
    .input (.powerBackoffChange 4 true)] ++ List.replicate 10 .tick
    ++ [.input (.ulResources true false false)])).2 == [.generate .single, .generate .single]
#guard (phrFormat { phrCfg with multiplePhr := true, assumedPusch := true } false false
  == .multipleAssumedPusch)
#guard (phrFormat { phrCfg with twoPhrMode := true } true false == .enhancedSingleStx2p)

/-! ## DRX -/

def drxCfg : DrxConfig :=
  { onDurationTicks := 4, inactivityTicks := 3, retxDlTicks := 2, retxUlTicks := 2,
    rttDlTicks := 2, rttUlTicks := 2, longCycle := 40, startOffset := 5,
    shortCycle := some 10, shortCycleTimerCycles := 2 }
def drx := (DrxMachine drxCfg).toMachine .canonical

#guard (longStart 40 5 0 5 == true) && (longStart 40 5 0 45 == true) && (longStart 40 5 0 6 == false)
#guard (longStart 40 5 1 5 == false) && (longStart 40 5 1 0 == false)
#guard (shortStart 10 25 0 5 == true) && (shortStart 10 25 1 5 == true) && (shortStart 10 25 0 4 == false)
-- Non-integer long cycle 2.5 ms = 5/2, offset 0: starts at subframes 0, 2.5, 5, ...
#guard (longStartNonInt 5 2 0 0 0 0 == true) && (longStartNonInt 5 2 0 0 0 5 == true)
#guard (longStartNonInt 5 2 0 0 0 1 == false)
#guard (initSfnCounter true 100 == 1) && (initSfnCounter true 600 == 0)

-- On-duration at the cycle start; it ends after 4 ms.
#guard (drx.run drx.init [.input (.subframe 0 5 true)]).2 == [.onDurationStarted]
#guard (activeTime (drx.run drx.init [.input (.subframe 0 5 true)]).1.timers {} == true)
#guard (activeTime (drx.run drx.init ([.input (.subframe 0 5 true)] ++ List.replicate 4 .tick)).1.timers {}
  == false)
-- A new transmission starts the inactivity timer (3 ms); at its expiry the short cycle starts.
#guard (activeTime (drx.run drx.init ([.input .newTx] ++ List.replicate 2 .tick)).1.timers {} == true)
#guard ((drx.run drx.init ([.input .newTx] ++ List.replicate 3 .tick)).2 == [.useShortCycle])
#guard ((drx.run drx.init ([.input .newTx] ++ List.replicate 3 .tick)).1.st.cycle == .short)
-- Short cycle timer: 2 cycles x 10 ms; then the long cycle.
#guard ((drx.run drx.init ([.input .newTx] ++ List.replicate 23 .tick)).1.st.cycle == .long)
-- DL transmission, decoding failure: RTT timer (2), then retransmission timer (2) in Active Time.
#guard (activeTime (drx.run drx.init [.input (.dlTx 3), .input (.firstSymbolAfterDlHarqFeedback 3 false true 0), .input (.dlResult 3 false), .tick]).1.timers {}
  == false)
#guard (activeTime (drx.run drx.init [.input (.dlTx 3), .input (.firstSymbolAfterDlHarqFeedback 3 false true 0), .input (.dlResult 3 false), .tick,
    .tick]).1.timers {} == true)
-- Decoded successfully: no retransmission timer.
#guard (activeTime (drx.run drx.init [.input (.dlTx 3), .input (.firstSymbolAfterDlHarqFeedback 3 false true 0), .input (.dlResult 3 true), .tick,
    .tick]).1.timers {} == false)
-- DRX Command MAC CE stops the on-duration timer.
#guard (activeTime (drx.run drx.init [.input (.subframe 0 5 true), .input .drxCommand]).1.timers {}
  == false)

/-! ## Configured grants and SPS -/

def p30 : FrameParams := { slotsPerFrame := 20 }
-- DL SPS, 20 ms period, 30 kHz SCS: the 1st assignment is 40 slots after the start.
#guard (dlSpsSlot p30 100 3 20 0 == 20 * 100 + 3) && (dlSpsSlot p30 100 3 20 1 == 20 * 100 + 43)
-- Wrap-around at 1024 frames.
#guard (dlSpsSlot p30 1023 19 20 1 == 39)
-- periodicityExt = 3 at 30 kHz SCS is 1.5 ms, that is 3 slots.
#guard (dlSpsSlot p30 100 3 (3 / 2) 2 == 20 * 100 + 9)
#guard (type1Symbol { slotsPerFrame := 10 } 0 4 2 140 0 == 4 * 14 + 2)
#guard (type1Symbol { slotsPerFrame := 10 } 0 4 2 140 3 == 4 * 14 + 2 + 420)
#guard (type2Symbol { slotsPerFrame := 10 } 8 1 3 280 2 == 8 * 140 + 14 + 3 + 560)
#guard (multiPuschSymbol { slotsPerFrame := 10 } 100 3 == 128)
#guard (periodicitySL 10240 20 == 20) && (periodicitySL 10240 7 == 7) && (periodicitySL 5000 20 == 10)
#guard (cgAvailable true true false false == false) && (cgAvailable true false true true == true)
#guard (cgAvailable false false true false == false)
-- SSB selection for CG-SDT.
def ssbs : List SsbCand := [{ idx := 1, rsrp := 10 }, { idx := 2, rsrp := 50 }, { idx := 3, rsrp := 60 }]
#guard (sdtSelect 40 ssbs .initial == some 2)
#guard (sdtSelect 40 ssbs (.retx 1) == some 1) && (sdtSelect 40 ssbs (.retx 9) == none)
#guard (sdtSelect 40 ssbs (.subsequent 3 60) == some 3) && (sdtSelect 40 ssbs (.subsequent 1 10) == some 2)
#guard (sdtFallbackRa 99 ssbs true true == some .initiateRandomAccess) && (sdtFallbackRa 40 ssbs true true == none)
#guard (ltmValid 4 4 7 == some 4) && (ltmValid 7 4 7 == some 7) && (ltmValid 5 4 7 == none)

def cg := CgMachine
-- Type 2: activation triggers a confirmation, generated with the next UL resources;
-- deactivation clears the grant once its confirmation is transmitted.
#guard (cg.run cg.init [.activateType2, .ulResources false]).2 == [.generateConfirmation false]
#guard (cg.run cg.init [.activateType2, .ulResources true, .ulResources true]).2
  == [.generateConfirmation true]
#guard (cg.run cg.init [.activateType2, .ulResources false, .deactivateType2, .ulResources false,
    .confirmationTransmitted]).2 == [.generateConfirmation false, .generateConfirmation false, .grantCleared]
#guard ((cg.run cg.init [.activateType2, .release]).1 == {})

/-! ## UL HARQ entity -/

def hcfg : UlHarqConfig :=
  { configuredGrantTimer := some 5, cgRetransmissionTimer := some 3, cgProcess := fun h => h = 2 }
def harq := (UlHarqMachine hcfg).toMachine .canonical
def gC (ndi : Bool) : UlGrantIn := { addr := .cRnti, harq := 1, ndi := ndi, muxPdu := true }

-- First C-RNTI grant on an empty buffer: new transmission; same NDI: retransmission;
-- toggled NDI: new transmission again.
#guard (harq.run harq.init [.input (.grant (gC false) false)]).2 == [.newTx 1 .muxAssembly]
#guard (harq.run harq.init [.input (.grant (gC false) false), .input (.grant (gC false) false)]).2
  == [.newTx 1 .muxAssembly, .retx 1]
#guard (harq.run harq.init [.input (.grant (gC false) false), .input (.grant (gC true) false)]).2
  == [.newTx 1 .muxAssembly, .newTx 1 .muxAssembly]
-- A grant in a RAR is always new and takes the PDU from the Msg3 buffer.
#guard (harq.run harq.init [.input (.grant { addr := .rar, harq := 0, msg3Pdu := true } false)]).2
  == [.newTx 0 .msg3Buffer]
-- No PDU from Multiplexing and Assembly: the buffer is flushed.
#guard (harq.run harq.init [.input (.grant { gC false with muxPdu := false } false)]).2 == [.flush 1]
-- The NDI of a Temporary C-RNTI grant is ignored (still new transmission only on empty buffer).
#guard (ndiToggled { gC true with addr := .tempCRnti } false == false)
-- Configured grant transmission starts configuredGrantTimer (5) and cg-RetransmissionTimer (3);
-- an LBT failure starts neither and marks the process pending.
def gCg : UlGrantIn := { addr := .configured, harq := 4, ndi := true, muxPdu := true }
#guard ((harq.run harq.init [.input (.grant gCg false), .input (.transmitted 4 false)]).1.timers.remaining
    (.configuredGrant 4) == some 5)
#guard ((harq.run harq.init [.input (.grant gCg false), .input (.transmitted 4 false)]).1.timers.remaining
    (.cgRetransmission 4) == some 3)
#guard ((harq.run harq.init [.input (.grant gCg false), .input (.transmitted 4 true)]).1.timers.remaining
    (.configuredGrant 4) == none)
#guard ((harq.run harq.init [.input (.grant gCg false), .input (.transmitted 4 true)]).1.st.harq.procs 4).pending
-- Acknowledgement stops configuredGrantTimer.
#guard ((harq.run harq.init [.input (.grant gCg false), .input (.transmitted 4 false),
    .input (.feedback 4 true)]).1.timers.remaining (.configuredGrant 4) == none)
-- HARQ process IDs of a configured grant: period 10 symbols... 4 processes.
#guard (cgHarqProcessId { periodicity := 140, nrofHarqProcesses := 4 } 0 0 == 0)
#guard (cgHarqProcessId { periodicity := 140, nrofHarqProcesses := 4 } 140 0 == 1)
#guard (cgHarqProcessId { periodicity := 140, nrofHarqProcesses := 4 } 700 0 == 1)
#guard (cgHarqProcessId { periodicity := 140, nrofHarqProcesses := 4, offset2 := some 8 } 280 0 == 10)
#guard (cgHarqProcessId { periodicity := 140, nrofHarqProcesses := 8, multiPusch := some 2 } 140 1 == 3)
#guard (currentSymbol 10 14 2 3 4 == 2 * 140 + 3 * 14 + 4)
-- Prioritization.
#guard (prioritizedGrant .rar false false false == true)
#guard (prioritizedGrant .configured true false true == false)
-- Grant priority with priorityAdjustmentThreshold (F4): the better of priority and
-- additionalPriority while the PDU is not built; the applied one afterwards.
def chAdjT : LcpChannel :=
  { id := 1, priority := 5, additionalPriority := some 2, priorityAdjustmentThreshold := some 10 }
def chP : LcpChannel := { id := 2, priority := 3 }
#guard (grantPriority [(chAdjT, .notBuilt true), (chP, .notBuilt true)] == some 2)
-- No priority adjustable PDCP SDU buffered: additionalPriority cannot apply.
#guard (grantPriority [(chAdjT, .notBuilt false), (chP, .notBuilt false)] == some 3)
#guard (grantPriority [(chAdjT, .notBuilt false)] == some 5)
#guard (grantPriority [(chAdjT, .applied false), (chP, .notBuilt true)] == some 3)
#guard (grantPriority [(chAdjT, .applied true), (chP, .applied false)] == some 2)
#guard (grantPriority [] == none)
#guard (grantPriorityBetter (some 3) none == true)



/-! ## Review fixes -/

-- F1: a configured-grant retransmission is not delivered while cg-RetransmissionTimer runs.
#guard (cgGrantDelivery { cgRetxConfigured := true, cgRetxRunning := true, prevDeliveredWasCg := true }
  == none)
#guard (cgGrantDelivery { cgRetxConfigured := true, prevDeliveredWasCg := true, procPending := true }
  == some { ndiToggled := false })
#guard (cgGrantDelivery { cgRetxConfigured := true } == some { ndiToggled := true })
#guard (cgGrantDelivery { cgRetxConfigured := true, cgTimerRunning := true } == none)
#guard (cgGrantDelivery {} == some { ndiToggled := true })
#guard (cgGrantDelivery { sdtRetxConfigured := true, sdtRetxRunning := true, sdtInitialCcch := true } == none)
#guard (cgGrantDelivery { sdtRetxConfigured := true, sdtInitialCcch := true } == some { ndiToggled := true })
#guard (cgGrantDelivery { rrcRetxConfigured := true, hoOngoing := true, prevWasHoFirst := true } == some { ndiToggled := false })

-- A new transmission needs one of the listed conditions, a usable PUSCH duration, and the same
-- HARQ process rule for the RACH-less completion.
#guard (cgGrantDelivery { sdtOngoing := true } == none)
#guard (cgGrantDelivery { sdtOngoing := true, sdtPdcchReceived := true } == some { ndiToggled := true })
#guard (cgGrantDelivery { hoOngoing := true } == none)
#guard (cgGrantDelivery { overlapsPdcch := true } == none)
#guard (cgGrantDelivery { lchBased := true, overlapsPdcch := true } == some { ndiToggled := true })
#guard (cgGrantDelivery { lchBased := true, overlapsTempCRnti := true } == none)
def cgSdtBusy : CgDeliveryCtx :=
  { sdtRetxConfigured := true
    sdtPdcchReceived := true
    prevWasSdtInitial := true
    cgTimerRunning := true }
#guard (cgGrantDelivery cgSdtBusy == none)
#guard (cgGrantDelivery { sdtRetxConfigured := true, prevWasSdtInitial := true } == some { ndiToggled := false })
#guard (cgSetHarqProcessId { overlapsRar := true } { periodicity := 14, nrofHarqProcesses := 4 }
  28 0 == none)
def rcOtherProc : CRntiGrantCtx :=
  { forCRnti := true
    prevCsOrConfigured := false
    procCg := false
    afterFirstPusch := true
    ongoingRachlessHo := true
    ongoingRachlessLtm := false }
#guard (cRntiCompletionActions rcOtherProc == [])
#guard retxIgnored { sTx2Panel := true }
  { addr := .configured, harq := 1, partOfBundle := true, overlapsPdcchGrant := true }
  { } == false
#guard retxIgnored {}
  { addr := .configured, harq := 1, partOfBundle := true, overlapsPdcchGrant := true }
  { } == true
-- A bundle grant that may not be used for initial transmission, with no MAC PDU
-- obtained for the bundle, is neither a new transmission nor retransmitted.
def gBundleNoPdu : UlGrantIn :=
  { addr := .configured, harq := 1, partOfBundle := true, bundleNoPdu := true }
#guard (isNewTx gBundleNoPdu { bufferEmpty := false } == false)
#guard retxIgnored {} gBundleNoPdu { } == true
#guard isNewTx { gBundleNoPdu with bundleMayBeInitial := true } { bufferEmpty := false }

-- F2: timer actions at grant reception.
def hc2 : UlHarqConfig := { hcfg with cgSdtRetransmissionTimer := some 4, cgRrcRetransmissionTimer := some 6 }
#guard (grantRxCmds hc2 { addr := .tempCRnti, harq := 1 }
  == [.stop (.cgSdtRetransmission 1), .stop (.cgRrcRetransmission 1)])
#guard (grantRxCmds hc2 { addr := .rar, harq := 2 }
  == [.stop (.cgSdtRetransmission 2), .stop (.cgRrcRetransmission 2)])
#guard (grantRxCmds hc2 { addr := .cRnti, harq := 2 }
  == [.start (.configuredGrant 2) 5, .stop (.cgRetransmission 2),
      .stop (.cgSdtRetransmission 2), .stop (.cgRrcRetransmission 2)])
#guard (grantRxCmds hc2 { addr := .cRnti, harq := 1 }
  == [.stop (.cgSdtRetransmission 1), .stop (.cgRrcRetransmission 1)])
#guard (grantRxCmds hc2 { addr := .csRnti, harq := 3, ndi := true }
  == [.start (.configuredGrant 3) 5, .stop (.cgRetransmission 3),
      .stop (.cgSdtRetransmission 3), .stop (.cgRrcRetransmission 3)])
-- CS-RNTI activation (NDI 0) stops only configuredGrantTimer and cg-RetransmissionTimer.
#guard (grantRxCmds hc2 { addr := .csRnti, harq := 3, ndi := false }
  == [.stop (.configuredGrant 3), .stop (.cgRetransmission 3)])
-- A CS-RNTI grant with NDI 1 is never a toggled NDI: a retransmission (ignored on an empty buffer).
#guard (ndiToggled { addr := .csRnti, harq := 1, ndi := true } false == false)
#guard (isNewTx { addr := .csRnti, harq := 1, ndi := true } { bufferEmpty := false } == false)
#guard (isNewTx { addr := .csRnti, harq := 1, ndi := true } { bufferEmpty := true } == false)

-- F3: completion of the RACH-less handover only for a grant on the C-RNTI.
def rc : CRntiGrantCtx :=
  { forCRnti := true, prevCsOrConfigured := false, procCg := false, afterFirstPusch := true,
    newTxOnFirstPuschProcess := true,
    ongoingRachlessHo := true, ongoingRachlessLtm := false }
#guard (cRntiGrantActions rc).contains .rachlessHoCompleted
#guard !(cRntiGrantActions { rc with forCRnti := false }).contains .rachlessHoCompleted
#guard (cRntiGrantActions { rc with ongoingRachlessHo := false, ongoingRachlessLtm := true }).contains
  .ltmCellSwitchCompleted

-- F5: PDU source.
def gRar : UlGrantIn := { addr := .rar, harq := 0, msg3Pdu := true, msgaPdu := true, muxPdu := true }
-- A MAC RAR (not fallback) takes the Msg3 buffer even if a MSGA PDU exists.
#guard (pduSource hcfg gRar false == some .msg3Buffer)
-- A fallbackRAR that completed the Random Access takes the MSGA buffer; if it did not, Msg3.
#guard (pduSource hcfg { gRar with fallbackRar := true, raCompleted := true } false == some .msgaBuffer)
#guard (pduSource hcfg { gRar with fallbackRar := true } false == some .msg3Buffer)
#guard (pduSource hcfg { gRar with addr := .msgA } false == some .msgaBuffer)
-- Msg3 size mismatch with a completed procedure: subPDUs included in a PDU from Multiplexing.
#guard (pduSource hcfg { gRar with msgaPdu := false, grantSizeMismatch := true, raCompleted := true } false
  == some .msg3ThenMux)
#guard (pduSource hcfg { gRar with msgaPdu := false, grantSizeMismatch := true } false == some .msg3Buffer)
-- A fallbackRAR (not a MAC RAR) gets the Msg3 PDU as is, whatever the size and completion.
#guard (pduSource hcfg { gRar with msgaPdu := false, fallbackRar := true, grantSizeMismatch := true, raCompleted := true } false == some .msg3Buffer)
#guard (includeMsg3SubPdus { gRar with fallbackRar := true, grantSizeMismatch := true, raCompleted := true }) == none
#guard (includeMsg3SubPdus { gRar with grantSizeMismatch := true, raCompleted := true }).isSome
-- The indication does not depend on the Multiplexing and Assembly entity having a PDU.
#guard (includeMsg3SubPdus { gRar with muxPdu := false, grantSizeMismatch := true, raCompleted := true }).isSome
-- A C-RNTI grant takes the Msg3 buffer only after a beam failure recovery Random Access.
#guard (pduSource hcfg { gC false with msg3Pdu := true } false == some .muxAssembly)
#guard (pduSource hcfg { gC false with msg3Pdu := true, bfrRaCompleted := true } false == some .msg3Buffer)

-- A configured grant cancelled by CI-RNTI / high PHY-priority PUCCH is de-prioritized; with
-- autonomousTx (and lch-basedPrioritization) its running timers stop.
def hcfgL : UlHarqConfig := { hcfg with lchBasedPrioritization := true }
def gCgA : UlGrantIn := { addr := .configured, harq := 4, ndi := true, autonomousTx := true, muxPdu := true }
def cancelRun (cfg : UlHarqConfig) (g : UlGrantIn) (cause : CgCancelCause) :=
  let m := (UlHarqMachine cfg).toMachine .canonical
  m.run m.init [.input (.grant g false), .input (.transmitted 4 false), .input (.cgCancelled 4 cause)]
#guard (cancelRun hcfgL gCgA .ciRnti).2 == [.newTx 4 .muxAssembly, .deprioritized 4]
#guard (cancelRun hcfgL gCgA .highPriorityPucch).2 == [.newTx 4 .muxAssembly, .deprioritized 4]
#guard !(cancelRun hcfgL gCgA .ciRnti).1.timers.isRunning (.configuredGrant 4)
#guard !(cancelRun hcfgL gCgA .ciRnti).1.timers.isRunning (.cgRetransmission 4)
-- without autonomousTx the timers keep running
#guard (cancelRun hcfgL { gCgA with autonomousTx := false } .ciRnti).1.timers.isRunning (.configuredGrant 4)
-- without lch-basedPrioritization nothing happens
#guard (cancelRun hcfg gCgA .ciRnti).2 == [.newTx 4 .muxAssembly]
#guard (cancelRun hcfg gCgA .ciRnti).1.timers.isRunning (.configuredGrant 4)
-- a grant that is not a configured grant is not concerned
#guard (cancelRun hcfgL (gC false) .ciRnti).2 == [.newTx 1 .muxAssembly]

-- A C-RNTI PDCCH counts for the SDT failure indication only when received after the initial
-- CG-SDT transmission whose configuredGrantTimer expires.
def gSdt : UlGrantIn := { addr := .configured, harq := 4, ndi := true, kind := .sdtInitial, muxPdu := true }
def sdtRun (pre post : Bool) :=
  (harq.run harq.init
    ((if pre then [.input .sdtPdcchReceived] else []) ++
     [.input (.grant gSdt false), .input (.transmitted 4 false)] ++
     (if post then [.input .sdtPdcchReceived] else []) ++ List.replicate 5 .tick)).2
#guard (sdtRun false false).contains .sdtFailure
#guard !(sdtRun false true).contains .sdtFailure
#guard (sdtRun true false).contains .sdtFailure
#guard !(sdtRun true true).contains .sdtFailure

-- F6: a PDU already obtained for a de-prioritized autonomousTx grant is not delivered.
def gAuto : UlGrantIn := { addr := .configured, harq := 4, ndi := true, autonomousTx := true, muxPdu := true }
#guard ((harq.run harq.init [.input (.grant gAuto true)]).2 == [.newTx 4 .alreadyObtained])
#guard ((harq.run harq.init [.input (.grant { gAuto with prioritized := false } true)]).2 == [.notDelivered])
#guard ((harq.run harq.init [.input (.grant { gAuto with prioritized := false } true)]).1.st.harq.procs 4
  == {})

-- F7: new transmission versus retransmission timer commands (cg-RetransmissionTimer 3, configuredGrantTimer 5).
def hNew : UlGrantIn := { addr := .configured, harq := 4, ndi := true, muxPdu := true }
-- The process 4 is a configured-grant process only through addr .configured.
-- A configured-grant retransmission of a non-pending process restarts only cg-RetransmissionTimer.
#guard (txTimerCmds hcfg 4 .configured .normal false true false == [.start (.cgRetransmission 4) 3])
-- ... and of a pending process also configuredGrantTimer.
#guard (txTimerCmds hcfg 4 .configured .normal false true true
  == [.start (.configuredGrant 4) 5, .start (.cgRetransmission 4) 3])
-- A CS-RNTI retransmission starts configuredGrantTimer; a CS-RNTI new transmission does not.
#guard (txTimerCmds hcfg 4 .csRnti .normal false true false == [.start (.configuredGrant 4) 5])
#guard (txTimerCmds hcfg 4 .csRnti .normal false false false == [])
-- End to end: new tx with LBT failure marks the process pending, the retransmission without
-- LBT failure starts both timers and clears the pending flag; a retx on a non-pending
-- process with LBT failure does not mark it pending.
def hRun1 := harq.run harq.init [.input (.grant hNew false), .input (.transmitted 4 true),
  .input (.grant { hNew with ndi := true } false), .input (.transmitted 4 false)]
#guard (hRun1.1.st.harq.procs 4).pending == false
#guard (hRun1.1.timers.remaining (.configuredGrant 4) == some 5)
#guard (hRun1.1.timers.remaining (.cgRetransmission 4) == some 3)
def hRun2 := harq.run harq.init [.input (.grant hNew false), .input (.transmitted 4 false),
  .input (.grant hNew false), .input (.transmitted 4 true)]
#guard (hRun2.1.st.harq.procs 4).pending == false

-- F8: pending is cleared by a new transmission without LBT failure.
#guard ((harq.run harq.init [.input (.grant hNew false), .input (.transmitted 4 true),
  .input (.transmitted 4 false)]).1.st.harq.procs 4).pending == false

-- F9/F10: nothing else is modelled for the retransmission on another configured grant.

-- F11: a Padding BSR is generated from the padding bits of the MAC PDU.
def padRun (p : Nat) := bsr.run bsr.init [.input (.setData 1 100), .input (.setData 2 100),
  .input .pduWithBsrTransmitted, .input (.padding p), .input (.evaluate true false false true)]
#guard (padRun 24).2 == [.cancelSr, .instructMultiplexingAssembly .longTruncated]
#guard (padRun 16).2 == [.cancelSr, .instructMultiplexingAssembly .shortTruncated]
#guard (padRun 48).2 == [.cancelSr, .instructMultiplexingAssembly .long]
#guard (padRun 8).2 == [.cancelSr]
def padRun1 (p : Nat) := bsr.run bsr.init [.input (.setData 1 100), .input .pduWithBsrTransmitted,
  .input (.padding p), .input (.evaluate true false false true)]
#guard (padRun1 16).2 == [.cancelSr, .instructMultiplexingAssembly .short]
-- Periodic BSR timer is not restarted for a truncated BSR but retxBSR-Timer is.
#guard ((padRun 24).1.timers.remaining .retx == some 20) && ((padRun 24).1.timers.remaining .periodic == none)
-- A regular BSR has precedence over the padding BSR.
#guard ((bsr.run bsr.init [.input (.setData 1 100), .input (.padding 100),
  .input (.evaluate true true false true)]).2 == [.instructMultiplexingAssembly .short])

-- F12: a Regular BSR triggered by retxBSR-Timer expiry handles logicalChannelSR-DelayTimer.
def bsrChsD : List BsrLch :=
  [{ id := 1, priority := 5, lcg := some 1, logicalChannelSrDelayTimerApplied := true },
   { id := 2, priority := 2, lcg := some 2 }]
def bsrCfgD : BsrConfig := { retxTicks := 2, srDelayTicks := some 7 }
def bsrD := (BsrMachine bsrCfgD bsrChsD).toMachine .canonical
#guard ((bsrD.run bsrD.init [.input (.setData 1 100), .input .pduWithBsrTransmitted, .input .newDataGrant,
  .tick, .tick]).1.timers.remaining .srDelay == some 7)
-- ... with a channel without the delay timer applied, the running timer is stopped.
#guard ((bsrD.run bsrD.init [.input (.setData 1 100), .input .pduWithBsrTransmitted, .input (.setData 2 100),
  .input .pduWithBsrTransmitted, .input .newDataGrant, .input (.setData 1 0),
  .tick, .tick]).1.timers.remaining .srDelay == none)

-- F13: cancelling all triggered BSRs when the grant fits all data but not the BSR CE is a choice.
#guard ((bsr.run bsr.init [.input (.setData 1 100), .input (.grantFitsAllData true)]).1.st.regular == false)
#guard ((bsr.run bsr.init [.input (.setData 1 100), .input (.grantFitsAllData false)]).1.st.regular == true)

-- F16: the DL RTT timer includes the UE-gNB RTT in NTN.
#guard ((drx.run drx.init [.input (.dlTx 3), .input (.firstSymbolAfterDlHarqFeedback 3 true true 5)]).1.timers.remaining (.rttDl 3) == some 7)
#guard ((drx.run drx.init [.input (.dlTx 3), .input (.firstSymbolAfterDlHarqFeedback 3 true false 0)]).1.timers.remaining (.rttDl 3) == none)
#guard ((drx.run drx.init [.input (.ulTx 3 .noTimer)]).1.timers.remaining (.rttUl 3) == none)
#guard ((drx.run drx.init [.input (.ulTx 3 (.ntn 4))]).1.timers.remaining (.rttUl 3) == some 6)
#guard ((drx.run drx.init [.input (.dlTx 3), .input (.firstSymbolAfterDlHarqFeedback 3 false true 0)]).1.timers.remaining (.rttDl 3) == some 2)

-- F18: the MPE P-MPR change trigger fires on a change from a value at or above mpe-Threshold,
-- while the current value is below it.
def phrM : PhrConfig := { phrCfg with mpeReportingFr2 := true, mpeThreshold := 10 }
def phrMm := (PhrMachine phrM).toMachine .canonical
#guard ((phrMm.run phrMm.init [.input (.mpe 12 0 0)]).1.st.mpeTriggered == true)
#guard ((phrMm.run phrMm.init [.input (.mpe 4 12 5)]).1.st.mpeTriggered == true)
#guard ((phrMm.run phrMm.init [.input (.mpe 4 12 2)]).1.st.mpeTriggered == false)
#guard ((phrMm.run phrMm.init [.input (.mpe 4 5 5)]).1.st.mpeTriggered == false)

-- F19: per-trigger cancellation of pending SRs.
#guard (srCancelledBy .bsr .bsrPduTransmitted) && (srCancelledBy .bsr .grantsFitAllData)
#guard !(srCancelledBy .bsr .triggerCancelled) && !(srCancelledBy .bsr .scellDeactivated)
#guard (srCancelledBy .preemptiveBsr .preemptiveBsrPduTransmitted)
#guard !(srCancelledBy .preemptiveBsr .grantsFitAllData)
#guard (srCancelledBy .bfrScell .bfrPduTransmitted) && (srCancelledBy .bfrScell .scellDeactivated)
#guard (srCancelledBy .bfrBfdSet .bfrPduTransmitted) && !(srCancelledBy .bfrBfdSet .scellDeactivated)
#guard (srCancelledBy .bfrBfdSetScell .scellDeactivated)
#guard (srCancelledBy .lbtFailure .lbtFailurePduTransmitted) && (srCancelledBy .lbtFailure .triggerCancelled)
#guard (srCancelledBy .timingAdvanceReport .triggerCancelled) && !(srCancelledBy .timingAdvanceReport .bsrPduTransmitted)
#guard (srCancelledBy .dsr .triggerCancelled) && (srCancelledBy .l1Report .triggerCancelled)
#guard (srCancelledBy .posGapRequest .triggerCancelled) && !(srCancelledBy .posGapRequest .scellDeactivated)
-- In the machine: a TAR-triggered SR is cancelled when the report is cancelled, not by a BSR PDU.
#guard ((sr.run sr.init [.input (.triggerBy .timingAdvanceReport), .input (.cancelEvent .bsrPduTransmitted)]).1.st.pending == true)
#guard ((sr.run sr.init [.input (.triggerBy .timingAdvanceReport), .input (.cancelEvent .triggerCancelled)]).1.st.pending == false)
#guard ((sr.run sr.init [.input .trigger, .input (.cancelEvent .triggerCancelled)]).1.st.pending == true)

-- A MAC reset cancels the triggered PHR and forgets that a first UL resource was seen (5.12).
#guard ((phr.run phr.init [.input (.event .configured), .input (.ulResources false false false),
  .input .macReset]).1.st == {})
#guard (phr.run phr.init [.input (.event .configured), .input .macReset,
  .input (.ulResources true false false)]).2 == []

-- MBS DRX: the on-duration timer starts after drx-SlotOffsetPTM, not at the cycle start.
def mbsC : MbsDrxConfig :=
  { mode := .multicastConfigured, onDurationTicks := 4, slotOffset := 3, longCycle := 20, startOffset := 0 }
def mbsM := (MbsDrxMachine mbsC).toMachine .canonical
#guard ((mbsM.run mbsM.init [.input (.beginningOfSubframe 0 0)]).1.timers.isRunning .slotOffsetPtm)
#guard !((mbsM.run mbsM.init [.input (.beginningOfSubframe 0 0)]).1.timers.isRunning .onDurationPtm)
#guard !(mbsActiveTime mbsC (mbsM.run mbsM.init [.input (.beginningOfSubframe 0 0), .tick, .tick]).1.timers)
#guard (mbsActiveTime mbsC (mbsM.run mbsM.init [.input (.beginningOfSubframe 0 0), .tick, .tick, .tick]).1.timers)
#guard ((mbsM.run mbsM.init (.input (.beginningOfSubframe 0 0) :: List.replicate 3 .tick)).1.timers.remaining .onDurationPtm == some 4)
-- A DRX Command during the wait cancels the start.
#guard !(mbsActiveTime mbsC (mbsM.run mbsM.init [.input (.beginningOfSubframe 0 0), .tick, .input .drxCommand, .tick, .tick, .tick]).1.timers)
-- No offset: immediate.
def mbsM0 := (MbsDrxMachine { mbsC with slotOffset := 0 }).toMachine .canonical
#guard ((mbsM0.run mbsM0.init [.input (.beginningOfSubframe 0 0)]).1.timers.isRunning .onDurationPtm)

-- SR overlap: the SR is prioritized only when its conditions hold.
def ovG (id prio : Nat) : OvGrant := { id := id, harq := 0, addr := .cRnti, priority := some prio }
def srX : SrCtx := { lchBasedPrioritization := true, lchPriority := 3 }
-- higher priority than the grant: prioritized, grant de-prioritized
#guard (evalSrOverlap srX [ovG 1 5]).prioritized && (evalSrOverlap srX [ovG 1 5]).deprioGrants == [1]
-- lower priority than the grant: de-prioritized SR
#guard !(evalSrOverlap srX [ovG 1 2]).prioritized
-- without lch-basedPrioritization an overlapping blocking grant wins
#guard !(evalSrOverlap { srX with lchBasedPrioritization := false } [ovG 1 5]).prioritized
-- a grant already de-prioritized or allowed simultaneously does not block
#guard (evalSrOverlap srX [{ ovG 1 2 with deprioritized := true }]).prioritized
#guard (evalSrOverlap { srX with lchBasedPrioritization := false } [{ ovG 1 2 with simultaneousWithSr := true }]).prioritized
#guard (evalSrOverlap { srX with lchBasedPrioritization := false } [{ ovG 1 2 with simultaneousWithSr := true }]).deprioGrants == []
-- an overlap with the RAR / MSGA PUSCH prevents the lch-based rule
#guard !(evalSrOverlap { srX with overlapsRarTempMsga := true } [ovG 1 5]).prioritized
-- SL-SCH overlap, not simultaneous: prioritized if the SL transmission is not prioritized
#guard (evalSrOverlap { srX with slSchOverlap := true, slSchPrioritized := false } []).prioritized
#guard !(evalSrOverlap { srX with slSchOverlap := true, slSchPrioritized := true } []).prioritized
#guard (evalSrOverlap { srX with slSchOverlap := true, slSchPrioritized := true, ulPrioritizationThres := some 4 } []).prioritized
#guard (evalSrOverlap { srX with slSchOverlap := true, ableSimultaneousSlSch := true, slSchPrioritized := true } []).prioritized
-- thresholds
#guard !(evalSrOverlap { srX with overlapsGap := true } [ovG 1 5]).prioritized
#guard (evalSrOverlap { srX with prohibitTimerRunning := true } [ovG 1 5]).deprioGrants == []
def srT : SrCtx :=
  { srX with slTriggered := true, slSrPriority := 2, overlapsUlSchPdu := true,
             slPrioritizationThres := some 3, ulPrioritizationThres := some 4,
             pduHighestLchPriority := 5 }
#guard (evalSrOverlap srT [ovG 1 1]).prioritized
-- The rules for an SR triggered as in 5.4.5 do not apply to an SR triggered by something else.
#guard !(evalSrOverlap { srX with bsrTriggered := false } [ovG 1 5]).prioritized
#guard !(evalSrOverlap { srT with prioritizedCeInPdu := true } [ovG 1 1]).prioritized

-- Sidelink coexistence: the NR alternative of the fourth condition holds with V2X grants too.
#guard ulOverSidelink { nrSlGrant := true, v2xCg := true, nrPrioritized := true, v2xPrioritized := true, simultaneousNr := true }
#guard !ulOverSidelink { nrSlGrant := true, v2xCg := true, nrPrioritized := true, v2xPrioritized := true }
#guard ulOverSidelink { nrSlGrant := true, nrPrioritized := false }
#guard !ulOverSidelink { nrSlGrant := true, nrPrioritized := true }

-- LCP at RLC SDU granularity: an SDU that fits into the grant is not cut by the Bj of
-- the first round; the first SDU that does not fit is cut to fill the grant.
def lc1 : LcpChannel := { id := 1, priority := 1, pbr := .finite 10, bsd := 5 }
def lc2 : LcpChannel := { id := 2, priority := 2, pbr := .finite 10, bsd := 20 }
def lg : LcpGrant := { scs := 0, puschDuration := 0, cell := 0 }
def sl1 : SduSlot := { cfg := lc1, sdus := [100, 100], bj := 50 }
def sl2 : SduSlot := { cfg := lc2, sdus := [100], bj := 200 }
#guard (lcpSdu 2 150 lg [sl1, sl2]).2.map (·.served) == [100, 46]
#guard (lcpSdu 2 150 lg [sl1, sl2]).2.map (·.sdus) == [[100], [54]]
#guard (lcpSdu 2 150 lg [sl1, sl2]).1 == 0
-- Bj of the first channel is negative after serving a whole SDU (NOTE 1).
#guard (lcpSdu 2 150 lg [sl1, sl2]).2.map (·.bj) == [-50, 154]
-- The byte-level allocation cuts the first SDU at Bj.
#guard (lcp 2 150 lg [{ cfg := lc1, avail := 200, bj := 50 }, { cfg := lc2, avail := 100, bj := 200 }]).2.map (·.served)
  == [50, 96]
-- A segment fills the grant: the grant is exhausted exactly when an SDU is cut.
#guard (lcpSdu 2 60 lg [{ sl1 with sdus := [30, 100] }]).1 == 0
#guard (lcpSdu 2 60 lg [{ sl1 with sdus := [30, 100] }]).2.map (·.sdus) == [[72]]
-- With enough grant everything is served and nothing is cut.
#guard (lcpSdu 2 400 lg [sl1, sl2]).2.map (·.sdus) == [[], []]
-- SDU-granular entity: the buckets fill up over ticks.
def lcpSduM := LcpSduMachine [lc1, lc2]
#guard (lcpSduM.run lcpSduM.init (List.replicate 5 .tick ++ [.grant 150 2 lg [(1, [100, 100], 0), (2, [100], 0)]])).2
  == [.served 1 100, .served 2 46, .leftover 0]
#guard (lcpSduM.run lcpSduM.init (List.replicate 5 .tick ++ [.grant 150 2 lg [(1, [100, 100], 0), (2, [100], 0)]])).1.chs.map (·.bj)
  == [-50, 4]

-- Equal service of equal priorities with the equalShare policy: both channels of equal
-- priority get the same number of bytes in the first turn, subheaders paid.
def eq1 : Slot := { cfg := { id := 1, priority := 3 }, avail := 100, bj := 0 }
def eq2 : Slot := { cfg := { id := 2, priority := 3 }, avail := 100, bj := 0 }
#guard (lcpWith .equalShare 2 104 lg [eq1, eq2]).2.map (·.served) == [50, 50]
#guard (lcpWith .equalShare 2 104 lg [eq1, eq2]).1 == 0
-- the list-order default serves the first channel before the second
#guard (lcpWith .listOrder 2 104 lg [eq1, eq2]).2.map (·.served) == [100, 0]

#guard preemptiveBsrKind true == .extendedPreemptive
#guard preemptiveBsrKind false == .preemptive

/-! ## Defects found by the second reading -/

-- Two procedures with a pending SR on one configuration: cancelling one keeps the other.
def twoSrs : List (TInput SrInput) :=
  [.input (.triggerBy .bsr), .input (.triggerBy .bfrScell), .input (.cancelEvent .bsrPduTransmitted)]
#guard (sr.run sr.init twoSrs).1.st.pending
#guard !(sr.run sr.init (twoSrs ++ [.input (.cancelEvent .bfrPduTransmitted)])).1.st.pending

-- A CS-RNTI grant with NDI = 0 (configured grant activation) is not a retransmission.
def gAct : UlGrantIn := { addr := .csRnti, harq := 1, ndi := false }
#guard (harq.run harq.init [.input (.grant (gC true) false), .input (.grant gAct false)]).2
  == (harq.run harq.init [.input (.grant (gC true) false)]).2
-- Deactivation stops no timer.
#guard grantRxCmds hc2 { gAct with cgDeactivation := true } == []

-- `lpwus-PDCCH-MonitoringTimer` running is Active Time.
#guard activeTime drx.init.timers { lpwusMonitoringRunning := true }

-- The BSR SR is cancelled by a covering PDU (not when a BSR was triggered since the assembly) or
-- by a grant that fits all data, and only then is the prohibit timer stopped.
def srBsrPend : SrState := { pendingSrs := [some .bsr] }
#guard (srCancelBsrStep srBsrPend (some .short) true false false).1.pendingSrs == []
#guard (srCancelBsrStep srBsrPend (some .shortTruncated) true false false).1.pendingSrs
  == [some .bsr]
#guard (srCancelBsrStep srBsrPend (some .refinedLong) false false false).1.pendingSrs
  == [some .bsr]
#guard (srCancelBsrStep srBsrPend (some .short) true false false).2.1 == [.stop .prohibit]
#guard (srCancelBsrStep srBsrPend (some .short) true true false).1.pendingSrs == [some .bsr]
#guard (srCancelBsrStep srBsrPend (some .short) true true false).2.1 == [.stop .prohibit]
-- Per-subject cancellation: only the SR triggered for that SCell goes, and a Pre-emptive BSR SR
-- only if it was triggered before the assembly.
#guard (srCancelItems [⟨.bfrScell, 1, true⟩, ⟨.bfrScell, 2, true⟩] .bfrPduTransmitted 1).1
  == [⟨.bfrScell, 2, true⟩]
#guard (srCancelItems [⟨.preemptiveBsr, 0, false⟩] .preemptiveBsrPduTransmitted 0).1.length == 1
#guard (srCancelItems [⟨.preemptiveBsr, 0, true⟩] .preemptiveBsrPduTransmitted 0).2
  == [.stop .prohibit]
#guard (srCancelItems [⟨.bsr, 0, true⟩] .grantsFitAllData 0).1.length == 1
#guard (srCancelBsrStep srBsrPend none false false true).1.pendingSrs == []
#guard (srCancelBsrStep srBsrPend none false false false).2.1 == []


-- Additional PUSCH allocations: two slots of two allocations of 4 symbols.
#guard cgGrantSymbols { nrofSlots := some 2, nrofPuschInSlot := some 2, length := 4 } 100
  == [100, 104, 114, 118]
#guard cgGrantSymbols { length := 4 } 100 == [100]
-- A Type 1 grant of mode-B UE-initiated CSI reporting carries no UL-SCH MAC PDU.
#guard ulSchDataGrants [⟨0, true, true⟩, ⟨1, true, false⟩, ⟨2, false, false⟩]
  == [⟨1, true, false⟩, ⟨2, false, false⟩]

end FiveGLean.TS38321.Tests
