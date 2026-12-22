/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchRepetition
import FiveGLean.TS38213.PucchOverlap
import FiveGLean.TS38213.LinkRecovery
import FiveGLean.TS38213.PdcchBudget
import FiveGLean.TS38213.PowerControlExt

/-! # TS 38.213 tests: PUCCH repetition and overlap, RLM/BFR, PDCCH budget, power remainders -/

namespace FiveGLean.TS38213.RemainderTests

open PucchUci (Fmt)

/-! ### 9.2.4 SR occasions -/

#guard srSlotOccasion 1 0 7
#guard srSlotOccasion 10 3 13
#guard !srSlotOccasion 10 3 14
#guard srSlotOccasion 4 1 1
#guard !srSlotOccasion 0 0 5
-- 7-symbol period, start symbol 2, offset 0: occasions at symbols 2 and 9 of every slot
#guard srSymbolOccasion 7 2 2
#guard srSymbolOccasion 7 2 9
#guard !srSymbolOccasion 7 2 3
#guard srSymbolOccasion 2 3 1 && !srSymbolOccasion 2 3 0
#guard srTransmit true 2 2
#guard !srTransmit true 1 2
#guard !srTransmit false 14 2
#guard srPriority none == 0 && srPriority (some 1) == 1
#guard lrrConfig false 2 == 1 && lrrConfig true 2 == 2 && lrrConfig true 1 == 1

/-! ### 9.2.6 repetition -/

#guard repetitionCount true (some 4) (some 2) == some 4
#guard repetitionCount false (some 4) (some 2) == some 2
#guard repetitionCount true none (some 2) == some 2
#guard msg4Repetitions [4] 3 == some 4
#guard msg4Repetitions [1, 2, 4, 8] 2 == some 4
#guard repFirstSymbol 10 none == 10
#guard repFirstSymbol 10 (some 7) == 3
#guard (List.range 6).map (hopPrbPerSlot 5 40) == [5, 40, 5, 40, 5, 40]
#guard (List.range 8).map (hopPrbPerInterval 5 40 2) == [5, 5, 40, 40, 5, 5, 40, 40]
#guard repetitionPrb false false 0 5 40 1 == 5
#guard repetitionPrb true false 0 5 40 1 == 40
#guard repetitionPrb true true 4 5 40 5 == 40
#guard hopInterval (some 2) (some 4) == some 2 && hopInterval none (some 4) == some 4
-- paired spectrum: consecutive slots
#guard collectSlots (fun _ => true) 10 4 4 == [10, 11, 12, 13]
-- unpaired: slots 3 and 4 are DL-only and skipped
#guard collectSlots (fun n => n != 3 && n != 4) 2 3 20 == [2, 5, 6]
#guard collectSlots (fun _ => false) 0 3 5 == []
-- symbol level availability: UL at symbols 8-13, SSB at 10
#guard slotAvailable (fun s => if s < 8 then .D else .U) (fun _ => false) 8 4
#guard !slotAvailable (fun s => if s < 8 then .D else .U) (fun s => s == 10) 8 4
#guard !slotAvailable (fun s => if s < 8 then .D else .U) (fun _ => false) 6 4
#guard slotAvailable (fun _ => .F) (fun _ => false) 0 14
#guard repOutcome 14 4 false == .sent
#guard repOutcome 3 4 false == .tooFewSymbols
#guard repOutcome 14 4 true == .overlapDropped
#guard (repSchedule [4, 5, 6] (fun s => if s == 5 then 2 else 14) 4 (fun s => s == 6)).map (·.2)
  == [.sent, .tooFewSymbols, .overlapDropped]
#guard (repWinner [⟨.csiHigh, 0⟩, ⟨.harq, 2⟩, ⟨.sr, 1⟩]).map (·.kind) == some .harq
#guard (repWinner [⟨.sr, 3⟩, ⟨.sr, 1⟩]).map (·.startSlot) == some 1
#guard (repWinner ([] : List RepPucch)) == none
#guard (List.range 4).map (spatialSetting 4 true) == [0, 1, 0, 1]
#guard (List.range 8).map (spatialSetting 8 false) == [0, 0, 1, 1, 0, 0, 1, 1]
#guard (List.range 2).map (spatialSetting 2 false) == [0, 1]

/-! ### 9.2.5 timeline and overlap -/

#guard symbolsTc 0 1 == 140288 && symbolsTc 1 1 == 70144
#guard muMin [1, 0, 2] == 0
-- PDSCH ends at t = 0, N1 + d = 8 symbols at 30 kHz: HARQ-ACK PUCCH may start at 8 symbols
#guard ({ mu := 1, firstStart := 8 * 70144, pdsch := [⟨0, 8⟩], pdcchNoPdsch := [], dci := [] } : Timeline).ok
#guard !({ mu := 1, firstStart := 8 * 70144 - 1, pdsch := [⟨0, 8⟩], pdcchNoPdsch := [], dci := [] } : Timeline).ok
#guard ({ mu := 0, firstStart := 100, pdsch := [], pdcchNoPdsch := [], dci := [⟨0, 20⟩] } : Timeline).okSps
#guard overlapExpected false { mu := 0, firstStart := 0, pdsch := [⟨0, 8⟩], pdcchNoPdsch := [], dci := [] }
#guard !overlapExpected true { mu := 0, firstStart := 0, pdsch := [⟨0, 8⟩], pdcchNoPdsch := [], dci := [] }
#guard csiUpdateNotRequired 1 0 [10] 5
#guard !csiUpdateNotRequired 1 1000000 [10] 5

private def r (f d : Nat) (k : UciKind) (fmt : Fmt) (prio : Nat := 0) : Res :=
  { first := f, dur := d, kind := k, fmt := fmt, prio := prio }

-- ordering: earlier first symbol first; same first symbol: longer first
#guard (sortRes [r 4 2 .sr .f0, r 0 2 .harq .f1, r 0 4 .csiHigh .f2]).map (fun x => (x.first, x.dur))
  == [(0, 4), (0, 2), (4, 2)]
-- merge: [0,4) and [2,4) and [3,2) overlap and are merged; [10,2) is untouched
private def mergeFirst (g : List Res) : Res :=
  match g with
  | [] => { first := 0, dur := 0, kind := .sr, fmt := .f0 }
  | h :: _ => { h with dur := (g.map (fun x => x.first + x.dur)).foldl max 0 - h.first }
#guard (mergeLoop false mergeFirst 5 [r 0 4 .harq .f2, r 2 4 .csiHigh .f2, r 10 2 .sr .f1, r 5 2 .sr .f0]).map
    (fun x => (x.first, x.dur)) == [(0, 7), (10, 2)]
-- different priority indexes are not merged without uci-MuxWithDiffPrio
#guard (mergeLoop false mergeFirst 5 [r 0 4 .harq .f1 0, r 2 4 .harq .f1 1]).length == 2
#guard (mergeLoop true mergeFirst 5 [r 0 4 .harq .f1 0, r 2 4 .harq .f1 1]).length == 1
-- exclusions
#guard (excludeRes false [r 0 2 .harq .f0, r 0 2 .csiHigh .f2]).length == 1
#guard (excludeRes true [r 0 2 .harq .f0, r 0 2 .csiHigh .f2]).length == 2
#guard (excludeRes false [r 0 2 .harq .f1, r 8 2 .csiHigh .f3]).length == 1
#guard (excludeRes false [r 0 2 .harq .f1, r 8 2 .csiHigh .f2]).length == 2
#guard (excludeRes false [r 0 2 .harq .f1, r 0 2 .csiHigh .f2]).length == 1
#guard (excludeRes false [({ first := 0, dur := 2, kind := .sr, fmt := .f0, positive := false } : Res),
  r 8 2 .harq .f1]).length == 1
-- CSI resources
#guard (csiResources [⟨2, 0, 2, .f2⟩, ⟨0, 4, 2, .f2⟩, ⟨1, 1, 4, .f2⟩]).map (·.pri) == [0, 2]
#guard (csiResources [⟨0, 0, 2, .f3⟩, ⟨1, 4, 2, .f2⟩, ⟨2, 6, 2, .f3⟩]).map (·.pri) == [0, 1]
#guard (csiResources [⟨0, 0, 2, .f3⟩, ⟨1, 4, 2, .f3⟩]).map (·.pri) == [0]
#guard (csiResources []).isEmpty
#guard csiWinner 3 1 == 1 && csiWinner 1 3 == 0
#guard finalAction true == .multiplexInPusch true && finalAction false == .transmitPucch
#guard timelineApplies false false == false && timelineApplies true false

/-! ### Clauses 5 and 6 -/

#guard rlmTable 4 == some (2, 2) && rlmTable 8 == some (6, 4) && rlmTable 64 == some (8, 8)
#guard rlmTable 16 == none
-- Q_out = -8, Q_in = -6 (dB): all worse -> out of sync; one better -> in sync; else nothing
#guard rlmIndication (-8) (-6) [-10, -9] == some .outOfSync
#guard rlmIndication (-8) (-6) [-10, -5] == some .inSync
#guard rlmIndication (-8) (-6) [-7, -10] == none
#guard rlmIndication (-8) (-6) [] == none
#guard indicationPeriod none [20, 40] == 20
#guard indicationPeriod none [5] == 10
#guard indicationPeriod (some 160) [20] == 160
#guard (defaultRlmRs 2 [⟨1, 40, true⟩, ⟨2, 20, true⟩, ⟨3, 20, true⟩, ⟨4, 10, false⟩]).map (·.coreset) == [3, 2]
#guard (defaultRlmRs 4 [⟨1, 40, true⟩, ⟨4, 10, false⟩]).map (·.coreset) == [1]
#guard tciRsChoice true false == some 1 && tciRsChoice false true == some 2 && tciRsChoice true true == none
#guard beamFailureInstance (-8) [-10, -9]
#guard !beamFailureInstance (-8) [-10, -7]
#guard !beamFailureInstance (-8) []
#guard bfiPeriod [1] == 2 && bfiPeriod [20, 5] == 5
-- candidates: SSB level as measured, CSI-RS after subtracting powerControlOffsetSS
#guard (reportedCandidates (-100) [⟨0, -90, false, 0⟩, ⟨1, -95, true, 10⟩, ⟨2, -105, false, 0⟩, ⟨3, -85, true, 3⟩]).map (·.idx)
  == [0, 3]
#guard (bestCandidate (-100) [⟨0, -90, false, 0⟩, ⟨3, -85, true, 3⟩]).map (·.idx) == some 3
#guard (bestCandidate (-100) [⟨2, -105, false, 0⟩]).isNone
#guard scellHasCandidate (-100) [⟨0, -90, false, 0⟩] && !scellHasCandidate (-100) []
#guard newBeamSymbol 100 == 128
#guard bfrWindowStart 10 1 none == 14 && bfrWindowStart 10 0 (some 3) == 17 &&
  bfrWindowStart 10 3 (some 3) == 38
#guard (defaultBfdSet 2 [⟨1, 40, true⟩, ⟨2, 20, true⟩, ⟨3, 20, true⟩]).map (·.coreset) == [3, 2]

-- RLF state machine: N310 = 3, N311 = 2, T310 = 100 ms
private def rcfg : RlfCfg := { n310Max := 3, n311Max := 2, t310Ms := 100 }
private def feed (l : List SyncIndication) : RlfState := l.foldl (RlfState.indicate rcfg) {}
#guard (feed [.outOfSync, .outOfSync]).t310 == none
#guard (feed [.outOfSync, .outOfSync, .outOfSync]).t310 == some 100
#guard (feed [.outOfSync, .outOfSync, .inSync, .outOfSync]).t310 == none
#guard (feed [.outOfSync, .outOfSync, .outOfSync, .inSync]).t310 == some 100
#guard (feed [.outOfSync, .outOfSync, .outOfSync, .inSync, .inSync]).t310 == none
#guard (feed [.outOfSync, .outOfSync, .outOfSync, .inSync, .outOfSync, .inSync]).t310 == some 100
#guard !((feed [.outOfSync, .outOfSync, .outOfSync]).elapse 99).failed
#guard ((feed [.outOfSync, .outOfSync, .outOfSync]).elapse 100).failed

-- BFD: max count 3, timer 10
private def bcfg : BfdCfg := { maxCount := 3, timerMs := 10 }
#guard ((({} : BfdState).instance bcfg).instance bcfg).bfiCounter == 2
#guard !((({} : BfdState).instance bcfg).instance bcfg).triggered
#guard (((({} : BfdState).instance bcfg).instance bcfg).instance bcfg).triggered
#guard ((({} : BfdState).instance bcfg).elapse 10).bfiCounter == 0
#guard ((({} : BfdState).instance bcfg).elapse 4).bfiCounter == 1

/-! ### 10.1 and 10.4 -/

#guard maxCandidatesPerSpan 0 (4, 3) == some 28 && maxCandidatesPerSpan 1 (2, 2) == some 12
#guard maxCandidatesPerSpan 2 (2, 2) == none
#guard maxCcesPerSpan 1 (7, 3) == some 56 && maxCcesPerSpan 0 (2, 2) == some 18
#guard maxCandidatesPerGroup 5 (4, 1) == some 20 && maxCandidatesPerGroup 5 (8, 1) == none
#guard maxCandidatesPerGroup 6 (8, 4) == some 20 && maxCandidatesPerGroup 6 (4, 2) == some 10
#guard maxCcesPerGroup 5 (4, 2) == some 32 && maxCcesPerGroup 6 (4, 1) == some 16
#guard cellCapacity none 3 2 2 == 7 && cellCapacity (some 6) 3 2 2 == 6
-- 4 cells at 15 kHz, 4 at 30 kHz, capability 4: shares of 44 and 36
#guard multiCellBudget 4 [4, 4] 0 44 == 4 * 44 * 4 / 8
#guard multiCellBudget 4 [4, 4] 1 36 == 72
#guard multiCellBudget 4 [2, 1] 0 44 == 88
#guard multiCellBudget 4 [] 0 44 == 0
#guard countNonOverlapped [⟨0, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩] == 3
private def ss (i m : Nat) (cs : List Nat) : SsAlloc := ⟨i, m, cs.map (⟨0, 0, ·⟩)⟩
-- budget 10 candidates and 8 CCEs: set 1 takes 4 + 4 CCEs, set 2 overlaps 2 of its CCEs
#guard (allocUss 10 8 [] [ss 1 4 [0, 1, 2, 3], ss 2 4 [2, 3, 4, 5], ss 3 4 [8, 9]]).map (·.id) == [1, 2]
-- stops at the first set that does not fit, even if a later one would
#guard (allocUss 10 8 [] [ss 1 4 [0, 1], ss 2 8 [4], ss 3 1 [9]]).map (·.id) == [1]
#guard (allocUss 10 3 [⟨0, 0, 0⟩] [ss 1 4 [0, 1, 2, 3]]).map (·.id) == [1]
#guard (allocUss 10 2 [⟨0, 0, 0⟩] [ss 1 4 [0, 1, 2, 3]]).isEmpty
#guard ussBudget 44 20 == 24 && ussBudget 10 20 == 0
#guard cssWithinBudget 20 30 44 56 && !cssWithinBudget 45 30 44 56
#guard (typeDWinner [⟨1, 0, true⟩, ⟨0, 5, false⟩, ⟨1, 2, true⟩, ⟨2, 1, true⟩]).map (fun s => (s.cell, s.ssIndex))
  == some (1, 0)
#guard (typeDWinner [⟨2, 3, false⟩, ⟨0, 5, false⟩, ⟨0, 4, false⟩]).map (fun s => (s.cell, s.ssIndex))
  == some (0, 4)
#guard (typeDWinner []).isNone

-- CCE-to-REG: 24 RBs, 2 symbols -> 8 CCEs
#guard numCces 24 2 == 8
#guard cceRegs 48 6 none 2 == [12, 13, 14, 15, 16, 17]
-- interleaved, L = 6, R = 2, N_REG = 48 -> 8 bundles, C = 4
#guard (List.range 8).map (interleaveF 48 6 2 0) == [0, 4, 1, 5, 2, 6, 3, 7]
#guard (List.range 8).map (interleaveF 48 6 2 3) == [3, 7, 4, 0, 5, 1, 6, 2]
#guard (cceBundles 48 6 (some (2, 0)) 3) == [5]
#guard cceRegs 48 6 (some (2, 0)) 3 == [30, 31, 32, 33, 34, 35]
-- L = 2: three bundles per CCE; the interleaver is a permutation of the 24 bundles
#guard (((List.range 24).map (interleaveF 48 2 3 0)).mergeSort (· ≤ ·)) == List.range 24
#guard (((List.range 24).map (interleaveF 48 2 6 7)).mergeSort (· ≤ ·)) == List.range 24
#guard (((List.range 8).map (interleaveF 48 6 2 5)).mergeSort (· ≤ ·)) == List.range 8
#guard ((List.range 8).flatMap (cceRegs 48 6 (some (2, 0)))).mergeSort (· ≤ ·) == List.range 48

#guard switchDelayMin 0 false == some 25 && switchDelayMin 0 true == some 10
#guard switchDelayMin 3 false == some 40 && switchDelayMin 3 true == none
#guard switchDelayMin 6 false == some 320 && switchDelayMin 5 false == some 160
-- PDCCH ends before symbol 20 of the slot counting from 0, delay 25: first slot start >= 45 is slot 4 (56)
#guard switchSlot 20 25 1 == 4
#guard switchSlot 20 25 4 == 4
#guard switchSlot 20 36 4 == 4 && switchSlot 20 40 4 == 8
#guard (({} : SsgState).byDci (some 5)).group == 1
#guard ((({} : SsgState).byDci (some 5)).slot).timer == some 4
#guard (((({} : SsgState).byDci (some 2)).slot).slot).group == 0
#guard (({ group := 1, timer := some 3 } : SsgState).byDci (some 5)).timer == some 5
#guard (({} : SsgState).byFlag (some 5) true).group == 1
#guard (({ group := 1, timer := some 5 } : SsgState).byFlag (some 5) false) == {}
#guard adaptField false 2 1 0 == .noSkip && adaptField false 2 1 1 == .skip 0
#guard (List.range 4).map (adaptField false 3 2) == [.noSkip, .skip 0, .skip 1, .skip 2]
#guard (List.range 4).map (adaptField false 2 2) == [.noSkip, .skip 0, .skip 1, .reserved]
#guard (List.range 4).map (adaptField true 0 2) == [.group 0, .group 1, .group 2, .reserved]
#guard (List.range 2).map (adaptField true 0 1) == [.group 0, .group 1]
#guard (List.range 4).map (adaptField true 1 2) == [.group 0, .group 1, .skip 0, .reserved]
#guard (List.range 4).map (adaptField true 2 2) == [.group 0, .group 1, .skip 0, .skip 1]

/-! ### Clause 7 remainders -/

#guard referenceSignalPower 1000 false (some 3000) == 1000
#guard referenceSignalPower 1000 true (some 3000) == 4000
#guard referenceSignalPower 1000 true none == 1000
#guard pathLoss 1000 (-100000) == 101000
#guard selectPlRs { dedicated := false } == .mibSsb
#guard selectPlRs {} == .mibSsb
#guard selectPlRs { plRsProvided := true, rarOrType2 := true } == .prachRs
#guard selectPlRs { plRsProvided := true, dci00 := true, pucchSpatial := true } == .pucchRs
#guard selectPlRs { plRsProvided := true, dci00 := true, defaultBeam00 := true } == .coresetTypeD
#guard selectPlRs { plRsProvided := true, dci00 := true } == .id0
#guard selectPlRs { defaultBeamSrs := true } == .srsRs
#guard selectPlRs { plRsProvided := true, hasSri := true, sriPcProvided := true } == .sriMapped
#guard selectPlRs { plRsProvided := true, hasSri := false, sriPcProvided := true } == .id0
-- Δ_TF = 10 log10(2^(1.25 BPRE) - 1): BPRE = 1 -> 1.394 dB, BPRE = 2 -> 6.68 dB, BPRE = 0.5 -> -2.66 dB
#guard ((deltaTfMdb 1 1 100).getD 0 - 1394).natAbs ≤ 6
#guard ((deltaTfMdb 2 1 100).getD 0 - 6682).natAbs ≤ 6
#guard ((deltaTfMdb 1 2 100).getD 0 - (-2658)).natAbs ≤ 6
-- beta offset 2 adds 3.01 dB
#guard ((deltaTfMdb 1 1 200).getD 0 - 4404).natAbs ≤ 6
#guard deltaTfMdb 0 5 100 == none
#guard deltaTf false 1 1 100 == 0
#guard bpreData 1000 500 == (1000, 500)
-- CSI only: Qm = 2, R = 0.5, beta = 2.0 -> BPRE 0.5
#guard ((deltaTfMdb (bpreCsi 2 512 200).1 (bpreCsi 2 512 200).2 100).getD 0 - (-2658)).natAbs ≤ 6

private def pp : PuschPower where
  pcmax := 23000
  p0 := -80000
  mu := 1
  mRb := 50
  alphaPct := 80
  pl := 100000
  deltaTf := 0
  f := 0
-- -80 + 20.0 + 80 = 20.0 dBm (bw term 10 log10(100) = 20 dB)
#guard (puschFormula pp - 20000).natAbs ≤ 2
#guard (phType1Actual pp - 3000).natAbs ≤ 2
#guard puschPower pp == puschFormula pp
#guard phType1Actual { pp with p0 := -70000 } < 0
#guard puschPower { pp with p0 := -70000 } == 23000
#guard phType1Reference 23000 (-80000) 80 100000 0 == 23000
-- the closed loop state f(i, 0) reduces the headroom
#guard phType1Reference 23000 (-80000) 80 100000 3000 == 20000
#guard phType3Reference 23000 (-80000) 100 100000 0 == 3000
#guard phrChoice true true == .type1 && phrChoice false false == .type1
#guard phrChoice true false == .type1 && phrChoice false true == .type3
#guard phrActual 10 20 && !phrActual 30 20
private def sp : SrsPower := { pcmax := 23000, p0 := (-80000), mu := 1, mSrs := 50, alphaPct := 80, pl := 100000, h := 0 }
#guard (phType3Actual sp - 3000).natAbs ≤ 2
-- Msg3
#guard msg3P0 (-100000) 1000 == -99000
#guard msg3Alpha none == 100 && msg3Alpha (some 80) == 80
-- plenty of room: ramp-up request of 6 dB fully applied, delta_msg2 = 2 dB
#guard msg3F0 23000 (-100000) 20000 100000 0 2000 6000 == 3000
-- little room: only 1 dB left below P_CMAX
#guard msg3F0 23000 (-80000) 20000 82000 0 2000 6000 == 2000 + 0
#guard msg3F0 23000 (-80000) 20000 80000 0 0 6000 == 3000
#guard msg3Power { pp with p0 := -99000, alphaPct := 100, mRb := 50 } 6000 2000
  == min 23000 (-99000 + 20000 + 100000 + 0 + msg3F0 23000 (-99000) 20000 100000 0 2000 6000)

end FiveGLean.TS38213.RemainderTests
