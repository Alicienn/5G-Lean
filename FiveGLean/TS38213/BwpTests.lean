/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Bwp
import FiveGLean.TS38213.Type0Pdcch
import FiveGLean.TS38213.HarqAckExtra
import FiveGLean.TS38213.GroupCommonDci

/-! # TS 38.213 tests: bandwidth parts (12), Type0-PDCCH tables (13), Type-3 HARQ-ACK (9.1.4, 9.1.5),
group common DCI formats (11.2 to 11.4) -/

namespace FiveGLean.TS38213.BwpTests

open FiveGLean.TS38213.Bwp
open FiveGLean.TS38213.Type0Pdcch
open FiveGLean.TS38213.HarqAckExtra
open FiveGLean.TS38213.GroupDci

/-! ### Clause 12 -/

#guard bwpSetValid [0, 1, 2, 3]
#guard !bwpSetValid [0, 1, 2, 3, 4]
#guard firstActiveBwp (some 2) 0 == 2
#guard firstActiveBwp none 0 == 0
#guard defaultDlBwp none 0 == 0
#guard defaultDlBwp (some 3) 0 == 3
#guard linkedUlBwp 2 [0, 2] == some 2
#guard linkedUlBwp 1 [0, 2] == none
#guard centerFrequencyConfigValid 1 1 3500000 3500000
#guard !centerFrequencyConfigValid 1 1 3500000 3500500
#guard centerFrequencyConfigValid 1 2 3500000 3500500
#guard initialUlBwpSingleRbSet 1
#guard !initialUlBwpSingleRbSet 2
-- initial DL BWP from CORESET 0 when not provided
#guard (initialDlBwp none ⟨1, false, 10, 48, 0⟩).numRb == 48
#guard (initialDlBwp (some ⟨1, false, 0, 106, 0⟩) ⟨1, false, 10, 48, 0⟩).numRb == 106
-- BWP indicator
#guard activeBwpAfterIndicator [0, 1, 2] 0 2 == 2
#guard activeBwpAfterIndicator [0, 1, 2] 0 3 == 0
-- field adaptation: prepend zeros, keep least significant bits
#guard adaptField [true, false] 4 == [false, false, true, false]
#guard adaptField [true, false, true, true] 2 == [true, true]
#guard adaptField [true, false, true] 3 == [true, false, true]
#guard adaptBlocks [[true], [false, true]] 3 == [[false, false, true], [false, false, true]]
#guard adaptType2 [true, false, true] [true, true] 2 4 == ([false, true], [false, false, true, true])
-- DCI format 0_3/1_3: frequency domain resource assignment special patterns
#guard !fdraNotSpecial .type0 [false, false]
#guard fdraNotSpecial .type0 [false, true]
#guard !fdraNotSpecial .type1 [true, true]
#guard fdraNotSpecial .type1 [true, false]
#guard !fdraNotSpecial .dynamicSwitch [true, true]
#guard !fdraNotSpecial .dynamicSwitch [false, false]
#guard fdraNotSpecial .dynamicSwitch [true, false]
#guard bwpIndicatorApplied true [0, 1] 1 .type0 [false, true]
#guard !bwpIndicatorApplied false [0, 1] 1 .type0 [false, true]
#guard bwpIndicatorApplied true [0, 1] 1 .type0 [false, false] true
#guard !bwpIndicatorApplied true [0, 1] 2 .type0 [false, false] true
#guard scheduleOnDormantBwpUnexpected 3 3 .type1 [true, true] true
#guard !bwpIndicatorApplied true [0, 1] 2 .type0 [false, true]
#guard !bwpIndicatorApplied true [0, 1] 1 .type0 [false, false]
#guard scheduleOnDormantBwpUnexpected 3 3 .type1 [true, false]
#guard !scheduleOnDormantBwpUnexpected 3 3 .type1 [true, true]
#guard !scheduleOnDormantBwpUnexpected 2 3 .type1 [true, false]
-- switching delay window: from the end of the third symbol of the PDCCH slot to the scheduled slot
#guard dlChangeInterruptionStart 5 == 73
#guard dlChangeInterruptionEnd 5 2 == 98
#guard ulChangeInterruptionEnd 5 4 == 126
#guard inInterruption 5 2 73
#guard !inInterruption 5 2 72
#guard inInterruption 5 2 97
#guard !inInterruption 5 2 98
#guard slotOffsetAllowed 3 2
#guard !slotOffsetAllowed 1 2
#guard bwpChangeDciPositionOk 2
#guard !bwpChangeDciPositionOk 3
#guard linkedPdcchReference 20 31 == 31
#guard changeDciSlotAllowed 10 10 12
#guard !changeDciSlotAllowed 11 10 12
#guard changeDciSlotAllowed 13 10 12
#guard changeDciSlotAllowed 9 10 12
#guard type0MonitoredInActiveBwp ⟨1, false, 0, 106, 1⟩ ⟨1, false, 0, 48, 0⟩ false 10 48
#guard !type0MonitoredInActiveBwp ⟨1, false, 0, 106, 1⟩ ⟨1, false, 0, 48, 0⟩ false 80 48
#guard !type0MonitoredInActiveBwp ⟨0, false, 0, 106, 1⟩ ⟨1, false, 0, 48, 0⟩ false 10 48
#guard type0MonitoredInActiveBwp ⟨0, false, 0, 106, 1⟩ ⟨1, false, 0, 48, 0⟩ true 80 48
#guard ncdSsbSameQcl 3 3
#guard pdcchMonitoringExpected false
#guard !pdcchMonitoringExpected true
-- bwp-InactivityTimer: one tick per subframe (FR1) or half subframe (FR2)
#guard inactivityTick 5 false (some 3) == ⟨some 2, false⟩
#guard inactivityTick 5 false (some 1) == ⟨none, true⟩
#guard inactivityTick 5 true (some 1) == ⟨some 5, false⟩
#guard inactivityTick 5 false none == ⟨none, false⟩
#guard runTicks 5 5 (some 5)
#guard !runTicks 5 4 (some 5)
#guard ticksPerMs false == 1
#guard ticksPerMs true == 2
#guard slotsPerTick false 1 == 2
#guard slotsPerTick true 3 == 4
#guard timerExpiryInterruption false 1 9 3 == (20, 23)
#guard timerExpiryInterruption true 3 9 3 == (40, 43)
#guard timerChangeStart false 1 21 20 30 == 30
#guard timerChangeStart false 1 21 22 30 == 22
#guard timerChangeStart false 1 21 10 21 == 22

/-! ### Clause 13 -/

#guard coreset0Row .t0 0 == some ⟨1, 12, 2, 0, 0⟩
#guard coreset0Row .t0 11 == some ⟨1, 24, 3, 0, 0⟩
#guard coreset0Row .t0 12 == none
#guard coreset0Row .t1 14 == some ⟨1, 96, 3, 38, 38⟩
#guard coreset0Row .t1 15 == none
#guard coreset0Row .t1A 7 == some ⟨1, 96, 2, 16, 16⟩
#guard coreset0Row .t2 13 == some ⟨1, 48, 3, 20, 20⟩
#guard coreset0Row .t3 8 == some ⟨1, 96, 3, 28, 28⟩
#guard coreset0Row .t4 15 == some ⟨1, 48, 2, 16, 16⟩
#guard coreset0Row .t4A 3 == some ⟨1, 48, 1, 3, 3⟩
#guard coreset0Row .t5 8 == some ⟨1, 96, 3, 56, 56⟩
#guard coreset0Row .t6 9 == some ⟨1, 48, 3, 28, 28⟩
#guard coreset0Row .t7 8 == some ⟨2, 48, 1, -41, -42⟩
#guard coreset0Row .t7 9 == some ⟨2, 48, 1, 49, 49⟩
#guard coreset0Row .t7 11 == some ⟨2, 96, 1, 97, 97⟩
#guard coreset0Row .t8 4 == some ⟨3, 24, 2, -20, -21⟩
#guard coreset0Row .t8 7 == some ⟨3, 48, 2, 48, 48⟩
#guard coreset0Row .t9 3 == some ⟨1, 96, 2, 16, 16⟩
#guard coreset0Row .t10 6 == some ⟨2, 48, 1, -41, -42⟩
#guard coreset0Row .t10A 15 == some ⟨3, 48, 2, 48, 48⟩
#guard ((coreset0Row .t7 8).map (·.offset false)) == some (-41)
#guard ((coreset0Row .t7 8).map (·.offset true)) == some (-42)
#guard ((coreset0Row .t8 4).map (·.offset true)) == some (-21)
-- table choice
#guard coreset0Table 15 15 .minBw3Narrow false false == some .t0
#guard coreset0Table 15 15 .minBw5or10 false false == some .t1
#guard coreset0Table 15 15 .minBw5or10 true false == some .t1A
#guard coreset0Table 15 30 .minBw5or10 false false == some .t2
#guard coreset0Table 30 15 .minBw5or10 false false == some .t3
#guard coreset0Table 30 15 .minBw40OrNote17 false false == some .t5
#guard coreset0Table 30 30 .minBw5or10 false false == some .t4
#guard coreset0Table 30 30 .minBw5or10 true false == some .t4A
#guard coreset0Table 30 30 .minBw40OrNote17 false false == some .t6
#guard coreset0Table 120 60 .minBw5or10 false false == some .t7
#guard coreset0Table 120 120 .minBw5or10 false false == some .t8
#guard coreset0Table 120 120 .minBw5or10 false true == some .t10A
#guard coreset0Table 240 60 .minBw5or10 false false == some .t9
#guard coreset0Table 240 120 .minBw5or10 false false == some .t10
#guard coreset0Table 960 960 .minBw5or10 false true == some .t10A
#guard coreset0Table 60 60 .minBw5or10 false false == none
#guard coreset0Size .t1 3 == some (24, 3)
-- monitoring occasions, pattern 1
#guard monTableFor 1 == some .m11
#guard monTableFor 3 == some .m12
#guard monTableFor 5 == some .m12A
#guard monTableFor 4 == none
#guard monRow .m11 1 == some ⟨0, false, 2, 1, .evenOddCoreset⟩
#guard monRow .m11 15 == some ⟨10, false, 1, 2, .fixed 2⟩
#guard monRow .m12 2 == some ⟨5, false, 1, 2, .fixed 0⟩
#guard monRow .m12 14 == none
#guard monRow .m12A 9 == some ⟨10, true, 1, 2, .fixed 0⟩
#guard monRow .m12A 15 == none
-- index 0 of Table 13-11: O = 0, M = 1: slot n_0 = i (mu = 1), frame of 20 slots
#guard (monRow .m11 0).map (fun r => monitoringSlot r 1 3) == some (3, 0)
#guard (monRow .m11 0).map (fun r => monitoringSlot r 1 23) == some (3, 1)
-- index 1: M = 1/2, two sets per slot: indices 2 and 3 share the slot
#guard (monRow .m11 1).map (fun r => monitoringSlot r 1 2) == some (1, 0)
#guard (monRow .m11 1).map (fun r => monitoringSlot r 1 3) == some (1, 0)
-- index 2: O = 2 ms: n_0 = 4 + i for mu = 1
#guard (monRow .m11 2).map (fun r => monitoringSlot r 1 0) == some (4, 0)
#guard (monRow .m11 2).map (fun r => type0SlotsPattern1 r 1 0) == some [4, 5]
-- Table 13-12 index 2: O = 2.5 ms, mu = 3: 20 slots offset, 80 slots per frame
#guard (monRow .m12 2).map (fun r => monitoringSlot r 3 0) == some (20, 0)
#guard (monRow .m12 2).map (fun r => monitoringSlot r 3 60) == some (0, 1)
-- Table 13-12A with X = 2 ms (X is lost in the converted text)
#guard (monRow .m12A 9).map (fun r => monitoringSlot r 5 0) == some (200, 0)
-- Table 13-12A rows with X: X = 1.25 ms (μ = 5) and 0.625 ms (μ = 6) are both 40 slots
#guard (monRow .m12A 2).map (fun r => monitoringSlot r 5 0) == some (40, 0)
#guard (monRow .m12A 2).map (fun r => monitoringSlot r 6 0) == some (40, 0)
#guard (monRow .m12A 2).map (fun r => type0SlotsPattern1 r 5 0) == some [40, 44]
#guard (monRow .m12A 2).map (fun r => type0SlotsPattern1 r 6 0) == some [40, 48]
-- first symbol
#guard (monRow .m11 1).map (fun r => monFirstSymbol r 2 3) == some 2
#guard (monRow .m11 1).map (fun r => monFirstSymbol r 2 4) == some 0
#guard (monRow .m12 1).map (fun r => monFirstSymbol r 2 5) == some 7
#guard (monRow .m11 11).map (fun r => monFirstSymbol r 2 5) == some 2
-- patterns 2 and 3
#guard [0, 1, 2, 3, 4, 5, 6, 7].map pat23FirstSymbol13 == [0, 1, 6, 7, 0, 1, 6, 7]
#guard [0, 1, 2, 3, 4, 5, 6, 7].map pat23FirstSymbol14 == [0, 1, 2, 3, 12, 13, 0, 1]
#guard [0, 1, 2, 3].map pat23FirstSymbol15 == [4, 8, 2, 6]
#guard [0, 1, 2, 3].map pat23FirstSymbol15A == [2, 9, 2, 9]
#guard pat23FirstSymbol .t15 5 == 8
-- GSCN offsets
#guard gscnOffsetFr1 24 0 == some 1
#guard gscnOffsetFr1 25 255 == some 512
#guard gscnOffsetFr1 26 0 == some 513
#guard gscnOffsetFr1 27 0 == some (-1)
#guard gscnOffsetFr1 29 255 == some (-768)
#guard gscnOffsetFr1 30 0 == none
#guard gscnOffsetFr1 24 256 == none
#guard gscnOffsetFr2 12 255 == some 256
#guard gscnOffsetFr2 13 0 == some (-1)
#guard gscnOffsetFr2 14 0 == none
#guard secondSsbGscn 7500 (-768) == 6732

/-! ### Clauses 9.1.4 and 9.1.5 -/

#guard enhType3Index none == 0
#guard enhType3Index (some 3) == 3
#guard selectedCells ⟨[true, false, true], []⟩ == [0, 2]
#guard selectedHarq ⟨[true, true], [[true, false, true], [false, false, true]]⟩ 1 == [2]
#guard enhType3Sizes [⟨[true, false, true], [[true, true], [], [false, true]]⟩] 0 == some (2, [2, 1])
#guard enhType3Sizes [] 0 == none
#guard enhType3IndexFromMcs .f1_1 5 [] (fun _ => 0) == some 5
#guard enhType3IndexFromMcs .f1_3 0 [3, 1] (fun c => c * 10) == some 10
#guard enhType3IndexFromMcs .f1_3 0 [] (fun c => c * 10) == none
#guard nHarqProcesses none == 8
#guard nHarqProcesses (some 16) == 16
#guard nTbMax 2 true false false == 1
#guard nTbMax 2 false false false == 2
#guard nTbMax 2 true true false == 2
#guard nTbMax 2 true false true == 2
#guard type2MsbBits 5 0 1 == 4 && type2MsbBits 5 1 0 == 6 && type2MsbBits 5 1 1 == 5
#guard type2LsbBits 1 == 0 && type2LsbBits 2 == 2 && type2LsbBits 5 == 4
#guard interlaceNotSpecial 0 [true, false] && !interlaceNotSpecial 0 [true, true]
#guard interlaceNotSpecial 1 [true] && !interlaceNotSpecial 1 [false, false]
#guard nCbgPerTb true true 4 == 4
#guard nCbgPerTb true false 4 == 1
#guard ndiBits true == 1
#guard cbgConfigConsistent [4, 4]
#guard !cbgConfigConsistent [4, 6]
-- bits of a HARQ process
def p2 : T3Params := { nTb := 2, nCbg := 1, ndi := false, bundling := false }
def h2 : HarqProc := { acks := [[true], [false]] }
#guard procBits p2 h2 == [true, false]
#guard procBits p2 { h2 with reported := true } == [false, false]
#guard procBits p2 { acks := [] } == [false, false]
#guard procBits p2 { h2 with enabled := false } == []
#guard procBits { p2 with nTb := 1, bundling := true } { acks := [[true], [true]] } == [true]
#guard procBits { p2 with nTb := 1, bundling := true } { acks := [[true], [false]] } == [false]
#guard procBits { p2 with nTb := 1, bundling := true } { acks := [[true]] } == [true]
#guard procBits { p2 with nTb := 1, bundling := true } { acks := [[false]] } == [false]
#guard procBits { p2 with bundling := true } { acks := [[true], [false]] } == [false, false]
#guard procBits { p2 with ndi := true } { h2 with ndis := [true, false] } == [true, true, false, false]
#guard procBits { nTb := 1, nCbg := 4, ndi := false, bundling := false } { acks := [[true, false, true, true]] } ==
  [true, false, true, true]
#guard procBits { nTb := 1, nCbg := 4, ndi := false, bundling := false } { acks := [[true, false]] } ==
  [true, false, false, false]
#guard procBits { nTb := 1, nCbg := 4, ndi := false, bundling := false } { acks := [] } == [false, false, false, false]
#guard procBits { nTb := 1, nCbg := 4, ndi := true, bundling := false } { acks := [[true, false, true, true]], ndis := [true] } ==
  [true, false, true, true, true]
#guard repeatTbAck 4 true == [true, true, true, true]
#guard procBits { nTb := 1, nCbg := 4, ndi := false, bundling := false } { acks := [[true]], noCbgSupport := true } ==
  [true, true, true, true]
#guard procBits { nTb := 1, nCbg := 4, ndi := true, bundling := false } { acks := [[false]], ndis := [true], noCbgSupport := true } ==
  [false, false, false, false, true]
#guard singleTbAssociation [true] == [[true]]
#guard bundledAck { acks := [[true], [true]] }
-- codebook of two cells, 2 and 3 HARQ processes
#guard (type3Codebook [(p2, [h2, h2]), ({ p2 with nTb := 1 }, [h2, h2, h2])]).length == 4 + 3
#guard type3Codebook [(p2, [h2]), (p2, [{ h2 with enabled := false }, { acks := [[false], [true]] }])] ==
  [true, false, false, true]
#guard selectByMask [true, false, true] ["a", "b", "c"] == ["a", "c"]
#guard multiplexedHarqAck true [true] [false, false] == [false, false]
#guard multiplexedHarqAck false [true] [false, false] == [true]
#guard type12ProcessesInType3 [(0, 1)] [(0, 1), (0, 2)]
#guard !type12ProcessesInType3 [(0, 3)] [(0, 1), (0, 2)]
#guard fdraRequestPattern .type0 [false, false]
#guard !fdraRequestPattern .type0 [true, false]
#guard fdraRequestPattern .dynamicSwitch [true, true]
#guard !fdraRequestPattern .dynamicSwitch [true, false]
#guard type3RequestOnlyCells true true [(0, .type0, [false, false]), (1, .type1, [true, false]), (2, .type1, [true, true])] == [0, 2]
#guard type3RequestOnlyCells true false [(0, .type0, [false, false])] == []
#guard type3RequestOnlyCells false true [(0, .type0, [false, false])] == []
#guard type3ResponseTimeOk 100 10 110
#guard !type3ResponseTimeOk 100 10 109
#guard spatialBundlingConfigured true false true
#guard !spatialBundlingConfigured false false true
-- clause 9.1.5
#guard retxSlotValid 10 8 4
#guard !retxSlotValid 10 8 2
#guard retxSlotValid 10 20 (-7)
#guard retxOffset 0 == some (-7)
#guard retxOffset 31 == some 24
#guard retxOffset 32 == none
#guard retxOffsetFromDci .f1_1 7 == some 0
#guard retxOffsetFromDci .f1_3 7 == none
#guard retxOffsetFormat13 [(2, .type0, [false, false]), (1, .type0, [false, false]), (0, .type0, [true, false])] (fun c => 10 + c) == some 4
#guard retxOffsetFormat13 [(0, .type0, [true, false])] (fun c => c) == none
#guard retxPriority (some 1) == 1
#guard retxPriority none == 0
#guard poolIndex none == 0
#guard codebookPool true 1 == some 1
#guard codebookPool false 1 == none
#guard appendFirstToSecond [true] [false, false] == [false, false, true]
#guard totalHarqAckBits [true] [false, false] == 3
#guard appendDeferred [true] [false] none == [true, false]
#guard appendDeferred [true] [false] (some [true, true]) == [true, true, true, false]
#guard firstPucchMultiplexed 3 5
#guard !firstPucchMultiplexed 5 3
#guard powerHarqAckBits 2 3 4 == 9

/-! ### Clauses 11.2 to 11.4 -/

#guard groupSizes 10 4 == [3, 3, 2, 2]
-- DCI format 2_4 puts the smaller groups first: symbol 2 is in the first of two groups of 5
#guard groupSizesCeilLast 10 4 == [2, 2, 3, 3]
#guard cancelBit [true, false] 2 5 1 2 0 == false && cancelBit [true, false] 2 5 1 1 0 == true
#guard (groupSizes 30 14).sum == 30
#guard (groupSizes 30 14).take 3 == [3, 3, 2]
#guard groupSizes 28 14 == List.replicate 14 2
#guard preemptionSymbolsTotal 2 14 1 0 == some 56
#guard preemptionSymbolsTotal 2 14 0 1 == some 14
#guard preemptionSymbolsTotal 1 7 0 1 == none
#guard preemptionSymbolsTotal 4 14 1 1 == some 56
#guard preemptionFieldFits 20 6
#guard !preemptionFieldFits 20 7
#guard preemptionField (List.replicate 3 true ++ List.replicate 14 false ++ [true]) 3 == List.replicate 14 false
-- 14 symbols before a PDCCH at symbol 28, symbols 20 and 21 are uplink: 12 symbols remain
#guard (preemptionSymbols 28 14 (fun s => 20 ≤ s && s < 22)).length == 12
#guard preemptionSymbols 28 14 (fun _ => false) == List.range' 14 14
#guard preemptionSymbols 28 14 (fun s => 20 ≤ s && s < 22) |>.contains 22
#guard !(preemptionSymbols 28 14 (fun s => 20 ≤ s && s < 22)).contains 20
-- set0: 28 symbols, 14 groups of 2; bit 3 set: symbols 6 and 7 are pre-empted
def f0 : List Bool := [false, false, false, true] ++ List.replicate 10 false
#guard preemptedBit .set0 f0 28 100 6 0 == some true
#guard preemptedBit .set0 f0 28 100 7 99 == some true
#guard preemptedBit .set0 f0 28 100 8 0 == some false
#guard preemptedBit .set0 f0 28 100 28 0 == none
-- set1: 14 symbols, 7 groups of 2, 20 PRBs; pair 1 = (1, 0): first 10 PRBs of symbols 2 and 3
def f1 : List Bool := [false, false, true, false] ++ List.replicate 10 false
#guard preemptedBit .set1 f1 14 20 2 0 == some true
#guard preemptedBit .set1 f1 14 20 3 9 == some true
#guard preemptedBit .set1 f1 14 20 3 10 == some false
#guard preemptedBit .set1 f1 14 20 4 0 == some false
-- an odd PRB count: first half has the larger part
#guard preemptedBit .set1 f1 14 21 2 10 == some true
#guard preemptedBit .set1 f1 14 21 2 11 == some false
#guard noTransmissionAssumed false (some true)
#guard !noTransmissionAssumed true (some true)
#guard !noTransmissionAssumed false (some false)
#guard !noTransmissionAssumed false none
-- DCI format 2_4
#guard cancellationSymbols true 10 14 4 == 6
#guard cancellationSymbols false 10 14 4 == 10
#guard cancellationField [true, false, true, true, false, false] 1 4 false 3 == [false, true, true]
#guard cancellationField [true, false, true, true, false, false] 1 4 true 2 == [false, false]
-- 8 bits, 2 partitions of symbols, 10 symbols, 8 PRBs: group 0 has no bit, group 1 PRB group 0 (PRBs 0, 1)
def ci : List Bool := [false, false, false, false, true, false, false, false]
#guard cancelBit ci 2 10 8 5 0
#guard cancelBit ci 2 10 8 9 1
#guard !cancelBit ci 2 10 8 9 2
#guard !cancelBit ci 2 10 8 4 0
#guard cancelledPuschSymbols false 0 ci 2 10 8 [3, 4, 5, 6, 7] [0] == [5, 6, 7]
#guard cancelledPuschSymbols false 0 ci 2 10 8 [3, 4, 5, 6, 7] [4] == []
#guard cancelledPuschSymbols true 1 ci 2 10 8 [3, 4, 5, 6, 7] [0] == []
#guard cancelledPuschSymbols true 0 ci 2 10 8 [3, 4, 5, 6, 7] [0] == [5, 6, 7]
#guard cancelledSrsSymbols ci 2 10 8 [4, 5, 6, 9] [1] == [5, 6, 9]
#guard cancellationApplicable true 10 11
#guard !cancellationApplicable true 11 11
#guard cancellationApplicable false 20 11
#guard secondSchedulingUnexpected true 30 28
#guard !secondSchedulingUnexpected true 20 28
#guard !secondSchedulingUnexpected false 30 28
#guard firstCancellableSymbol 20 5 == 26
-- DCI format 2_2
#guard tpcBlock [false, true, false, false, true, false] 1 true == some ⟨2, some 0⟩
#guard tpcBlock [true, false, true] 0 false == some ⟨2, none⟩
#guard tpcBlock [true, false] 0 true == none
#guard tpcBlockPusch [true, true, false, true, true, true] 0 3 true false == some ⟨3, none⟩
#guard tpcBlockPusch [true, true, false, true, true, true] 0 3 false false == some ⟨3, none⟩
#guard tpcBlockLen true == 3
#guard targetCellOf none 4 == 4
#guard targetCellOf (some 2) 4 == 2
#guard tpcValueDb false ⟨3, none⟩ == some 3
#guard tpcValueDb true ⟨3, none⟩ == some 4
#guard tpcValueDb false ⟨0, some 1⟩ == some (-1)
-- DCI format 2_3
#guard dci23Applicable true false
#guard !dci23Applicable false false
#guard dci23FieldLen .typeA 3 true 3 == 6 + 2 + 3
#guard dci23FieldLen .typeA 3 false 0 == 6
#guard dci23FieldLen .typeA 3 false 1 == 7
#guard dci23FieldLen .typeB 3 true 0 == 4
#guard dci23StartBit true 10 20 == 20
#guard dci23StartBit false 10 20 == 10

end FiveGLean.TS38213.BwpTests
