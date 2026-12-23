/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.RateMatch
import FiveGLean.TS38214.VrbPrb
import FiveGLean.TS38214.CsiRsConfig
import FiveGLean.TS38214.Srs
import FiveGLean.TS38214.SpsCg
import FiveGLean.TS38214.FreqHop

/-!
# Tests of the resource mapping, CSI-RS configuration, SRS, configured grant and hopping models
-/

namespace FiveGLean.TS38214.MappingTests

/-! ### VRB-to-PRB interleaving -/

/-- The PRB-level mapping is a permutation of the BWP for every tested BWP and bundle size. -/
def vrbIsPerm (L nStart nSize : Nat) : Bool :=
  let img := (List.range nSize).map (vrbToPrb (some L) nStart nSize)
  (List.range nSize).all fun p => img.count p == 1

#guard (List.range 40).all fun nSize => (List.range 8).all fun nStart =>
  [2, 4].all fun L => vrbIsPerm L nStart (nSize + 1)
#guard (List.range 60).all fun n => ((List.range n).map (vrbBundleMap n)).mergeSort == List.range n
#guard (List.range 7).map (vrbBundleMap 7) == [0, 3, 1, 4, 2, 5, 6]
#guard (List.range 6).map (vrbBundleMap 6) == [0, 3, 1, 4, 2, 5]
#guard vrbNumBundles 0 100 2 == 50
#guard vrbNumBundles 1 100 2 == 51
#guard vrbBundleSize 1 100 2 0 == 1
#guard vrbBundleSize 1 100 2 50 == 1
#guard (List.range 51).foldl (fun a j => a + vrbBundleSize 1 100 2 j) 0 == 100
-- non-interleaved is the identity
#guard (List.range 30).all fun v => vrbToPrb none 3 30 v == v
-- first bundle of an even-aligned BWP stays, second VRB bundle goes to the middle
#guard vrbToPrb (some 2) 0 8 2 == 4

/-! ### PRB bundling -/

#guard prgSizeSelect .notConfigured false false 10 100 == .n2
#guard prgSizeSelect (.staticBundling .n4) true true 3 100 == .n4
#guard prgSizeSelect (.dynamicBundling [.n4] .n2) false true 100 100 == .n2
#guard prgSizeSelect (.dynamicBundling [.n4] .n2) true true 100 100 == .n4
#guard prgSizeSelect (.dynamicBundling [.n2, .wideband] .n4) true true 51 100 == .wideband
#guard prgSizeSelect (.dynamicBundling [.n2, .wideband] .n4) true true 50 100 == .n2
-- 3 PRBs of a 100 PRB bandwidth part are not wideband
#guard prgSizeSelect (.dynamicBundling [.n2, .wideband] .n4) true true 3 100 == .n2
#guard prgSizeSelect (.dynamicBundling [.wideband, .n4] .n2) true false 50 60 == .n4
#guard prgFirstSize 3 4 == 1
#guard prgLastSize 3 10 4 == 1
#guard prgLastSize 0 8 4 == 4
#guard prgIndex 3 4 3 == 0 && prgIndex 3 4 4 == 1
#guard prgN4Allowed 4 none && !prgN4Allowed 2 none && !prgN4Allowed 4 (some 2)
#guard prgEdgeSizes 3 10 4 == (1, 1)
#guard prgTciIndex false 10 0 == 0 && prgTciIndex false 10 1 == 1
#guard prgTciIndex true 10 4 == 0 && prgTciIndex true 10 5 == 1

/-! ### Rate matching -/

def rb8 : List Bool := [true, true, false, false, true, false, false, false]
def sym14 : List Bool := (List.replicate 4 true) ++ List.replicate 10 false
def patA : RmPattern := { rbBitmap := rb8, symBitmap := sym14, periodicityAndPattern := none }
def patB : RmPattern :=
  { rbBitmap := rb8, symBitmap := sym14 ++ sym14, periodicityAndPattern := some [true, false] }

#guard patA.reserved 0 20 5 0 0 && !patA.reserved 0 20 5 2 0 && !patA.reserved 0 20 5 0 4
-- two slot unit, pattern 10 over 4 slots: slots 0,1 of every 4 slots present, 2,3 absent
#guard patB.slotInBitmap 0 20 0 == some 0 && patB.slotInBitmap 0 20 1 == some 1
#guard patB.slotInBitmap 0 20 2 == none && patB.slotInBitmap 0 20 3 == none
#guard patB.slotInBitmap 0 20 4 == some 0
-- the pattern restarts at sfn mod 4 = 0: frame 1 slot 0 has index 20 = 5 * 4
#guard patB.slotInBitmap 1 20 0 == some 0
#guard rmPeriodicityLengthOk 40 && !rmPeriodicityLengthOk 3
#guard rmPeriodicityDurationOk 40 1000 && !rmPeriodicityDurationOk 40 2000 && rmPeriodicityDurationOk 20 2000
#guard rmPatternCountOk 4 4 && !rmPatternCountOk 5 0

def grp : RmGroups := { group1 := [0], group2 := [1] }
#guard rmPatternBlocked grp .dci10 0 && rmPatternBlocked grp .dci10 2
#guard !rmPatternBlocked grp (.dci11 false false) 0 && rmPatternBlocked grp (.dci11 true false) 0
#guard !rmPatternBlocked grp (.dci11 true false) 1 && rmPatternBlocked grp (.dci11 true true) 1
#guard rmPatternBlocked grp (.dci11 false false) 2
#guard rmPatternBlocked grp .spsActivatedBy10 1 && !rmPatternBlocked grp (.spsActivatedBy11 false true) 0
#guard rmPatternsUnavailable [patA, patB] grp (.dci11 true false) 0 20 5 0 0
#guard rmPatternsUnavailable [patA, patB] grp (.dci11 false false) 0 20 5 2 0 == false
#guard rmSsbUnavailable .commonRnti true true false && !rmSsbUnavailable .siRntiIndicator0 true true true
#guard !rmSsbUnavailable .dedicatedRnti true true false
#guard rmAl16Unavailable 8 true true true && !rmAl16Unavailable 16 true true true
#guard rmAssociatedDmrsRegs true [1, 2, 3] [2] == [1, 2, 3] && rmAssociatedDmrsRegs false [1, 2, 3] [2] == [2]

def crs : RmLteCrsCfg := { l1 := [1], l2 := [2], l3 := [3], l4 := [4], twoPools := true, perPool := true }
#guard rmLteCrsBlocked crs 0 == [1, 3] && rmLteCrsBlocked crs 1 == [2, 4]
#guard rmLteCrsBlocked { crs with perPool := false } 0 == [1, 2, 3, 4]
#guard rmLteCrsBlocked { crs with twoPools := false } 0 == [1, 3, 4]
#guard rmLteCrsApplies 15 && !rmLteCrsApplies 30

#guard zpTriggeredSet 0 == none && zpTriggeredSet 1 == some 1 && zpTriggeredSet 3 == some 3
#guard zpTriggeredSet 4 == none
#guard (List.range 4).map zpTriggerBits == [0, 1, 2, 2]
#guard zpUnavailable .periodic false .dci10 && !zpUnavailable .aperiodic true .dci10
#guard zpUnavailable .aperiodic true (.dci11 false false) && !zpUnavailable .semiPersistent false .dci10
#guard zpSpApplyFromSlot 10 2 == 17 && zpSpApplyFromSlot 10 2 0 0 3 == 20
#guard zpSpApplyFromSlot 10 2 1 0 3 == 23

/-! ### CSI-RS and CSI-IM configuration -/

#guard csiRsComboAllowed 1 .three .noCdm && !csiRsComboAllowed 2 .three .fdCdm2
#guard csiRsComboAllowed 32 .halfEven .cdm8Fd2Td4 && !csiRsComboAllowed 4 .one .cdm4Fd2Td2
#guard csiRsCdmGroups 24 .cdm8Fd2Td4 == 3 && csiRsCdmGroups 12 .cdm4Fd2Td2 == 3
#guard csiRsCdmGroups 16 .fdCdm2 == 8
#guard csiRsRePerPrb 1 .three == 3 && csiRsRePerPrb 8 .one == 8
#guard ([1, 2, 4, 8, 12, 16, 24, 32].all fun n => [CsiRsDensity.three, .one, .halfEven, .halfOdd].all fun d =>
  [CsiRsCdm.noCdm, .fdCdm2, .cdm4Fd2Td2, .cdm8Fd2Td4].all fun c =>
    !csiRsComboAllowed n d c || csiRsCdmGroups n c * c.groupSize == n)
#guard csiRsPrbPresent .halfEven 4 && !csiRsPrbPresent .halfEven 5 && csiRsPrbPresent .halfOdd 5
#guard csiRsInitialCrb 10 4 == 10 && csiRsInitialCrb 10 12 == 12
#guard csiRsBandwidth 10 100 4 200 == 100 && csiRsBandwidth 10 100 12 20 == 20
#guard csiRsBandwidth 10 100 100 52 == 10
#guard powerControlOffsetOk (-8) && powerControlOffsetOk 15 && !powerControlOffsetOk 16
#guard csiRsScramblingIdOk 1023 && !csiRsScramblingIdOk 1024
#guard csiRsFreqOccupationOk 8 24 && !csiRsFreqOccupationOk 6 24
#guard csiImRes .pattern0 3 5 == [(3, 5), (4, 5), (3, 6), (4, 6)]
#guard csiImRes .pattern1 0 2 == [(0, 2), (1, 2), (2, 2), (3, 2)]

/-! ### SRS -/

#guard srsPeriodicSlot 20 0 4 5 4 && !srsPeriodicSlot 20 0 5 5 4 && srsPeriodicSlot 20 1 4 10 4
#guard srsSpApplyFromSlot 10 2 == 17
#guard srsRefSlot 3 1 1 2 0 == 5 && srsRefSlot 3 1 3 2 0 == 14 && srsRefSlot 7 3 1 0 0 == 1
#guard srsAperiodicSlotNoList 3 1 1 2 0 == 5
#guard srsAperiodicSlotMixedNoList (fun s => s % 5 != 0) 50 3 1 1 3 0 == some 6 && srsAperiodicSlotMixedNoList (fun s => s % 5 != 0) 50 3 1 1 2 0 == some 6
#guard srsAperiodicSlotWithList (fun s => s % 5 != 0) 50 3 1 1 2 0 1 == some 7
#guard srsAperiodicSlotWithList (fun s => s % 5 != 0) 50 3 1 1 3 0 0 == some 6
#guard srsAperiodicSlotWithList (fun _ => false) 50 3 1 1 3 0 0 == none
#guard srsMinTriggerGap .codebook 10 == 10 && srsMinTriggerGap .beamManagement 10 == 24
#guard srsRepetitionOk 4 4 && !srsRepetitionOk 4 2 && !srsRepetitionOk 9 14
#guard srsHopMode false 4 1 == .none && srsHopMode true 4 4 == .none
#guard srsHopMode true 4 1 == .perSymbol && srsHopMode true 8 2 == .perRepetition
#guard srsHopRepetitionOk 8 2 && !srsHopRepetitionOk 6 4 && !srsHopRepetitionOk 2 2
#guard srsSwitchShape .t1r4 == (4, 1) && srsSwitchShape .t2r6 == (3, 2) && srsSwitchShape (.txRx 4) == (1, 4) && srsSwitchShape (.txRx 3) == (1, 4)
#guard srsDroppedByPucch .periodic .reportsOnly true && !srsDroppedByPucch .aperiodic .reportsOnly true
#guard srsDroppedByPucch .aperiodic .ackSrEtc true && !srsDroppedByPucch .periodic .ackSrEtc false
#guard pucchDroppedByAperiodicSrs .aperiodic .reportsOnly true 20 10 5 && !pucchDroppedByAperiodicSrs .aperiodic .reportsOnly true 12 10 5
#guard srsSymbolsKept [8, 9, 10, 11] [10, 11, 12] == [8, 9]
#guard srsDroppedBySrs .periodic .aperiodic && !srsDroppedBySrs .aperiodic .periodic
#guard srsPosSetSizeOk 16 && !srsPosSetSizeOk 17 && !srsPosSetSizeOk 0
#guard srsNrofPorts none == 1 && srsNrofPorts (some 4) == 4

/-! ### PDSCH processing time and configured grant -/

#guard pdschN1Cap1 1 true 0 == some 10 && pdschN1Cap1 1 false 0 == some 13
#guard pdschN1Cap1 0 false (pdschN10 true) == some 14 && pdschN1Cap1 0 false (pdschN10 false) == some 13
#guard pdschN1Cap1 4 true 0 == none && pdschN1Cap1 6 false 0 == some 192
#guard pdschN1Cap2Half 1 true == some 9 && pdschN1Cap2Half 2 true == some 18 &&
  pdschN1Cap2Half 2 false == none && pdschN1Cap2Half 3 true == none
#guard pdschD11TypeA 4 == 3 && pdschD11TypeA 9 == 0
#guard (List.range 15).map (fun l => pdschD11TypeBCap1 l 2) ==
  [0, 0, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
#guard pdschD11TypeBCap1 3 5 == 4 && pdschD11TypeBCap1 5 2 == 2
#guard pdschD11TypeBCap2 2 1 true == 3 && pdschD11TypeBCap2 2 1 false == 1
#guard pdschD11TypeBCap2 5 2 false == 2 && pdschD11TypeBCap2 8 2 false == 0
#guard pdschD3Cap2 true true true 2 == some 2 && pdschD3Cap2 false false true 2 == some 0 &&
  pdschD3Cap2 false true true 2 == none && pdschD3Cap2 true true false 2 == some 0
#guard pdschD2 false false false true false false 3 == 3 &&
  pdschD2 false false false false true true 3 == 0 && pdschD2 true false true true false false 3 == 0
-- mu = 1: 10 + 7 symbols of 2192 * 64 / 2 Tc
#guard pdschTproc1 10 0 0 0 1 0 0 == 10 * 70144
-- d3 (capability 2) lengthens the processing time like d1,1 and d2
#guard pdschTproc1 10 1 2 3 0 0 0 == 16 * 140288
#guard harqAckValid 1000 1000 0 && !harqAckValid 1000 1999 1000
#guard !pdschUsesCap2 true true 1 137 && pdschUsesCap2 true true 1 136 && pdschUsesCap2 true true 0 273
#guard pdschUsesCap2 true false 1 273
#guard !pdschCap2Enabled true true true && pdschCap2Enabled true true false &&
  !pdschCap2Enabled false true false
#guard minSchedZLow 2 == some 2 && minSchedZHigh 6 == some 16 && minSchedZLow 5 == none
#guard minSchedZUsed 1 true == 2 && minSchedApplySlot 4 3 == 7 && minSchedApplySlot 4 3 (some 9) == 9

#guard cgRv none 3 == 0 && cgRv (some rvSeq0231) 1 == 0 && cgRv (some rvSeq0231) 2 == 2
#guard cgRv (some rvSeq0231) 5 == 0 && cgRv (some rvSeq0231) 8 == 1
#guard cgRvOcc rvSeq0231 5 == 0 && cgRvOcc rvSeq0231 3 == 3
#guard cgInitialStartAllowed false rvSeq0231 none 1 4 && !cgInitialStartAllowed false rvSeq0231 none 2 4
#guard cgInitialStartAllowed false rvSeq0303 none 3 4 && !cgInitialStartAllowed false rvSeq0303 none 2 4
#guard cgInitialStartAllowed false rvSeq0000 none 7 8 && !cgInitialStartAllowed false rvSeq0000 none 8 8
#guard cgInitialStartAllowed false rvSeq0000 none 4 4
#guard cgInitialStartAllowed false rvSeq0303 (some 2) 1 8 && !cgInitialStartAllowed false rvSeq0303 (some 2) 3 8 && cgInitialStartAllowed false rvSeq0303 (some 2) 5 8
#guard !cgInitialStartAllowed true rvSeq0000 none 2 4
#guard !cgInitialStartAllowed false rvSeq0000 (some 2) 2 4 && cgInitialStartAllowed false rvSeq0000 (some 2) 3 4
#guard cgAllocations 4 2 3 2 2 == [(4, 2, 3), (4, 5, 3), (5, 2, 3), (5, 5, 3)]
#guard (List.range 4).map (cgSrsSetOfRepetition true 4) == [0, 1, 0, 1]
#guard (List.range 4).map (cgSrsSetOfRepetition false 4) == [0, 0, 1, 1]
#guard (List.range 2).map (cgSrsSetOfRepetition false 2) == [0, 1]
#guard cgRepetitionSlots (fun s => s % 4 != 3) 20 2 4 == [2, 4, 5, 6]
#guard cgSlotCounted [10, 11] (fun s => s == 13) && !cgSlotCounted [10, 13] (fun s => s == 13)
#guard cgRepetitions (some 4) 2 == 4 && cgRepetitions none 2 == 2

/-! ### Frequency hopping -/

#guard hopStartRbIntraSlot 10 50 100 0 == 10 && hopStartRbIntraSlot 10 50 100 1 == 60
#guard hopStartRbIntraSlot 80 50 100 1 == 30
#guard hopSymbols 14 == (7, 7) && hopSymbols 13 == (6, 7)
#guard hopStartRbInterSlot 10 50 100 4 == 10 && hopStartRbInterSlot 10 50 100 5 == 60
#guard hopStartRbInterSlotBundling 10 50 100 4 3 == 10 && hopStartRbInterSlotBundling 10 50 100 4 4 == 60
#guard hopStartRbInterRepetition 10 50 100 3 == 60
#guard puschHoppingNumOffsets 49 == 2 && puschHoppingNumOffsets 50 == 4
#guard puschHoppingPerformed true true && !puschHoppingPerformed false true

end FiveGLean.TS38214.MappingTests
