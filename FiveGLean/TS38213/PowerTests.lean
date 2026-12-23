/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.ClosedLoop
import FiveGLean.TS38213.PuschParams
import FiveGLean.TS38213.PathLossRs
import FiveGLean.TS38213.PucchSrsPower
import FiveGLean.TS38213.PowerPriority
import FiveGLean.TS38213.PowerHeadroom

/-! Worked examples of the clause 7 rules of TS 38.213. -/

namespace FiveGLean.TS38213

open Loop PuschParam Pl Pucch Prio Phr

/-! ### Closed loop -/

private def cmds : List Tpc := [⟨5, 1000⟩, ⟨12, -1000⟩, ⟨20, 3000⟩, ⟨21, 1000⟩]

#guard windowSum cmds 0 12 == 0
#guard windowSum cmds 12 20 == 3000
#guard accumulate cmds 0 0 [12, 20, 30] == 4000
#guard accumulate cmds 0 0 [30] == 4000
#guard prevOffset (fun i => [3, 7, 7, 9].getD i 0) 3 == some 1
#guard prevOffset (fun i => [3, 7, 9, 9].getD i 0) 3 == some 2
#guard prevOffset (fun _ => 4) 3 == none
#guard pucchState 1000 cmds 0 30 true false == 1000
#guard pucchState 1000 cmds 0 30 false false == 5000
#guard srsAccumulated 1000 cmds 12 20 false true == 4000
#guard srsState true 7 9 == 7 && srsState false 7 9 == 9
#guard kDynamic 3 10 == 6 && kConfigured 14 [4, 2] == 28 && kPucch none 10 14 [2] == 28
#guard mayPostpone 10 12 5 && !mayPostpone 10 16 5
#guard puschLoopAllowed true false 1 && !puschLoopAllowed true true 1
#guard !pucchLoopAllowed true true false true 1
#guard tpcForLoop 1 (some 2) 0 == 1 && tpcForLoop 1 (some 2) 1 == 2 && tpcForLoop 3 none 1 == 3
#guard resetOnReconfig true false [1, 2] == [0, 0]
#guard resetLoops 3 (some [(3, 1), (2, 0)]) false == [1]
#guard resetLoops 0 (some [(3, 1)]) true == [1]
#guard rampUp 23000 20000 6000 == 3000 && rampUp 23000 24000 6000 == 0
#guard pucchG0 23000 20000 1000 6000 == 3000
#guard pucchDeltaSource false (some 10) 50 == .recoveryDci
#guard pucchDeltaSource true (some 10) 30 == .successRar

/-! ### PUSCH parameter set -/

#guard jOf {} 5 == 2
#guard jOf { rarGrant := true } 5 == 0
#guard jOf { configured := true } 5 == 1
#guard jOf { hasSri := true, sriPc := true } 5 == 5
#guard nominal0 (-100000) (some 1000) == -99000 && nominal0 (-100000) none == -100000
#guard nominal0MsgA none (-100000) none (some 2000) == -98000
#guard alpha0 true (some 70) (some 80) none false == 70
#guard alpha0 false (some 70) (some 80) (some 90) true == 90
#guard cgP0 .i00 1 2 == [1] && cgP0 .i01 1 2 == [2] && cgP0 .i11 1 2 == [1, 2]
#guard olpcSource (some 3) 2 == .p0Set 2 2
#guard olpcBoth none == (.alphaSet 1, .alphaSet 2)
#guard defaultAlphaPositions false .i11 == [1]
#guard setOfSri [(0, 4), (1, 7)] 1 == some 7
#guard setsOfTwoSriNonCodebook [(0, 4), (1, 7)] (fun _ f => f + 1) 0 0 == (some 4, some 7)
#guard p0OfSriOlpc [(7, [100, 200])] [(1, 7)] 1 == some 100
#guard (secondRs (1, 2) (3, 4) (5, 6) false 9).f == 9

/-! ### Path loss reference signals -/

#guard maintainedRs [1, 2, 3, 4, 5] [1, 2, 3, 5] && !maintainedRs [1, 2, 3, 4, 5] [1, 2, 3, 4, 5]
#guard rsUpdateSlot 10 1 10 (some 4) == 49
#guard prachOffset true 100 30 == 70 && prachOffset false 100 30 == 100
#guard cgRs { rrcGrant := true, update := true, fromSrsIndicator := 3, index := 4 } == 3
#guard cgRs { rrcGrant := true, index := 4 } == 4
#guard cgRs {} == 0
#guard mappedRs (macCeUpdate true [(0, 1), (2, 3)] 0 9) 0 == 9
#guard mappedRs (macCeUpdate false [(0, 1)] 0 9) 0 == 1
#guard pucchRs {} == .mibSsb
#guard pucchRs { defaultBeam := true } == .coresetTypeD
#guard pucchRs { rsProvided := true, spatialRelation := true } == .spatial
#guard pucchRs { rsProvided := true } == .id0
#guard srsDefaultRs [(3, [30]), (1, [10, 11])] [7, 2] == some 10
#guard srsDefaultRs [] [7, 2] == some 2
#guard posFallback true false false true == .drop
#guard posFallback false false false true == .mibSsb
#guard prachRefPower 1000 true (some 500) == 1500

/-! ### PUCCH and antenna ports -/

#guard p0Nominal (some (-90)) (some (-80)) true == -80 && p0Nominal none none false == 0
#guard p0OfRelation [(5, 1)] [(1, -700)] 5 == some (-700)
#guard p0Default [(3, 30), (1, 10)] == some 10
#guard deltaTfShort .f0 14 2 false 1 == some 0
#guard ((deltaTfShort .f1 14 14 false 2).getD 0 - 3010).natAbs ≤ 2
#guard ((deltaTfSmallUci 2 0 0 12).natAbs) ≤ 2
#guard nRe 1 8 4 == 32
private def mode1Ctx : ScaleCtx :=
  ⟨.mode1, true, 2, 4, 1, false⟩

#guard puschScale mode1Ctx == (2, 4)
#guard puschScale { mode := .mode2, indicatedPorts := 4, nonZeroPorts := 2 } == (2, 4)
#guard puschScale { mode := .fullpower, multiPortResources := true } == (1, 1)
#guard scaledPower 1000 (2, 4) == 500
#guard splitEqually 100 3 == [33, 33, 33]
#guard srsSharedPorts true [1000, 1001, 1002, 1003] == [1000, 1001, 1002]

/-! ### Priority, dual connectivity and headroom -/

#guard keyLe (key false (.pucchPusch 1 .data) {}) (key false (.pucchPusch 0 .ack) {})
#guard keyLe (key false (.pucchPusch 0 .ack) {}) (key false (.pucchPusch 0 .csi) {})
#guard keyLe (key false .prachPCell {}) (key false (.pucchPusch 1 .ack) {})
#guard !keyLe (key false .srsOther {}) (key false .srsAperiodic {})
#guard keyLe (key false .srsOther {}) (key false .srsOther { primaryCell := false })
#guard allocate 100 [60, 60, 60] == [60, 40, 0]
#guard symbolPower [(0, 4, 10), (2, 6, 5), (5, 8, 1)] 3 == 15
#guard reducedScg 60 70 100 == 40 && reducedScg 10 20 100 == 20
#guard mayDropScg 90 100 100 3000 && !mayDropScg 50 100 100 6000
#guard dynamicScgMax 80 100 (some 50) == 50 && dynamicScgMax 80 100 none == 100
#guard tOffset true ([3], [5]) ([9], [1]) == 9 && tOffset false ([3], [50]) ([4], []) == 50
#guard countsForScg (some 3) 10 5 true && !countsForScg (some 7) 10 5 true
#guard tpcUnexpected 1000 7 10 5 true && !tpcUnexpected (-1000) 7 10 5 true
#guard actualByConfiguredGrant 3 10 7 && !actualByConfiguredGrant 4 10 7
#guard dcPhrSlot false ⟨0, 28⟩ [⟨24, 38⟩, ⟨14, 28⟩] == some ⟨14, 28⟩
#guard ignoresSecondPusch true (some 3) (some 5) 0 0 0 && !ignoresSecondPusch true (some 3) (some 2) 0 0 0
#guard refSet 2 true none == ⟨1, 1, 1⟩ && refSet 2 false (some 8) == ⟨1, 8, 0⟩
#guard refCarrier [1, 2] none 1 == some 1 && refCarrier [2] (some 1) 1 == some 2

end FiveGLean.TS38213
