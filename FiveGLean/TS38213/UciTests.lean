/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck
import FiveGLean.TS38213.PucchUci
import FiveGLean.TS38213.RandomAccess
import FiveGLean.TS38213.SlotFormat

/-! # TS 38.213 tests: UCI, random access, slot format -/

namespace FiveGLean.TS38213.UciTests

open HarqAck PucchUci RandomAccess SlotFormat

/-! ### DAI and Type-2 codebook -/

#guard (List.range 4).map (fun i => daiValue ⟨i % 4, by omega⟩) == [1, 2, 3, 4]
#guard (List.range 9).map (fun n => (daiField (n + 1)).val) == [0, 1, 2, 3, 0, 1, 2, 3, 0]

private def det (c : Nat) (t : Option Nat) (a : List Bool) : Detection :=
  ⟨⟨c % 4, by omega⟩, t.map fun x => ⟨x % 4, by omega⟩, a⟩

-- no DCI missed: counter DAI 1,2,3, total DAI 3 in the last occasion
#guard type2Codebook 1 [det 0 none [true], det 1 none [false], det 2 (some 2) [true]]
  == [true, false, true]
-- second DCI missed: its position is reported as NACK
#guard type2Codebook 1 [det 0 none [true], det 2 (some 2) [true]] == [true, false, true]
-- last DCI missed: total DAI of an earlier occasion of 3 forces a third bit
#guard type2Codebook 1 [det 0 (some 2) [true], det 1 (some 2) [true]] == [true, true, false]
-- counter wraps after four: five detections, size 5
#guard (type2Codebook 1 [det 0 none [true], det 1 none [true], det 2 none [true],
  det 3 none [true], det 0 (some 0) [true]]).length == 5
-- two transport blocks per detection
#guard type2Codebook 2 [det 0 (some 1) [true, false], det 1 (some 1) [true, true]]
  == [true, false, true, true]
#guard type2Codebook 1 [] == []
-- one bit counter DAI (`T_D = 2`): the counter wraps after two
#guard type2Codebook 1 [det 0 none [true], det 1 none [true], det 0 none [false],
  det 1 none [true], det 0 none [true]] 2 == [true, true, false, true, true]
#guard type2Codebook 1 [det 0 none [true], det 1 none [true], det 0 none [true]] 2 == [true, true, true]
#guard type2Codebook 1 [det 0 none [true], det 0 none [true]] 2 == [true, false, true]
#guard (type2Size 1 [det 0 none [true]]) ≤ 1 * (4 * 1 + 4)

/-! ### Type-1 codebook -/

-- two non overlapping rows (symbols 0-3 and 4-9) give two occasions
#guard groupOccasions 2 [⟨0, 4⟩, ⟨4, 6⟩] == 2
-- overlapping rows share one occasion
#guard groupOccasions 2 [⟨0, 7⟩, ⟨2, 4⟩] == 1
-- three rows: {0..3}, {2..5} overlap, {7..9} separate
#guard groupOccasions 3 [⟨0, 4⟩, ⟨2, 4⟩, ⟨7, 3⟩] == 2
#guard slotOccasions false (fun _ => false) [⟨0, 4⟩, ⟨4, 6⟩] == 1
#guard slotOccasions true (fun _ => false) [⟨0, 4⟩, ⟨4, 6⟩] == 2
-- rows overlapping UL symbols are removed
#guard slotOccasions true (fun r => r.start ≥ 4) [⟨0, 4⟩, ⟨4, 6⟩] == 1
-- K1 = {1,2,3,4,5,6,7,8}, one occasion per slot, 2 TBs: 16 bits
#guard type1Size [(cellOccasions false (k1Dci10 1) (fun _ _ => false) [⟨2, 12⟩], 2)] == 16
#guard k1Dci10 5 == [7, 8, 12, 16, 20, 24, 28, 32]

/-! ### PUCCH resources -/

#guard commonTable.length == 16
#guard commonTable[0]? == some ⟨0, 12, 2, some 0, [0, 3]⟩
#guard commonTable[15]? == some ⟨1, 0, 14, none, [0, 3, 6, 9]⟩
private def cfgAll : Nat → Option (Option Nat) := fun _ => some none
#guard selectSet cfgAll 1 == some 0
#guard selectSet cfgAll 2 == some 0
#guard selectSet cfgAll 3 == some 1
#guard selectSet cfgAll 1706 == some 1
#guard selectSet cfgAll 1707 == none
private def cfgMax : Nat → Option (Option Nat) := fun i => if i = 1 then some (some 100) else
  if i = 2 then some (some 500) else if i = 3 then some none else none
#guard selectSet cfgMax 100 == some 1
#guard selectSet cfgMax 101 == some 2
#guard selectSet cfgMax 501 == some 3
#guard selectSet (fun i => if i = 0 then some none else none) 5 == none
-- r_PUCCH
#guard rPucchCommon 7 14 3 == 7
#guard rPucchCommon 0 14 0 == 0
#guard rPucchDedicated 8 4 10 5 == 5
-- R = 12: R mod 8 = 4, ceil(R/8) = 2, floor(R/8) = 1
#guard rPucchDedicated 12 4 10 2 == 4 * 2 / 10 + 2 * 2
#guard rPucchDedicated 12 9 10 6 == 9 * 1 / 10 + 6 * 1 + 4
#guard (List.range 8).all fun d => rPucchDedicated 32 15 16 d < 32
#guard pucchSlot (fun n => 2 * n + 1) 7 4 == 19
#guard timingValue [2, 4, 6] 1 == some 4
#guard resourceFromList [10, 11, 12, 13, 14] 2 3 == some 13
#guard resourceFromList [10, 11, 12, 13, 14] 1 3 == none
-- SR and CSI
#guard srWithHarq 2 .f0 .f0 true == .harqCsShifted
#guard srWithHarq 1 .f1 .f0 true == .harqOnly .f1
#guard srWithHarq 2 .f1 .f1 true == .harqOnSrResource
#guard srWithHarq 2 .f1 .f1 false == .harqOnly .f1
#guard srWithHarq 20 .f2 .f1 true == .srBitsAppended .f2
#guard srCyclicShift [true, false] == some 10
#guard harqCsiContent false true true == (true, false)
#guard harqCsiContent true true true == (true, true)
#guard additionalCsiResource .f3 [.f3, .f2] == some .f2
-- beta offsets
#guard betaAckTable 0 == some 1000
#guard betaAckTable 15 == some 126000
#guard betaAckTable 20 == some 50
#guard betaAckTable 21 == none
#guard betaCsiTable 18 == some 20000
#guard betaCsiTable 19 == none
#guard ackIndexChoice 2 1 2 3 == 1
#guard ackIndexChoice 11 1 2 3 == 2
#guard ackIndexChoice 12 1 2 3 == 3
#guard csiIndexChoice 11 4 5 == 4
#guard csiIndexChoice 12 4 5 == 5

/-! ### Random access -/

#guard preambleStart 4 64 0 == 0
#guard preambleStart 4 64 3 == 48
#guard preambleStart 0 64 3 == 0
#guard associationPeriods 20 == [1, 2, 4, 8]
#guard associationPeriod 40 (fun k => decide (k ≥ 2)) == some 2
#guard nGap 30 == some 2 && nGap 480 == some 8 && nGap 960 == some 16 && nGap 7 == none
#guard rarWindowStart [10, 24, 38] 11 0 == some 24
#guard rarWindowStart [10, 24, 38] 9 0 == some 10
#guard rarWindowStart [10, 24, 38] 38 0 == none
#guard rarWindowStart [10, 24, 38] 9 2 == some 24
#guard inRarWindow 10 5 14 && !inRarWindow 10 5 15
#guard (rarWidths false).sum == 27 && (rarWidths true).sum == 27
private def gr : RarGrant := ⟨1, 12345, 9, 7, 5, 0, 0⟩
#guard decodeRar false (encodeRar false gr) == gr
#guard (encodeRar false gr) < 2 ^ 27
#guard decodeRar true (encodeRar true ⟨0, 4095, 15, 15, 7, 1, 3⟩) == ⟨0, 4095, 15, 15, 7, 1, 3⟩
#guard (List.range 9).map rarTpcDb == [some (-6), some (-4), some (-2), some 0, some 2, some 4,
  some 6, some 8, none]
#guard msg3Slot 4 2 4 1 none == 10 && msg3Slot 4 2 4 1 (some 5) == 20
#guard msg3Delta 1 == some 3 && msg3Delta 6 == some 48
#guard msg3Repetitions none 9 == some 3
#guard msg3Repetitions (some [2, 4, 8, 16]) 14 == some 16
#guard msg3Rnti (some 77) 5 == 77 && msg3Rnti none 5 == 5
-- power ramping: -100 dBm target, step 2 dB, counter 3, path loss 90 dB: -100 + 4 + 90 = -6
#guard prachPower 23 (-100) 0 2 3 90 == -6
#guard prachPower 23 (-100) 0 2 3 140 == 23

/-! ### Slot format -/

#guard sfiTable.length == 56
#guard sfiFormat 0 == some (List.replicate 14 .D)
#guard sfiFormat 1 == some (List.replicate 14 .U)
#guard sfiFormat 2 == some (List.replicate 14 .F)
#guard sfiFormat 28 == some (List.replicate 12 .D ++ [.F, .U])
#guard sfiFormat 56 == none && sfiFormat 255 == none
-- DDDSU pattern at 30 kHz: period 5 slots (2.5 ms), 3 DL slots, 10 DL symbols, 1 UL slot, 2 UL symbols
private def p : Pattern := ⟨5, 3, 10, 1, 2⟩
#guard (List.range 14).all fun s => p.sym 0 s == .D
#guard (List.range 14).map (p.sym 3) == List.replicate 10 .D ++ List.replicate 2 .F ++ List.replicate 2 .U
#guard (List.range 14).map (p.sym 4) == List.replicate 14 .U
-- partial slots inside the same slot: DL 4, UL 3 -> 4 D, 7 F, 3 U
private def q : Pattern := ⟨2, 1, 4, 0, 3⟩
#guard (List.range 14).map (q.sym 1) == List.replicate 4 .D ++ List.replicate 7 .F ++ List.replicate 3 .U
#guard commonSym p none 7 0 == .D && commonSym p none 9 5 == .U
#guard commonSym p (some q) 6 0 == .D && commonSym p (some q) 6 5 == .F
#guard commonSym p (some q) 5 0 == .D
#guard validPeriod 1 500 && !validPeriod 0 500 && validPeriod 3 625 && !validPeriod 2 625
#guard validPeriod 6 625 && validPeriod 5 1000 && validPeriod 5 10000 && !validPeriod 6 10000
#guard periodSlots 1 2500 == 5
#guard overrideFlex .F .U == .U && overrideFlex .D .U == .D
#guard (DedSlot.explicit 3 2).sym 0 == .D && (DedSlot.explicit 3 2).sym 5 == .F
  && (DedSlot.explicit 3 2).sym 13 == .U
#guard effectiveSlot (List.replicate 14 .F) (some 28) == List.replicate 12 .D ++ [.F, .U]
#guard effectiveSlot (List.replicate 14 .D) (some 1) == List.replicate 14 .D
#guard effectiveSlot (List.replicate 14 .F) (some 255) == List.replicate 14 .F
#guard canReceive .D false && !canReceive .F false && canReceive .F true && !canReceive .U true
#guard canTransmit .U false && !canTransmit .F false && !canTransmit .D true
#guard pdcchMonitorable .F (some .D) && !pdcchMonitorable .F (some .F) && !pdcchMonitorable .F none
#guard dedConsistent .D .U == false && dedConsistent .F .U == true

end FiveGLean.TS38213.UciTests
