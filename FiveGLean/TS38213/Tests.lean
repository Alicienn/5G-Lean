/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Pdcch
import FiveGLean.TS38213.PowerControl

/-! # TS 38.213 tests -/

namespace FiveGLean.TS38213.Tests

-- 10 log10 x in milli-dB, within 2 mdB of the true value
#guard (tenLog10 1 == 0)
#guard (tenLog10 2 - 3010).natAbs ≤ 2
#guard (tenLog10 10 - 10000).natAbs ≤ 2
#guard (tenLog10 100 - 20000).natAbs ≤ 2
#guard (tenLog10 273 - 24362).natAbs ≤ 2
#guard (tenLog10 1000000 - 60000).natAbs ≤ 2
#guard (tenLog10 3 - 4771).natAbs ≤ 2
#guard (tenLog10 (2 ^ 3 * 106) - 29284).natAbs ≤ 2

-- TPC tables
#guard (List.range 4).map tpcAccumulated == [some (-1), some 0, some 1, some 3]
#guard (List.range 4).map tpcAbsolute == [some (-4), some (-1), some 1, some 4]
#guard tpcAccumulated 4 == none

-- closed loop state
#guard adjState true 2000 3000 false false == 5000
#guard adjState true 2000 3000 true false == 2000
#guard adjState true 2000 (-1000) false true == 2000
#guard adjState true 2000 (-1000) true false == 1000
#guard adjState false 2000 (-4000) false false == -4000

-- PUSCH: P0 = -90 dBm, mu = 1, 10 RB, alpha = 80 %, PL = 100 dB, f = 3 dB
-- = -90 + 13.01 + 80 + 0 + 3 = 6.01 dBm, below Pcmax = 23 dBm
def mkPusch (pcmax p0 : Int) (mu mRb : Nat) (alphaPct pl f : Int) : PuschPower :=
  ⟨pcmax, p0, mu, mRb, alphaPct, pl, 0, f⟩

#guard (puschPower (mkPusch 23000 (-90000) 1 10 80 100000 3000) - 6010).natAbs ≤ 2
-- power limited case
#guard puschPower (mkPusch 23000 (-60000) 0 273 100 120000 0) == 23000
#guard puschPower (mkPusch 23000 0 0 1 0 0 0) == 0
#guard (srsPower ⟨23000, -80000, 0, 4, 100, 90000, 0⟩ - 16020).natAbs ≤ 2
#guard (pucchPower ⟨23000, -100000, 0, 1, 95000, 1000, 0, -1000⟩ - (-5000)).natAbs ≤ 2

-- search space timing: ks = 10, offset 3, duration 2
#guard (List.range 30).filter (SsTiming.monitored ⟨10, 3, 2⟩) == [3, 4, 13, 14, 23, 24]
#guard (List.range 30).filter (SsTiming.monitored ⟨1, 0, 1⟩) == List.range 30
#guard (List.range 12).filter (SsTiming.monitored ⟨4, 1, 1⟩) == [1, 5, 9]
#guard absSlot 2 20 5 == 45

-- hash
#guard hashA 0 == 39827 && hashA 4 == 39829 && hashA 8 == 39839
#guard ussY 0 1 0 == 39827
#guard ussY 0 1 1 == (39827 * 39827) % 65537
#guard (List.range 20).all fun n => ussY 1 12345 n < 65537

-- candidates: CORESET with 48 CCEs, L = 4, 4 candidates, CSS
#guard (List.range 4).map (fun m => candidateCce { nCce := 48, l := 4, mMax := 4 } 0 m 0)
    == [0, 12, 24, 36]
#guard (List.range 4).map (fun m => candidateCce { nCce := 48, l := 4, mMax := 4 } 0 m 3)
    == [3, 15, 27, 39]
-- all candidates in range for a spread of hash values
#guard (List.range 200).all fun y => (List.range 6).all fun m => (List.range 8).all fun i =>
  candidateCce { nCce := 36, l := 8, mMax := 6 } (ussY 2 (y + 1) 3) m i < 36
#guard type0Candidates == [(4, 4), (8, 2), (16, 1)]
#guard maxCandidatesPerSlot 1 == some 36 && maxCcesPerSlot 3 == some 32
#guard maxCandidatesPerSlot 4 == none

-- CORESET bitmap: bits 1,0,1 -> PRBs 0..5 and 12..17
#guard coresetPrbs 0 [true, false, true] == [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17]
#guard (coresetPrbs 6 [true, true]).length == 12

end FiveGLean.TS38213.Tests
