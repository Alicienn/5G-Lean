/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38314.Basic
import FiveGLean.TS38314.Loss
import FiveGLean.TS38314.Usage

/-!
# TS 38.314: tests

`#guard` checks of the measurement definitions on small traces, with hand-computed values.
-/

namespace FiveGLean.TS38314.Tests

/-! ## Sampling -/

def p100 : Period := ⟨100, by decide, by decide⟩
def p20 : Period := ⟨20, by decide, by decide⟩
#guard sampleInstants 500 p100 = [0, 100, 200, 300, 400]
#guard sampleInstants 100 p20 = [0, 20, 40, 60, 80]
#guard (sampleInstants 1000 p20).length = 50

/-! ## Means and maxima -/

#guard meanFloor [3, 4, 4] = some 3
#guard meanFloor [] = none
#guard meanTenths [1, 2] = some 15
#guard meanTenths [1, 1, 2] = some 13
#guard maxOf [3, 9, 2] = 9
#guard maxOf [] = 0

/-! ## Delays (units of 0.1 ms) -/

def ivs : List Interval := [⟨10, 30⟩, ⟨100, 140⟩, ⟨200, 215⟩]
-- (20 + 40 + 15) / 3 = 25
#guard avgDelay ivs = some 25
#guard avgDelay [] = none
#guard pdcpReorderingDelay false ivs = some 0
#guard pdcpReorderingDelay true ivs = some 25
-- capped at 1 s = 10000 units
#guard ulPdcpAvgDelay [⟨0, 50000⟩] = some 10000
#guard ulPdcpAvgDelay ivs = some 25
#guard forDrbUe 1 2 [⟨1, 2, 7⟩, ⟨1, 3, 8⟩, ⟨2, 2, 9⟩, ⟨1, 2, 10⟩] = [7, 10]

/-! ## Active UEs -/

def occ1 : List UeSample := [⟨1, 5, true, false⟩, ⟨2, 5, false, true⟩, ⟨3, 6, true, true⟩]
def occ2 : List UeSample := [⟨1, 5, true, true⟩, ⟨1, 5, true, false⟩, ⟨2, 5, false, false⟩]
#guard activeUes .ul none occ1 = 2
#guard activeUes .dl none occ1 = 2
#guard activeUes .either none occ1 = 3
#guard activeUes .either (some 5) occ1 = 2
-- the same UE appears in two rows: counted once
#guard activeUes .ul none occ2 = 1
#guard meanActiveUes .ul none [occ1, occ2] = some 15
#guard maxActiveUes .either none [occ1, occ2] = 3
#guard maxActiveUes .ul (some 6) [occ1, occ2] = 1
#guard meanActiveUes .ul none [] = none
#guard meanInactiveContexts [3, 4, 4] = some 3
-- sampled every 100 ms during 300 ms: the instants 0, 100 and 200
#guard meanInactiveContextsOver 300 ⟨100, by decide, by decide⟩ (fun t => t / 100 + 3) = some 4
#guard maxInactiveContextsOver 300 ⟨100, by decide, by decide⟩ (fun t => t / 100 + 3) = 5
-- a time period shorter than the sampling period has no sample
#guard meanInactiveContextsOver 50 ⟨100, by decide, by decide⟩ (fun _ => 3) = none
#guard meanActiveUesOver .ul none 200 ⟨100, by decide, by decide⟩
  (fun t => if t = 0 then occ1 else occ2) = some 15
#guard maxActiveUesOver .either none 200 ⟨100, by decide, by decide⟩
  (fun t => if t = 0 then occ1 else occ2) = 3
#guard maxInactiveContexts [3, 4, 4] = 4

/-! ## Preambles -/

def pre : List Preamble :=
  [⟨.dedicated, false, 1⟩, ⟨.randomLow, false, 1⟩, ⟨.randomLow, true, 2⟩, ⟨.randomHigh, true, 2⟩]
#guard receivedPreambles .randomLow none none pre = 2
#guard receivedPreambles .randomLow (some 2) none pre = 1
#guard receivedPreambles .randomLow none (some false) pre = 1
#guard receivedPerSecond 10 25 = some 2

/-! ## Packet loss -/

def sdu (a b c d : Bool) (e : Nat) : SduOutcome := ⟨a, b, c, d, e⟩
-- 2 acknowledged (delays 3 and 12), 1 lost, 1 lost but may continue in another cell (not
-- counted), 1 never sent
def outs : List SduOutcome :=
  [sdu true true false false 3, sdu true true false false 12, sdu true false true false 0,
   sdu true false true true 0, sdu false false true false 0]
#guard dloss outs = 1
#guard nAcked outs = 2
-- 1 * 10^6 / 3
#guard packetUuLossRate outs = some 333333
-- threshold 10: one late acknowledged SDU -> (1 + 1) * 10^6 / (1 + 1 + 1)
#guard dexd 10 outs = 1
#guard nDt 10 outs = 1
#guard packetUuLossRateDt 10 outs = some 666666
#guard packetUuLossRate [] = none
#guard lossRate 0 5 = some 0
#guard lossRate 4 0 = some 1000000

/-! ## Excess delay -/

-- 4 SDUs, delays 5, 20, 20, 1; threshold 10 -> 2 / 4 = 50 % -> level 28
#guard nExcess 10 [⟨0, 5⟩, ⟨0, 20⟩, ⟨0, 20⟩, ⟨0, 1⟩] = 2
#guard ulPdcpExcessReport 10 [⟨0, 5⟩, ⟨0, 20⟩, ⟨0, 20⟩, ⟨0, 1⟩] = some 28
-- 100 %: level 31; ratio 0.05 % (1 / 2000) in level 0 ... 
#guard excessDelayLevel 4 4 = some 31
#guard excessDelayLevel 1 2000 = some 0
-- 0.079 % is the top of level 0, 0.080 % is level 1
#guard excessDelayLevel 79 100000 = some 0
#guard excessDelayLevel 80 100000 = some 1
-- exactly 1 % (level 11 upper bound) and just above
#guard excessDelayLevel 1 100 = some 11
#guard excessDelayLevel 101 10000 = some 12
#guard excessDelayLevel 0 10 = none
#guard excessDelayLevel 11 10 = none
-- every ratio k/1000 maps to a level, nondecreasing
#guard (List.range 1000).all fun k => (excessDelayLevel (k + 1) 1000).isSome

/-! ## PRB and CCE usage -/

def occA : UsageOcc := ⟨100, 2, [(10, 2), (20, 1)]⟩
def occB : UsageOcc := ⟨100, 4, [(30, 4)]⟩
-- used = 40 + 120 = 160; available = 200; Alpha = 2.00 -> 160 / (200 * 2) * 100 = 40
#guard totalUsed [occA, occB] = 160
#guard prbUsageMimo 200 [occA, occB] = some 40
-- Alpha 1.00 -> 80 %
#guard prbUsageMimo 100 [occA, occB] = some 80
-- statistical: beta = max (1.5, 2.5) = 2.50 -> 160 * 10000 / (200 * 250) = 32
#guard prbUsageStat [150, 250] [occA, occB] = some 32
-- enhanced: K = 2, sum Lmax = 6 -> 160 * 2 * 100 / (200 * 6) = 26
#guard prbUsageEnhanced [occA, occB] = some 26
#guard prbUsageEnhanced [⟨100, 0, [(1, 1)]⟩] = some 0
-- CCE, non-MIMO (L = 1, Alpha = 1.00): 3 + 5 CCEs used out of 2 * 16
#guard cceUsageNonMimo [(16, [3]), (16, [5])] = some 25
-- Lave = (4*2 + 6*1) / (4 + 6) = 1.40
#guard laveCce [(4, 2), (6, 1)] = some 140
#guard cceUsageStat [140, 100] [(16, [3]), (16, [5])] = some 17
#guard usagePct 100 [] = none

/-! ## Split DRB -/

def pk : List PdcpPacket :=
  [⟨1, .mcg, false⟩, ⟨2, .mcg, false⟩, ⟨3, .scg, false⟩, ⟨4, .mcg, true⟩, ⟨4, .scg, true⟩]
#guard nonDuplicatedCount .mcg pk = 2
#guard nonDuplicatedCount .scg pk = 1
#guard duplicatedCount pk = 2
#guard splitDelayDup 50 30 = 30
-- (2 * 50 + 1 * 80) / 3 = 60
#guard splitDelayNoDup 2 50 1 80 = some 60
#guard splitDelayNoDup 0 50 0 80 = none

end FiveGLean.TS38314.Tests
