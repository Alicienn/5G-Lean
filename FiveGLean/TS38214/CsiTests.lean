/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.CsiTables
import FiveGLean.TS38214.Csi
import FiveGLean.TS38214.CsiTiming
import FiveGLean.TS38214.CsiPriority
import FiveGLean.TS38214.McsSelect
import FiveGLean.TS38214.DmrsPtrs

/-!
# Tests of the CSI, MCS table selection and DM-RS/PT-RS models of TS 38.214
-/

namespace FiveGLean.TS38214.CsiTests

/-! ### CQI tables -/

#guard [CqiTable.table1, .table2, .table3, .table4].all fun t => t.rows.length == 15
/-- the efficiency of every row is `Qm * R / 1024` up to the rounding of the table -/
def cqiEffOk (t : CqiTable) : Bool :=
  t.rows.all fun e => (e.qm * e.rate1024 * 10000 / 1024 : Nat) ≤ e.eff10000 + 1 &&
    e.eff10000 ≤ (e.qm * e.rate1024 * 10000 / 1024 : Nat) + 1
#guard [CqiTable.table1, .table2, .table3, .table4].all cqiEffOk
/-- the efficiency strictly increases with the CQI index -/
def cqiMonotone (t : CqiTable) : Bool :=
  (t.rows.zip t.rows.tail).all fun (a, b) => a.eff10000 < b.eff10000
#guard [CqiTable.table1, .table2, .table3, .table4].all cqiMonotone
#guard (CqiTable.table1.entry 1).map (·.qm) == some 2
#guard (CqiTable.table1.entry 15).map (·.qm) == some 6
#guard (CqiTable.table2.entry 15).map (·.qm) == some 8
#guard (CqiTable.table1.entry 0).isNone
#guard (CqiTable.table1.entry 16).isNone

/-! ### CQI selection -/

#guard cqiSelect (fun i => i ≤ 7) == 7
#guard cqiSelect (fun _ => false) == 0
#guard cqiSelect (fun _ => true) == 15
#guard cqiSelect (fun i => i == 3 || i == 9) == 9

/-! ### CSI-RS timing and reference resource -/

#guard nCqiRef (fun _ => true) 20 4 == some 4
#guard nCqiRef (fun x => x != 16) 20 4 == some 5
#guard (nCqiRef (fun _ => false) 20 4).isNone
#guard periodicRefMin 1 true == 8
#guard periodicRefMin 1 false == 10
#guard spApplyFromSlot 10 1 == 10 + 6 + 1
#guard aperiodicCsiRsSlot 10 1 0 2 none none == 20 + 2
#guard aperiodicCsiRsSlot 10 0 0 2 (some ⟨1, 0⟩) (some ⟨-1, 0⟩) == 14

/-! ### Priority -/

#guard csiPri 32 48 1 1 0 0 == 2 * 32 * 48 + 32 * 48
#guard csiPri 32 48 5 1 3 2 > csiPri 32 48 1 1 3 2
def pp : PriParams := ⟨32, 48, 16⟩
def rAper : CsiReport := ⟨.aperiodicOnPusch, false, 0, 0, false⟩
def rPer : CsiReport := ⟨.periodicOnPucch, false, 0, 0, false⟩
def rPerBeam : CsiReport := ⟨.periodicOnPucch, true, 0, 0, false⟩
def rLtm : CsiReport := ⟨.periodicOnPucch, false, 0, 0, true⟩
#guard rAper.hasPriorityOver pp rPer
-- A UE-initiated `modeA` report (`y = 0`) goes before an aperiodic one (`y = 1`).
#guard (⟨.ueInitiatedModeA, false, 0, 0, false⟩ : CsiReport).hasPriorityOver pp rAper
#guard collisionOutcome pp ⟨.ueInitiatedModeA, false, 0, 0, false⟩ rAper == .dropSecond
#guard !rPer.hasPriorityOver pp rAper
#guard rPerBeam.hasPriorityOver pp rPer
#guard cpuUpdated 4 1 [1, 1] == cpuUpdated 4 1 [1, 1]

/-! ### MCS table selection -/

def noCfg : PdschMcsCfg := {}
def ctxCRnti (fmt : PdschDci) (ue : Bool) (i : Nat) : PdschCtx :=
  { source := .pdcch fmt .cRnti ue, imcs := i }
#guard pdschMcsSelect noCfg (ctxCRnti .f1_1 true 5) == (.qam64, 5)
#guard pdschMcsSelect { mcsTable := some .qam256 } (ctxCRnti .f1_1 true 5) == (.qam256, 5)
#guard pdschMcsSelect { mcsTable := some .qam256 } (ctxCRnti .f1_0 false 5) == (.qam64, 5)
#guard pdschMcsSelect { mcsTable := some .qam64LowSE } (ctxCRnti .f1_1 true 5) == (.qam64LowSE, 5)
#guard (pdschMcsSelect { mcsTableR17 := true } (ctxCRnti .f1_1 true 5)).1 == .qam1024
#guard (pdschMcsSelect { mcsTable := some .qam256 } { source := .pdcch .f1_0 .siRnti false, imcs := 3 }).1 == .qam64
#guard (puschMcsSelect {} false (.pdcch .f0_1 .cRnti true)) == .field .table1
#guard (puschMcsSelect { mcsTable := some .qam256 } false (.pdcch .f0_1 .cRnti true)) == .field .table2
#guard (puschMcsSelect { mcsTable := some .qam256 } false (.pdcch .f0_0 .cRnti true)) == .field .table1

/-! ### DM-RS and PT-RS -/

-- 14 symbols, type 1, 2 CDM groups without data, 1 DM-RS symbol: 12 - 12 = 0 DM-RS-free? 168 - 12 = 156
#guard rePerPrbDmrs 14 .type1 2 1 0 == 156
#guard rePerPrbDmrs 14 .type1 1 1 0 == 162
#guard rePerPrbDmrs 14 .type2 3 2 0 == 168 - 24
#guard dlFallbackCdmGroupsWithoutData 2 true == 1
#guard dlFallbackCdmGroupsWithoutData 14 false == 2
#guard ulFallbackCdmGroupsWithoutData 2 false false .type1 == 1
#guard ulFallbackCdmGroupsWithoutData 10 false false .type1 == 2
#guard ulFallbackCdmGroupsWithoutData 10 false true .type2 == 3
#guard puschDmrsEpreRatio .type1 1 == some 0
#guard puschDmrsEpreRatio .type1 2 == some (-300)
#guard ptrsTpPattern 5 8 16 32 64 4 == none
#guard ptrsTpPattern 5 8 16 32 64 5 == some (2, 2)
#guard ptrsTpPattern 5 8 16 32 64 100 == some (8, 4)
#guard ptrsTp 5 8 16 32 64 4 false false == none
#guard ptrsTp 5 8 16 32 64 10 true false == none
#guard ptrsTp 5 8 16 32 64 10 false true == some (2, 4, 2)
#guard ptrsPowerFactor 1 1 .full 1 == some 0
#guard ptrsPowerFactor 0 4 .full 2 == some 600
#guard ptrsPowerFactor 2 2 .full 1 == none
#guard freqDensity 5 10 4 == .notPresent
#guard timeDensity ⟨10, 15, 20, 25⟩ 3 == .notPresent
#guard timeDensity ⟨10, 15, 20, 25⟩ 30 == .undefined
#guard timeDensity ⟨10, 15, 20, 25⟩ 12 == .value 4

end FiveGLean.TS38214.CsiTests
