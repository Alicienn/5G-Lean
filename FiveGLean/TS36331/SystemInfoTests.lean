/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.SystemInfo
import FiveGLean.TS36331.InterRat

/-!
# Executed cases for system information and inter-RAT procedures
-/

namespace FiveGLean.TS36331.SystemInfoTests

open FiveGLean.TS36331

def store : List StoredSi :=
  [⟨.mib, 3, 0⟩, ⟨.sib 1, 3, 0⟩, ⟨.sib 2, 3, 0⟩, ⟨.sib 25, 3, 0⟩]

/-- With a valid MIB, SIB1 and SIB2 the UE may connect; three hours later it
may not. -/
example : mayInitiate 1000 3 store = true ∧ mayInitiate (siValidityMs {}) 3 store = false := by
  decide

/-- A new value tag invalidates SIB2 but not SIB25. -/
example : (purge 1000 4 store).map (·.block) = [.sib 25] := by decide

/-- With a modification period of 64 frames, a change notified in frame 100 is
acquired from frame 128. -/
example : acquisitionStart 64 100 false = 128 := by decide

/-- The LTE anchor of an NSA network advertises 5G to the selected PLMN. -/
example : upperLayerIndication { upperLayerIndication := [20801] } 20801 = some true := by decide

example : onSib1
    { accessEpc := [⟨20801, 7, 42⟩], freqBandIndicator := 3, multiBandInfoList := [7] }
    .epc 20801 (· == 7) (fun _ => false) true =
    .camp ⟨20801, 7, 42⟩ := by decide

example : (ulPreparationTransfer .hrpd [] 5).meid = none := by decide

end FiveGLean.TS36331.SystemInfoTests
