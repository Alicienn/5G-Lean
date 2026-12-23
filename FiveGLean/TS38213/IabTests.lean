/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.IabSlot
import FiveGLean.TS38213.IabAvailability

/-!
# Tests for the IAB procedures of clause 14
-/

namespace FiveGLean.TS38213.Iab

open FiveGLean.TS38213.SlotFormat

#guard assocPeriods 10 = some [1, 2, 4, 8, 16, 32, 64]
#guard assocPeriods 640 = some [1]
#guard assocPeriods 30 = none
#guard timingParams true = (-70528, 64)
#guard twiceTimeDiff 200000 25600 100 true = 200000 + 2 * (-70528 + 6400) - 25600
#guard (duTimeDiff 1000 0 0 false).isNone
#guard txMode none = .case1
#guard nTaOffset2 2 1 = 1024
#guard txTime (some .case7) 100 1 0 = .ta 1124

#guard (List.range 14).map (Slot.sym (.explicit (some 2) (some 1))) =
  [.D, .D, .F, .F, .F, .F, .F, .F, .F, .F, .F, .F, .F, .U]
#guard (List.range 14).map (Slot.sym (.explicitIab (some 2) (some 1))) =
  [.U, .U, .F, .F, .F, .F, .F, .F, .F, .F, .F, .F, .F, .D]

#guard iabFormat 56 = some (List.replicate 13 .U ++ [.F])
#guard iabFormat 96 = some (List.replicate 7 .U ++ List.replicate 7 .D)
#guard iabFormat 97 = none

private def busy : MtUse := ⟨true, true⟩
private def idle : MtUse := ⟨false, true⟩

#guard duMayUse .soft [idle] ⟨false, false, false⟩ []
#guard duMayUse .soft [busy] ⟨false, false, false⟩ [] = false
#guard duMayUse .soft [busy] ⟨false, true, false⟩ []
#guard duMayUse .soft [busy] ⟨true, true, false⟩ [busy] = false
#guard duMayUse .soft [busy] ⟨true, true, false⟩ [idle]
#guard duMayUse .soft [busy] ⟨true, true, true⟩ [busy]
#guard duMayUse .unavailable [idle] ⟨false, true, true⟩ [] = false
#guard rbSetType .hard (some .unavailable) false = .unavailable
#guard rbSetType .soft (some .hard) true = .soft
#guard aiFieldBits 0 = 1
#guard aiFieldBits 4 = 3
#guard resourceAvailability 5 .flexible
#guard resourceAvailability 5 .ul = false
#guard combinationConsistent [3, 3]
#guard combinationConsistent [3, 4] = false

end FiveGLean.TS38213.Iab
