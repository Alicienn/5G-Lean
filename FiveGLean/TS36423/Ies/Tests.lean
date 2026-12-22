/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.Ies.Descriptive
import FiveGLean.TS36423.Ies.Mdt
import FiveGLean.TS36423.Ies.Presence
import FiveGLean.TS36423.Ies.Semantics
import FiveGLean.TS36423.Ies.Stateful
import FiveGLean.TS36423.Ies.Syntax

/-!
# IE rules: executable checks (TS 36.423 clause 9)
-/

namespace FiveGLean.TS36423.Ies

#guard presenceOk (ifChoMod (some .choReplace)) false == false
#guard presenceOk (ifChoMod none) false

#guard assignedCount 12 ⟨4095, 1⟩ 1 == 2 * 4096
#guard discardForwarded 15 ⟨10, 0⟩ ⟨9, 0⟩

#guard capacityBitOk [true, false, false, true]
#guard !capacityBitOk [true, false, false, false]

#guard ({ mbrDl := 1, mbrUl := 2, gbrDl := 3, gbrUl := 4, mbrUlExtended := some 20 } : GbrQos).rates
  == (1, 20, 3, 4)

#guard arpOfIe 0 .mayTrigger .preemptable == none

#guard capacityValue 100 30 50 == 50
#guard capacityValue 100 100 0 == 0
#guard capacityClass 0 10 == 1

#guard (({} : LowerLayers).apply .reestablish).isNone
#guard ((({} : LowerLayers).apply .suspend).bind (·.apply .resume)).any (·.scg)

#guard activityReportOk (some .inactive) .reactivated
#guard !activityReportOk (some .reactivated) .reactivated

#guard !({ start := some 10, stop := some 5 } : Schedule).wellFormed

#guard !bit [false, true] 1
#guard ifM1A2 [true] .a2EventTriggeredPeriodic

#guard !x2apBasicCarrier 11 true
#guard x2apBasicCarrier 8 true

end FiveGLean.TS36423.Ies
