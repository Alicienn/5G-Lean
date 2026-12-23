/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AreaLists
import FiveGLean.TS24301.PeriodicTimers
import FiveGLean.TS24301.PowerSaving
import FiveGLean.TS24301.CiotFeatures

/-! Executable checks of the clause 5.3 models. -/

namespace FiveGLean.TS24301

#guard (Areas.onCause ⟨[], []⟩ 12 ⟨1, 2⟩).regional.length = 1
#guard (Areas.onReceivedTais ⟨[], []⟩ [1] [⟨1, 2⟩, ⟨9, 2⟩] []).roaming = [⟨1, 2⟩]
#guard Areas.s101Add 0 [7] 11 8 = [8]
#guard Areas.onPlmnEvent [1] .switchOff = [1]
#guard Periodic.onT3412 false false .noCell = .startT3423
#guard Periodic.onT3412 false false .normalService = .periodicTau
#guard Periodic.resume 100 (some 30) = some 70
#guard Periodic.mayReject true false .detach = false
#guard Saving.mayRequestPsm .rlosAttach = false
#guard Saving.mayIncludeWus true .ordinary
#guard Ciot.netStarts true true 600 true true ⟨false, false, false⟩ = some 360
#guard (Ciot.store [] 1 2 3).length = 1
#guard Ciot.lookup (Ciot.store [] 1 2 3) 4 2 = none

end FiveGLean.TS24301
