/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EstablishmentCause

/-!
Executable tests for annex D.1: precedence between overlapping rows and EAB.
-/

namespace FiveGLean.TS24301.RrcCause

#guard (attach { emergencyType := true, lowPriority := true }).cause = .emergencyCall
#guard (tau { emergencyPdn := true, exceptionData := true }).cause = .emergencyCall
#guard (tau { exceptionData := true, paging := some .ps }).cause = .moExceptionData
#guard (tau { paging := some .cs, lowPriority := true }).cause = .mtAccess
#guard (packet { emergency := true, pagingPs := true }).cause = .emergencyCall
#guard (packet { media := .moVoice, lowPriority := true }).cause = .moData
#guard detach.cause = .moSignalling
#guard eabApplies { configured := true } .moData
#guard !eabApplies { configured := true } .emergencyCall
#guard !eabApplies { configured := true, overrideAllowed := true, pdnWithOverride := true } .moData
#guard eabApplies { configured := true, upperLayerOverride := true } .moData

end FiveGLean.TS24301.RrcCause
