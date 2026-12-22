/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.InformationElements

/-!
Executable tests for the coding rules of clause 9.9.3.
-/

namespace FiveGLean.TS24301.IeRules

#guard encodePlmn (.ofDecimal 2 0 8 0 1 none) = [0x02, 0xF8, 0x10]
#guard decodePlmn 0x02 0xF8 0x10 = .ofDecimal 2 0 8 0 1 none
#guard receivedEmmCause 3 = 3
#guard receivedEmmCause 200 = 0x6F
#guard attachType 4 = .eps
#guard updateType 5 = some .ta
#guard serviceType 5 = none
#guard elementCount 0 = 1 && elementCount 15 = 16 && elementCount 31 = 16
#guard identityTail [1, 2, 3] = [0x21, 0xF3]
#guard decodeUtilization [1] = none
#guard decodeUtilization [2, 5] = some (some (.currentPlmn, 5))
#guard nbS1DrxCycle 1 = some 32 && nbS1DrxCycle 6 = some 1024 && nbS1DrxCycle 7 = none
#guard validReplayedContainer [0x07, 0x41]
#guard !validReplayedContainer [0x17, 0x41]
#guard validEsmContainer [0x02, 0x01, 0xD0]
#guard shortMacInput [0xC7, 0x21, 0xAA, 0xBB] = [0xC7, 0x21]

end FiveGLean.TS24301.IeRules
