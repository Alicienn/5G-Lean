/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchOverlapRules

/-!
# Tests for the overlapping occasion rules
-/

namespace FiveGLean.TS38213.PdcchOverlapRules

#guard monitoredProperties true [.ssb 0, .ssb 0, .csiRs 0, .ssb 1] = [.ssb 0, .csiRs 0]
#guard monitoredProperties false [.ssb 0, .csiRs 0] = [.ssb 0]
#guard overlappingUss [(3, true), (1, false), (2, true)] = some 2
#guard pendingOk 2 32 32
#guard !pendingOk 1 17 0
#guard acceptDci false 5 = none
#guard applicableBwp 2 1 true = 2
#guard !ussFormatsOk true true

end FiveGLean.TS38213.PdcchOverlapRules
