/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchCandidateRules

/-!
# Tests for the candidate monitoring rules
-/

namespace FiveGLean.TS38213.PdcchCandidateRules

#guard receptionCandidates 1 none = [1]
#guard defaultCombination 6 = some (8, 1)
#guard !monitorsMu 6 false
#guard pickCombination 4 [(2, 2, 20), (4, 3, 36), (7, 3, 56)] = some (4, 3, 36)
#guard slotAllowed false 1 4 3
#guard !slotAllowed true 1 4 3
#guard blockedBySib1Ssb true false true
#guard cellSets [1, 2, 0, 2] = (2, 2)

end FiveGLean.TS38213.PdcchCandidateRules
