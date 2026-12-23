/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2Groups

/-!
# Tests for the sub-codebook membership
-/

namespace FiveGLean.TS38213.Type2Groups

#guard poolVisits true 3 = [(3, 0), (3, 1)]
#guard byStart [4, 1] = [1, 4]
#guard !inTbCodebook true (.dci true 1 1)
#guard secondSubCbg true (.dci true 1 1)
#guard splitTbg [(4, true), (1, true), (2, false)] = ([1, 2], [4])
#guard lastDai false (some 1) (some 3) = 3
#guard receivedTbg true false 1 2 3 4 = 2

end FiveGLean.TS38213.Type2Groups
