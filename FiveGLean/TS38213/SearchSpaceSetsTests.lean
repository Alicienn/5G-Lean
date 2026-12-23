/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SearchSpaceSets

/-!
# Tests for the search space set types
-/

namespace FiveGLean.TS38213.SearchSpaceSets

#guard allows .type0 true .si
#guard !allows .type0 false .si
#guard allows .type3 false .mcch
#guard !allows .type3 true .mcch
#guard allows .type3 true .ps
#guard !allows .type3 false .ps
#guard dciClass true .gMulticast = .multicastInactive
#guard usesTable1011 .type2A
#guard !usesTable1011 .type1
#guard followedSsb [(.tciActivation, 1), (.randomAccess false, 2), (.randomAccess true, 3)]
  = some 2
#guard maxCoresets true = 5
#guard precoderOk true 4
#guard !precoderOk true 5
#guard coresetInUnion [1, 2] [[1], [2, 3]]

end FiveGLean.TS38213.SearchSpaceSets
