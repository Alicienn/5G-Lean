/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.VersioningExtras

/-!
# TS 29.501 version assignment across Releases and discovery tests

Executable `#guard` tests for `FiveGLean.TS29501.VersioningExtras`.
-/

namespace FiveGLean.TS29501.VersioningExtrasTests

open FiveGLean.TS29501

#guard assignNewMajor 5 [(15, 1, 0), (16, 2, 0), (17, 3, 0)] == [(15, 5), (16, 6), (17, 7)]
#guard assignNewMajor 5 [(15, 2, 0), (16, 2, 1)] == [(15, 5), (16, 5)]
#guard assignNewMajor 5 [(15, 2, 1), (16, 2, 1)] == [(15, 5), (16, 5)]
#guard minorAfterSharing 3 2 == 5
#guard minorsForReleases 3 [15, 16, 17, 18] [15, 17] == [(15, 3, 0), (17, 3, 2)]
#guard minorsForReleases 3 [15, 16, 17] [16, 17] == [(16, 3, 0), (17, 3, 1)]
#guard assignNewMajor 5 [(15, 2, 0), (16, 2, 1)] [16] == [(15, 5), (16, 6)]

private def v1 : ApiVersion := { major := 1, minor := 0, patch := 0 }
#guard operatorFieldPresentAfterFreeze false v1 && !operatorFieldPresentAfterFreeze true v1
#guard operatorFieldPresentAfterFreeze true { v1 with build := ["op".toList] }

#guard bumpApi [("a", v1), ("b", v1)] "a" .incompatible ==
  [("a", { major := 2, minor := 0, patch := 0 }), ("b", v1)]

private def nrf : Nrf := { profiles := [(1, { versions := [v1] })], subscriptions := [(10, 1), (11, 2)] }
#guard nrf.query 1 == some { versions := [v1] } && nrf.query 2 == none
#guard (nrf.update 1 { versions := [v1], retirement := some 99 }).2 == [10]
#guard (nrf.update 2 { versions := [] }).2 == [11]
#guard ((nrf.update 1 { versions := [v1], retirement := some 99 }).1.query 1).map (·.retirement) == some (some 99)
#guard ({ versions := [v1] } : NfProfile).withRetirement 7 == { versions := [v1], retirement := some 7 }

#guard withdrawnListed [v1] [v1, { v1 with major := 2 }] && !withdrawnListed [v1] []

end FiveGLean.TS29501.VersioningExtrasTests
