/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.ApiVersion

/-!
# TS 29.501 API versioning tests

Executable `#guard` tests for `FiveGLean.TS29501.ApiVersion`: parsing and rendering of
version numbers, the bump rules, the resource URI segment and the support rules.
-/

namespace FiveGLean.TS29501.Tests

open FiveGLean.TS29501

#guard parseVersion "1.0.0" == some { major := 1, minor := 0, patch := 0 }
#guard parseVersion "1.0.0-alpha.1" == some initialVersion
#guard parseVersion "17.3.12-alpha.4" ==
  some { major := 17, minor := 3, patch := 12, nonFrozen := some 4 }
#guard parseVersion "1.2.3+op-x.7" ==
  some { major := 1, minor := 2, patch := 3, build := ["op-x".toList, "7".toList] }
-- fewer than three fields, leading zeroes, wrong pre-release format, bad build identifier
#guard parseVersion "1.0" == none
#guard parseVersion "01.0.0" == none
#guard parseVersion "1.0.0-beta.1" == none
#guard parseVersion "1.0.0-alpha.01" == none
#guard parseVersion "1.0.0+a_b" == none
#guard parseVersion "1.0.0+" == none

#guard renderVersion initialVersion == "1.0.0-alpha.1"
#guard renderVersion { major := 2, minor := 1, patch := 0, build := ["op".toList, "9".toList] } == "2.1.0+op.9"
#guard ([initialVersion, { major := 3, minor := 4, patch := 5 },
    { major := 1, minor := 0, patch := 0, nonFrozen := some 12, build := ["x".toList] }].all
  fun v => parseVersion (renderVersion v) == some v)

-- bump rules, frozen and non-frozen
#guard applyFrozen { major := 1, minor := 2, patch := 3 } .incompatible == { major := 2, minor := 0, patch := 0 }
#guard applyFrozen { major := 1, minor := 2, patch := 3 } .feature == { major := 1, minor := 3, patch := 0 }
#guard applyFrozen { major := 1, minor := 2, patch := 3 } .correction == { major := 1, minor := 2, patch := 4 }
private def frozen : ApiVersion := { major := 1, minor := 2, patch := 3 }
private def dev : ApiVersion := applyNonFrozen frozen frozen .feature
#guard dev == { major := 1, minor := 3, patch := 0, nonFrozen := some 1 }
-- a second feature or a correction only moves `alpha.n`
#guard applyNonFrozen frozen dev .feature == { dev with nonFrozen := some 2 }
#guard applyNonFrozen frozen dev .correction == { dev with nonFrozen := some 2 }
-- the first incompatible change increments MAJOR once
#guard applyNonFrozen frozen dev .incompatible == { major := 2, minor := 0, patch := 0, nonFrozen := some 1 }
#guard applyNonFrozen frozen (applyNonFrozen frozen dev .incompatible) .incompatible ==
  { major := 2, minor := 0, patch := 0, nonFrozen := some 2 }
#guard applyReleaseChange frozen frozen .feature true == { frozen with nonFrozen := some 1 }
#guard freeze { major := 1, minor := 0, patch := 0, nonFrozen := some 6 } == { major := 1, minor := 0, patch := 0 }
#guard freezeConsistent false initialVersion && freezeConsistent true (freeze initialVersion)
#guard !freezeConsistent true initialVersion
#guard nextTsVersion initialVersion initialVersion [] true == { major := 1, minor := 0, patch := 0 }
#guard nextTsVersion frozen frozen [] false == frozen
#guard withBuild frozen ["op".toList] == some { frozen with build := ["op".toList] }
#guard withBuild initialVersion ["op".toList] == none

-- resource URI
#guard uriVersion { major := 2, minor := 7, patch := 1, nonFrozen := some 3 } == "v2"
#guard openApiInfoVersion initialVersion == "1.0.0-alpha.1"

-- support and withdrawal
#guard mustSupportPreviousMajor 10 10 [frozen] [] && !mustSupportPreviousMajor 11 10 [frozen] []
#guard !mustSupportPreviousMajor 5 10 [frozen] [frozen]
#guard !mustSupportPreviousMajor 5 10 [frozen, initialVersion] [frozen]
#guard shouldDeprecate 11 10 && !shouldDeprecate 10 10
#guard !mayBeWithdrawn initialVersion && mayBeWithdrawn (freeze initialVersion)

end FiveGLean.TS29501.Tests
