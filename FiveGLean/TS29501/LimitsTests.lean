/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Limits

/-!
# TS 29.501 message limit tests

Executable `#guard` tests for `FiveGLean.TS29501.Limits`.
-/

namespace FiveGLean.TS29501.LimitsTests

open FiveGLean.TS29501

private def p : JsonVal := .prim "x"

#guard p.leaves == 1
#guard (JsonVal.arr [p, p, p]).leaves == 1 && (JsonVal.arr []).leaves == 1
#guard (JsonVal.arr [.obj [("a", p), ("b", p)], .obj [("a", p)]]).leaves == 3
#guard (JsonVal.obj [("a", p), ("b", .arr [p, p]), ("c", .obj [("d", p)])]).leaves == 3

#guard p.level == 1 && (JsonVal.arr [p, p]).level == 1
#guard (JsonVal.obj [("a", p)]).level == 2
#guard (JsonVal.obj [("a", .obj [("b", p)])]).level == 3
#guard (JsonVal.arr [.obj [("a", p)]]).level == 2
#guard (JsonVal.obj [("a", .arr [.obj [("b", p)]])]).level == 3
#guard (JsonVal.arr [.arr [p]]).level == 2

#guard (JsonVal.obj [("a", p), ("b", p)]).keysUnique
#guard !(JsonVal.obj [("a", p), ("a", p)]).keysUnique
#guard !(JsonVal.obj [("x", .arr [.obj [("a", p), ("a", p)]])]).keysUnique

-- nested structure of depth n
private def nest : Nat → JsonVal
  | 0 => p
  | n + 1 => .obj [("a", nest n)]

#guard withinLimits 1000 (nest 31) && !withinLimits 1000 (nest 40)
#guard !withinLimits 16000001 p && withinLimits 16000000 p
#guard receive 10 (.obj [("a", p)]) == .accepted
#guard receive 10 (.obj [("a", p), ("a", p)]) == .rejected
#guard receive 10 (nest 40) == .rejected
#guard receive 20000000 (.obj [("a", p)]) == .rejected

#guard guidelinesFollowed true true true && !guidelinesFollowed true false true && guidelinesFollowed false false false
#guard n32Identified true true && !n32Identified true false && n32Identified false false

end FiveGLean.TS29501.LimitsTests
