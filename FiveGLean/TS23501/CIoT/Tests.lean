/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.CIoT.RateControl
import FiveGLean.TS23501.Tsc.Tsn

/-!
# TS 23.501 CIoT and TSC: test vectors
-/

namespace FiveGLean.TS23501

open FiveGLean.TS23501.CIoT FiveGLean.TS23501.Tsc

example : cpOnly ⟨true, false, some false, true, true⟩ = false := by decide
example : cpOnly ⟨false, false, none, false, false⟩ = true := by decide
example : sendUplink ⟨2, 1⟩ ⟨2, 0⟩ true = some ⟨2, 1⟩ := by decide
example : sendUplink ⟨2, 1⟩ ⟨2, 1⟩ true = none := by decide
example : reachableForPaging (some ⟨10, some 5⟩) 14 = true := by decide
example : reachableForPaging (some ⟨10, some 5⟩) 15 = false := by decide
example : amfEnforce .moSms 10 30 = some 20 := by decide

example : authorizeCoverage (some [1, 2]) [2, 3] = some [2] := by decide
example : acceptable [(1, 5), (2, 7)] [(1, 4)] = false := by decide
example : acceptable [(1, 5)] [(1, 4), (9, 100)] = true := by decide
example : (selectFiveQi [⟨82, 255, 10⟩, ⟨85, 1358, 5⟩] 600 none false).map (·.value) =
    some 85 := by decide
example : (reactiveOffset false none 3).1 = some 3 := by decide
example : effectiveCoverage [1] [1, 2] = [1, 1, 2] := by decide

end FiveGLean.TS23501
