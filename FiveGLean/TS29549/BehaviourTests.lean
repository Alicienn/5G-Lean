/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Behaviour
import FiveGLean.TS29549.General
import FiveGLean.TS29549.Procedures.AnalyticsA

/-! # TS 29.549: executable checks of the service operations -/

namespace FiveGLean.TS29549.Tests

open FiveGLean.TS29549 FiveGLean.TS29549.Procedures

-- Subscribing to VAL performance analytics: 201, 403 and error cases.
#guard (p5_11_1_2_2_2.serve { method := .post, authorized := true }).status == 201
#guard (p5_11_1_2_2_2.serve { method := .post, authorized := false }).applied == none
#guard (p5_11_1_2_2_2.serve { method := .get, authorized := true }).status == 405
#guard (p5_11_1_2_2_2.serve
  { method := .post, authorized := true, redirect := some ("https://b", true) }).status == 308

#guard subscribeTargets true (· != "bad") ["a", "bad"] == some ⟨["a"], ["bad"]⟩
#guard subscribeTargets false (· != "bad") ["a", "bad"] == none
#guard commonServices (fun u => if u == "u1" then ["s1", "s2"] else ["s2"]) ["u1", "u2"]
  ["s1", "s2"] == ["s2"]
#guard sealUri "https://x" "ss-nra" "v1" ["tsc-streams", "7"] ==
  "https://x/ss-nra/v1/tsc-streams/7"

end FiveGLean.TS29549.Tests
