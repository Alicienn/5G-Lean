/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.ApiBehaviour

/-! # Tests of the Namf operation tables and resource behaviour -/

namespace FiveGLean.TS29518.Api.BehaviourTests

open FiveGLean.TS29518.Api

#guard c6_1_3_2_4_4_2.causesFor 404 == ["CONTEXT_NOT_FOUND"]
#guard c6_1_3_2_4_4_2.causesFor 403 == ["INTEGRITY_CHECK_FAIL"]
#guard c6_1_3_2_4_4_2.answers 200
#guard c6_4_3_2_4_4_2.answers 204
#guard resource_c6_1_3_2_2.variables == ["apiRoot", "apiVersion", "ueContextId"]
#guard ueContextId { supi := some "imsi-1", pei := "imei-1" } == "imsi-1"
#guard ueContextId
  { supi := some "imsi-1", pei := "imei-1", emergencyRegistered := true,
    supiAuthenticated := false } == "imei-1"
#guard eventCallbackUri "a" (some "b") true == "b"
#guard eventCallbackUri "a" none true == "a"
#guard (reachabilityDeliveries "u" [("x", true, false), ("y", false, false)]).length == 1

end FiveGLean.TS29518.Api.BehaviourTests
