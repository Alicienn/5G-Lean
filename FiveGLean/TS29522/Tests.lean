/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29522.Apis
import FiveGLean.TS29522.Rules

/-!
# TS 29.522: tests of the clause 5 models
-/

namespace FiveGLean.TS29522

example : apis.length = 44 := by decide

example : Api4.api.uri "https://nef.example" =
    "https://nef.example/3gpp-traffic-influence/v1" := by decide

/-- `ipDomain` may only be provided together with `ipv4Addr`. -/
example : valid [Rules.r5_4_3_3_2_4] (fun _ => false) [("ipDomain", "x")] = false := by decide

example : valid [Rules.r5_4_3_3_2_4] (fun _ => false)
    [("ipDomain", "x"), ("ipv4Addr", "10.0.0.1")] = true := by decide

/-- A subscription to events requires the notification destination. -/
example : valid [Rules.r5_4_3_3_2_5] (fun _ => false) [("subscribedEvents", "x")] = false := by
  decide

end FiveGLean.TS29522
