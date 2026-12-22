/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Apis.Location
import FiveGLean.TS29549.Apis.EventsKeys
import FiveGLean.TS29549.Apis.AnalyticsA
import FiveGLean.TS29549.Constraints

/-! # TS 29.549: executable checks of the API definitions -/

namespace FiveGLean.TS29549.Tests

open FiveGLean.TS29549 FiveGLean.TS29549.Apis

/-- A periodic triggering criteria type: `reportingMode` drives the rules. -/
def periodicOnly : Attr :=
  { name := "repPeriod", dtype := "DurationSec", presence := .c, cardinality := "0..1",
    rules := [.requiredIf (.attrIn "reportingMode" ["PERIODIC"])] }

#guard periodicOnly.ok { attrs := [("reportingMode", "PERIODIC")] } == false
#guard periodicOnly.ok { attrs := [("reportingMode", "PERIODIC"), ("repPeriod", "60")] }
#guard periodicOnly.ok { attrs := [("reportingMode", "ON_EVENT_DETECTION")] }

-- The application performance subscription is created with 201 and a `Location` header.
#guard c7_10_1_2_2_3_1_op.answers 201
#guard c7_10_1_2_2_3_1_op.hasHeader 201 "Location"
#guard c7_10_1_2_2_3_1_op.method == .post
#guard c7_10_1_2_2_3_1_op.request.map (·.1) == ["AppPerfSub"]

-- The SEAL Location Reporting features, negotiated.
#guard (negotiate c7_1_1_6_features [(1, "PatchUpdate"), (9, "Other")]) == [(1, "PatchUpdate")]

#guard bdtConfigIdOk "https://nrm.example/ss-nra/v1/bdt-policy-configs/abc" "abc"
#guard aggregationWindowOk (some 10) (some 5) == false
#guard keyedBy ["ue1"] [("ue2", "x")] == false

end FiveGLean.TS29549.Tests
