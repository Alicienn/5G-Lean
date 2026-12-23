/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29519.PolicyOps
import FiveGLean.TS29519.ApplicationOps
import FiveGLean.TS29519.ExposureOps
import FiveGLean.TS29519.Filters
import FiveGLean.TS29519.Notifications

/-!
# TS 29.519: execution checks on the operation tables, the selections and the notifications
-/

namespace FiveGLean.TS29519

open FiveGLean.TS29519.Policy FiveGLean.TS29519.Application FiveGLean.TS29519.Exposure

/-! ## Operation tables -/

#guard Policy.resources.length == 17 && Application.resources.length == 27 &&
  Exposure.resources.length == 4

-- Every operation belongs to a listed resource, and lists at least one response.
#guard Policy.operations.all fun o => Policy.resources.contains o.resource && !o.responses.isEmpty
#guard Application.operations.all fun o =>
  Application.resources.contains o.resource && !o.responses.isEmpty
#guard Exposure.operations.all fun o =>
  Exposure.resources.contains o.resource && !o.responses.isEmpty

-- A resource offers each method once, apart from the second PUT form of ECS address data.
#guard (Policy.operations.map fun o => (o.resource.uri, o.method)).eraseDups.length
  == Policy.operations.length

#guard accessAndMobilityPolicyDataGet.acceptsQuery [("supp-feat", 1)]
#guard !accessAndMobilityPolicyDataGet.acceptsQuery [("dnn", 1)]
#guard !accessAndMobilityPolicyDataGet.acceptsQuery [("supp-feat", 2)]
#guard uEPolicySetPut.requiredHeaders 201 == ["Location"]
#guard uEPolicySetPut.responseAllowed 204 ""
#guard !accessAndMobilityPolicyDataGet.responseAllowed 201 "AmPolicyData"

/-! ## Selections -/

private def d1 : Datum := ⟨"a", [("dnn", "internet"), ("snssai", "1-000001"), ("supi", "imsi-1")]⟩
private def d2 : Datum := ⟨"b", [("dnn", "ims"), ("snssai", "1-000001"), ("supi", "imsi-2")]⟩

#guard select (smPolicyCriteria (some "ims") none) [d1, d2] == [d2]
#guard select (smPolicyCriteria none (some "1-000001")) [d1, d2] == [d1, d2]
#guard select [.oneOf "dnn" ["ims", "internet"], .oneOf "supi" ["imsi-1"]] [d1, d2] == [d1]
#guard select [.oneOf "dnn" ["x"]] [d1, d2] == []
#guard (select (appliedBdtCriteria (some ["p"]) none (some ["imsi-1"]))
  [⟨"c", [("bdtPolicyId", "p"), ("supi", "imsi-1")]⟩, d1]).length == 1
-- A query by DNN alone is not filtered by the omitted parameters.
#guard select (influenceSlice (some ["ims"]) none) [d1, d2] == [d2]
#guard select (amInfluenceByTarget none (some ["imsi-2"]) false none) [d1, d2] == [d2]
#guard select (amInfluenceByTarget none none true none) [d1, d2] == []
#guard filterByPlmn "AM" (some ["00101"]) none == [.oneOf "plmn" ["00101"]]
#guard filterByPlmn "PFD" (some ["00101"]) (some ["00101"]) == []
#guard sameElements ["g1", "g2"] ["g2", "g1"]
#guard policySubsCriteria none none == none
#guard fieldsParam ["a", "b"] ["a"] == some ["a"]
#guard fieldsParam ["a", "b"] ["b", "a"] == none

/-! ## Subscriptions and notifications -/

#guard policySubscriptionExpiry (some 100) (some 50) == some 50
#guard policyImmediateReport ⟨true, true⟩ ["immReports"]
#guard !policyImmediateReport ⟨false, true⟩ ["immReports"]
#guard deletionNotification ["resUri"]
#guard !deletionNotification ["resUri", "trafficInfluData"]
#guard policyIdentifiers ["bdtRefId", "bdtData"]
#guard !policyIdentifiers ["bdtRefId"]
#guard commonEasPresence ["COMMON_DNAI"] ["corrType"]
#guard !commonEasPresence ["COMMON_DNAI"] ["fqdnRange"]

end FiveGLean.TS29519
