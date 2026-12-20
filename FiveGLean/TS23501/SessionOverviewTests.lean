/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.SessionOverview

/-!
# Tests for the TS 23.501 session management overview model
-/

namespace FiveGLean.TS23501.Tests

open FiveGLean.TS23501

def smOverviewSubscription : SmSubscription :=
  { subscribedDnns := ["internet"], defaultDnn := some "internet" }

def smOverviewPolicy : SmDnnReplacementPolicy :=
  { replaceUnsupported := true, replacementDnn := some "internal" }

#guard smDnnSubscribed smOverviewSubscription "internet" false
#guard smDnnSubscribed smOverviewSubscription "other" true
#guard smHandleDnn smOverviewPolicy "snssai-1" "requested" false == .replaced "internal"
#guard smRejectCpOnlyMove .threeGpp .nonThreeGpp true
#guard !smRejectCpOnlyMove .threeGpp .nonThreeGpp false
#guard smUlClassifierTypeAllowed .ethernet
#guard !smUlClassifierTypeAllowed .unstructured
#guard smUlRoute { pduType := .ipv4, destinationRoutes := [("10/8", 3)] } "10/8" == some 3
#guard smBranchRoute { pduType := .ipv6, sourceRoutes := [("2001:db8::/32", 4)] }
  "2001:db8::/32" == some 4
#guard smAllowedSessions
  [{ sessionId := 1, access := .threeGpp, uePolicyAllows := true, snssaiAllowed := true },
   { sessionId := 2, access := .threeGpp, uePolicyAllows := false, snssaiAllowed := true },
   { sessionId := 3, access := .nonThreeGpp, uePolicyAllows := true, snssaiAllowed := true }]
  .threeGpp == [1]
#guard smPagingAccess .idle .threeGpp == some .threeGpp
#guard smReactivatePagedSession 1 [1, 2] true
#guard !smReactivatePagedSession 3 [1, 2] true
#guard !smDeactivateForInactivity { alwaysOn := true }
#guard smDeactivateForInactivity { alwaysOn := false }

end FiveGLean.TS23501.Tests
