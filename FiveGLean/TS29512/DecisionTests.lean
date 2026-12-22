/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.SessionRules
import FiveGLean.TS29512.InfoRequests
import FiveGLean.TS29512.DataRate
import FiveGLean.TS29512.XrServices

/-!
# Tests for clauses 4.2.6.3 to 4.2.6.10
-/

namespace FiveGLean.TS29512

private def rule (id : String) : SessionRuleData := { sessRuleId := id }

private def timed : List CondSessionRule :=
  [{ rule := rule "morning", cond := { activationTime := some 10 } },
   { rule := rule "evening", cond := { activationTime := some 20 } }]

#guard (enforcedByTime 5 (rule "base") timed).sessRuleId == "base"
#guard (enforcedByTime 15 (rule "base") timed).sessRuleId == "morning"
#guard (enforcedByTime 25 (rule "base") timed).sessRuleId == "evening"

private def access : List CondSessionRule :=
  [{ rule := rule "3gpp", cond := { accessType := some .access3gpp } },
   { rule := rule "nr", cond := { ratType := some "NR" } }]

#guard (enforcedByAccess false .access3gpp "NR" none access).map (·.rule.sessRuleId) == some "nr"
#guard (enforcedByAccess false .access3gpp "EUTRA" none access).map (·.rule.sessRuleId)
  == some "3gpp"
#guard enforcedByAccess true .access3gpp "NR" none access == none

#guard applyTriggers ["US_RE"] none == ["US_RE"]
#guard applyTriggers ["US_RE"] (some none) == []
#guard applyTriggers ["US_RE"] (some (some ["AN_INFO"])) == ["AN_INFO"]

#guard countedRules { umId := "u", exUsagePccRuleIds := ["b"] } ["a", "b"] == ["a"]
#guard timeCounted { umId := "u", inactivityTime := some 5 } true (some 10) 15
#guard !timeCounted { umId := "u", inactivityTime := some 5 } true (some 10) 16
#guard timeCounted { umId := "u", inactivityTime := some 0 } true (some 10) 100

#guard utilizedRate [{ sessionId := "a", ambr := 5, gbrMbr := [2, 3] },
  { sessionId := "b", ambr := 7 }] == 17
#guard takeRate .slice 10 4 == .inr 6
#guard takeRate .vnGroup 3 4 == .inl (403, "EXCEEDED_GROUP_DATA_RATE")

#guard flowRates [{ gbr := 1, mbr := 2, qos := { qosId := "a" } },
  { gbr := 3, mbr := 4, qos := { qosId := "b" } }] == (4, 6)
#guard lowestLossRate [{ lossRate := some 5, qos := { qosId := "a" } },
  { qos := { qosId := "b" } }, { lossRate := some 2, qos := { qosId := "c" } }] == some 2

end FiveGLean.TS29512
