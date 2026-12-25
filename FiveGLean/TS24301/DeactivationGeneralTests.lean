/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EpsBearerDeactivate
import FiveGLean.TS24301.GeneralUpdate

/-! # Tests for TS 24.301 clauses 6.4.4 and 5.3.7 -/

namespace FiveGLean.TS24301.Deact

private def bs : List Bearer :=
  [⟨5, 5, false, false, true⟩, ⟨6, 5, false, true, false⟩, ⟨7, 7, true, false, true⟩]

#guard (nonEmergencyBearers bs).length = 2
#guard (initiate false 5 none).isNone
#guard (remaining bs 5).map (·.ebi) = [7]
#guard (remaining bs 6).map (·.ebi) = [5, 7]
#guard emergencyOnly (remaining bs 5)
#guard (localDeactivate bs).map (·.ebi) = [5, 7]
#guard (onReactivation 39 true false true).reconnectEmergency
#guard releasesAggregate 0 = none
#guard (withT3396 ⟨5, none, none, 36, none⟩ (some 4)).t3396 = none
#guard noApnAction false false .zero = some ⟨.noApn, .stopped, true⟩
#guard afterSwitchOn 9 (some 3) = some 6
#guard onLastDefault true false = .detach true
#guard ueAfter false [] = .localDetach
#guard mmeAfter true [] = .registered
#guard (onS1apLost bs).map (·.ebi) = [5, 7]

end FiveGLean.TS24301.Deact

namespace FiveGLean.TS24301.General

#guard isEmergency ⟨[112], [911], []⟩ 911
#guard setupFor .cs ⟨[112], [], [999]⟩ 999 = .setup
#guard csCall true ⟨[112], [], []⟩ 112 = ⟨some .emergencyCall, .emergencySetup⟩
#guard csCall true ⟨[112], [], []⟩ 5 = ⟨some .call, .setup⟩
#guard csCall false ⟨[112], [], []⟩ 112 = ⟨none, .emergencySetup⟩
#guard (receive {} ⟨some (List.range 12), none, .country⟩).1.localList.length = 10
#guard extendedAfterAccept ⟨[1], [2], .plmnOnly⟩ ⟨none, none, .country⟩ true false = some []
#guard extendedAfterAccept ⟨[1], [2], .country⟩ ⟨none, none, .country⟩ true false = some [2]
#guard (onBarring { t3245 := some 3 } 9).t3245 = some 3
#guard (onT3245Expiry { plmns := [1], invalidEps := true } false).plmns = []
#guard startT3247 .attachReject false false false 3 100 = some 37
#guard startT3247 .attachReject true false false 3 0 = none
#guard (deregisterOnUsimCause {} (some 2) none 3 7).isSome
#guard deregisterOnUsimCause { counters := { invalidGprs := 2 } } (some 2) none 3 7 = none
#guard gmmAsCause true true 35 = some 11
#guard (countVisitedReject {} false none (some 3) 208 14).psAttempts = [(208, 1)]
#guard (onDisasterReject .serviceReject false false {} 3 208 80).disaster = [(208, 1)]
#guard (onDisasterReject .serviceReject false true {} 3 208 80).disaster = []
#guard removeCounted 3 [(1, 1), (2, 3)] [1, 2] = [2]
#guard validForEps 3 (some 3) = false

end FiveGLean.TS24301.General
