/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerAllocation
import FiveGLean.TS24301.EpsBearerModify

/-! # Tests for TS 24.301 clauses 6.4.3 and 6.5.3 -/

namespace FiveGLean.TS24301.Modify

#guard (initiate 5 (.bearerResourceModification 3)).1.pti = some 3
#guard (initiate 5 .network).1.pti = none
#guard !mayInitiateForUrsp none
#guard stopsT3396 false true = .nothing
#guard ratesAfter true ⟨1, 2, 3, 4⟩ none = ⟨1, 2, 3, 4⟩
#guard releasedAggregate 0 true = none
#guard releasedAggregate 7 true = some 7
#guard uplinkMapping [⟨1, .downlink⟩] = none
#guard classify .deleteExisting true false false = some .deleteDedicated
#guard classify .createNew true true false = some .createExisting
#guard resolveFirst .deleteDedicated = some (.reject 41)
#guard resolveSyntax .deleteMissing false = some .filterDeleted
#guard (resolveFilter .semantic true).cause = some 44
#guard (resolvePrecedence .duplicatePrecedenceDefault true).releasesConnection
#guard (onCollisionUe 0 true false false).any (·.entersActive)
#guard (onCollisionUe 1 true false false).isNone

end FiveGLean.TS24301.Modify

namespace FiveGLean.TS24301.BearerAlloc

#guard mayRequest true = false
#guard (initiate 5 1 2 0 ⟨9, none⟩).isNone
#guard (initiate 5 1 2 1 ⟨9, none⟩).any (·.2.t3480)
#guard (reject true true true 1 26).any (·.cause = 60)
#guard (reject true false true 1 26).isNone
#guard causeFor .noUplinkFilter = some 44
#guard causeFor .duplicatePrecedenceDedicated = none
#guard (addBackoff ⟨1, 26, none, none⟩ (some 5) (some 1)).reattempt = none
#guard (onCause26 26 (some (.running 60)) ⟨false, false⟩ [] .pdnConnectivity none).bind (·.noApn) = some ⟨.started 60, false⟩
#guard onCause26 27 (some (.running 60)) ⟨false, false⟩ [] .pdnConnectivity none = none
#guard (onCause26 26 (some .deactivated) ⟨true, false⟩ [] .pdnConnectivity none).bind (·.noApn) = none
#guard (apnBackoff (some .deactivated) [.plmnChange] .resourceAllocation).mayRequest = false
#guard (apnBackoff (some .deactivated) [] (.resourceModification true)).mayRequest
#guard (apnBackoff (some .deactivated) [.usimRemoved] .resourceAllocation).mayRequest
#guard (otherBackoff 31 .deactivated [.expiry]).map (·.mayRequest) = some false
#guard afterSwitchOn 10 (some 4) = some 6
#guard afterSwitchOn 10 (some 12) = none
#guard withoutBackoffIe 32 ⟨false, some 5, none⟩ none = .running 12
#guard blockedInS1 [⟨false, true, false⟩] false = false
#guard blockedInS1 [⟨true, true, false⟩] false
#guard blockedInS1 [⟨true, true, false⟩] true = false
#guard checkLinked 5 false false = some ⟨5, 43, none, none⟩

end FiveGLean.TS24301.BearerAlloc
