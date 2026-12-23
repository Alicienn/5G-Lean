/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.LocationReporting
import FiveGLean.TS23502.EpsGeneral
import FiveGLean.TS23502.EpsN26Handover
import FiveGLean.TS23502.EpsN26Idle
import FiveGLean.TS23502.EpsWithoutN26

/-!
# Tests for TS 23.502 clauses 4.10 and 4.11
-/

open FiveGLean.TS23502

#guard Location.cancel [⟨1, .single, 0, none, some 5, false⟩] 1 (some 6) ≠ []
#guard EpsGeneral.freshSessionId [1, 3] == 64
#guard EpsGeneral.freshSessionId [3, 69] == 70
#guard EpsN26Handover.toPdnType .ethernet == (.nonIp, some .ethernet)
#guard (EpsN26Handover.additionalGuti 1 [2] [⟨7, 3⟩, ⟨8, 2⟩]).map (·.value) == some 8
#guard EpsN26Idle.syncBearers (some [5]) [5, 6] == ([5], [6])
#guard (EpsN26Idle.revoke [] [⟨5, 1, false, 1⟩, ⟨6, 9, false, 2⟩]).map (·.ebi) == some 6
#guard !EpsWithoutN26.mayRequestHandover 2

#guard (EpsGeneral.mapPolicyToEps id ⟨[(1, 9)], none⟩).rules == [(1, ⟨9, 9⟩)]
#guard EpsGeneral.discoverPcfsAtRegistration false [(1, true)] == []
#guard (EpsGeneral.provideTriggers ⟨true, false, true, []⟩ [1]).isNone
#guard EpsGeneral.subscriptionRestrictions ⟨true, false⟩ == [.nrIn5gs]
#guard (EpsGeneral.preferCombined false true true).isNone
#guard (EpsGeneral.queryRegisteredIds true false fun _ => [1]).isNone
#guard EpsGeneral.repeatUrspIndication true true
#guard !EpsGeneral.releaseAfterReauthInEps (some .keep)
#guard EpsGeneral.pdnReleaseSteps false == [.bearers]
