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

#guard (EpsGeneral.mapPolicyToEps id ⟨[(1, 9)], none, none⟩).rules == [(1, ⟨9, 9⟩)]
#guard EpsGeneral.discoverPcfsAtRegistration false [(1, true)] == []
#guard (EpsGeneral.provideTriggers ⟨true, false, true, []⟩ [1]).isNone
#guard EpsGeneral.subscriptionRestrictions ⟨true, false⟩ == [.nrIn5gs]
#guard (EpsGeneral.preferCombined false true true).isNone
#guard (EpsGeneral.queryRegisteredIds true false fun _ => [1]).isNone
#guard EpsGeneral.repeatUrspIndication true true true
#guard !EpsGeneral.releaseAfterReauthInEps (some .keep)
#guard EpsGeneral.pdnReleaseSteps false == [.bearers]

#guard EpsN26Handover.flowsRequiringEbi ⟨true, []⟩ [⟨1, true, 1⟩, ⟨2, false, 9⟩] == [1]
#guard EpsN26Handover.forwardingIndications false false == ⟨true, false⟩
#guard EpsN26Handover.discoverSmf [(1, ["a"]), (2, ["b"])] "b" == some 2
#guard EpsN26Handover.storeRateStatus [] 4 true none (some 9) == [(4, 9)]
#guard EpsN26Handover.erabsToEstablish [5] [6] == [5]
#guard (EpsN26Handover.eventsToReport [1] [2]).isNone
#guard (EpsN26Handover.relocateToReselected true 1 (fun _ => true) 3 4
  ⟨7, 0, [], 0, 0, 0, 0, [], []⟩).isNone
#guard (EpsN26Handover.relocateToReselected true 1 (fun _ => false) 3 4
  ⟨7, 0, [], 0, 0, 0, 0, [], []⟩).isSome
#guard (EpsN26Handover.relocateToReselected false 1 (fun _ => false) 3 4
  ⟨7, 0, [], 0, 0, 0, 0, [], []⟩).isNone
#guard (EpsN26Idle.transferFromOldAmf true 1 (fun _ => true) (some 7) (fun _ => 2)).isSome
#guard (EpsN26Idle.transferFromOldAmf true 2 (fun _ => true) (some 7) (fun _ => 2)).isNone
#guard (EpsN26Idle.transferFromOldAmf true 1 (fun _ => false) (some 7) (fun _ => 2)).isNone
#guard EpsN26Handover.flowsToRemoveAfterHandover true [1, 2] [1] == some [2]
#guard EpsN26Handover.initiateCancel false false .timerExpiry == some (.timerExpiry, .mme)
#guard (EpsN26Handover.onRelocationCancel false [⟨1, true⟩, ⟨2, false⟩] [8]).1 == [⟨2, false⟩]

#guard EpsN26Idle.mayObtainContext .ueContextTransfer false false
#guard !EpsN26Idle.mayObtainContext .udsfQuery true false
#guard EpsN26Idle.emergencyOnlySecurity true true true false == (false, true)
#guard EpsN26Idle.releaseDeletedBearers [5] [⟨5, [1], [1]⟩, ⟨6, [2], [2]⟩] == [⟨5, [1], [1]⟩]
#guard (EpsN26Idle.releaseOthers ⟨5, 1, true, 1⟩ [⟨5, 1, true, 1⟩, ⟨6, 9, false, 1⟩,
  ⟨7, 9, false, 2⟩]) == some ⟨1, [6]⟩
#guard !EpsN26Idle.mayProvideRule true .qosEnforcement
#guard EpsN26Idle.steeringAnswer .attach true (fun _ => 15) == .reject 15
#guard (EpsN26Idle.ueStoreFromPco ⟨none, some (1, 2), none⟩ ⟨some [3], none, none⟩).snssai
  == some (1, 2)
#guard EpsN26Idle.mmeAfterAcknowledge 1 2 false == 1

#guard !EpsWithoutN26.releasesAddress true
#guard !EpsWithoutN26.sendsReleaseCommand (EpsWithoutN26.hSmfReleaseUpdate true)
#guard !EpsWithoutN26.deletesSmPolicy true
#guard EpsWithoutN26.parseUpdateFlag "update" == some .update
#guard EpsWithoutN26.parseUpdateFlag "remove" == none
#guard (EpsWithoutN26.countOtherNf true ⟨[1]⟩ 2 7).2 == 7
#guard !EpsWithoutN26.validNsacfAssignment 2 1 3
#guard EpsWithoutN26.epdgSelectGateway true false true true == some .combined
#guard (EpsWithoutN26.cnTypeSubscribe 1 (some 60)).durationOfReporting == some 60
#guard EpsN26Handover.smfBearerPdnType .ethernet true false == some .nonIp
#guard EpsN26Handover.smfBearerPdnType .ethernet true true == none
#guard (EpsN26Handover.emergencyFallbackHandover true true (fun b => if b then [1] else [])).2 == [1]
