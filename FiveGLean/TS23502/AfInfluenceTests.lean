/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.AfInfluence

/-! Executable checks for AF influence, UP deactivation, and slice selection. -/

namespace FiveGLean.TS23502

private def afSample : AfInfluenceRequest :=
  { transaction := 7, ueAddress := some 11, privateAddress := true,
    dnais := [9, 10], sfcIds := [3], headerControl := some 5,
    eventSubscriptions := [6], considerN6Delay := true,
    notificationTarget := some 8, dynamicDnais := true }

private def afRecord : AfHrSboInfo := { ueIp := 11, supi := 4, hplmnDnn := 1, hplmnSnssai := 2 }

#guard (afPolicyFromRequest afSample).dnais == [9, 10]
#guard (afPolicyFromRequest afSample).headerControl == some 5
#guard afSmfInformUpfHrSbo .vSmf true false 11 4 1 2 == some (.vSmf, "L-PSA UPF", afRecord)
#guard afSmfInformUpfHrSbo .hSmf true false 11 4 1 2 == none
#guard afSmfInformUpfHrSbo .vSmf false false 11 4 1 2 == none
#guard afNefIsHrSboPrivate true [] true [afRecord] 11 == some true
#guard afNefIsHrSboPrivate true [] false [afRecord] 11 == some false
#guard afNefIsHrSboPrivate true [11] false [] 11 == some true
#guard afNefIsHrSboPrivate false [11] true [afRecord] 11 == none
#guard afFindPcf none [(11, 40)] 11 == some 40
#guard afFindPcf (some 41) [(11, 40)] 11 == some 41

private def afSession : AfSessionRef :=
  { dnn := 1, snssai := 2, ueIp := 11, gpsi := 30, groups := [50], subscriberCategories := [60] }

#guard afImpactedSessions .anyUe 1 2 [afSession] == [afSession]
#guard afImpactedSessions (.subscriberCategories [60] [51]) 1 2 [afSession] == []
#guard afImpactedSessions (.subscriberCategories [60] []) 1 2 [afSession] == [afSession]
#guard (afSubmitRequest .anyUe true afSample []) == (.viaNef, [afSample])
#guard (afSubmitRequest (.ueAddress 11) true afSample []) == (.directPcf, [])
#guard afAnyUeSubscribers (some 1) == [.pcf, .smfViaNef]
#guard (afAddTargetDnais afSample [12] .n6Routing).hasN6Routing
#guard afInstanceChangeOperations .source == [.update]
#guard (afUpdateSubscription ⟨8⟩ (some 9)).notificationTarget == 9
#guard afPcfDnaiList [9, 10] (some [⟨9, 1⟩, ⟨10, 5⟩]) 3 == [10]
#guard afSmfTargetDnai [9, 10] (some [⟨9, 1⟩, ⟨10, 5⟩, ⟨12, 9⟩]) == some 10
#guard afSmfTargetDnai [9, 10] none == some 9
#guard (afSmfEasAssistance (some (afPolicyFromRequest afSample)) true true (fun _ => 70)
  none).map (·.easDeploymentInfo) == some (some 70)
#guard (afSmfEasAssistance (some (afPolicyFromRequest afSample)) true false (fun _ => 70)
  none).map (·.easDeploymentInfo) == some none
#guard afSmfEasAssistance none true true (fun _ => 70) none == none
#guard afSmfEasAssistance (some (afPolicyFromRequest afSample)) false true (fun _ => 70)
  none == none
#guard afSmfSteeringRule (afPolicyFromRequest afSample) true 80 ==
  some (.n6LanSteering [3] 80)
#guard afSmfSteeringRule (afPolicyFromRequest afSample) false 80 == none
#guard afSmfHeaderRule (afPolicyFromRequest afSample) true == some (.headerHandling 5)
#guard afSmfHeaderRule (afPolicyFromRequest afSample) false == none

private def afSubscription : AfEventSubscription :=
  { notificationTarget := 8, viaNef := true, early := true, late := true, sourceAfDnais := [9] }

#guard afNotificationReceiver none .early == none
#guard (afNotificationReceiver (some afSubscription) .early) == some .nef
#guard (afEarlyNotification afSubscription (.targetDnai 10) true (some 90)).map
  (·.2.targetAfId) == some (some 90)
#guard (afEarlyNotification afSubscription (.targetDnai 10) true none).map (·.2.targetAfId) ==
  some none
#guard (afEarlyNotification afSubscription (.targetDnai 9) true (some 90)).map
  (·.2.targetAfId) == some none
#guard afLateNotification afSubscription (.servingPlmnChange 1 2 3) false true (some 90) ==
  none
#guard afCandidateDnais [9, 10, 12] (some fun d => 20 - d) none 2 == [10, 12]
#guard afCandidateDnais [9, 10, 12] (some fun d => 20 - d) (some fun a b => decide (b ≤ a)) 2 ==
  [12, 10]
#guard afCandidateDnais [9, 10, 12] none none 2 == [9, 10]
#guard (afEarlyReply true { accepted := true }).accepted == false
#guard (afEarlyReply false { accepted := false }).accepted == true
#guard afBufferingAfterReply true { accepted := true, bufferingNoLongerNeeded := true } == false
#guard (afFollowUpRequest .npcfPolicyAuthorization .update (some 4) (some 5)).routingData == some 4
#guard afVsmfSubscriptionKey ⟨1, 2, none⟩ true true 3 == ⟨1, 2, some 3⟩
#guard afVsmfSubscriptionKey ⟨1, 2, none⟩ true false 3 == ⟨1, 2, none⟩
#guard afHnefHplmnParams none (some (1, 2)) == some (1, 2)
#guard (afVsmfOnNotification { transaction := 1, dnais := [7] } false false) == (none, none)
#guard afVsmfRouteReconfiguration (some afSample) false == none
#guard (afVsmfRouteReconfiguration (some afSample) true).isSome
#guard (afAddHplmnContext afSample (some 4) none).hplmnId == some 4
#guard (afAddHplmnContext afSample none (some (1, 2))).hplmnContext == some (1, 2)
#guard (afVsmfOnNotification { transaction := 1, dnais := [7] } true false).2 == none
#guard (afVsmfOnNotification { transaction := 1, dnais := [7] } false true).2 ==
  some { targetDnai := some 7 }

#guard (afDeactivateUp { alwaysOn := true } .inactivity true false).reportInactivity == false
#guard (afDeactivateUp { alwaysOn := false } .inactivity true false).reportInactivity
#guard afReleasesN3Upf .handoverFailure false
#guard afSmfInactivityReport true 5 (some 7) == none
#guard afSmfInactivityReport false 5 (some 7) == some ⟨7⟩
#guard afReleaseIntermediateUpfs true [1, 2] == [.sessionRelease 1, .sessionRelease 2]
#guard afModifyConnectingUpf false 1 true true true true == none
#guard afModifyN3Upf false 1 true false true true ==
  some (.sessionModification 1 false true false false)
#guard afNgRanReleaseSignalling 5 true true == none
#guard afNgRanReleaseSignalling 5 false false == none
#guard (afNgRanReleaseSignalling 5 false true).isSome
#guard afAmfSelectNewNsi true true 3 (fun s => [s, 4]) == some 3
#guard afAmfSelectNewNsi true false 3 (fun s => [s, 4]) == none
#guard (afSelectSliceInstance [] true).changedSlices

example (s : AfDeactivateState) (c : AfDeactivateCause) (r l : Bool)
    (h : s.alwaysOn = true) :
    (afDeactivateUp s c r l).reportInactivity = false := by
  exact af_always_on_no_inactivity_report s c r l h

end FiveGLean.TS23502
