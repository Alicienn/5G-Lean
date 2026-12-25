/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.SmsTrigger
import FiveGLean.TS23502.VoiceFallback
import FiveGLean.TS23502.EventExposure
import FiveGLean.TS23502.UpfExposure
import FiveGLean.TS23502.ParameterProvisioning
import FiveGLean.TS23502.AfRequests
import FiveGLean.TS23502.TimeSyncExposure
import FiveGLean.TS23502.UeIdExposure
import FiveGLean.TS23502.MemberUeSelection

/-!
# Tests for TS 23.502 clauses 4.13 to 4.15
-/

open FiveGLean.TS23502

#guard (Sms.udmAnswer [] true [1, 2, 3, 4, 5] fun _ => true).nodes == [1, 2, 3, 4]
#guard Sms.activate [(.threeGpp, 1)] .threeGpp 2 == [(.threeGpp, 2)]
#guard (Sms.activateBoth [(.threeGpp, 1)] 2).2 == [.uecmRegistration .nonThreeGpp]
#guard Sms.reportToNef .pending 1 2 3 == none
#guard Sms.smsfUecmDeregistration none 1 2 [.threeGpp] == []
#guard !Sms.retryOtherAccess false true true
#guard VoiceFallback.targetCn (some .eps) false true == none
#guard VoiceFallback.onRejection true ⟨true, .ngRan⟩ == ⟨false, .non3gpp⟩
#guard VoiceFallback.onLastRelease ⟨[1, 2]⟩ [(1, 2)] 1 0 true == (⟨[2]⟩, [])
#guard (VoiceFallback.anTunnelInfo 7 [(1, true), (2, false)]).qfis == [1]
#guard Exposure.guardDeadline 0 10 (some 5) == 5
#guard Exposure.report [(1, 3), (2, 3)] 1 == [(1, 2), (2, 3)]
#guard Provisioning.meets (.range true false 9) 3 3
#guard !Provisioning.meets (.range false false 9) 3 3
#guard !Provisioning.notifiable ⟨[1], some ⟨none, some (.atLeast, 5)⟩⟩ ⟨some 9, none⟩
#guard !Provisioning.validGroupParameterRequest true (some 1) none (some 2)
#guard Provisioning.usableBy .movingTrajectory == [.amf]
#guard Provisioning.extendedBuffer true false true true (some 3) == some (.nef, 3)
#guard Provisioning.maxResponseGuides true true (some 10) (· + 1) (· + 2) 0 0 == (11, 12)
#guard Provisioning.maxResponseGuides true false (some 10) (· + 1) (· + 2) 3 0 == (3, 12)
#guard Provisioning.maxResponseGuides false true (some 10) (· + 1) (· + 2) 3 4 == (3, 4)
#guard TimeSync.sendToRan .other ⟨true, none, none, none, false⟩ == none
#guard UeIdExposure.verify 33600000000 33600000000
#guard !UeIdExposure.validUeIdRequest ⟨none, some 1, none, none, none, none, none, none⟩
#guard UpfExposure.onAoiUeListChange true [1, 2] [2, 3] == [.cancel 1, .subscribe 3]
#guard UpfExposure.usageRoute false .direct 1 2 3 == none
#guard MemberSelection.separated 10 [0, 10, 30]
#guard !MemberSelection.separated 10 [0, 5]
#guard MemberSelection.differentDirections [(1, 90), (2, 180)]
#guard !MemberSelection.differentDirections [(1, 90), (2, 90)]
#guard MemberSelection.discoverSmfs [⟨1, [5], [(1, 1)]⟩, ⟨2, [5], []⟩] 5 (some (1, 1)) == [1]
#guard MemberSelection.monitoringTargets true [1, 2] == [.udm]
#guard MemberSelection.monitoringModification [1, 2] [1] == some [2]
#guard MemberSelection.monitoringModification [1] [1] == none
#guard MemberSelection.experienceCandidates 10 (some 1) [⟨7, (0, 9), 3, 1, 2⟩] (fun _ m => m)
  [⟨1, 7, 5, 3, 1, 6⟩, ⟨2, 8, 5, 3, 1, 6⟩, ⟨3, 7, 5, 3, 2, 60⟩] == [1]
#guard MemberSelection.transferCandidates [⟨100, true, some 20, none⟩] [1, 2]
  [⟨1, true, 100, 10, 50⟩, ⟨2, true, 100, 30, 0⟩] == [1]
#guard AfRequests.dnAaaAddressing false true (some 4) == some 4
#guard AfRequests.validGroupData none false
#guard !AfRequests.validGroupData none true
#guard AfRequests.chargeableUpdate [1] ⟨9, 2, true, 3⟩ == none
#guard AfRequests.validAlternatives [.reference 1, .reference 2]
#guard !AfRequests.validAlternatives [.reference 1, .individual ⟨none, none, none, none, none, none, none⟩]
#guard AfRequests.pcfSubscription .nef [] true == [.resourceAllocationStatus]
#guard AfRequests.interimReport true true false ==
  some (.nef, "Npcf_EventExposure_Notify", .temporarilyUnreachable)
#guard AfRequests.completeParameters [(1, 2)] [(1, 3), (4, 5)] == [(1, 2), (4, 5)]
#guard (AfRequests.amRequestToPcf (.supi 1) none none .delete [7]).unsubscribes == [7]
#guard AfRequests.serviceParameterPlmns (.ue 1) true [] == none
#guard AfRequests.serviceParameterPlmns (.ue 1) false [] == some ⟨[], []⟩
#guard AfRequests.storeAfterAuthorisation true (fun _ _ => false) (.ue 1) (2, 3) [] == []
#guard Exposure.guardAdvised 5 10
#guard Exposure.reportedEvents true (some [(1, 0), (2, 0)]) [(2, 1), (3, 0)] ==
  ⟨[(3, 0)], [(1, 0)], [(2, 1)]⟩
#guard !Exposure.idleStatusAsked .location true
#guard Exposure.completeRemoved [(1, 3), (2, 3)] [1] == [(1, 0), (2, 3)]
#guard Exposure.requestParams .reachability (some 1) none (some 2) none == [.maxResponseTime 2]
#guard Exposure.appliedValueNotice 5 5 true == []
#guard Exposure.validAddress (.mac 1) true
#guard TimeSync.statusListeners [(1, .area [5]), (2, .ue 9)] [5] 3 == [1]
#guard !TimeSync.validSpatialCondition true (.geographic 1)
#guard TimeSync.replyFrom false .tsctsf == none
#guard TimeSync.portReport true false (some .failure) == some (false, .failure)
#guard TimeSync.updateUeCapabilities true .other 1 2 [(1, 0)] == [(1, 2)]
#guard TimeSync.updateUeCapabilities true .release 1 2 [(1, 0)] == []
#guard (TimeSync.configUpdateNotify false true true [(1, 0)] 1 2 true true) == ([(1, 2)], none)
#guard (TimeSync.configUpdateNotify true false true [] 1 2 true false).2 ==
  some ⟨1, 2, none, some false⟩
#guard TimeSync.amfAsksNodes (fun _ => false) (fun _ => true) [1] [30] [(10, 1), (20, 2), (30, 3)]
  == [10, 30]
#guard TimeSync.removeImprovedScope true true [1, 2, 3] [2] == [1, 3]
#guard TimeSync.removeImprovedScope false true [1, 2, 3] [2] == [1, 2, 3]
