/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.RrcState
import FiveGLean.TS23502.Handover
import FiveGLean.TS23502.AccessHandover
import FiveGLean.TS23502.LocationReporting

/-!
# Tests for TS 23.502 clauses 4.8 and 4.9
-/

open FiveGLean.TS23502

#guard RrcState.mayInactivateForMt ⟨true, false, true, 11, 1, false⟩
#guard !RrcState.mayInactivateForMt ⟨true, false, true, 10, 1, false⟩
#guard (RrcState.onEnterIdle ⟨true, false⟩ .other).running
#guard !(RrcState.onEnterIdle ⟨true, false⟩ .pagingMt).running
#guard (RrcState.onTransition [⟨1, .singleConnected⟩] 1 .connected).2 == []

#guard Handover.outcome ⟨1, [⟨1, true, none, false⟩], false, true, true⟩ == .modified
#guard Handover.pathSwitchFails [⟨1, [⟨1, false, none, false⟩], false, false, false⟩]
#guard Handover.pathModificationOrder [1, 2, 3] 2 == [1, 3, 2]
#guard Handover.amfWait [30, 10, 20] == some 10
#guard Handover.cancel true .timerExpiry [1] == none

#guard (AccessHandover.move ⟨1, .threeGpp, [1, 2], [], false, true, true⟩
  .untrustedNon3gpp (· != 2)).establishmentFlows == [1]
#guard !AccessHandover.mayMove ⟨1, .threeGpp, [], [], true, true, true⟩ .untrustedNon3gpp

#guard Handover.handoverTargetsAllowed true == [.ngRan, .eutra5gc]
#guard Handover.handoverTargetsAllowed false == [.ngRan]
-- New CN Tunnel Info is asked for only when it may differ for the target, and only by choice.
#guard Handover.mayAskCnTunnel true true 7 == some ⟨7⟩
#guard Handover.mayAskCnTunnel true false 7 == none
#guard Handover.mayAskCnTunnel false true 7 == none
#guard Handover.proceduresFor 4 4 true == [.n2]
#guard Handover.proceduresFor 4 5 true == [.xn, .n2]
#guard Handover.reattemptAfterHandover ⟨7, true⟩ .completed true == some 7
#guard Handover.reattemptAfterHandover ⟨7, true⟩ .executing true == none
#guard Handover.inRejectedList ⟨1, [⟨1, true, none, false⟩], false, false, true⟩ true
#guard !Handover.inRejectedList ⟨1, [⟨1, true, none, false⟩], false, true, true⟩ true
#guard Handover.redundantFlowsToRelease [3] [8] true == [3]
#guard Handover.redundantFlowsToRelease [3] [8] false == []
#guard Handover.redundantFlowsToRelease [3] [8, 9] true == []
#guard Handover.registrationStepsAfterHandover [1] false == none
#guard Handover.registrationStepsAfterHandover [1] true == some [1, 2, 3, 17, 21]
#guard (Handover.iUpfPaths true false 1 2 3 4).length == 1
#guard (Handover.iUpfPaths true true 1 2 3 4).length == 2
#guard Handover.indirectForwardingUpf 1 true [1, 2] == some 2
#guard Handover.amfHandlesN2 .preparation true ⟨1, false⟩ == .pause
#guard Handover.amfHandlesN2 .completed false ⟨1, false⟩ == .drop
#guard Handover.initiateCancel true .timerExpiry 3 == none
#guard AccessHandover.sourceReleaseSteps true == [.anResources, .n4]
#guard AccessHandover.sourceReleaseSteps false == []

#guard (RrcState.initiateInactive ⟨false, true, false, 0, 0, false⟩ true 20).isNone
#guard (RrcState.requestToCoreNetwork 3 none).sentAt == 3
#guard RrcState.upfOnDownlinkPdu true == .buffer
#guard (RrcState.ranPagingForResume 1 [⟨5, none, none, none, none⟩] false).perFlow == []
#guard RrcState.resumeTarget false true == .inactive
#guard RrcState.resumeTarget false false == .connected
#guard RrcState.storeFlow true [⟨5, none, none, none, none⟩] ⟨6, none, none, none, none⟩ ==
  [⟨6, none, none, none, none⟩]
#guard (RrcState.storeFlow false [⟨5, none, none, none, none⟩]
  ⟨6, none, none, none, none⟩).map (·.qfi) == [5, 6]
#guard (RrcState.dlDataSizes true [⟨5, none, none, none, some 100⟩]).2 == [(5, 100)]
#guard RrcState.ueReleaseAssistance true false true == some .singleDownlink
#guard RrcState.ueReleaseAssistance false true true == none
#guard RrcState.resumeResponseTime true false 30 == none
#guard (RrcState.updateAfterPaging false 7).isNone

#guard Location.knownPscell true ⟨true, true, 1, 2, some 7, false, 0⟩ == some 7
#guard Location.locationAtLevel .trackingArea 4 9 == .tai 4
#guard (Location.cellChangeReportWhenInactive ⟨1, .single, 0, none, none, false⟩
  ⟨true, true, 1, 2, none, false, 0⟩).isNone
#guard (Location.interestReport ⟨1, .areaOfInterest 3, 0, some [1], some 3, false⟩
  ⟨true, false, 1, 1, none, false, 0⟩ .unknown .inside).isSome
#guard (Location.cancelReporting [⟨1, .single, 0, none, none, false⟩] 1 (.inl .single)).isEmpty
