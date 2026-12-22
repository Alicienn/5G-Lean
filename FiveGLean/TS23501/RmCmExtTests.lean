/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCmConnection

/-! Executable checks for the completed RM and CM models. -/
namespace FiveGLean.TS23501

#guard ueRmActions .deregistered { needsRegisteredService := true } == [.initialRegistration]
#guard ueRmActions .registered { currentTaiInList := false, periodicTimerExpired := true } ==
  [.mobilityRegistrationUpdate, .periodicRegistrationUpdate]
#guard ueRmActions .registered { wantsToDeregister := true } ==
  [.deregistrationProcedure, .enterDeregistered]
#guard determineRatType .nr { satellite := some .leo } == .nrSatellite .leo
#guard determineRatType .nr { redCap := true } == .nrRedCap
#guard determineRatType .eutra { lteM := true } == .lteM
#guard determineRatType .nonThreeGpp { userLocationKind := some .ieee80211 } ==
  .nonThreeGpp .ieee80211
#guard periodicTimerFor .nonThreeGpp (some 3600) == none
#guard periodicTimerFor .threeGpp (some 3600) == some 3600
#guard canStartRegistration (fun a => a == .threeGpp) .nonThreeGpp true == false
#guard canStartRegistration (fun a => a == .threeGpp) .nonThreeGpp false == true
#guard selectGutiForSecondAccess 1 1 (some ⟨1, 7, 9, true⟩) [] == some ⟨1, 7, 9, true⟩
#guard selectGutiForSecondAccess 1 2 (some ⟨1, 7, 9, true⟩) [⟨1, 1, 1, true⟩, ⟨3, 4, 5, true⟩] ==
  some ⟨3, 4, 5, true⟩
#guard registrationIdentity none == .suci
#guard newAmfRequired ⟨1, 7, 9, false⟩ .nonThreeGpp .threeGpp
#guard selectAmfForNonThreeGpp (some 4) 9 == 4
#guard (ueIdleActions { pagingReceived := true, mico := true }) == []
#guard (ueIdleActions { uplinkPending := true, ladnRelated := true, ladnConditionsMet := false }) == []
#guard amfSendsPaging .registered .idle { dataOrSignallingPending := true } == true
#guard amfSendsPaging .registered .idle { dataOrSignallingPending := true, mico := true } == false
#guard amfAfterNasProcedure (amfRetentionPolicy {}) .connected == .idle
#guard amfAfterNasProcedure (amfRetentionPolicy { uePreferenceKeep := true }) .connected == .connected
#guard amfProvidesAssistance { keepConnectedNeeded := true } == false
#guard ranGuardTimerTick 0 == (0, .initiateAnRelease false)
#guard ranPagingFailureAction { drxMs := 5120, pendingNas := true } == .initiateAnRelease true
#guard ranPagingFailureAction { drxMs := 20000, pendingUserPlane := true } ==
  .keepN2AndRequestCnMtHandling
#guard inactiveFailureOutcome .rrcResumeFails == (.idle, true, false)
#guard ranLocationAction .areaOfInterest .inside 5 6 == .sendAoiReport ⟨some .inside, some 5, some 6⟩
#guard nfN2Step true true (nfN2Step true false .sentToOldNode) == .reattempted
#guard amfDownlinkNotification ⟨.idle, .connected⟩ true false == some .pagingViaThreeGpp
#guard amfDownlinkNotification ⟨.idle, .connected⟩ true true == some .nasNotificationViaNonThreeGpp

/-! ## Regressions -/

#guard ueRmStep .registered .networkDeregister == .deregistered
#guard ueRmStep .registered .registrationReject == .deregistered
#guard ueRmStep .registered .implicitDeregister == .registered
#guard amfCmStep .connected .nasProcedureComplete == .connected
#guard ueCmStep .connectedInactive .paging == .idle
#guard mayResumeRrc .periodicRanaUpdate
#guard allocateArea {} .threeGpp [⟨1, .threeGpp, false⟩, ⟨2, .threeGpp, true⟩] ==
  .taiList [⟨1, .threeGpp, false⟩]
#guard allocateArea { micoMode := true, wholePlmnServing := true } .nonThreeGpp [] == .taiList []
#guard gutiUsableOn ⟨1, 7, 9, false⟩ .threeGpp .nonThreeGpp

end FiveGLean.TS23501
