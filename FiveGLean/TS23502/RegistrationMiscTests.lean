/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.RegistrationMisc

/-! Executable checks for registration details, re-allocation, onboarding, and reachability. -/
namespace FiveGLean.TS23502

open FiveGLean.TS23501

#guard retrievePeiDuringRegistration { initialRegistration := true, peiNeeded := true } == true
#guard retrievePeiDuringRegistration { initialRegistration := false, peiNeeded := true } == false
#guard (amfUecmRegistration 1 (some 7)).pei == some 7
#guard udmPeiUpdate true 1 7 == some ⟨1, 7⟩
#guard !(rerouteStepPerformed true 2)
#guard rerouteViaRanRequest { initialAmfInTargetSet := false, candidateAmfAvailable := false }
  [1] [] 3 == some ⟨[1], [], 3⟩
#guard nssfRejections [1, 2] [1] (fun _ => 62) == [(2, 62)]
#guard selectRegistrationReroute
  { rerouteNeeded := true, securityAssociationEstablished := true } == .forwardDirectly
#guard selectRegistrationReroute
  { rerouteNeeded := true, initialAmfInTargetSet := false,
    candidateAmfAvailable := false, ranCanSelectTarget := true } == .forwardViaRan
-- A CM-CONNECTED UE is never re-allocated via the (R)AN.
#guard selectRegistrationReroute
  { rerouteNeeded := true, ueCmConnected := true, initialAmfInTargetSet := false,
    candidateAmfAvailable := false, ranCanSelectTarget := true } == .forwardDirectly
#guard targetSecuritySource true == .initialAmf
#guard onboardingIndicationRequired
  { kind := .mobilityUpdate, access := .threeGpp, contextRegisteredForOnboarding := true } == true
#guard onboardingSuciPresent
  { kind := .initialOnboarding, access := .threeGpp, hasDefaultCredentialSuci := true } == true
#guard acceptOnboarding.registeredForOnboarding == true
#guard onboardingDeregistrationTimer { kind := .initialOnboarding, access := .threeGpp } true 30
  == some 30
#guard timerAfterContextTransfer true true true 30 == some 30
#guard !(onboardingRequestValid { kind := .initialOnboarding, access := .threeGpp })
#guard udmSubscribable .smsDelivery
#guard directReachabilityNotification true .smsDelivery == false
#guard directReachabilityNotification true .ueReachableForDl == true
#guard authorizeReachabilityRequest false true == .rejected
#guard authorizeReachabilityRequest false false == .discarded
#guard amfReachabilityActivity
  { event := .ueReachableForDl, reportOnceWhenReachable := true } .reachable ==
    ({ event := .ueReachableForDl, reportOnceWhenReachable := false }, .udm)

end FiveGLean.TS23502

