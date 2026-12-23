/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.RegistrationMisc

/-! Executable checks for registration details, re-allocation, onboarding, and reachability. -/
namespace FiveGLean.TS23502

open FiveGLean.TS23501

#guard retrievePeiDuringRegistration { initialRegistration := true, peiNeeded := true } == true
#guard retrievePeiDuringRegistration { initialRegistration := false, peiNeeded := true } == false
#guard peiForUdm { peiRetrieved := true } == some 1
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
#guard onboardingDeregistrationTimer true true == some 1
#guard directReachabilityNotification true .smsDelivery == false
#guard directReachabilityNotification true .ueReachableForDl == true
#guard authorizeReachabilityRequest false true == .rejected
#guard authorizeReachabilityRequest false false == .discarded
#guard amfReachabilityActivity
  { event := .ueReachableForDl, reportOnceWhenReachable := true } .reachable ==
    ({ event := .ueReachableForDl, reportOnceWhenReachable := false }, .udm)

end FiveGLean.TS23502

