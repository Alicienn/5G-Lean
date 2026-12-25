/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.DeregConfig

/-! Executable checks covering every procedure path of deregistration, UE configuration
update, transparent UE policy delivery, and AN release. -/

namespace FiveGLean.TS23502

open FiveGLean.TS23501

/-! ## Shared fixtures -/

/-- A representative connected compact context with two sessions. -/
def testContext : AccessContext :=
  { rm := .registered, cm := .connected, pduSessions := [1, 2] }

/-- Normal non-emergency PDU session on 3GPP access. -/
def sess3gppNormal : DeregPduSession :=
  { id := 10, access := .threeGpp, snssai := 1 }

/-- Emergency PDU session on 3GPP access. -/
def sess3gppEmergency : DeregPduSession :=
  { id := 11, access := .threeGpp, isEmergency := true, isRegulatoryPrioritized := true, snssai := 1 }

/-- Normal PDU session on non-3GPP access. -/
def sessNon3gpp : DeregPduSession :=
  { id := 12, access := .nonThreeGpp, snssai := 2 }

/-- Base UE state registered and connected on both accesses. -/
def testUe : UeState :=
  { supi := 42
    guti := 9001
    servingPlmn := 20801
    sessions := [sess3gppNormal, sessNon3gpp]
    allPlmnSliceConfig :=
      [ { plmnId := 20801, configuredNssai := [1], allowedNssai := [1] }
      , { plmnId := 20810, configuredNssai := [2], allowedNssai := [2] } ]
    racsCapIds := [(20801, 77), (20810, 88)] }

/-- Base AMF state registered and connected on both accesses with active PCF associations. -/
def testAmf : AmfState :=
  { supi := 42
    sessions := [sess3gppNormal, sessNon3gpp]
    hasAmPolicyAssoc := true
    hasUePolicyAssoc := true }

/-- Base SMF state holding the sample sessions. -/
def testSmf : SmfState :=
  { activeSessions := [sess3gppNormal, sessNon3gpp] }

/-- Base UPF state with two active N4 sessions and buffered packets. -/
def testUpf : UpfState :=
  { sessions :=
      [ { n4SessionId := 10, tunnelActive := true, bufferedPackets := 5 }
      , { n4SessionId := 12, tunnelActive := true, bufferedPackets := 3 } ] }

/-- Base PCF state. -/
def testPcf : PcfState := { supi := 42 }

/-- Base UDM state. -/
def testUdm : UdmState := { supi := 42 }

/-- Base Service Gap context where SGC applies and no exception holds. -/
def testSgActive : ServiceGapContext :=
  { sgcApplied := true, timerRunning := false }

/-! ## Compact API checks -/

#guard (deregister testContext .ueRequested).rm == .deregistered
#guard (deregister testContext .networkRequested).pduSessions == []
#guard (applyUeConfigUpdate testContext { allowedSessions := some [2] }).pduSessions == [2]
#guard (anRelease testContext .other).1.cm == .idle
#guard (anRelease testContext .userInactivity).2.preserveGbr
#guard !(anRelease testContext .ranLinkFailure).2.preserveGbr

-- Clause 4.2.6 only gives examples of causes for each initiator.
#guard (anReleaseExampleCauses .ran).contains .mobilityRestriction
#guard anReleaseExampleCauses .amf == [.unspecifiedFailure]

/-! ## Clause 4.2.2.3.2: UE-initiated Deregistration paths -/

-- Normal 3GPP deregistration leaves non-3GPP registered and emits Accept + N2 Release + SMF/UPF.
def ueDeregNormalRes :=
  runUeDeregFlow testUe testAmf testSmf testUpf .normal .threeGpp false

#guard ueDeregNormalRes.2.1.rm.threeGpp == .deregistered
#guard ueDeregNormalRes.2.1.rm.nonThreeGpp == .registered
#guard ueDeregNormalRes.2.2.2.1.sessions.length == 1
#guard ueDeregNormalRes.2.2.2.2.contains (.nasDeregAccept .threeGpp)
#guard ueDeregNormalRes.2.2.2.2.contains (.nsmfReleaseSmContextRequest 10)
#guard ueDeregNormalRes.2.2.2.2.contains (.n4SessionReleaseRequest 10)
#guard ueDeregNormalRes.2.2.2.2.contains (.n4SessionReleaseResponse 10)
#guard !(ueDeregNormalRes.2.2.2.2.contains (.amPolicyAssociationTerminate 42))

-- Switch-off deregistration over both accesses omits Deregistration Accept and terminates PCF.
def ueDeregSwitchOffBothRes :=
  runUeDeregFlow testUe testAmf testSmf testUpf .switchOff .both false

#guard ueDeregSwitchOffBothRes.2.1.rm.threeGpp == .deregistered
#guard ueDeregSwitchOffBothRes.2.1.rm.nonThreeGpp == .deregistered
#guard ueDeregSwitchOffBothRes.2.1.sessions.isEmpty
#guard ueDeregSwitchOffBothRes.2.2.2.1.sessions.isEmpty
#guard !(ueDeregSwitchOffBothRes.2.2.2.2.contains (.nasDeregAccept .both))
#guard ueDeregSwitchOffBothRes.2.2.2.2.contains (.amPolicyAssociationTerminate 42)
#guard ueDeregSwitchOffBothRes.2.2.2.2.contains (.uePolicyAssociationTerminate 42)

-- NAS message container rule.
example : shouldIncludeNasContainer true true true = true := by decide
example : shouldIncludeNasContainer true true false = false := by decide
example : shouldIncludeNasContainer false true true = false := by decide

-- Secondary RAT reporting defers PDU session release until report completes.
#guard (amfStep testAmf (.recvUeDeregRequest .normal .threeGpp true)).1.waitingForSecondaryRatReport
#guard (amfStep testAmf (.recvUeDeregRequest .normal .threeGpp true)).2 ==
  [.nasDeregAccept .threeGpp, .n2UeContextReleaseCommand .deregistration]

/-! ## Clause 4.2.2.3.3: Network-initiated Deregistration paths -/

-- UDM-initiated Subscription Withdrawn deregistration.
def netDeregUdmRes :=
  runNetworkDeregFlow testUdm testAmf testUe .subscriptionWithdrawn .noReRegistration .both true

#guard netDeregUdmRes.2.2.2.contains (.nudmUecmDeregNotification 42 .both .subscriptionWithdrawn)
#guard netDeregUdmRes.2.2.2.contains (.nudmUecmDeregNotificationAck 42)
#guard netDeregUdmRes.2.2.2.contains (.nudmSdmUnsubscribe 42)
#guard netDeregUdmRes.2.1.rm.threeGpp == .deregistered
#guard netDeregUdmRes.2.1.rm.nonThreeGpp == .deregistered

-- Disaster condition ended includes cause plmnNotAllowed and return wait range + Re-reg flag.
def netDeregDisasterRes :=
  runNetworkDeregFlow testUdm testAmf testUe (.disasterConditionEnded 120) .reRegistration
    .threeGpp false

#guard netDeregDisasterRes.2.2.2.contains
  (.networkDeregRequest .reRegistration .threeGpp [] (some .plmnNotAllowed) (some 120))
#guard netDeregDisasterRes.2.2.1.pendingReRegistration

-- Emergency PDU session blocks network-initiated deregistration and releases non-emergency only.
def amfWithEmergency : AmfState := { testAmf with sessions := [sess3gppNormal, sess3gppEmergency] }
def netDeregEmergencyRes :=
  runNetworkDeregFlow testUdm amfWithEmergency testUe .plmnNotAllowedInLocation
    .noReRegistration .threeGpp false

#guard netDeregEmergencyRes.2.1.rm.threeGpp == .registered
#guard netDeregEmergencyRes.2.1.sessions == [sess3gppEmergency]
#guard netDeregEmergencyRes.2.2.2 == [.nsmfReleaseSmContextRequest 10]

-- A UDM request is acknowledged even when an emergency session blocks deregistration.
#guard (amfStep amfWithEmergency (.recvNetworkDeregTrigger .subscriptionWithdrawn
  .noReRegistration .threeGpp true)).2.contains (.nudmUecmDeregNotificationAck 42)

-- A CM-IDLE UE is paged first; it receives the request after it answers.
def amfIdle : AmfState :=
  { testAmf with cm := { threeGpp := .idle, nonThreeGpp := .idle } }

def pagedDereg :=
  amfStep amfIdle (.recvNetworkDeregTrigger .plmnNotAllowedInLocation .noReRegistration
    .threeGpp false)

#guard pagedDereg.2 == [.pagingRequest 42]
#guard pagedDereg.1.rm == amfIdle.rm && pagedDereg.1.sessions == amfIdle.sessions

#guard (amfStep pagedDereg.1 .recvPagingResponse).2.contains
  (.networkDeregRequest .noReRegistration .threeGpp [] (some .plmnNotAllowedInLocation) none)
#guard (amfStep pagedDereg.1 .recvPagingResponse).1.rm.threeGpp == .deregistered

-- PLMN not allowed in location cause.
example : networkDeregCauseForTrigger .plmnNotAllowedInLocation =
    (some .plmnNotAllowedInLocation, none) := by decide

/-! ## Clause 4.2.4.2: UE Configuration Update (AM parameters) paths -/

-- NITZ-only update does not request ack and emits no Complete message.
def cfgNitzRes :=
  runUeConfigUpdateFlow testAmf testUe .networkPolicy .threeGpp { nitz := some 1 } false false

#guard !(cfgNitzRes.2.2.contains (.ueConfigUpdateComplete .threeGpp))

-- A new Allowed NSSAI alone keeps the stored Configured NSSAI of the serving PLMN.
def cfgAllowedRes :=
  runUeConfigUpdateFlow testAmf testUe .networkPolicy .threeGpp { allowedNssai := some [3] }
    false false

#guard cfgAllowedRes.2.1.allPlmnSliceConfig.head? ==
  some { plmnId := 20801, configuredNssai := [1], allowedNssai := [3] }

-- Network Slicing Subscription Change requests ack and erases all stored PLMN configs.
def cfgSliceRes :=
  runUeConfigUpdateFlow testAmf testUe (.udmSdmNotification false) .threeGpp {} true false

#guard cfgSliceRes.2.2.contains (.ueConfigUpdateComplete .threeGpp)
#guard cfgSliceRes.2.1.allPlmnSliceConfig.isEmpty
#guard cfgSliceRes.2.2.contains (.nudmSdmInfo 42 false true)

-- GUTI update sends UE Identity Index update to RAN after Complete.
def cfgGutiRes :=
  runUeConfigUpdateFlow testAmf testUe .networkPolicy .threeGpp { guti := some 9999 } false false

#guard cfgGutiRes.2.1.guti == 9999
#guard cfgGutiRes.2.2.contains (.ranUeIdentityIndexUpdate 9999)

-- RACS deletion removes only the serving PLMN's Radio Capability ID.
def cfgRacsDelRes :=
  runUeConfigUpdateFlow testAmf testUe .racsUpdate .threeGpp { racsCapIdDelete := true } false false

#guard cfgRacsDelRes.2.1.racsCapIds == [(20810, 88)]

-- Target NSSAI via NSSF and RFSP via PCF.
#guard (amfDetermineTargetNssai [1] [2] true [1]).2 == [.nnssfNsSelectionGet [1] [2]]
#guard (amfDetermineTargetRfsp [1] true 5).2 == [.npcfAmPolicyControlUpdate [1]]
#guard (amfDetermineTargetRfsp [1] false 5).1 == some 5

-- Configured NSSAI omits Allowed/Partially Allowed when Allowed cannot be determined.
#guard (buildConfiguredNssaiFields false
  { configuredNssai := some [1], allowedNssai := some [1],
    partiallyAllowedNssai := some [2] }).allowedNssai == none

-- Pending required registration rejects non-emergency PDU Session Establishment Request.
#guard (amfStep { testAmf with pendingRequiredReg := true }
  (.recvPduSessionEstReq 20 false 11)).2 == [.nasPduSessionEstReject 20 11]
#guard (amfStep { testAmf with pendingRequiredReg := true }
  (.recvPduSessionEstReq 20 true 11)).2 == []

-- Once the registration has completed, PDU Session Establishment is accepted again.
#guard (amfStep (amfStep { testAmf with pendingRequiredReg := true } .recvRegistrationComplete).1
  (.recvPduSessionEstReq 20 false 11)).2 == []

-- The required registration starts when the UE enters CM-IDLE.
#guard (ueStep { testUe with pendingRequiredReg := true }
  (.recvRrcRelease .threeGpp { sgcApplied := false, timerRunning := false } true [1])).2 ==
  [.rrcConnectionReleaseComplete, .nasRegistrationRequest .mobilityRegistrationUpdate
    { includeFiveGSTmsi := false, includeGuami := false, requestedNssai := some [1] }]

-- A CM-IDLE UE is paged before a configuration update.
#guard (amfStep amfIdle (.initiateConfigUpdate .networkPolicy .threeGpp false {} {}
  { guti := some 9 } false false false true false none none)).2 == [.pagingRequest 42]

-- A later update without a registration indication keeps the awaited registration.
#guard (amfStep { testAmf with pendingRequiredReg := true }
  (.initiateConfigUpdate .networkPolicy .threeGpp false {} {}
    { guti := some 9 } false false false true false none none)).1.pendingRequiredReg

-- Only NITZ: no acknowledgement. An indication without any parameter: acknowledgement.
#guard !requiresConfigAck { nitz := some 1 } false false
#guard requiresConfigAck {} false true

-- Step 3a only when nothing else than MICO or Enhanced Coverage Restricted information is sent.
#guard (amfStep testAmf (.initiateConfigUpdate .networkPolicy .threeGpp false {} {}
  { mico := some true } false false true true false none none)).1.pendingConfigFollowUp ==
  .step3aImmediateReg
#guard (amfStep testAmf (.initiateConfigUpdate .networkPolicy .threeGpp false {} {}
  { mico := some true, guti := some 9 } false false true true false none none)).1.pendingConfigFollowUp ==
  .step3cAnd4ReleaseThenReg

-- A new Allowed NSSAI releases, after the acknowledgement, the sessions of removed slices.
def amfSliceUpdate :=
  amfStep { testAmf with sessions := [{ sess3gppNormal with snssai := 7 }] }
    (.initiateConfigUpdate .networkPolicy .threeGpp false {} {}
      { allowedNssai := some [1] } false false false true false none none)

#guard (amfStep amfSliceUpdate.1 (.recvConfigUpdateComplete .threeGpp none)).2.contains
  (.nsmfReleaseSmContextRequest sess3gppNormal.id)
#guard (amfStep amfSliceUpdate.1 (.recvConfigUpdateComplete .threeGpp none)).1.sessions == []

-- Emergency session delays required Mobility Registration Update until released.
def ueWithEmergency : UeState := { testUe with sessions := [sess3gppEmergency], pendingRequiredReg := true }
#guard (ueStep ueWithEmergency (.emergencySessionReleased true [1])).2 ==
  [.nasRegistrationRequest .mobilityRegistrationUpdate
    { includeFiveGSTmsi := false, includeGuami := false, requestedNssai := some [1] }]

-- CAG removal on UDM SDM Notification triggers AN release when no emergency session exists.
def amfCag :=
  (amfStep testAmf (.initiateConfigUpdate (.udmSdmNotification true) .threeGpp false {} {} {}
    false false false true false none none)).1
#guard (amfStep amfCag (.recvConfigUpdateComplete .threeGpp none)).2.contains
  (.n2UeContextReleaseCommand .mobilityRestriction)

-- CAG validity condition change option: release without updating RAN.
#guard (amfStep testAmf (.recvConfigUpdateComplete .threeGpp (some .releaseWithoutUpdatingRan))).2.contains
  (.n2UeContextReleaseCommand .mobilityRestriction)

-- Non-roaming Slice Usage Policy capability gating.
example : mayIncludeSliceUsagePolicy false { supportsSliceUsagePolicy := true } = true := by decide
example : mayIncludeSliceUsagePolicy true { supportsSliceUsagePolicy := true } = false := by decide

-- Step 3a / 3b / 3c+4 selection.
example : selectConfigFollowUp true true false = .step3aImmediateReg := by decide
example : selectConfigFollowUp true false false = .step3cAnd4ReleaseThenReg := by decide
example : selectConfigFollowUp true false true = .step3cAnd4ReleaseThenReg := by decide

/-! ## Clause 4.2.4.3: Transparent UE Policy delivery paths -/

-- Connected reachable UE receives container transparently and replies.
def policyOkRes :=
  runPolicyDeliveryFlow testPcf testAmf testUe [1, 2, 3] .threeGpp

#guard policyOkRes.2.2.2 ==
  [ .namfN1N2MessageTransfer 42 [1, 2, 3]
  , .dlNasTransportPolicy .threeGpp [1, 2, 3]
  , .uePolicyResult .threeGpp 0 ]
#guard policyOkRes.2.2.1.lastPolicyContainer == [1, 2, 3]

-- Unreachable UE causes failure notification and PCF subscribes to connectivity changes.
def amfUnreachable : AmfState :=
  { testAmf with reachableThreeGpp := false, reachableNonThreeGpp := false }
def policyFailRes :=
  runPolicyDeliveryFlow testPcf amfUnreachable testUe [4, 5] .threeGpp

#guard policyFailRes.2.2.2 ==
  [ .namfN1N2MessageTransfer 42 [4, 5]
  , .namfN1N2TransferFailure 42
  , .npcfUePolicyAssocModify 42 .connectivityStateChanges ]
#guard (pcfStep policyFailRes.1 .recvConnectivityStateConnected).2 ==
  [.namfN1N2MessageTransfer 42 [4, 5]]

-- Paging triggers UE Service Request when CM-IDLE and MICO disabled.
#guard (ueStep { testUe with cm := { threeGpp := .idle, nonThreeGpp := .idle } }
  (.recvPaging .threeGpp)).2 == [.nasServiceRequest 42]

/-! ## Clause 4.2.6: AN Release paths -/

def testRan : RanState :=
  { isNgEnbWus := true
    secondaryRatReportingConfigured := true
    activePduSessionIds := [10]
    recommendedCells := [100, 101]
    secondaryRatReport := some 555 }

-- (R)AN-initiated AN Release for User Inactivity reaches CM-IDLE, starts Service Gap timer,
-- and preserves GBR QoS Flows.
def anRelInactRes :=
  runAnReleaseFlow testRan testAmf testUe testSmf testUpf .threeGpp
    (.ranInitiated .userInactivity) testSgActive

#guard anRelInactRes.2.1.cm.threeGpp == .idle
#guard anRelInactRes.2.2.1.cm.threeGpp == .idle
#guard anRelInactRes.2.1.serviceGapTimerRunning
#guard anRelInactRes.2.2.1.serviceGapTimerRunning
#guard anRelInactRes.2.2.2.1.preservedGbrSessions == [10]
#guard !(anRelInactRes.2.2.2.2.2.contains (.triggerPduSessionModificationForGbr 10))
#guard anRelInactRes.2.2.2.2.2.contains
  (.n2UeContextReleaseComplete [10] 1 0 (some [100, 101]) (some 555))

-- AMF-initiated AN Release for Radio Link Failure triggers GBR PDU Session Modification.
def anRelRlfRes :=
  runAnReleaseFlow testRan testAmf testUe testSmf testUpf .threeGpp
    (.amfInitiated .ranLinkFailure) testSgActive

#guard anRelRlfRes.2.2.2.1.modifiedGbrSessions == [10]
#guard anRelRlfRes.2.2.2.2.2.contains (.triggerPduSessionModificationForGbr 10)

-- AS RAI with single DL waits until singleDlTransferred; without single DL emits immediately.
def ranRaiWait := ranStep testRan (.asRaiReceived true)
#guard ranRaiWait.1.awaitingSingleDlForRai
#guard ranRaiWait.1.rrcConnected
#guard ranRaiWait.2 == []
#guard (ranStep ranRaiWait.1 .singleDlTransferred).2 == [.n2UeContextReleaseRequest .asRai [10]]

-- CP CIoT unreachable activates UPF buffering.
#guard (smfStep testSmf (.recvUpdateSmContext 10 10 .userInactivity true true true)).2 ==
  [.n4SessionModificationRequest 10 false true, .nsmfUpdateSmContextResponse 10]

-- Satellite out of PLMN area allows optional deregistration before AN Release.
#guard canDeregisterBeforeAnRelease .satelliteOutOfPlmnArea
#guard canDeregisterBeforeAnRelease .mbsrNotAuthorized
def satelliteRelease :=
  amfStep testAmf (.recvAnReleaseRequest .satelliteOutOfPlmnArea true [10])

#guard satelliteRelease.2.contains
  (.networkDeregRequest .noReRegistration .threeGpp [] (some .plmnNotAllowedInLocation) none)
#guard satelliteRelease.1.rm.threeGpp == .deregistered
#guard satelliteRelease.2.getLast? == some (.n2UeContextReleaseCommand .satelliteOutOfPlmnArea)

-- An emergency session blocks that deregistration; the release still goes on.
#guard (amfStep amfWithEmergency
  (.recvAnReleaseRequest .satelliteOutOfPlmnArea true [10])).1.rm.threeGpp == .registered

-- Secondary RAT usage data reported by NG-RAN reaches the SMF.
#guard (runAnReleaseFlow
  { secondaryRatReportingConfigured := true, secondaryRatReport := some 9,
    activePduSessionIds := [10] }
  testAmf testUe {} {} .threeGpp (.ranInitiated .userInactivity)
  { sgcApplied := false, timerRunning := false }).2.2.2.2.2.contains
    (.nsmfUpdateSmContextRequest 10 .userInactivity true false (some 9))

/-! ## Checks on tightened helper functions -/

#guard hasMandatoryAckParam { guti := some 1 }
#guard !(hasMandatoryAckParam { nitz := some 1 })
#guard ranRecommendedCellsForPaging { isNgEnbWus := true, recommendedCells := [] } == some []
#guard ranRecommendedCellsForPaging { isNgEnbWus := false, recommendedCells := [] } == none
#guard ranSecondaryRatReport { secondaryRatReportingConfigured := true, secondaryRatReport := some 9 } == some 9
#guard ranSecondaryRatReport { secondaryRatReportingConfigured := false, secondaryRatReport := some 9 } == none
#guard amfN2MobilityRestrictionList true { mobilityRestrictions := some [3] } == some [3]
#guard amfN2MobilityRestrictionList false { mobilityRestrictions := some [3] } == none
#guard amfConfigCompleteReleaseMsgs { testAmf with pendingCagUpdated := true, sessions := [] } none
  == [.n2UeContextReleaseCommand .mobilityRestriction]
#guard (amfHandlePolicyTransfer testAmf 42 [7] .threeGpp).2 == [.dlNasTransportPolicy .threeGpp [7]]

-- CAG validity change: update the NG-RAN, or release a UE without emergency services.
#guard amfCagValidityChange false false [7] == [.ranMobilityRestrictionUpdate [7]]
#guard amfCagValidityChange true false [7] == [.n2UeContextReleaseCommand .mobilityRestriction]
#guard amfCagValidityChange true true [7] == [.ranMobilityRestrictionUpdate [7]]
#guard amfRegistrationIndication false true

end FiveGLean.TS23502
