/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.StateBehaviourProofs

/-!
# Executable checks of the 5GMM state behaviour
-/

namespace FiveGLean.TS24501.MM.Behaviour.Tests

open FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Behaviour

def sh (a : Act) : Reaction := Reaction.shall a
def mayR (a : Act) : Reaction := Reaction.may a

-- Network side.
#guard AmfState.deregistered.mayAnswerInitialRegistration
#guard !AmfState.registered.mayAnswerInitialRegistration
#guard AmfState.registered.pduSessionMayExist
#guard (UeState.registered .normalService).pduSessionMayExist
#guard !(UeState.deregistered .normalService).pduSessionMayExist

-- Data and signalling guards.
#guard !userDataAllowed (.registered .updateNeeded)
#guard !userDataAllowed (.registered .attemptingRegistrationUpdate)
#guard userDataAllowed (.registered .normalService)
#guard updateNeededMaySignal true false && !updateNeededMaySignal false false
#guard (UeState.registered .updateNeeded).mayInitiateRefined .threeGpp false true .serviceRequest
#guard !(UeState.registered .updateNeeded).mayInitiateRefined .threeGpp false false .serviceRequest

-- Interworking.
#guard commonRegistration true true true && !commonRegistration true true false
#guard afterN1Registration true == { ue := .registered .nonAllowedService, emm := .registeredNoCellAvailable, resetRegistrationAttempts := true, resetEpsAttempts := true }
#guard (iscS1ToN1 false).next == some .mobilityRegistrationUpdating
#guard afterS1Success.ue == .registered .noCellAvailable
#guard (iscN1ToS1 false true .noCellAvailable).next == some .trackingAreaUpdating
#guard (iscN1ToS1 false false .noCellAvailable).emm == .deregistered
#guard (iscS1ToN1Idle true .noCellAvailable).next == some .initialRegistrationEmergency
#guard notRegisteredConsistent false (.deregistered .noSupi) .deregistered
#guard !notRegisteredConsistent false (.deregistered .noSupi) .registeredNormalService

-- Substate selection.
#guard powerOnSubstate true == some .plmnSearch
#guard powerOnSubstate false == none
#guard afterPlmnSearchSubstate { cellSelected := false } == .noCellAvailable
#guard afterPlmnSearchSubstate { usimInvalid := true } == .noSupi
#guard afterPlmnSearchSubstate { snpnAccessMode := true, noSubscription := true } == .noSupi
#guard afterPlmnSearchSubstate {} == .normalService
#guard afterPlmnSearchSubstate { cellLimited := true } == .limitedService
#guard afterPlmnSearchSubstate { manualNoCell := true } == .noCellAvailable
#guard afterPlmnSearchSubstate { eCallOnly := true } == .eCallInactive
#guard returnSubstate { cellFound := false } == .noCellAvailable
#guard returnSubstate { initialRegistrationRequired := true } == .attemptingRegistration
#guard returnSubstate { plmnReselectionNeeded := true } == .plmnSearch
#guard returnSubstate { suitableCellAllowed := false, eCallOnly := true, t3444T3445Idle := true } == .eCallInactive
#guard returnActions == [sh .cellSelection]
#guard eCallInactiveExit .coverageLost == some (.deregistered .plmnSearch)
#guard eCallInactiveExit .other == none
#guard eCallCallSetupAfterExit .testOrReconfigurationCallRequest == some false

-- 5GMM-DEREGISTERED.
#guard deregNormalService {} .registrationNeeded == [sh (.initialRegistration false)]
#guard deregNormalService { t3346Running := true } .registrationNeeded == []
#guard deregNormalService { t3346Running := true } (.expiry .t3346) == [sh (.initialRegistration false)]
#guard deregNormalService { t3346Running := true } .emergencyRegistration == [mayR (.initialRegistration true)]
#guard deregLimitedService .enterNormalServiceCell == [sh (.initialRegistration false)]
#guard deregAttempting .threeGpp {} (.expiry .t3502) == [sh (.initialRegistration false)]
#guard deregAttempting .threeGpp {} (.expiry .t3444) == []
#guard deregAttempting .threeGpp { plmnForbidden := true } .enterNewNetwork == []
#guard deregAttempting .nonThreeGpp { plmnForbidden := true } .enterNewNetwork == [sh (.initialRegistration false)]
#guard deregAttempting .threeGpp { t3346Running := true } .taiChanged == []
#guard deregAttempting .threeGpp { status := .notUpdated } .updateStatusCheck == [sh (.initialRegistration false)]
#guard deregAttempting .threeGpp { status := .notUpdated, t3511Running := true } .updateStatusCheck == []
#guard (deregAttempting .threeGpp { fasterRecovery := true, entryByAbnormalCase := true, t3511Running := true, shortTimerCounterBelowMax := true } .shortTimerEvent) == [mayR (.registerAndIncrementShortCounter true)]
#guard deregAttempting .nonThreeGpp { fasterRecovery := true, entryByAbnormalCase := true, t3511Running := true, shortTimerCounterBelowMax := true } .shortTimerEvent == []
#guard deregPlmnSearch { cellLimited := true } .newNetworkSelected ==
  [sh .resetRegistrationAttempts, sh (.initialRegistration false), mayR (.initialRegistration true)]
#guard deregNoSupi .emergencyRegistration == [mayR (.initialRegistration true)]
#guard deregNoCell .cellFound == [sh .cellSelection, sh .enterNewSubstate]
#guard deregNoCell .cellEvent == [sh .cellSelection]
#guard deregPlmnSearch { newIsSnpn := true, cellLimited := true } .newNetworkSelected ==
  [sh .resetRegistrationAttempts, sh (.initialRegistration false)]
#guard deregInitialRegistrationNeeded true .barringAlleviated == [sh (.initialRegistration false)]
#guard deregBehaviour .limitedService .threeGpp {} true .enterNormalServiceCell == [sh (.initialRegistration false)]

-- 5GMM-REGISTERED.
#guard regNormalService .nonThreeGpp {} (.mobilityOrPeriodicUpdateDue true) == []
#guard regNormalService .nonThreeGpp {} (.mobilityOrPeriodicUpdateDue false) == [sh .mobilityRegistration]
#guard regNormalService .threeGpp {} (.expiry .t3511) == [sh .mobilityRegistration]
#guard regNormalService .threeGpp { eCallOnly := true } (.expiry .t3444) == [sh .eCallInactivityProcedure]
#guard regNormalService .threeGpp {} .proSeAuthenticationDue == []
#guard regNormalService .threeGpp { relayUe := true } .proSeAuthenticationDue == [sh .authenticationAsProSeRelay]
#guard regNonAllowedService {} .serviceNeeded == [sh .nonAllowedAreaRules]
#guard regAttempting .threeGpp {} (.expiry .dcMaxOffset) == [sh .mobilityRegistration]
#guard regAttempting .nonThreeGpp {} (.expiry .dcMaxOffset) == []
#guard regAttempting .threeGpp { t3346Running := true } .enterNewNetwork == [sh .mobilityRegistration]
#guard regAttempting .threeGpp { t3346Running := true, equivalentToT3346Net := true } .enterNewNetwork == []
#guard regAttempting .threeGpp {} .taiChanged == [sh .mobilityRegistration]
#guard regAttempting .threeGpp { taForbidden := true } .taiChanged == []
#guard regAttempting .threeGpp {} .pagingOrNotification3gpp == [sh .mobilityRegistration]
#guard regAttempting .threeGpp { taiInNonAllowedList := true } .mmtelRequest == []
#guard regAttempting .threeGpp {} .mmtelRequest == [mayR .mobilityRegistration]
#guard regAttempting .threeGpp { taiInTaiList := true } (.upperLayerDeregistration true) == [mayR (.deregistrationSignalling false)]
#guard regAttempting .threeGpp {} (.upperLayerDeregistration true) == []
#guard regAttempting .nonThreeGpp {} (.upperLayerDeregistration true) == []
#guard regAttempting .nonThreeGpp { t3346Running := true } (.upperLayerDeregistration true) == [mayR (.deregistrationSignalling false)]
#guard regAttempting .threeGpp { ranTimingSyncSupported := true, t3502Running := true } .ranTimingSyncChange == [sh .mobilityRegistration]
#guard regAttempting .threeGpp { highPrioritySnpn := true } .highPriorityPduRequest == [mayR .mobilityRegistration]
#guard regAttempting .nonThreeGpp { highPrioritySnpn := true } .highPriorityPduRequest == []
#guard regLimitedService {} .cellEvent == [sh .cellSelection]
#guard regPlmnSearch { newIsSnpn := true, snpnsEquivalent := true, snpnIdsGloballyUnique := true }
  .newNetworkSelected == [sh .resetRegistrationAttempts, sh .mobilityRegistration]
#guard regPlmnSearch { newIsSnpn := true } .newNetworkSelected == [mayR .localDeregistration, sh (.initialRegistration false)]
#guard regNoCell .cellFound == [sh .cellSelection, sh .enterNewSubstate]
#guard regNoCell .cellEvent == [sh .cellSelection]
#guard regUpdateNeeded {} .barringAlleviated == [sh .enterNewSubstate]
#guard regBehaviour .updateNeeded .threeGpp {} .cellEvent == [sh .cellSelection]

-- Fixes of the second review.
#guard regUpdateNeeded { updateStillNeeded := true, pendingDeregistration := some true } .barringAlleviated ==
  [sh .enterNewSubstate, sh .mobilityRegistration, sh (.deregistrationSignalling true)]
#guard regPlmnSearch { newIsSnpn := true, cellLimited := true } .newNetworkSelected ==
  [mayR .localDeregistration, sh (.initialRegistration false)]
#guard regPlmnSearch { cellLimited := true } .newNetworkSelected ==
  [sh .resetRegistrationAttempts, sh .mobilityRegistration, mayR .localDeregistrationEmergencyRegistration]
#guard returnSubstate { eCallOnly := true, t3444T3445Idle := true } == .eCallInactive
#guard returnSubstate { eCallOnly := true } == .normalService
#guard deregAttempting .threeGpp { fasterRecovery := true, t3502Running := true, longTimerCounterBelowMax := true } .longTimerEvent == []
#guard deregAttempting .threeGpp { fasterRecovery := true, entryByAbnormalCase := true, t3502Running := true, longTimerCounterBelowMax := true } .longTimerEvent == [mayR (.reEnableRegisterAndIncrementLongCounter true)]
#guard iscN1ToS1Idle true true true ==
  { ue := .deregistered .noCellAvailable, emm := .deregistered,
    next := some .epsAttachHandover, emmNormalService := true }
#guard (iscN1ToS1Idle true true false).next == some .trackingAreaUpdating
#guard (iscN1ToS1Idle false true true).next == some .epsAttach
#guard commonRegistrationHolds true true true (.registered .normalService) .registeredNormalService
#guard !commonRegistrationHolds true true true (.registered .normalService) .deregistered
#guard commonRegistrationHolds true true false (.registered .normalService) .deregistered
#guard regAttempting .threeGpp { t3346Running := true, snpnForbidden := true } .enterNewNetwork == [sh .mobilityRegistration]

end FiveGLean.TS24501.MM.Behaviour.Tests
