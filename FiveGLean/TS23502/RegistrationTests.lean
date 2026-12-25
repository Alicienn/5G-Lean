/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Registration
import FiveGLean.TS23502.RegistrationRules

/-! Executable checks and proofs tests for TS 23.502 clause 4.2.2.2.2 general registration. -/

namespace FiveGLean.TS23502

open FiveGLean.TS23501

private def testSliceA : RegSnssai := { sst := 1, sd := some 1 }
private def testSliceB : RegSnssai := { sst := 1, sd := some 2 }
private def testTai1 : TrackingArea := { id := 10, access := .threeGpp, nbIot := false }
private def testArea1 : RegistrationArea := .taiList [testTai1]
private def testGutiSame : RegGuti := { value := 100, guami := 7, scope := .sameNetwork }
private def testGutiEq : RegGuti := { value := 101, guami := 8, scope := .equivalentNetwork }
private def testGutiOther : RegGuti := { value := 102, guami := 9, scope := .otherNetwork }

/-! ## Step 1 identity selection tests -/

#guard selectUeIdentity (.plmn 1) .initial
  { validEpsGuti := some (50, 3), nativeGutis := [testGutiOther, testGutiSame], suci := some 99 }
  == .mappedEpsGuti 50 3

#guard selectUeIdentity (.plmn 1) .initial
  { nativeGutis := [testGutiOther, testGutiEq, testGutiSame], suci := some 99 }
  == .nativeGuti testGutiSame

#guard selectUeIdentity (.plmn 1) .initial
  { suci := some 99 }
  == .suci 99

#guard selectUeIdentity (.snpn 1 42) .initial
  { validEpsGuti := some (50, 3), nativeGutis := [testGutiEq], suci := some 99 }
  == .nativeGuti testGutiEq

#guard selectAdditionalGuti (.plmn 1) .initial
  { validEpsGuti := some (50, 3), nativeGutis := [testGutiOther, testGutiEq] }
  == some testGutiEq

#guard selectUeIdentity (.plmn 1) .emergency { pei := some 777 } == .pei 777
#guard selectUeIdentity (.plmn 1) .emergency { supi := some 12, suci := some 34, pei := some 777 } == .suci 34

/-! ## Container, GUAMI, and session tests -/

#guard computeNasMessageContainer true true 42 == some 42
#guard computeNasMessageContainer true false 42 == none
#guard computeNasMessageContainer false true 42 == none
#guard selectAnGuami .initial (.nativeGuti testGutiSame) == some 7
#guard selectAnGuami .initial (.suci 99) == none

#guard buildPduSessionsToActivate .threeGpp [
  { id := 1, access := .threeGpp, snssai := testSliceA, hasPendingUplink := true },
  { id := 2, access := .threeGpp, snssai := testSliceA, alwaysOn := true, hasPendingUplink := false },
  { id := 3, access := .nonThreeGpp, snssai := testSliceA, hasPendingUplink := true },
  { id := 4, access := .threeGpp, snssai := testSliceA, hasPendingUplink := false }
] == [1, 2]

#guard (releaseSessionsNotInStatus .threeGpp [
  { id := 1, access := .threeGpp, snssai := testSliceA },
  { id := 2, access := .threeGpp, snssai := testSliceB },
  { id := 3, access := .nonThreeGpp, snssai := testSliceB }
] (some [1])).2 == [2]

#guard (releaseSessionsNotInStatus .threeGpp
  [{ id := 1, access := .threeGpp, snssai := testSliceA }] none).2 == []

/-! ## Multi-USIM, NSSAA, and signalling release tests -/

#guard amfNegotiateMultiUsim
  { regType := .initial, ueId := .suci 1,
    ueMmCap := { multiUsim := { pagingRestriction := true } } }
  { pagingRestriction := true, connectionRelease := true }
  == {}

#guard amfNegotiateMultiUsim
  { regType := .emergency, ueId := .suci 1,
    ueMmCap := { multiUsim := { connectionRelease := true, pagingCauseForVoice := true } } }
  { connectionRelease := true, pagingCauseForVoice := true }
  == {}

#guard amfEvaluateSignallingRelease true true (some { duration := some 10 }) == (true, false)
#guard amfEvaluateSignallingRelease true true (some { start := some 5 }) == (false, true)
#guard amfEvaluateSignallingRelease true false none == (false, false)
#guard amfEvaluateSignallingRelease false false none == (true, false)
-- A Release Request releases although a follow-on request is present.
#guard amfEvaluateSignallingRelease true true none (releaseRequested := true) == (true, false)
-- PDU Sessions to activate, or a start in CM-CONNECTED, keep the connection.
#guard amfEvaluateSignallingRelease false false none (activatesSessions := true) == (false, false)
#guard amfEvaluateSignallingRelease false false none (cmConnected := true) == (false, false)

#guard amfPostNssaaAction [] [] [{ snssai := testSliceA, cause := 2 }]
  == .networkDeregister [{ snssai := testSliceA, cause := 2 }]
#guard amfPostNssaaAction [testSliceA] [] [{ snssai := testSliceB, cause := 2 }]
  == .ueConfigUpdate [testSliceA] [{ snssai := testSliceB, cause := 2 }]

/-! ## End-to-end registration acceptance, rejection, and session release -/

private def sampleSys : RegSystemState := {
  ue := {
    rm := { threeGpp := .deregistered, nonThreeGpp := .deregistered }
    cm := { threeGpp := .idle, nonThreeGpp := .idle }
    storedIds := { suci := some 99 }
    sessions := [{ id := 1, access := .threeGpp, snssai := testSliceA }]
  }
  ran := {}
  amf := {
    rm := { state := .deregistered, hasValidLocationOrRouting := false }
    cm := { state := .idle }
    sessions := [
      { id := 1, access := .threeGpp, snssai := testSliceA },
      { id := 2, access := .threeGpp, snssai := testSliceA }
    ]
  }
  smf := { activeSessionIds := [1, 2] }
}

private def sampleCfg : RegAmfConfig := {
  amfId := 1
  access := .threeGpp
  network := .plmn 1
  allocatedGuti := testGutiSame
  allocatedArea := some testArea1
  availableSnssaisInTa := [testSliceA]
}

private def sampleSub : RegSubscriptionData := {
  subscribedSnssais := [testSliceA]
  defaultSnssais := [testSliceA]
}

private def sampleUeInp : RegUeBuildInput := {
  access := .threeGpp
  network := .plmn 1
  regType := .initial
  requestedNssai := [testSliceA]
}

#guard
  let (sys', out) := runGeneralRegistration sampleCfg sampleUeInp [testTai1] 5 sampleSub sampleSys
  match out with
  | .accept _ =>
    sys'.ue.rm.threeGpp == .registered &&
    sys'.amf.rm.state == .registered &&
    sys'.amf.regArea == some testArea1 &&
    sys'.amf.releasedSessionIds == [2] &&
    sys'.smf.activeSessionIds == [1]
  | .reject _ => false

#guard
  let badCfg := { sampleCfg with authSucceeds := false }
  let (sys', out) := runGeneralRegistration badCfg sampleUeInp [testTai1] 5 sampleSub sampleSys
  match out with
  | .reject r =>
    r.cause == .authenticationOrSecurityFailure &&
    sys'.ue.rm.threeGpp == .deregistered &&
    sys'.amf.rm.state == .deregistered
  | .accept _ => false

/-! ## Decidable checks on proved properties -/

example : selectAnGuami .initial (.suci 42) = none := by decide
example : amfShouldRegisterWithUdm { regType := .emergency, ueId := .suci 1 } false true = false := by decide
example : (amfEvaluateSignallingRelease false false (some { duration := some 3 })).1 = true := by decide
example : (amfEvaluateSignallingRelease false false (some { start := some 3 })).2 = true := by decide

/-! ## Checks on tightened helper functions -/

#guard selectPlmnInitialUeId { validEpsGuti := some (10, 2), suci := some 99 } == .mappedEpsGuti 10 2
#guard selectSnpnInitialUeId { validEpsGuti := some (10, 2), nativeGutis := [testGutiSame], suci := some 99 }
  == .nativeGuti testGutiSame
#guard selectEmergencyUeId { pei := some 555 } == .pei 555
#guard selectLadnRequest
  { access := .threeGpp, network := .plmn 1, regType := .initial,
    ladnDnns := [1], requestLadnInfo := true } == ([1], false)
#guard amfSelectEquivalentLists (.plmn 1) true [2, 3] [9] == ([2, 3], [])
#guard amfSelectEquivalentLists (.snpn 1 7) true [2, 3] [9] == ([], [9])
#guard amfSelectEquivalentLists (.snpn 1 7) false [2, 3] [9] == ([], [])
#guard amfSelectLadnInfo { sampleCfg with ladnInfo := [
  { dnn := 1, snssai := none, taiList := [testTai1] },
  { dnn := 2, snssai := some testSliceA, taiList := [testTai1] } ] }
  { regType := .initial, ueId := .suci 1, ueMmCap := { ladnPerDnnSnssai := false } }
  == [{ dnn := 1, snssai := none, taiList := [testTai1] }]
#guard amfDetermineSatelliteEdrx
  { regType := .initial, ueId := .suci 1,
    requestedEdrx := some { cycle := 4 }, unavailability := some { duration := some 10 } }
  == some { cycle := 10 }
#guard amfDeterminePeriodicRegTimer
  { regType := .initial, ueId := .suci 1,
    unavailability := some { duration := some 20 } } (some 12) == some 20
#guard amfSelectRacsAccept { sampleCfg with racsSupported := true }
  { regType := .initial, ueId := .suci 1, ueMmCap := { racs := true }, ueRadioCapId := some 7 } true
  == (none, true)
#guard amfSelectSatelliteReturnAndOffset true true (some 5) == (true, some 5)
#guard amfSelectSatelliteReturnAndOffset false true (some 5) == (false, none)
#guard amfSelectDisasterRoamingInfo true [10] (some 2) (some 3) == ([10], some 2, some 3)
#guard amfSelectDisasterRoamingInfo false [10] (some 2) (some 3) == ([], none, none)

/-! ## Regressions: emergency registration and slice admission -/

/- An unauthenticated emergency registration has no subscription data: it is accepted, and
the AMF does not register with the UDM. -/
#guard
  let cfg := { sampleCfg with
    supportEmergencyUnauth := true, authSucceeds := false, plmnAllowedAtLocation := false }
  let inp := { sampleUeInp with regType := .emergency, requestedNssai := [] }
  let (sys', out) := runGeneralRegistration cfg inp [testTai1] 5 {} sampleSys
  match out with
  | .accept _ => !sys'.amf.udmRegistered && sys'.amf.rm.state == .registered
  | .reject _ => false

/- When no requested S-NSSAI is permitted, the default subscribed S-NSSAI is allowed. -/
#guard (amfEvaluateNssai sampleCfg
  { regType := .initial, ueId := .suci 1, requestedNssai := [testSliceB] }
  sampleSub).1 == [testSliceA]

/- An S-NSSAI whose NSSAA already succeeded is allowed, not pending. -/
#guard (amfEvaluateNssai { sampleCfg with nssaaSucceededSnssais := [testSliceA] }
  { regType := .initial, ueId := .suci 1, requestedNssai := [testSliceA],
    ueMmCap := { nssaaSupport := true } }
  { sampleSub with nssaaRequiredSnssais := [testSliceA] }).1 == [testSliceA]

/- A rejected mobility registration leaves neither side RM-REGISTERED. -/
#guard
  let cfg := { sampleCfg with plmnAllowedAtLocation := false }
  let sys := { sampleSys with
    ue := { sampleSys.ue with rm := { threeGpp := .registered, nonThreeGpp := .deregistered } }
    amf := { sampleSys.amf with rm := { state := .registered, hasValidLocationOrRouting := true } } }
  let inp := { sampleUeInp with regType := .mobilityUpdate }
  let (sys', _) := runGeneralRegistration cfg inp [testTai1] 5 sampleSub sys
  sys'.ue.rm.threeGpp == .deregistered && sys'.amf.rm.state == .deregistered

-- The MBSR Indication needs both MBSR node membership and an attempt at MBSR operation.
#guard !(buildRegAnParamsMbsr .initial (.suci 0) { sampleUeInp with isMbsrNode := true }
  false).mbsrIndication
#guard (buildRegAnParamsMbsr .initial (.suci 0) { sampleUeInp with isMbsrNode := true }
  true).mbsrIndication

-- The PEI is in an Emergency Registration Request only when the UE chooses to include it.
#guard ueEmergencyPeiChoice .emergency (some 7) true == some 7
#guard ueEmergencyPeiChoice .emergency (some 7) false == none
#guard ueEmergencyPeiChoice .initial (some 7) true == none

-- An accept with an Allowed NSSAI alone keeps the stored Configured NSSAI.
#guard ueSlicingConfigAfterAccept
    [{ plmn := 1, configuredNssai := [testSliceA], allowedNssai := [testSliceA] }] 1
    { access := .threeGpp, allowedNssai := [testSliceB] } ==
  [{ plmn := 1, configuredNssai := [testSliceA], allowedNssai := [testSliceB] }]
-- A pending NSSAI without an Allowed NSSAI deletes the stored Allowed NSSAI only.
#guard ueSlicingConfigAfterAccept
    [{ plmn := 1, configuredNssai := [testSliceA], allowedNssai := [testSliceA] }] 1
    { access := .threeGpp, pendingNssai := [testSliceB] } ==
  [{ plmn := 1, configuredNssai := [testSliceA] }]

-- The old AMF unsubscribes the subscriptions reported as not needed only if it chooses to.
#guard (analyticsRecreated { amfId := 1, access := .threeGpp, analyticsSubIds := [1, 2] }
  true [2] true).2.analyticsSubIds == [1]
#guard (analyticsRecreated { amfId := 1, access := .threeGpp, analyticsSubIds := [1, 2] }
  true [2] false).2.analyticsSubIds == [1, 2]
-- The indication in the request to the AUSF is a choice, for Disaster Roaming only.
#guard (amfAusfRequestDisaster { suci := some 1, supi := none }
  { regType := .disasterInitial, ueId := .suci 1 } true).disasterRoamingInd
#guard !(amfAusfRequestDisaster { suci := some 1, supi := none }
  { regType := .disasterInitial, ueId := .suci 1 } false).disasterRoamingInd
#guard !(amfAusfRequestDisaster { suci := some 1, supi := none }
  { regType := .initial, ueId := .suci 1 } true).disasterRoamingInd

-- The old AMF removes the context only if it chooses to, and not while the timer runs.
#guard !(oldAmfMayRemoveContext { amfId := 1, access := .threeGpp } false true).ueContextPresent
#guard (oldAmfMayRemoveContext { amfId := 1, access := .threeGpp } false false).ueContextPresent
#guard (oldAmfMayRemoveContext
  { amfId := 1, access := .threeGpp, guardTimerRunning := true } false true).ueContextPresent
#guard !(oldAmfMayRemoveContext
  { amfId := 1, access := .threeGpp, guardTimerRunning := true } true true).ueContextPresent

-- With MICO mode allowed, the AMF may still leave both values out.
#guard amfMicoExtras true none false == (none, false)
#guard amfMicoExtras false (some 5) true == (none, false)
private def testCagReq : RegRequest :=
  { regType := .initial, ueId := .suci 1, ueMmCap := { cagSupported := true } }
#guard amfMobilityRestrictionsCag testCagReq true true 7 == some 7
#guard amfMobilityRestrictionsCag testCagReq true false 7 == none
#guard amfMobilityRestrictionsCag testCagReq false true 7 == none
private def testUnavailableReq : RegRequest :=
  { regType := .initial, ueId := .suci 1, unavailability := some { duration := some 100 } }
#guard amfPeriodicTimerChoice testUnavailableReq (some 10) true == some 100
#guard amfPeriodicTimerChoice testUnavailableReq (some 10) false == some 10

#guard amfSatelliteReturnProvision true false (some 5) none == (false, some 5, none)
#guard amfSatelliteReturnProvision false true (some 5) (some 9) == (false, none, none)

end FiveGLean.TS23502
