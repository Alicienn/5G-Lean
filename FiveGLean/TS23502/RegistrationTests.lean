/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Registration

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

#guard (releaseSessionsNotInStatus [
  { id := 1, access := .threeGpp, snssai := testSliceA },
  { id := 2, access := .threeGpp, snssai := testSliceB }
] [1]).2 == [2]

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

end FiveGLean.TS23502
