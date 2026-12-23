/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.GapsProofs

/-!
# Executable checks of the remaining 5GMM behaviour of `Gaps`
-/

namespace FiveGLean.TS24501.MM.Gaps.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

def acc0 : AccessData :=
  { state := .registered .normalService, updateStatus := .updated, guti := some [7],
    taiList := [[1]], lastVisitedTai := some [1], store := ⟨some ⟨⟨.native, 1⟩, [1], some ⟨2, 2⟩, Tx.fresh, Rx.fresh, none⟩, none⟩ }

def ue0 : UeMm :=
  { tg := acc0, ntg := { acc0 with state := .deregistered .normalService }, net := .plmn,
    ePlmns := [[9]], eSnpns := [], usimValid3gpp := true, usimValidNon3gpp := true,
    usimValidNonEps := true, entryValid3gpp := true, entryValidNon3gpp := true, counters := {},
    counterMax := 4, registrationAttempts := 3, serviceRequestAttempts := 2, suci := none,
    forbiddenOnboarding := [], servingNet := [1] }

#guard mayStartAka true && !mayStartAka false
#guard onFailureCause true true 21 == .resynchroniseThenAka
#guard onFailureCause true true 20 == .identification
#guard onFailureCause false true 26 == .proceed
#guard onFailureCause true false 20 == .proceed
#guard afterFailedAuth true true == .identifyThenRestart
#guard afterFailedAuth false true == .authenticationReject
#guard ueMayReject true false && !ueMayReject true true
#guard discardAuthResponse false true && !discardAuthResponse true true
#guard emergencyAuthFailure true == .nullSmc
-- F33: release deferred during an ongoing establishment
#guard (releaseNonEmergency true [⟨1, true⟩, ⟨2, false⟩]) == ([⟨1, true⟩, ⟨2, false⟩], true)
#guard (releaseNonEmergency false [⟨1, true⟩, ⟨2, false⟩]) == ([⟨1, true⟩], false)
#guard asRegisteredForEmergency false [⟨1, true⟩]
#guard asRegisteredForEmergency true []
#guard !asRegisteredForEmergency false [⟨1, false⟩]
-- F32: no release of the N1 NAS signalling connection, timer by case
#guard (authFallback true true true).disableN1
#guard !(authFallback true true true).releaseN1
#guard (authFallback true false false).stopTimer == 3517
#guard (authFallback false false false).stopTimer == 3510
#guard (authFallback true false false).abortProcedure
#guard (authFallback true false false).releaseResources
#guard (authFallback true false false).enterRegistered
#guard (authFallback true false false).selectEutra
#guard (Security.Gaps.emergencyFallback true false false).releaseN1
#guard (Security.Gaps.emergencyFallback true false false).stopTimer == 3517
#guard (Security.Gaps.emergencyFallback false false false).stopTimer == 3510
#guard !(Security.Gaps.emergencyFallback true true false).disableN1
-- F35, F36
#guard amfMayContinue true true && !amfMayContinue false true && !amfMayContinue true false
#guard barCell false false false true
#guard !barCell true false false true
#guard !barCell false true false true
-- F37: only registrations in the same PLMN block each other
#guard !mayInitiateRegistration true { ue0 with ntg := { acc0 with state := .registeredInitiated } } .threeGpp
#guard mayInitiateRegistration false { ue0 with ntg := { acc0 with state := .registeredInitiated } } .threeGpp
#guard mayInitiateRegistration true ue0 .threeGpp

def c0 : RegCounters := ⟨3, 2, 4, 5, true, some [1]⟩
#guard (c0.apply false .threeGpp .powerOn) == ⟨0, 0, 0, 0, false, none⟩
#guard (c0.apply false .threeGpp .taiChanged) == c0
#guard (c0.apply true .threeGpp .taiChanged).regAttempts == 0
#guard (c0.apply true .threeGpp .taiChanged).lowerLayer == 2
#guard (c0.apply false .threeGpp .enteredConnected).lowerLayer == 0
#guard (c0.apply false .threeGpp .enteredConnected).regAttempts == 3
#guard (c0.apply false .nonThreeGpp .epsProcedureCompletedSingleReg) == c0
#guard (c0.apply false .threeGpp .t3502Started).whileT3502 == 0
#guard c0.bump.regAttempts == 4

#guard ecallStart (.registered .normalService) true true false false false
#guard !ecallStart (.registered .normalService) true true false false true
#guard !ecallStart (.registered .noCellAvailable) true true true false false
#guard ecallStart (.registered .limitedService) true true true true true
#guard !ecallStart (.registered .normalService) false true false false false
#guard ((ecallInactivity ue0 .threeGpp false).ue.tg.state) == .deregistered .eCallInactive
#guard (ecallInactivity ue0 .threeGpp false).deregister
#guard (ecallInactivity ue0 .threeGpp false).ue.ePlmns == []
#guard (ecallInactivity ue0 .threeGpp false).ue.serviceRequestAttempts == 0
#guard (ecallOnlyMove (some 5) none) == ⟨some 5, none, true, false, true⟩

def u0 : ProseUe := ⟨[], none, none, none⟩
def r1 := u0.onLinkRequest [8] [1] [2] [3]
#guard (r1.map (·.2)) == some (.send (.keyRequest 1 [1] [2] [3]))
#guard (r1.map (·.1.t3527)) == some (some 0)
def u1 : ProseUe := (r1.map (·.1)).getD u0
#guard (u1.onLinkRequest [9] [1] [2] [3]).map (fun p => p.1.prtis.length) == some 2
#guard (u1.onT3527 1).2 == [.send (.keyRequest 1 [1] [2] [3])]
def u4 : ProseUe := { u1 with t3527 := some 3 }
#guard (u4.onT3527 1).1.t3527 == some 4
def u5 : ProseUe := { u1 with t3527 := some 4 }
-- F39: the fifth expiry only aborts
#guard (u5.onT3527 1).2 == [.aborted]
-- F40: the collision proceeds with the network initiated de-registration
#guard (u1.onDeregCollision 1).2 == [.proceedDeregistration, .pc5Failure]
#guard (u5.onT3527 1).1.prtis == []
#guard (u1.onEapResponse 1 [4]).2 == .send (.authResponse 1 [4])
#guard (u1.onKeyAccept 1 (some [5]) [6] [7]).1.cpPrukId == some [7]
#guard (u1.onKeyAccept 1 none [6] [7]).2.length == 2
#guard (u1.onKeyReject 1).2 == .pc5Failure
#guard (u1.release 1).prtis == []
def amf : ProseAmf := ⟨some 1, true⟩
#guard amf.eapRequest [1] == some (.authRequest 1 [1])
#guard amf.keyAccept (some [1]) [2] [3] [4] == some (.keyAccept 1 (some [1]) [2] [3] [4])
#guard amf.keyReject none == some (.keyReject 1 none)
#guard ProseAmf.abnormal .otherProcedureCollision == (true, false)

end FiveGLean.TS24501.MM.Gaps.Tests
