/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauRequest

/-! Executable checks for the content of the TRACKING AREA UPDATE REQUEST. -/
namespace FiveGLean.TS24301.Tau

open FiveGLean.TS24301.Attach

#guard (buildTau { cases := [.b] }).updateType == .periodicUpdating
#guard (buildTau { cases := [.b, .a] }).updateType == .taUpdating
#guard (buildTau { cases := [.n] }).radioCapabilityUpdateNeeded
#guard !(buildTau { cases := [.a] }).radioCapabilityUpdateNeeded
#guard (buildTau { cases := [.r] }).active && (buildTau { cases := [.r] } true).signallingActive
#guard !(buildTau { cases := [.r] }).signallingActive
#guard (radioCapabilityChangeInConnected true true {}).1
#guard tinForCaseL [.l] .ratRelatedTmsi == .ptmsi && tinForCaseL [.a] .ratRelatedTmsi == .ratRelatedTmsi
#guard (tauActiveForProseV2x false true {}).active && (tauActiveForProseV2x true false {}).active
#guard !(tauNoPdnActive false true false { active := true }).active
#guard (tauNoPdnActive false true true { active := true }).active
#guard serviceRequestInsteadOfTau true true true && !serviceRequestInsteadOfTau true false true
#guard usesCurrentEpsIntegrityKey true false && !usesCurrentEpsIntegrityKey true true
#guard (buildTau { cases := [.a] }).drxIe
#guard !(buildTau { cases := [.a], drxIndicatedInGeranUtran := true }).drxIe
#guard !(buildTau { cases := [.b], nbS1 := true, wantsNbDrx := true }).drxNbS1Ie
#guard (buildTau { cases := [.a], nbS1 := true, wantsNbDrx := true }).drxNbS1Ie
#guard (buildTau { cases := [.a], edc := true }).cap.edcBit
#guard !(buildTau { cases := [.b], edc := true }).cap.edcBit
#guard (buildTau { cases := [.b], nbN1Capable := true }).cap.cpCiot5gsBit
#guard !(buildTau { cases := [.b], nbS1 := true }).cap.cpCiotEpsBit
#guard (buildTau { cases := [.a], nbS1 := true, ciot := true, smsOnlyEps := true }).smsOnly
#guard (buildTau { cases := [.a], netSupportsEdc := true, satelliteEutran := true,
                   needsUnavailabilityInfo := true }).unavailabilityIe
#guard (buildTau { cases := [.a], dcnr := true }).cap.additionalSecurityCapability
#guard (buildTau { cases := [.a], musim := true, pagingRestriction := true }).cap.pagingRestrictionBit == false
#guard timersAtTauStart ⟨true, true, true, false⟩ == ⟨false, false, false, true⟩
#guard (oldGutiNoLegacy [.a] { validGuti := true }).oldGutiType == some .native
#guard (oldGutiNoLegacy [.z] { validGuti := true }).oldGuti == .none
#guard tauOldGuti [.a] true .ptmsi { validPtmsiRai := true, validGuti := true, ptmsiSignature := true }
  == { oldGuti := .gutiMappedFromPtmsi, oldGutiType := some .mapped, oldPtmsiSignature := true,
       additionalGuti := true }
#guard (tauOldGuti [.a] true .guti { validGuti := true }).oldGuti == .guti
#guard (tauOldGuti [.a] true .guti {}).oldGuti == .none
#guard (oldGutiCaseZ [.z] { validGuti := true }).any (·.ueStatusRegistered)
#guard (oldGutiCaseZ [.zd] {}).isNone && (oldGutiCaseZd [.z] {}).isNone
#guard (oldGutiCaseZd [.zd] { validGuti := true }).any (·.additionalGuti)
#guard mayRequestActive true true false false && !mayRequestActive false true false false
#guard maySignallingActive true true false false && !maySignallingActive false true false true
#guard tauKsi [.a] true == .eksi && tauKsi [.z] true == .noKeyAvailable && tauKsi [.a] false == .noKeyAvailable
#guard tauProtection [.a] true false == .currentEps && tauProtection [.a] false false == .none
#guard tauProtection [.z] true true == .nas5g && tauProtection [.z] true false == .none
#guard tauProtection [.zd] false false == .mappedEps
#guard includesGprsCksnAndNonce true true .ptmsi && !includesGprsCksnAndNonce true true .guti
#guard derivesMappedKeysAndResetsCounts true true
#guard (nonCurrentNativeKsi true).tscNative && (nonCurrentNativeKsiN1 [.zd] false).any (!·.ksiIncluded)
#guard (nonCurrentNativeKsiN1 [.a] true).isNone
#guard (tauCaseZActive [.z] true false {}).active && !(tauCaseZActive [.a] true false {}).active
#guard mustIncludeBearerStatus true false false false && !mustIncludeBearerStatus false true false false
#guard (tauFirstAfterRegistration false true true {}).radioCapabilityUpdateNeeded
#guard (tauCipherKeys { cases := [.zb], cipheredBroadcast := true, needsNewKeys := true } false false {}).cap.cipherKeyRequested == false
#guard (tauCipherKeys { cases := [.ee] } false false {}).cap.cipherKeyRequested
#guard (tauCipherKeys { cases := [.b], cipheredBroadcast := true } false true {}).cipherKeyShould
#guard (tauUrcida { cases := [.n], wbS1 := true, racs := true } true false {}).urcida
#guard (tauUrcida { cases := [.a], wbS1 := true } false true {}).urcida
#guard !(tauUrcida { cases := [.b], wbS1 := true } false true {}).urcida
#guard (tauImsiOffset { cases := [.a], musim := true, needsImsiOffset := true } false {}).mayIncludeImsiOffset
#guard !(tauImsiOffset { cases := [.a], musim := true, needsImsiOffset := true } true {}).imsiOffsetIe
#guard (tauImsiOffset { cases := [.c], musim := true, needsImsiOffset := true } true {}).imsiOffsetIe
#guard (tauReleaseRequest true true true true { active := true }).requestTypeRelease
#guard !(tauReleaseRequest true true true true { active := true }).active
#guard (tauDisaster { cases := [.zj] } true {}).updateType == .disasterRoamingUpdate
#guard (tauKeepDisaster true true {}).updateType == .disasterRoamingUpdate

end FiveGLean.TS24301.Tau
