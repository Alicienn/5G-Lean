/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject3

/-! Executable checks for the SERVICE REJECT model (clauses 5.6.1.5, 5.6.1.5A, 5.6.1.5B, 5.6.1.7). -/

namespace FiveGLean.TS24301.ServiceRequestReject

-- MME side
#guard mayRejectForTimerChange true false == some 10
#guard mayRejectForTimerChange false false == none
#guard lipaRejectCause true == 40 && lipaRejectCause false == 10
#guard siptoAnswer false == .detachReattachRequired && siptoAnswer true == .reject 40
#guard congestionCause .serviceGapControl == 22 && t3346Mandatory .serviceGapControl == false
#guard cpDataBackoff false true true == some 22 && cpDataBackoff true true true == none
#guard atucReject true true true true == some (15, true) && atucReject true false true true == none
#guard disasterEndCause true false == some 13 && disasterEndCause false true == some 11
#guard discardsUnprotected false 25 && !discardsUnprotected true 25
#guard feederLinkReject true true true == some 83 && causeAllowedFor 83 false == false

-- UE side per cause
#guard (effect368 {} 3).eu == some .eu3 && (effect368 {} 3).state == .deregNoImsi
#guard (effect368 { singleReg := true } 8).fiveG == .deregU3
#guard (effect368 { singleReg := true } 6).fiveG == .perTs24501
#guard (effect368 { keepsGprsCounter := true } 3).counterGprsMax
#guard !(effect368 { keepsGprsCounter := true, integrity := false } 3).counterGprsMax
#guard (effect7 { csPsMode := true } ).csPsUpdateU2 && (effect7 {}).neverReselectEutra
#guard (effect9 {}).state == .deregNormal && (effect9 {}).eu == some .eu2
#guard (e9Csfb { csfb := true }).selectsGeranUtran && !(e9Csfb { csfb := true, csfbCancelled := true }).selectsGeranUtran
#guard (e9Onex { onexCsfb := true, dualRxTxEnhanced := true }).newAttach
#guard (e9Onex { emergencyPdn := true }) == {}
#guard (e9Onex {}).newAttach
#guard (effect10 {}).deletesMappedContext
#guard (effect11 { t3245Configured := true } 11).startsT3245
#guard (effect11 { singleReg := true } 35).fiveG == .deregU3
#guard (effect11 { disasterWaitIe := true, supportsMintEps := true } 11).storesDisasterWait
#guard !(effect11 { disasterWaitIe := true, supportsMintEps := true } 35).storesDisasterWait
#guard (effect12 { integrity := false }).memorizesNonIntegrity
#guard (effect13 {}).state == .regPlmnSearch && (effect13 {}).removesTaiFromList
#guard (effect15 {} false false).storesTaiRoaming
#guard !(effect15 {} true false).storesTaiRoaming
#guard !(effect15 {} false true).storesTaiRoaming
#guard (effect15 { integrity := false } false true).storesTaiRoaming
#guard (effect15 { integrity := false } false true).memorizesNonIntegrity
#guard (effect15 {} false true).storesAtuc
#guard (e18State).state == .regNormal
#guard e18ImsVoiceUnavailable true true true == (true, true)
#guard t3346Applies .value && !t3346Applies .zeroOrDeactivated
#guard (e22Abort false).state == .registered && (e22Abort true).state == .unchanged
#guard t3346Start true == (true, .ieValue) && t3346Start false == (true, .randomDefault)
#guard (t3448Nonzero true .value).isSome && (t3448Nonzero false .value).isNone
#guard (t3448Zero true .zeroOrDeactivated).isSome && t3448Abnormal true .absent
#guard (effect25 { singleReg := true }).fiveG == .registeredU3
#guard (effect31 {}).enablesN1 && (effect31 {}).disablesEutra && (effect31 {}).resetsCounter
#guard (effect36 {}).state == .deregPlmnSearch
#guard (e39Timer 10).startsT3442 && !(e39Timer 0).startsT3442
#guard e39Blocks false true false && !e39Blocks true true false && !e39Blocks false true true
#guard (effect40 {}).state == .deregNormal && (effect40 { singleReg := true }).fiveG == .deregistered
#guard (effect42 {}).excludesPlmnRat && e42Timer 5 == (10, true)
#guard (effect78 { singleReg := true }).state == .deregPlmnSearch && (effect78 {}).resetsCounter
#guard e78Abnormal false && !e78Abnormal true
#guard (effect83 { singleReg := true }).fiveG == .registeredU2 && (effect83 {}).state == .registered
#guard sfWaitTimer true true true == .waitTime && sfWaitTimer true true false == .unprotectedRule
#guard sfWaitTimer true false true == .none
#guard (effectForCause {} 22).isNone && (effectForCause {} 9).isSome

-- Emergency, RLOS and network abnormal cases
#guard emergencyFailureProcedure true true == some .authenticationReject
#guard emergencyOutcome true true == .informUpperLayers
#guard emergencyOutcome true false == .detachLocallyAndAttachEmergency
#guard emergencyOutcome false true == .notInSamePlmn
#guard (emergencyAbnormalOther "b" false true false).isSome && (emergencyAbnormalOther "l" false true false).isNone
#guard rlosSelectsOtherPlmn true 17 false && !rlosSelectsOtherPlmn true 9 false
#guard !rlosSelectsOtherPlmn true 17 true
#guard rlosAbnormal "a" true == some true && rlosAbnormal "h" true == none
#guard protocolErrorCauses == [96, 99, 100, 111]
#guard duplicateRequestAction true == .abortPreviousAndProgressNew
#guard duplicateRequestAction false == .continuePreviousIgnoreNew
#guard (attachDuringServiceRequest true).deletesContext && !(tauDuringServiceRequest true).deletesContext
#guard userDataForDeactivatedBearer false == (true, true)

end FiveGLean.TS24301.ServiceRequestReject
