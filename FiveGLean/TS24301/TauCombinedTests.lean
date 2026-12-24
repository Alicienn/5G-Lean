/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauCombinedReject

/-! Executable checks for the combined tracking area updating model (TS 24.301 5.5.3.3). -/

namespace FiveGLean.TS24301.Tau

open FiveGLean.TS24301.Attach

#guard mayInitiateCombined true true
#guard !mayInitiateCombined true false
#guard combinedUpdateType { wantsNonEpsAttach := true } == .combinedWithImsiAttach
#guard combinedUpdateType { fromAGbOrIu := true, mmNotUpdated := true } == .combinedWithImsiAttach
#guard combinedUpdateType
  { fromAGbOrIu := true, csfbEmergencyMm := true, updatedSinceThen := true,
    otherLocationArea := true } == .combined
#guard combinedUpdateType { csProcedureThere := true } == .combined
#guard combinedTin [TauCase.c] .ratRelatedTmsi false == .ptmsi
#guard combinedTin [TauCase.c] .ratRelatedTmsi true == .ratRelatedTmsi
#guard combinedTin [TauCase.l] .ratRelatedTmsi true == .ptmsi
#guard combinedTin [TauCase.l] .guti false == .guti
#guard combinedRadioCapNeeded [TauCase.zc]
#guard !combinedRadioCapNeeded [TauCase.a]
#guard combinedRadioCapInConnected true true == (true, true)
#guard combinedActiveForCaseR [TauCase.r]
#guard sendsExtendedServiceRequest true true false
#guard !sendsExtendedServiceRequest true false false
#guard sendsExtendedServiceRequest true true true && !sendsExtendedServiceRequest false false true
#guard combinedIes false true == { tmsiStatus := true, oldLai := true, tmsiNriContainer := false }
#guard combinedMustIncludeBearerStatus false true false true
#guard !combinedMustIncludeBearerStatus false true false false
#guard combinedUrcida [TauCase.n] true true true false
#guard !combinedUrcida [TauCase.a] true true true false
#guard combinedUrcida [TauCase.a] true true false true
#guard combinedCompleteReturned false true
#guard !combinedCompleteReturned false false
#guard (mmeTmsiReallocation true).t3450Running
#guard taiListSpansAtMostOneLa false 1
#guard !taiListSpansAtMostOneLa false 2
#guard taiListSpansAtMostOneLa true 3
#guard removeForbiddenLai [1, 2] [2, 3] 2 == ([1], [3])
#guard eplmnWithCsPlmn [1] 2 1 == [1, 2]
#guard eplmnWithCsPlmn [1] 1 1 == [1]
#guard !mayUseCsfbForMo .mode2 true
#guard mayUseCsfbForMo .mode1ImsVoiceNotAvailable true
#guard combinedTmsiAfterAccept (some 5) true none == none
#guard combinedTmsiAfterAccept (some 5) false (some 6) == some 6
#guard combinedTmsiAfterAccept (some 5) false none == some 5
#guard disablesEutraOnSmsOnly .mode1ImsVoiceNotAvailable true
#guard (eoCause2State 2).deletesTmsiLaiCksn
#guard eoCause2State 16 == {}
#guard !(cause2Usim 2 false).counterNonGprsMax && (cause2Usim 2 true).counterNonGprsMax
#guard (cause2Fallback 2 { mode := .mode1ImsVoiceNotAvailable, persistentBearer := true }).disableEutraAfterBearerRelease
#guard (cause2Fallback 2 { mode := .mode1ImsVoiceNotAvailable }).disableEutra
#guard cause2Fallback 18 { mode := .mode1ImsVoiceNotAvailable } == {}
#guard cause1617Counter 16 2 == ({ stopsT3430 := true, mmIdle := true, incrementsCounter := true }, 3)
#guard (cause1617Counter 17 5).2 == 5
#guard cause1617Counter 18 2 == ({}, 2)
#guard cause1617Below5 16 5 == {}
#guard (cause1617At5 16 { mode := .mode2 } 5).startsT3402
#guard cause1617At5 16 { mode := .mode2 } 4 == {}
#guard (cause1617AfterRelease 16 { mode := .mode1ImsVoiceNotAvailable, persistentBearer := true } 5
  true true).selectGeranUtran
#guard cause1617AfterRelease 16 { mode := .mode1ImsVoiceNotAvailable, persistentBearer := true } 5
  false true == {}
#guard cause18Notify 16 {} == {}
#guard (epsOnlyCause 22 {} 0).isSome
#guard (epsOnlyCause 99 {} 0).isNone
#guard (eoCause22State 22).setsCounter5 && !(eoCause22State 22).failedForNonEps
#guard (untreatedCauseFailsNonEps none).failedForNonEps
#guard untreatedCauseFailsNonEps (some 22) == {}
#guard eoCause22State 18 == {}
#guard abnormalEpsOnly (some 18) 2 == ({}, 2)
#guard abnormalBelow5 none 5 == {}
#guard (abnormalAt5 none .mode2 5 true).2
#guard abnormalAt5 none .mode2 4 true == ({}, false)
#guard (abnormalUpdateStatus 3 true).eu2
#guard !(abnormalUpdateStatus 5 true).keepsLaiTmsiCksnEplmn
#guard (csfbOnAbnormal true true false).abortToMm
#guard (csfbOnAbnormal true true true).proceedMmCc

-- Combined reject
#guard mmeCombinedRejectCause10 2 0 == some 10
#guard mmeCombinedRejectCause10 1 1 == none && mmeCombinedRejectCause10 0 0 == none
#guard mmeCombinedRejectCause true false false false == some 22
#guard mmeCombinedRejectCause false true false false == some 9
#guard (combinedRejectEffect 8 { integrityOk := true } {}).extra.usimInvalidNonEps
#guard (combinedRejectEffect 8 { integrityOk := true } {}).base.state == .deregNoImsi
#guard (combinedRejectEffect 7 { csPsMode := true } {}).extra.mmUpdate == some 2
#guard (combinedRejectEffect 9 {} { csfb := true }).extra.selectGeranUtran
#guard (combinedRejectEffect 9 {} { csfb := true, cellFound := false }).extra.abortToMm
#guard !(combinedRejectEffect 9 {} { csfb := true, pagingOnly := true, cellFound := false }).extra.abortToMm
#guard (combinedRejectEffect 9 {} {}).extra.autoAttach
#guard !(combinedRejectEffect 9 {} { emergencyPdn := true }).extra.autoAttach
#guard (combinedRejectEffect 10 {} { onex := true, dualRxTx := true, enhanced1x := true }).extra.newAttachEnhanced1x
#guard !(combinedRejectEffect 10 {} { onex := true, enhanced1x := true }).extra.newAttachEnhanced1x
#guard !(combinedRejectEffect 9 {} { csfb := true }).base.startsAttach
#guard (combinedRejectEffect 9 {} {}).base.startsAttach
#guard (combinedRejectEffect 10 {} {}).extra.newAttach
#guard (combinedRejectEffect 13 {} {}).extra.indicateImsiAttach
#guard (combinedRejectEffect 15 {} {}).extra.indicateImsiAttach
#guard (combinedRejectEffect 40 {} {}).base.deactivatesBearers
#guard (combinedRejectEffect 42 {} {}).base.setsTauCounter5
#guard (combinedRejectEffect 99 {} {}) == {}
#guard (crC22State 22 { t3346 := some 10 }).isSome
#guard (crC22State 22 { t3346 := some 0 }).isNone && (crC22State 9 { t3346 := some 10 }).isNone
#guard (crC22Timer 22 {} true 7 9 true).map (·.1) == some 7
#guard (crC22Timer 22 {} false 7 9 false).map (·.1) == some 9
#guard (crC22Timer 22 {} true 7 9 true).any (·.2.extra.notifyCongestion)
#guard (crC22Timer 9 {} true 7 9 true).isNone

end FiveGLean.TS24301.Tau
