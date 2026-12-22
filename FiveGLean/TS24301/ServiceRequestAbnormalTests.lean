/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestAbnormal

/-! Executable checks for the abnormal cases of the service request procedure (clause 5.6.1.6). -/

namespace FiveGLean.TS24301.ServiceRequestAbnormal

open FiveGLean.TS24301.ServiceRequestReject

#guard pagingResponseNotStarted true true && !pagingResponseNotStarted false true
#guard csfbSpecificBarring true true true true == (true, true)
#guard (csfbBarredPlan { csfb := true } true false).selectsGeranUtran
#guard !(csfbBarredPlan { csfb := true } true true).selectsGeranUtran
#guard startsDespiteAcb false true false false == (true, true)
#guard startsDespiteAcdc true true false false true && !startsDespiteAcdc true true false false false
#guard nbBarredOriginating true false && !nbBarredOriginating true true
#guard (lowerLayerCsfb { csfb := true } false).2 == failedIndicated
#guard (lowerLayerCsfb { csfb := true } true).2 == {}
#guard lowerLayerCancelled true true == failedUpdate
#guard (lowerLayerOther false).state == .registered && (lowerLayerOther true).state == .unchanged
#guard mayRetryCaseO 4 && !mayRetryCaseO 5
#guard (t3417Expired true true).incrementsCounter && !(t3417Expired false true).incrementsCounter
#guard counterNotIncremented { ac11to15 := true } && !counterNotIncremented {}
#guard startsT3325 5 && !startsT3325 4
#guard mayAttemptDuringT3325 { pagingResponse := true } && !mayAttemptDuringT3325 {}
#guard mayAttemptDuringT3325Other true {}
#guard (t3417Connected true).2
#guard tauTriggered.1.performsTau && sendsExtendedServiceRequestAfterTau true false
#guard detachCauseNotImsiUnknown (some 3) true false == (true, true, true)
#guard detachCauseNotImsiUnknown (some 2) true false == (false, false, false)
#guard detachImsiUnknown (some 2) true false == (true, false)
#guard detachImsiUnknown (some 2) false false == (false, true)
#guard (txFailureTaiOutside false).performsTau && (txFailureTaiOutside true) == {}
#guard (txFailureTaiInList true false).restarts && (txFailureTaiInList true true).state == .registered
#guard startsT3346WithExtendedWait false true false && !startsT3346WithExtendedWait false true true
#guard extendedWaitCpDataTimer true true == .t3448 && extendedWaitCpDataTimer true false == .t3346
#guard extendedWaitCpDataTimer false true == .ignored
#guard mayStartDuringT3346 { paging := true } && !mayStartDuringT3346 {}
#guard mayStartDuringT3346b { exceptionDataAllowed := true, t3346NotMoExceptionData := true }
#guard noSuitableCell.indicatesAbortToMm && noSuitableCell.abortsProcedure
#guard mayInitiateCpUserData true false true false && !mayInitiateCpUserData true false false false
#guard mayStartDuringT3447 true false false && mayStartDuringT3447b false true

end FiveGLean.TS24301.ServiceRequestAbnormal
