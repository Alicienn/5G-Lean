/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestAbnormal

/-! Executable checks for the abnormal cases of the service request procedure (clause 5.6.1.6). -/

namespace FiveGLean.TS24301.ServiceRequestAbnormal

open FiveGLean.TS24301.ServiceRequestReject

#guard pagingResponseNotStarted true true && !pagingResponseNotStarted false true
#guard pagingRestart true true true false true == .mayStart
#guard pagingRestart true false true false true == .noRule
#guard csfbSpecificBar true { moCsfb := true, csfbSpecific := true } == .shallNotStart
#guard csfbSpecificBarRestart true { moCsfb := true, csfbSpecific := true } true false true ==
  .mayStart
#guard (csfbBarredPlan { csfb := true } true false).selectsGeranUtran
#guard !(csfbBarredPlan { csfb := true } true true).selectsGeranUtran
#guard startsDespiteAcb { originating := true, byAccessClass := true }
  { userPlane := true, media := .moVoice } == some .mmtelVoice
#guard startsDespiteAcb { originating := true, byAccessClass := true }
  { moSmsOverNasOrS102 := true } == some .sms
#guard startsDespiteAcb { originating := true } { moSmsOverNasOrS102 := true } == none
#guard startsDespiteAcdc true true false false true && !startsDespiteAcdc true true false false false
#guard wbS1Barred true { barring := { originating := true } } == .shallNotStart
#guard wbS1Barred true
  { barring := { originating := true, byAccessClass := true },
    request := { moSmsOverNasOrS102 := true } } == .noRule
#guard wbS1Barred true
  { barring := { originating := true }, request := { supportsAcdc := true },
    barredAcdcCategory := true, higherCategoryRequested := true } == .noRule
#guard nbS1Barred true false { barring := { originating := true } } == .shallNotStart
#guard nbS1Barred true true { barring := { originating := true } } == .shallStart

#guard (lowerLayerCsfb .lowerLayerFailure { csfb := true } false).map (·.2) == some failedIndicated
#guard (lowerLayerCsfb .lowerLayerFailure {} false) == none
#guard (lowerLayerCsfb .t3417Expiry { csfb := true } false) == none
#guard lowerLayerCancelled .lowerLayerFailure { csfb := true, csfbCancelled := true } ==
  some failedUpdate
#guard (lowerLayerOnex .lowerLayerFailure { onexCsfb := true } .setNotUpdated true).map
  (·.2.performsCellSelection) == some true
#guard (lowerLayerGeneral .lowerLayerFailure {}).map (·.state) == some .registered
#guard (lowerLayerGeneral .lowerLayerFailure { csfb := true }).map (·.abortsProcedure) == some true
#guard mayRetryCaseO .lowerLayerFailure .o 4 && !mayRetryCaseO .lowerLayerFailure .o 5

#guard (t3417Expired .t3417Expiry true true {}).map (·.incrementsCounter) == some true
#guard (t3417Expired .t3417Expiry true true { pagingResponse := true }).map (·.incrementsCounter) ==
  some false
#guard startsT3325 .t3417Expiry 5 && !startsT3325 .t3417Expiry 4
#guard t3325Followup .t3417Expiry 5 .moVideo false == some .notifyNotAcceptedAndT3325Running
#guard t3325Followup .t3417Expiry 5 .none true == some .mayTryOtherRat
#guard mayAttemptDuringT3325 true { newPlmn := true } && !mayAttemptDuringT3325 true {}
#guard (t3417Connected .t3417Expiry true true false).map (·.considersFailed) == some true
#guard (t3417extExpired .t3417extExpiry true false).map (·.2) == some failedUpdate
#guard (otherCauseGeneral .otherCauseReject {}).map (·.state) == some .registered
#guard (onTauTriggered .tauTriggered .active { csfb := true }).map (·.sendsEsrAfterTau) == some true

#guard detachNoReattach (.detachRequest .reattachNotRequired (some 2)) true {} false == none
#guard (detachImsi (.detachRequest .reattachNotRequired (some 2)) true true {} false).map
  (·.abortsServiceRequest) == some true
#guard (detachImsi (.detachRequest .imsiDetach none) true false {} false).map
  (·.abortsServiceRequest) == some false
#guard (txFailureTaiInList .txFailureTaiChange true .p).map (·.state) == some .registered
#guard (txFailureWithoutTaiChange .txFailureNoTaiChange .a).map (·.restarts) == some true

#guard extendedWaitTimer (.extendedWaitTime 9) (.extendedServiceRequest false) true false false ==
  some .ignored
#guard extendedWaitTimer (.extendedWaitTime 9) .serviceRequest true false false ==
  some (.startT3346 9)
#guard extendedWaitCpDataTimer (.extendedWaitTimeCpData 7) true true == some (.startT3448 7)
#guard extendedWaitCpDataTimer (.extendedWaitTimeCpData 7) false true == some .ignored
#guard mayStartDuringT3346 true { paging := true } && !mayStartDuringT3346 true {}
#guard (noSuitableCell .redirectionNoCell { csfb := true }).map (·.indicatesAbortToMm) == some true
#guard !mayInitiateCpUserData true true false .onlyCpCiot false {}
#guard mayInitiateCpUserData true true false .onlyCpCiot true {}
#guard mayStartDuringT3447 true { paging := true } && !mayStartDuringT3447 true {}

end FiveGLean.TS24301.ServiceRequestAbnormal
