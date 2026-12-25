/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.NasConnection

/-!
Executable tests for the NAS signalling connection.
-/

namespace FiveGLean.TS24301.Conn

#guard routing { n26Required := true, has5gGuti := true, interSystemFromN1 := true } = .nativeGummeiMappedFrom5gs
#guard routing { n26Required := true, has5gGuti := true, wasRegisteredInN1 := true,
                  message := .tauRequest } = .none
#guard routing { tin := .ptmsi, validPtmsiRai := true } = .mappedGummeiFromPtmsi
#guard routing { tin := .ptmsi, validGuti := true } = .none
#guard dcnId .attachRequest false none (some 4) = some 4
#guard dcnId .tauRequest true none (some 4) = none
#guard indications { iabNode := true, disasterRoaming := true, emergencyPdn := true } .tau
  = [.iabNode]
#guard caseA 14 true = .no
#guard caseA 14 false = .shall
#guard caseB { startedIdle := true } = .shall
#guard caseB { startedIdle := true, activeFlag := true } = .no
#guard caseD .tauReject 40 false true = .no
#guard caseD .serviceReject 9 false false = .no
#guard caseD .tauReject 9 false false = .shall
#guard caseE .serviceReject 9 .extendedServiceRequest false = .no
#guard caseH .serviceAccept true true false = .no
#guard caseH .attachAccept true true false = .shall
#guard caseM .detachRequest .reattachRequired false = .no
#guard (onRelease { sgcSupported := true, serviceGap := some 3, forMoUplinkData := true }).startT3447
  = some 3
#guard (onBearersSetUp .b .ordinarySignalling).mustSendOnExisting = false
#guard (onDownlink .a .dataTransport false false).mayRestartT3440 = false
#guard (onExpiry .g).localRelease = false
#guard (onExpiry .k).localRelease = false
#guard sentOnResume { message := .serviceRequest } = none
#guard sentOnResume { message := .emmTransport, dataContainer := true }
  = some { message := .emmTransport, ciphered := true }
#guard sentOnResume { message := .extendedServiceRequest, packetViaS1 := true,
                      nasMessageContainer := true } = none
#guard (onFallback .connected (some .tauRequest)).send = none
#guard mayStopForMoRequest .a1 .moSms false true = { stopT3440 := true, localRelease := true }
#guard mayStopForMoRequest .a1 .moSms true true = {}

#guard mayStopForException .h true true true = { stopT3440 := true, localRelease := true }
#guard mayStopForException .h true true false = {}
#guard mayStopForException .a true true true = {}
#guard suspend true {} = { mode := .idleSuspended }
#guard suspend false {} = {}
#guard updateSuspendIndication true false .idleSuspended = .idle
#guard updateSuspendIndication false false .idleSuspended = .idleSuspended
#guard triggerWhileSuspended .idle .detach false = none
#guard triggerWhileSuspended .idleSuspended .detach true = some .leaveSuspendAndUpdate
#guard onResumeFailure true true = { mode := .idleSuspended, restartOngoingProcedure := true }

end FiveGLean.TS24301.Conn
