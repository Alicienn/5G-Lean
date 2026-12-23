/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.SecurityModeControl

/-! # Tests for TS 24.301 clause 5.4.3 -/

namespace FiveGLean.TS24301.Smc

private def ue : UeState := ⟨.mapped, 2, some 5, 7, 9, false⟩

private def cmd : Command := ⟨⟨.native, 5⟩, ⟨2, 2⟩, true, true, none, 3, false, false, false,
  none⟩

#guard isAdditional .takeContextIntoUse = false
#guard requestedBy .requestCoarseLocation = some .requestCoarseLocation
#guard downlinkCountForInitialCommand .afterAuthentication 9 = 0
#guard commandProtection.ciphered = false
#guard mmeUsesNullContext { ongoing := .attach, emergencyAttach := true }
#guard mmeUsesNullContext { ongoing := .attach, emergencyAttach := true, sharedContext := true }
  = false
#guard mmeUsesNullContext
  { ongoing := .authentication, authenticationFailed := true, establishingRlosPdn := true }
#guard ueProcessesNullContext { ongoing := .tau, rlosPdn := true }
#guard ksiWithoutContext true true 3 = ⟨.native, 0⟩
#guard ksiWithoutContext false true 3 = ⟨.mapped, 3⟩
#guard (changeAlgorithms ⟨1, 1⟩ ⟨1, 1⟩).isNone
#guard includesHash .tau true false
#guard includesHash .serviceRequest true true = false
#guard askRadioCapabilityId ⟨.tau, .wbS1, true, true, true, true, false, false⟩ = .optional
#guard askRadioCapabilityId ⟨.tau, .wbS1, true, true, true, false, false, false⟩ = .required
#guard askCoarseLocation ⟨.serviceRequest, .nbS1Satellite, false, false, false, false, true,
  true⟩ = .optional
#guard accepts ue cmd
#guard (takeIntoUse ue cmd).nonCurrentNative = none
#guard resetsUplink ue cmd false = false
#guard resetsUplink ue { cmd with keySet := ⟨.mapped, 3⟩ } false
#guard newDownlinkCount cmd false 9 = 3
#guard mappedKey ue { cmd with keySet := ⟨.mapped, 2⟩, nonces := some (1, 2) } true
  = some .keepCurrent
#guard capabilityId .wbS1 true ⟨1, none, some 8, false, 0⟩ = some 8
#guard (complete .attach .wbS1 { cmd with hashDiffers := some true } ⟨1, none, none, false, 0⟩
  ).replayed
#guard answer ue { cmd with replayMatches := false } = .securityModeReject 23
#guard answer ue { cmd with algorithms := ⟨0, 0⟩ } = .securityModeReject 24
#guard (onComplete start).t3460 = false
#guard (onReject start).triggerOngoing = false
#guard recoverServiceRequest (.taiChange false) = .initiateTau
#guard onCollision (.detach true) = .progressBoth
#guard onHandoverOutcome (.failed true) = .retransmit

end FiveGLean.TS24301.Smc
