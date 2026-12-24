/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.SecurityModeControl

/-! # Tests for TS 24.301 clause 5.4.3 -/

namespace FiveGLean.TS24301.Smc

private def ue : UeState := ⟨.mapped, 2, some 5, 7, 9, false⟩

private def cmd : Command := ⟨⟨.native, 5⟩, ⟨2, 2⟩, true, true, none, 3, false, false, false,
  none⟩

#guard mayAlsoInitiate { contextInUse := false, newAlgorithms := true } = false
#guard mayAlsoInitiate { contextInUse := false, coarseLocation := true }
#guard downlinkCountForInitialCommand .afterAuthentication 9 = 0
#guard (protectCommand ⟨.native, 1⟩).ciphered = false
#guard (mmeNullCommand { ongoing := .attach, emergencyAttach := true }).isSome
#guard mmeNullCommand { ongoing := .attach, emergencyAttach := true, sharedContext := true }
  = none
#guard (mmeNullCommand
  { ongoing := .authentication, authenticationFailed := true, establishingRlosPdn := true }).isSome
#guard ueNullCommand { ongoing := .tau, rlosPdn := true } true = some ⟨true⟩
#guard ueNullCommand { ongoing := .attach, rlosPdn := true } true = none
#guard keySetChoices true false true true 3 = some [⟨.mapped, 3⟩, ⟨.native, 0⟩]
#guard keySetChoices true false false true 3 = some [⟨.mapped, 3⟩]
#guard keySetChoices true true true true 3 = none
#guard mayChangeAlgorithms true ⟨1, 1⟩ ⟨1, 1⟩ = false
#guard mayChangeAlgorithms true ⟨1, 1⟩ ⟨2, 2⟩
#guard includesHash .tau true false
#guard includesHash .serviceRequest true true = false
#guard askRadioCapabilityId ⟨.tau, .wbS1, true, true, true, true, false, false⟩ = .optional
#guard askRadioCapabilityId ⟨.tau, .wbS1, true, true, true, false, false, false⟩ = .required
#guard askCoarseLocation ⟨.serviceRequest, .nbS1Satellite, false, false, false, false, true,
  true⟩ = .optional
#guard accepts ue cmd
#guard (takeIntoUse ue cmd).nonCurrentNative = none
#guard uplinkCountAfterCommand ue cmd false = 7
#guard uplinkCountAfterCommand ue { cmd with keySet := ⟨.mapped, 3⟩ } false = 0
#guard uplinkCountAfterCommand ue { cmd with integrityOk := false } true = 7
#guard downlinkCountAfterCommand ue cmd true false = 3
#guard downlinkCountAfterCommand ue cmd false false = 9
#guard (completeFor ue cmd).isSome
#guard laterProtection ue { cmd with integrityOk := false } = none
#guard acceptsIntegrityAlgorithm 0 {} = false
#guard hashDiffersFor .serviceRequest (some 1) 2 = none
#guard hashDiffersFor .tau (some 1) 2 = some true
#guard mappedKey ue { cmd with keySet := ⟨.mapped, 2⟩, nonces := some (1, 2) } true
  = some .keepCurrent
#guard capabilityId .wbS1 true ⟨1, none, some 8, false, 0⟩ = some 8
#guard (complete .attach .wbS1 { cmd with hashDiffers := some true } ⟨1, none, none, false, 0⟩
  ).replayed
#guard answer ue { cmd with replayMatches := false } = .securityModeReject 23
#guard answer ue { cmd with algorithms := ⟨0, 0⟩ } = .securityModeReject 24
#guard (onComplete start).t3460 = false
#guard (onReject start).triggerOngoing = false
#guard recoverServiceRequest .serviceRequest (.taiChange false) = some .initiateTau
#guard recoverMobility none .tau = none
#guard onLowerLayerFailure { t3460 := false } = none
#guard onCollision (.detach true) = .progressBoth
#guard onHandoverOutcome (.failed true) = .retransmit

end FiveGLean.TS24301.Smc
