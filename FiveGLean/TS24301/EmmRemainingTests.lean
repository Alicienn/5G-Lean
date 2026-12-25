/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.IdentityProcedures
import FiveGLean.TS24301.EmmRemaining

/-! Executable checks of the remaining clause 5 models. -/

namespace FiveGLean.TS24301

#guard (Identity.onT3450 4 ⟨some 1, 2, none, [3], true, 4, none⟩).1 = .resend
#guard (Identity.onT3450 5 ⟨some 1, 2, none, [3], true, 5, none⟩).2 = some ⟨[1, 2], [[3]]⟩
#guard Identity.edrxPagingOrder true true false 5 2 = [.newTmsi]
#guard Identity.edrxPagingOrder true true true 1 2 = [.oldTmsi, .newTmsi]
#guard Identity.edrxPagingOrder true false true 1 2 = []
#guard (Identity.reinitiates false true).mayIdentifyFirst
#guard Identity.abortOnResponseTransmissionFailure .trackingAreaUpdate false true = .tau
#guard Identity.onAttachDuring true false = .notTreatedFurther
#guard Identity.onAttachDuring false false = .proceedWithAttach
#guard Identity.onExtendedServiceDuring false = none
#guard (Identity.onInformation false [1]).emmStatusCause = some 97
#guard (Identity.withRacs true true none (Identity.command 1 none none).1).capabilityId = none
#guard (Identity.withRacs true true (some (.capabilityId 4)) (Identity.command 1 none none).1).capabilityId
  = some 4
#guard Identity.onTaiChange false false = none
#guard (Identity.onTaiChange true false).isSome
#guard EmmExtra.mayInitiate .noCell .attach = false
#guard EmmExtra.toS1 false false = some ⟨.deregistered, .deregistered, .attach⟩
#guard EmmExtra.toS1 false true = some ⟨.normalService, .noCell, .trackingAreaUpdate⟩
#guard (EmmExtra.Reg.mk false .normal .deregistered).consistent = false
#guard EmmExtra.csPsProcedure true true true = some .combinedDetach
#guard EmmExtra.csPsProcedure false false false = none
#guard EmmExtra.usesMmTimer true true false = false
#guard EmmExtra.reactsToMmTimer false true false
#guard (EmmExtra.tauMessage 1 2).updateType = "TA updating"
#guard EmmExtra.onStatus 3 97 = 3

end FiveGLean.TS24301
