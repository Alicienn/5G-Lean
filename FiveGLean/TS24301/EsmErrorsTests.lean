/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.EsmProceduresExtras
import FiveGLean.TS24301.ErrorHandling

/-! Executable checks of the clause 6.5 to 7 models. -/

namespace FiveGLean.TS24301

#guard (EsmMore.onT3492 ⟨true, true, 4, 5⟩).1 = .abortLocally
#guard (EsmMore.onT3492 ⟨true, true, 0, 5⟩).1 = .resend
#guard EsmMore.onT3489 3 = .rejectPdn 53
#guard (EsmMore.checkLinked [5] 6 1) = some ⟨1, 43⟩
#guard EsmMore.onTransmissionFailure true false true true = .afterTau true
#guard Errors.networkPti .pdnConnectivityRequest .reserved = some (.reject 81)
#guard Errors.onActivateDefault .unmatched false = some (.reject 47)
#guard Errors.ueEbiRest .deactivate .assignedUnknown = some .accept
#guard Errors.handled none [1, 2] = [1]
#guard Errors.onSemantic .ue none = .status 95

end FiveGLean.TS24301
