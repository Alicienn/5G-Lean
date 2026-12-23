/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.StateBehaviour

/-! # Tests for TS 24.301 clause 5.2 -/

namespace FiveGLean.TS24301.States

#guard atSwitchOn ⟨false, true, true, false, false, false, false, false⟩ = .noImsi
#guard atSwitchOn ⟨true, true, true, false, false, false, false, false⟩ = .normalService
#guard atSwitchOn ⟨true, true, false, false, false, false, false, false⟩ = .noCellAvailable
#guard mayAttachNow .attach true = false
#guard mayAttachNow .emergency true
#guard attachInAttempting none false false = false
#guard plmnSearch true 4 .attach = (0, some .attach)
#guard leaveEcallInactive .paging = none
#guard onReturn ⟨true, true, false, true, false, false, false, false⟩ = .attemptingToAttach
#guard (normalDuties true).periodicUpdate = false
#guard sendsUserData .limitedService = false
#guard updateOnCondition ⟨false, false, false, false, false, false, false, false, true⟩
#guard mayDetach false false = false
#guard movesForCm false true = false
#guard limitedMaySignal true false false false = false

end FiveGLean.TS24301.States
