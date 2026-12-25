/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.StateBehaviour

/-! # Tests for TS 24.301 clause 5.2 -/

namespace FiveGLean.TS24301.States

#guard substateAtSwitchOn ⟨true, false, true, true, false, false, false, false, false, false⟩ = none
#guard noCellAfterSearch ⟨true, true, true, true, false, false, true, false, false, false⟩ =
  some .noCellAvailable
#guard normalServiceAttachDue .normalService .running = false
#guard normalServiceAttachDue .normalService .justExpired
#guard mayIgnoreTimerToAttach .attemptingToAttach .t3346 .emergency false
#guard mayIgnoreTimerToAttach .attemptingToAttach .t3402 .emergency false = false
#guard usesOfNonEpsRequest .attemptingToAttach false true = [.selectOtherRat]
#guard mayAttachOnRequest .attemptingToAttach .rlosPdn false true = false
#guard (deregPlmnSearch .plmnSearch true 4).map (·.attachAttempts) = some 0
#guard leaveEcallInactive .paging = none
#guard cellSelectionOnReturn .registered .deregistered
#guard returnByProcedure ⟨true, true, false, true, false, true, true, false, false, false, false⟩ =
  some .plmnSearch
#guard periodicUpdateDue .normalService true true = false
#guard userDataAllowed .updateNeeded = false
#guard userDataAllowed .limitedService
#guard updateOnPaging .attemptingToUpdate ⟨.imsi, false⟩ = false
#guard mayStartDetach .attemptingToUpdate .normalDetach false = false
#guard movesForCmRequest .attemptingToUpdateMm false true = false
#guard signallingAllowedIn .updateNeeded .serviceRequest .other = false
#guard signallingAllowedIn .normalService .serviceRequest .other
#guard respondsToPsPaging .attemptingToUpdateMm ⟨.imsi, true⟩ = false
#guard mayEnterPlmnSearch false false (some .serviceRequest)
#guard mayEnterPlmnSearch false true none = false
#guard startsCombinedUpdate .attemptingToUpdateMm true false false false false =
  some .combinedTaLaUpdatingWithImsiAttach
#guard startsCombinedUpdate .attemptingToUpdateMm false false true false true = none

end FiveGLean.TS24301.States
