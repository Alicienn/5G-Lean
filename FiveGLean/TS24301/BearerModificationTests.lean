/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerModificationBackoff

/-! Executable checks for the bearer resource modification model (clause 6.5.4). -/

namespace FiveGLean.TS24301.BearerMod

#guard !mayRequestModification true && mayRequestModification false
#guard mayInitiateDespiteBackoff true true && !mayInitiateDespiteBackoff false true
#guard tftOpFor .changeGbrOnly false == .noOp && tftOpFor .modifyFilters true == .add
#guard (initiation 5 1).txn.t3481 && (gbrChange [1]).op == .noOp
#guard tftOpFor .modifyFilters false == .replace && tftOpFor .releaseResources false == .delete
#guard includesRequiredQos .releaseResources true false false && !includesRequiredQos .releaseResources true false true
#guard requiredQos .changeGbrOnly true true false 9 100 == some ⟨9, 100⟩
#guard linkedFilter .add 3 == some 3 && linkedFilter .replace 3 == none
#guard setsPsDataOffStatus false true && !setsPsDataOffStatus false false
#guard psDataOffOption true false true == some true && psDataOffOption false false true == none
#guard keepsUplinkFilter true 0 0 && !keepsUplinkFilter true 2 0 && keepsUplinkFilter false 2 0
#guard (c2Container true true false 7 8).isSome && (c2Container false true false 7 8).isNone
#guard (unneededAggregate false ⟨9, 1, true, 2, 3⟩ 5) == ⟨1, 0, false, 0, 5⟩
#guard acceptedProcedure false false true == .modify && acceptedProcedure true false false == .activateDedicated
#guard !dedicatedEbiUnused [5, 6] 5
#guard cleanupModification true [1, 2] [2, 3] == some ⟨0, [2]⟩
#guard rejectForConnection true true 7 31 == some { pti := 7, cause := 60 } &&
  rejectForConnection false true 7 31 == none
#guard semanticOpOutcome .unknownOperation .add == some (.reject 41)
#guard semanticOpOutcome .defaultWithoutTft .add == some (.proceed .createNew)
#guard deleteWithoutTft none 5 == .modify 5 .deleteExisting []
#guard deleteLastFilters true none 6 == .deleteTftAndDeactivate && deleteLastFilters false (some 44) 5 == .reject 44
#guard missingFilter true none 5 [1] == .modify 5 .add [1]
#guard syntaxOpOutcome .replaceMissing == .proceed .add && syntaxOpOutcome .emptyFilterList == .reject 42
#guard semanticFilterError false true true == some 44 && semanticFilterError false false true == none
#guard syntaxFilterError true true false == some 45 && syntaxFilterError false true false == none
#guard (duplicatePrecedenceDefault true false).detachReattach && !(duplicatePrecedenceDefault true true).detachReattach
#guard !rejectCauseAllowed 26 true && rejectCauseAllowed 26 false
#guard t3396AfterSwitchOn 60 (some 20) == some 40
#guard (apnBackoff (some .deactivated) [] .resourceAllocation).mayRequest == false
#guard (otherBackoff 31 .deactivated [] true).map (·.mayRequest) == some true
#guard backoffForSubscriptionCauses 32 false none == some 12 && backoffForSubscriptionCauses 8 false none == none
#guard (onT3481Expiry ⟨.pending, true, some 1, 3⟩).resends && !(onT3481Expiry ⟨.pending, true, some 1, 4⟩).resends
#guard checkRequest 1 false false == some { pti := 1, cause := 43 }
#guard checkRequest 1 true true == some { pti := 1, cause := 30 }

end FiveGLean.TS24301.BearerMod
