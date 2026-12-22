/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.BearerModification

/-! Executable checks for the bearer resource modification model (clause 6.5.4). -/

namespace FiveGLean.TS24301.BearerMod

#guard !mayRequestModification true && mayRequestModification false
#guard mayInitiateDespiteBackoff true true && !mayInitiateDespiteBackoff false true
#guard tftOpFor .changeGbrOnly false == .noOp && tftOpFor .modifyFilters true == .add
#guard tftOpFor .modifyFilters false == .replace && tftOpFor .releaseResources false == .delete
#guard includesRequiredQos .releaseResources true false false && !includesRequiredQos .releaseResources true false true
#guard linkingFilterCount .add == 1 && linkingFilterCount .replace == 0
#guard setsPsDataOffStatus false true && !setsPsDataOffStatus false false
#guard keepsUplinkFilter 0 0 && !keepsUplinkFilter 2 0
#guard (c2Container true).isSome && (c2Container false).isNone
#guard (emptyTftHeader 5).length == 1 && emptyTftBearer (emptyTftHeader 5) == (0, 5)
#guard acceptedProcedure false false true == .modify && acceptedProcedure true false false == .activateDedicated
#guard handlingClause .activateDedicated true == none && handlingClause .deactivate false == some "6.4.4"
#guard rejectForConnection true true == some (some 60) && rejectForConnection false false == some none
#guard semanticOpOutcome .unknownOperation .add == some (.reject 41)
#guard semanticOpOutcome .defaultWithoutTft .delete == some (.proceed .deleteExisting)
#guard semanticOpOutcome .defaultWithoutTft .add == some (.proceed .createNew)
#guard deleteWouldEmptyOutcome true == .deleteTftThenDeactivate && deleteWouldEmptyOutcome false == .removeDefaultTft
#guard syntaxOpOutcome .replaceMissing == .proceed .add && syntaxOpOutcome .emptyFilterList == .reject 42
#guard semanticFilterCause == 44 && syntaxFilterCause == 45
#guard (duplicatePrecedenceDefault true false).detachReattach && !(duplicatePrecedenceDefault true true).detachReattach
#guard !rejectCauseAllowed 26 true && rejectCauseAllowed 26 false
#guard (t3396ForApn .value).startsTimer && (t3396ForNoApn .value false false).startsTimer
#guard (t3396ForNoApn .value true false) == {}
#guard (t3396Deactivated .deactivated).1.blockEnd == .switchOffOrUsim
#guard (t3396Zero .zero).mayResend && (noBackoffResend .absent).mayResend
#guard t3396AfterSwitchOn 60 (some 20) == some 40
#guard (backoffDeactivatedOrZero .zero).mayResend
#guard backoffForSubscriptionCauses 32 false none == some 12 && backoffForSubscriptionCauses 8 false none == none
#guard equivalentPlmnTimers (some { equivalentPlmnAllowed := false, otherRatAllowed := true }) == some true
#guard equivalentPlmnTimers none == none
#guard onT3481Expiry 4 == .resend && onT3481Expiry 5 == .abort
#guard onUnspecifiedReject 31 true == (true, true) && onUnspecifiedReject 31 false == (false, false)
#guard networkRejectCause false false == some 43 && networkRejectCause true true == some 30

end FiveGLean.TS24301.BearerMod
