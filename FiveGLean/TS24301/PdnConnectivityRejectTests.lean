/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivityReject

/-! Executable checks for the PDN CONNECTIVITY REJECT model (clauses 6.5.1.4.1 to 6.5.1.4.3). -/

namespace FiveGLean.TS24301.Pdn

#guard !mayIncludeBackoffFor26 26 true false && mayIncludeBackoffFor26 26 false false
#guard !mayIncludeBackoffFor26 26 false true
#guard !mayIncludeBackoffOther 8 true && mayIncludeBackoffOther 26 true
#guard mayIncludeReattempt 8 true && !mayIncludeReattempt 26 true
#guard mayIncludeReattemptWithoutBackoff 50 && mayIncludeReattemptWithoutBackoff 66
#guard mayChangeApn (some 19) && !mayChangeApn (some 17)
#guard mayRetryAsNonIp .ethernet 58 && !mayRetryAsNonIp .ipv4 58
#guard !mayRequestUasAgain true false && mayRequestUasAgain true true
#guard ignoresReattemptFor26 26 true
#guard t3396Stopped .value true .initialRequest == (true, false)
#guard t3396Stopped .value false .initialRequest == (false, true)
#guard t3396Stopped .value false .emergency == (false, false)
#guard t3396BlocksUntilExpiry .value == .timerExpiryOrSwitchOffOrUsim
#guard t3396DeactivatedBlocks .deactivated false == .switchOffOrUsim
#guard t3396DeactivatedBlocks .deactivated true == .none
#guard (t3396Zero .zero).mayResend
#guard (t3396Unprotected false).randomValue && (t3396Unprotected true) == {}
#guard (t3396ProtectedNonzero .value).startsTimer
#guard (t3396ProtectedOther .zero).proceedsAsAttachAbnormalD
#guard t3396AfterSwitchOn 100 (some 30) true == some 70 && t3396AfterSwitchOn 100 (some 130) true == none
#guard t3396AfterSwitchOn 100 none true == some 100
#guard generalBackoffApplies 8 .value && !generalBackoffApplies 26 .value
#guard (standaloneNonzero .value).startsTimer && (standaloneDeactivated .deactivated).blockEnd == .switchOffOrUsim
#guard (standaloneZero .zero).mayResend
#guard (attachUnprotected false).randomValue
#guard backoffForSubscriptionCauses 27 true (some 5) == some 5
#guard backoffForSubscriptionCauses 27 false (some 5) == some 12
#guard backoffForSubscriptionCauses 26 true (some 5) == none
#guard timerScopeAndRats (some { equivalentPlmnAllowed := false, otherRatAllowed := true }) == (.allEquivalentPlmns, true)
#guard blockedWithMultipleTimers 2 false == .timerExpiryOrSwitchOffOrUsim
#guard blockedWithMultipleTimers 2 true == .switchOffOrUsim
#guard unknownPdnType 28 true == (true, true)
#guard ignoresBackoffForIpTypeCauses 61 && !ignoresBackoffForIpTypeCauses 8
#guard pdnTypeBlockEnds true none false false && !pdnTypeBlockEnds false none false false
#guard pdnTypeBlockEnds true (some { equivalentPlmnAllowed := false, otherRatAllowed := false }) true false
#guard ignoresRatcBit 66 && !ignoresRatcBit 8
#guard maxBearersDetermined 65 7 == some 7 && maxBearersDetermined 8 7 == none
#guard cause66NoBackoff true .absent none == some .currentPlmnOnly
#guard cause66NoBackoff true .absent (some { equivalentPlmnAllowed := false, otherRatAllowed := false }) == some .allEquivalentPlmns
#guard (cause66WithBackoff true .deactivated).blockEnd == .switchOffOrUsim
#guard (cause66Attach true false).randomValue
#guard cause54NextRequestType 54 == some .initialRequest
#guard uuaaFailed true true true true && !uuaaFailed true false true true

end FiveGLean.TS24301.Pdn
