/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Paging

/-! # Tests for TS 24.301 clause 5.6.2 -/

namespace FiveGLean.TS24301.Paging

private def ue : Ue :=
  ⟨true, true, [5, 6], true, some 1, [1, 2], some 9, some 3, .updated, false, true, [], false⟩

#guard ignoresSTmsiPaging false false false
#guard ignoresSTmsiPaging true false false = false
#guard basicPaging true false false
#guard basicPaging true true false = false
#guard dataPaging .exceptVoice ⟨false, true⟩ = false
#guard dataPaging .exceptVoiceAndPdn ⟨false, true⟩
#guard signallingPaging .exceptVoice ⟨true, false, false⟩
#guard signallingPaging .exceptPdn ⟨false, true, false⟩ = false
#guard timerFor true false = .t3415
#guard timerFor true true = .t3413
#guard validT3415 3 5
#guard (parameters true true true true [1] [2] none).csgList = none
#guard (parameters true true true false [1] [2] none).csgList = some [1, 2]
#guard (reactionPlain false true).resumesConnection
#guard (reactionCiot false true).response = .suspendedBehaviour
#guard (onAnswer ⟨some .t3413, false⟩ .serviceRequest ⟨false, false, false⟩).timer
  = some .t3413
#guard (onAnswer ⟨some .t3413, false⟩ .tauRequest ⟨false, false, true⟩).timer = none
#guard onExpiry .t3415 = .abortAndContinue
#guard (withPriority ⟨some .t3413, false⟩ true .t3413).priority
#guard onAttachDuringPaging false false = .progress
#guard (onImsiPaging ue false).status = .notUpdated
#guard (onImsiPaging ue true).bearers = []
#guard (onImsiPaging ue true).gmmHandled.length = 6
#guard attachAfter true = .combined
#guard csPagingAllowed true .exceptVoice
#guard csPagingAllowed true .exceptPdn = false
#guard (notify true true none).isNone
#guard (csReaction false true true).asksUser = false
#guard csOnAnswer .detachImsi = some .progressDetach
#guard pagesForSms ⟨true, false, false, false⟩
#guard (smsPaging (some 2) true true).priority
#guard (initiatePaging true false).startsTimer = .t3415

end FiveGLean.TS24301.Paging
