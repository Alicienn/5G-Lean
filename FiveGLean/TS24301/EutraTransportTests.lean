/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.DataTransport
import FiveGLean.TS24301.EutraDisabling

/-! # Tests for TS 24.301 clauses 4.5 and 5.6.5 -/

namespace FiveGLean.TS24301.Eutra

#guard planAfter false false true .detachEpsOnly = some (.plmnSelection false)
#guard planAfter false true false .other = some (.plmnSelection true)
#guard planAfter true false true .other = none
#guard (onNoSuitableCell 31 false true false true).map (·.choicesAtExpiry) = some []
#guard onNoSuitableCell 15 false true true true = none
#guard capabilityBitsSent true true .attachRequest ⟨true, true, true, true⟩ =
  ⟨false, false, false, false⟩
#guard planWithoutAlternative .imsVoiceUnavailable true true = .reenableBothModes
#guard planWithoutAlternative .imsVoiceUnavailable false false = .reenableEutra
#guard reenablesAtSelection .detachEpsOnly false = false
#guard (onCause15 {} true true 15 true 208).plmns = [208]
#guard (leaveForOtherRat true true false).beforeSelecting = some .waitForBearerRelease
#guard enablesOtherwise .other .psModeChange
#guard onTimerExpiry .rrConnected = .delayUntilRelease
#guard (enable ⟨[1, 2], true⟩ 1).plmns = [2]

end FiveGLean.TS24301.Eutra

namespace FiveGLean.TS24301.Transport

#guard usable true true false = false
#guard locationLength 1 (some [1, 2, 3]) [] = 3
#guard mmeDeliver (ueUserData 5 0 [7]) = .esm 5 [7]
#guard ddxFor .sms (some .singleDownlink) = none
#guard ddxFor .userData (some .singleDownlink) = some 2
#guard (ueReceive (mmeSms [1])).t3346Running = false
#guard maySendUnderT3346 true ⟨false, false, false, false, false⟩ = false
#guard maySendUnderT3447 false true ⟨false, false, false, false, false⟩

end FiveGLean.TS24301.Transport
