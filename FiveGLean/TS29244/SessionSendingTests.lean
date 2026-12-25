/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionSending

/-! Checks of the clause 7.5 builders of `SessionSending`. -/

namespace FiveGLean.TS29244.SessionSending

open FiveGLean.TS29244

#guard establishmentFlags {} == none
#guard establishmentFlags { reestablishing := true, upAllocatesUeIp := true }
  == some { kind := 186, content := [0x01] }
#guard establishmentFlags { smfSset := true, upfMpas := true, excludeFromRestoration := true }
  == none
#guard establishmentFlags { smfSset := true, upfSset := true, excludeFromRestoration := true }
  == some { kind := 186, content := [0x08] }
#guard modificationFlags
    { vSmfSupportsHrSbo := true, pduSessionInHrSbo := true, peerIsVplmnLocalPsa := true }
  == some { kind := 49, content := [0x40] }
#guard chooseUeIpAddress true true true == some { kind := 93, content := [0x30] }
#guard chooseUeIpAddress false true true == none
#guard (poolIdentityIes (some [1]) (some [2])).map (·.content) == [[0, 1, 1], [0, 1, 2]]
#guard (poolIdentityIes (some [1]) (some [1])).length == 1
#guard ethernetSdfFilters true 0x0806 [[]] == []
#guard (duplicateParameters [{ kind := 1, content := [1] }, { kind := 2, content := [2] }]
    [{ kind := 2, content := [3] }]).map (·.content) == [[3], [1]]

end FiveGLean.TS29244.SessionSending
