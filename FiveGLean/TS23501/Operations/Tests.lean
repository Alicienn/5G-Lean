/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Selection
import FiveGLean.TS23501.Services.Emergency

/-!
# TS 23.501: executable checks of the operations and selection models
-/

namespace FiveGLean.TS23501.Operations

/-- Two SMFs, only one serving the slice 1 in area 7. -/
def testSmfs : List Smf :=
  [⟨1, [10], [1], [7], true⟩, ⟨2, [10], [2], [7], false⟩]

#guard (smfCandidates 10 1 7 true testSmfs).map (·.instanceId) == [1]
#guard (smfCandidates 99 1 7 false testSmfs).map (·.instanceId) == [1]
#guard preferredConnectivity ⟨1, [.s2a, .fiveG]⟩ == some .fiveG
#guard nodeOrder .epdg true false == [.epdg, .n3iwf]
#guard nodeOrder .epdg true true == [.epdg]
#guard burstArrival 100 [(false, 5), (false, 7), (true, 3), (false, 9)] == 112
#guard latestOffset 500 100 200 == 300
#guard commonDnai [[1, 2, 3], [3, 2], [2]] == some 2
#guard userPlaneStack false true == ["PDU", "GRE", "IPsec", "UDP"]
#guard startUac [true, false] false false == false
#guard startUac [true, true] false false == true
#guard protect .required false == none

end FiveGLean.TS23501.Operations
