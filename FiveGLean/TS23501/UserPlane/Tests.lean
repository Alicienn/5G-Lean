/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.UserPlane.Rules
import FiveGLean.TS23501.Mobility.Satellite

/-!
# Tests for TS 23.501 mobility (clauses 5.3, 5.4) and user plane (clause 5.8)
-/

namespace FiveGLean.TS23501.UserPlane

/-! A learnt destination is sent to its port only; an unknown one is flooded to
all other ports. -/
private def bridge : Bridge := { sessions := [1, 2], table := [(10, .session 2)] }

#guard bridge.forward (.session 1) (some 10) == [.session 2]
#guard bridge.forward (.session 1) (some 99) == [.n6, .session 2]
#guard bridge.forward (.session 2) (some 10) == []

#guard requestedType none (some .ipv4v6) .v4Only == .ipv4
#guard requestedType none (some .ipv4) .dual == .ipv4

#guard ({ targetOther := some 3, duplicateToSmf := true } : Monitoring).recipients ==
  [.other 3, .smf]
#guard ((Buffer.start 1).arrive 5 |>.1 |>.arrive 6).2.2

end FiveGLean.TS23501.UserPlane

namespace FiveGLean.TS23501.Mobility

#guard areaStatus [3] (.allowed [1, 2]) .threeGpp 3 == .forbidden
#guard areaStatus [3] (.allowed [1, 2]) .threeGpp 4 == .nonAllowed
#guard areaStatus [] .unlimited .threeGpp 4 == .allowed
#guard extendAllowed 2 [1] 5 == [5, 1]
#guard extendAllowed 2 [1, 2] 5 == [1, 2]
#guard needsMobilityUpdate [1, 2] ⟨[3, 4]⟩

end FiveGLean.TS23501.Mobility
