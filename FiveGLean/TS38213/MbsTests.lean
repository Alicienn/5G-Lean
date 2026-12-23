/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Mbs

/-!
# Tests for the multicast rules of clause 18
-/

namespace FiveGLean.TS38213.Mbs

#guard nackOnlyResource [false] = some 1
#guard nackOnlyResource [true] = none
#guard nackOnlyResource [true, false] = some 2
#guard nackOnlyResource [false, true] = some 3
#guard nackOnlyResource [true, true, true, false] = some 8
#guard nackOnlyResource [false, false, false, true] = some 9
#guard nackOnlyResource [true, true, true, true] = none
#guard pucchNeeded .nackOnly [true, false]
#guard pucchNeeded .ackNack [true]
#guard effectiveMode .nackOnly true = .ackNack
#guard feedbackProvided false true false false = false
#guard feedbackProvided false true true false
#guard muxCodebooks [true] [false, true] = [true, false, true]
#guard resourceSource false true = .multicastConfig

end FiveGLean.TS38213.Mbs
