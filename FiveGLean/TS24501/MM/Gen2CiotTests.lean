/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2CiotProofs

/-!
# Executable runs of clauses 5.3.21, 5.3.22 and 5.3.23
-/

namespace FiveGLean.TS24501.MM.Gen2.Ciot.Tests

open FiveGLean.TS24501.MM.Gen2.Ciot

def full : Caps := { controlPlane := true, userPlane := true, n3Data := true }
def noN3 : Caps := { controlPlane := true }

#guard ({ caps := { userPlane := true } } : UeIndication).valid == false
#guard ({ caps := full, pref := some .userPlane } : UeIndication).valid
#guard ({ caps := noN3, pref := some .userPlane } : UeIndication).valid == false
#guard netValid full
#guard !netValid { userPlane := true }

#guard cpOnly false full full { nefUnstructured := true } false
#guard cpOnly false full full { interworkEps := true, existingEps := [false, true] } false
#guard !cpOnly false full full { interworkEps := true, existingEps := [false] } true
#guard cpOnly false full full { interworkEps := true } true
#guard !cpOnly false full full { interworkEps := true } false
#guard cpOnly false full full {} true
#guard cpOnly true full noN3 {} false
#guard !cpOnly false full noN3 {} true

#guard mayUse { supported := [.controlPlane] } .controlPlane
#guard !mayUse { supported := [.controlPlane] } .userPlane

#guard maxUserPlane false == 1 && maxUserPlane true == 2
#guard mayRequestResources true 2 1 1
#guard !mayRequestResources true 2 1 2
#guard mayRequestResources false 1 5 5
#guard !mayInitiatePdu true (some .userPlane) true 2 2
#guard mayInitiatePdu true (some .userPlane) false 2 2
#guard mayInitiatePdu true (some .controlPlane) true 2 2
#guard mayInitiatePdu true (some .userPlane) true 2 1

#guard qosRulesValid true [true]
#guard !qosRulesValid true []
#guard qosRulesValid false [true, false]

#guard rrcIndication true { userPlane := true } == [.userPlane]
#guard rrcIndication true { n3Data := true } == [.userPlane, .n3Data]
#guard rrcIndication false { controlPlane := true, userPlane := true } == [.controlPlane, .userPlane]
#guard rrcIndication false { n3Data := true } == []

#guard edrxAllowsPaging true true 10 20
#guard !edrxAllowsPaging true true 10 19
#guard edrxAllowsPaging false true 10 1

#guard amfCause true true == some 77 && amfCause true false == none && amfCause false true == none
#guard !(onReject77 {}).mayAccess
#guard !((onReject77 {}).step .rg5g .fnCrgSwitchedOff).mayAccess
#guard ((onReject77 {}).step .rg5g .switchedOff).mayAccess
#guard ((onReject77 {}).step .wagfFnCrg .fnCrgSwitchedOff).mayAccess
#guard ((onReject77 {}).step .wagfN5gc .fnCrgSwitchedOff).mayAccess
#guard !((onReject77 {}).step .wagfN5gc .switchedOff).mayAccess

end FiveGLean.TS24501.MM.Gen2.Ciot.Tests
