/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Overload

/-!
# Executable tests for TS 29.500 clauses 6.3 and 6.4
-/

namespace FiveGLean.TS29500

private def smf : ReqHeaders.ControlScope := .nfInstance "smf-1"
private def store : List OverloadRecord :=
  storeOci 0 (storeOci 0 [] { scope := smf, time := 1, metric := 20, validity := 60 })
    { scope := smf, snssais := ["s1"], dnns := ["ims"], time := 1, metric := 50, validity := 60 }

#guard smfSelectionReduction 10 store smf "s1" "ims" = 50
#guard smfSelectionReduction 10 store smf "s1" "internet" = 20
-- information for another slice with the same DNN does not apply
#guard smfSelectionReduction 10 store smf "s2" "ims" = 20
#guard smfSelectionReduction 60 store smf "s1" "ims" = 0
#guard lossCount 20 100 = 20
#guard replaceForScope
  [{ scope := .nfInstance "i", snssais := ["1"], time := 1, metric := 10 }] (.nfInstance "i")
  [{ scope := .nfInstance "i", time := 2, metric := 20 }] =
  [{ scope := .nfInstance "i", time := 2, metric := 20 }]
#guard !worthAdvertisingOci 20 25
#guard worthAdvertisingOci 20 26
#guard !worthAdvertising 20 24 && worthAdvertising 20 25
#guard smfOciMessageOk [{ scope := .scpFqdn "s", metric := 1, validity := 1, time := 1 }] []
#guard (throttle 50 [⟨1, false⟩, ⟨9, true⟩]).length = 1

-- every receiver must have got the new information, after the change and in time
#guard timelyConveyance 5 10 ["amf", "smf"] (fun _ => some 15)
#guard !timelyConveyance 5 10 ["amf"] (fun _ => some 9)
#guard !timelyConveyance 5 10 ["amf"] (fun _ => some 16)
#guard !timelyConveyance 5 10 ["amf", "smf"] (fun r => if r == "amf" then some 11 else none)

end FiveGLean.TS29500
