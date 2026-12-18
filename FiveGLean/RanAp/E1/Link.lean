/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.RanAp.E1.Procedures
import FiveGLean.RanAp.E1.Messages

/-!
# E1AP link monitor instance

UE association: `a` is the gNB-CU-CP UE E1AP ID, `b` the gNB-CU-UP UE E1AP ID. Either E1 setup procedure (CU-UP or CU-CP initiated) makes the interface operational.
-/

namespace FiveGLean.RanAp.E1

open FiveGLean.RanAp

/-- The parameters of the generic link monitor for E1AP. -/
def spec : ApSpec where
  procs := procedures
  msgs := messages
  ueIdIEs := ["id-gNB-CU-CP-UE-E1AP-ID", "id-gNB-CU-UP-UE-E1AP-ID"]
  setupCodes := codesOf procedures ["gNB-CU-UP-E1Setup", "gNB-CU-CP-E1Setup"]
  removalCodes := codesOf procedures ["e1Release"]
  resetCodes := codesOf procedures ["reset"]
  freeCodes := []
  createCodes := codesOf procedures ["bearerContextSetup"]
  releaseOn := [(codesOf procedures ["bearerContextRelease"]).map (·, .successful)].flatten

/-- The E1AP link monitor. -/
def machine := linkMachine spec

example : spec.setupCodes.length = 2 := by decide
example : spec.removalCodes.length = 1 := by decide
example : spec.createCodes.length = 1 := by decide
example : spec.freeCodes.length = 0 := by decide
example : spec.releaseOn.length = 1 := by decide

end FiveGLean.RanAp.E1
