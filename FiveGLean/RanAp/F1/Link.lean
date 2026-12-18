/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.RanAp.F1.Procedures
import FiveGLean.RanAp.F1.Messages

/-!
# F1AP link monitor instance

UE association: `a` is the gNB-CU UE F1AP ID, `b` the gNB-DU UE F1AP ID. F1 Setup (TS 38.473 clause 8.2.3) makes the interface operational; F1 Removal ends it.
-/

namespace FiveGLean.RanAp.F1

open FiveGLean.RanAp

/-- The parameters of the generic link monitor for F1AP. -/
def spec : ApSpec where
  procs := procedures
  msgs := messages
  ueIdIEs := ["id-gNB-CU-UE-F1AP-ID", "id-gNB-DU-UE-F1AP-ID"]
  setupCodes := codesOf procedures ["f1Setup"]
  removalCodes := codesOf procedures ["f1Removal"]
  resetCodes := codesOf procedures ["reset"]
  freeCodes := []
  createCodes := codesOf procedures ["initialULRRCMessageTransfer", "uEContextSetup"]
  releaseOn := [(codesOf procedures ["uEContextRelease"]).map (·, .successful)].flatten

/-- The F1AP link monitor. -/
def machine := linkMachine spec

example : spec.setupCodes.length = 1 := by decide
example : spec.removalCodes.length = 1 := by decide
example : spec.createCodes.length = 2 := by decide
example : spec.freeCodes.length = 0 := by decide
example : spec.releaseOn.length = 1 := by decide

end FiveGLean.RanAp.F1
