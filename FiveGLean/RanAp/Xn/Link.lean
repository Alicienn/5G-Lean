/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.RanAp.Xn.Procedures
import FiveGLean.RanAp.Xn.Messages

/-!
# XnAP link monitor instance

UE association: `a` is the source or master NG-RAN node UE XnAP ID, `b` the target or secondary NG-RAN node UE XnAP ID.
-/

namespace FiveGLean.RanAp.Xn

open FiveGLean.RanAp

/-- The parameters of the generic link monitor for XnAP. -/
def spec : ApSpec where
  procs := procedures
  msgs := messages
  ueIdIEs := ["id-M-NG-RANnodeUEXnAPID", "id-S-NG-RANnodeUEXnAPID", "id-sourceNG-RANnodeUEXnAPID", "id-targetNG-RANnodeUEXnAPID"]
  setupCodes := codesOf procedures ["xnSetup"]
  removalCodes := codesOf procedures ["xnRemoval"]
  resetCodes := codesOf procedures ["reset"]
  freeCodes := codesOf procedures ["reset", "errorIndication", "privateMessage"]
  createCodes := codesOf procedures ["handoverPreparation", "sNGRANnodeAdditionPreparation"]
  releaseOn := [(codesOf procedures ["uEContextRelease"]).map (·, .initiating), (codesOf procedures ["handoverCancel"]).map (·, .initiating)].flatten

/-- The XnAP link monitor. -/
def machine := linkMachine spec

example : spec.setupCodes.length = 1 := by decide
example : spec.removalCodes.length = 1 := by decide
example : spec.createCodes.length = 2 := by decide
example : spec.freeCodes.length = 3 := by decide
example : spec.releaseOn.length = 2 := by decide

end FiveGLean.RanAp.Xn
