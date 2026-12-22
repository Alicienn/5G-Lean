/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.RanAp.X2.Procedures
import FiveGLean.RanAp.X2.Messages

/-!
# X2AP link monitor instance (TS 36.423), including the EN-DC X2 interface

UE association: `a` is the X2AP ID allocated by the (source or master) eNB, `b` the one allocated
by the other node (target eNB or en-gNB).
-/

namespace FiveGLean.RanAp.X2

open FiveGLean.RanAp

/-- The parameters of the generic link monitor for X2AP. -/
def spec : ApSpec where
  procs := procedures
  msgs := messages
  ueIdIEs := ["id-MeNB-UE-X2AP-ID", "id-SgNB-UE-X2AP-ID", "id-Old-eNB-UE-X2AP-ID",
    "id-New-eNB-UE-X2AP-ID", "id-SeNB-UE-X2AP-ID"]
  setupCodes := codesOf procedures ["x2Setup", "endcX2Setup"]
  removalCodes := codesOf procedures ["x2Removal", "endcX2Removal"]
  resetCodes := codesOf procedures ["reset", "endcPartialReset"]
  freeCodes := codesOf procedures ["reset", "errorIndication", "privateMessage"]
  createCodes := codesOf procedures
    ["handoverPreparation", "sgNBAdditionPreparation", "seNBAdditionPreparation",
      "retrieveUEContext"]
  releaseOn := (codesOf procedures ["uEContextRelease", "handoverCancel"]).map (·, .initiating)

/-- The X2AP link monitor. -/
def machine := linkMachine spec

example : spec.setupCodes.length = 2 := by decide
example : spec.removalCodes.length = 2 := by decide
example : spec.resetCodes.length = 2 := by decide
example : spec.createCodes.length = 4 := by decide
example : spec.freeCodes.length = 3 := by decide
example : spec.releaseOn.length = 2 := by decide

end FiveGLean.RanAp.X2
