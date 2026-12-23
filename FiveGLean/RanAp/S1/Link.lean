/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.RanAp.S1.Procedures
import FiveGLean.RanAp.S1.Messages

/-!
# S1AP link monitor instance (TS 36.413)

UE association: `a` is the MME UE S1AP ID, `b` the eNB UE S1AP ID.
-/

namespace FiveGLean.RanAp.S1

open FiveGLean.RanAp

/-- The parameters of the generic link monitor for S1AP. -/
def spec : ApSpec where
  procs := procedures
  msgs := messages
  ueIdIEs := ["id-MME-UE-S1AP-ID", "id-eNB-UE-S1AP-ID", "id-UE-S1AP-IDs",
    "id-SourceMME-UE-S1AP-ID"]
  setupCodes := codesOf procedures ["s1Setup"]
  removalCodes := codesOf procedures ["s1Removal"]
  resetCodes := codesOf procedures ["reset"]
  freeCodes := codesOf procedures ["reset", "errorIndication", "privateMessage"]
  createCodes := codesOf procedures
    ["initialUEMessage", "initialContextSetup", "handoverResourceAllocation", "pathSwitchRequest",
      "downlinkNASTransport", "uERadioCapabilityMatch", "connectionEstablishmentIndication",
      "traceStart", "uEContextResume"]
  releaseOn := (codesOf procedures ["uEContextRelease"]).map (·, .successful) ++
    (codesOf procedures ["handoverResourceAllocation"]).map (·, .unsuccessful)

/-- The S1AP link monitor. -/
def machine := linkMachine spec

example : spec.setupCodes.length = 1 := by decide
example : spec.removalCodes.length = 1 := by decide
example : spec.resetCodes.length = 1 := by decide
example : spec.createCodes.length = 9 := by decide
example : spec.freeCodes.length = 3 := by decide
example : spec.releaseOn.length = 2 := by decide

end FiveGLean.RanAp.S1
