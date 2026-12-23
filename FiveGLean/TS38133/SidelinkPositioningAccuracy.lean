/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 10.4A: sidelink positioning measurement accuracy

The total error bounds of 10.4A.2.2 and 10.4A.4.2 are in `TS38133.MeasurementAccuracy`.
-/

namespace FiveGLean.TS38133.SidelinkPositioningAccuracy

/-! ## Sidelink positioning accuracy and reporting (10.4A) -/

@[req "REQ-38133-10.4A.1-001"]
def receivesSlPrs (monitorsPscch sameSlot : Bool) : Bool := monitorsPscch && sameSlot

@[req "REQ-38133-10.4A.3.1.1-001" "REQ-38133-10.4A.5.1.1-001"]
def signalledRangeOk (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

@[req "REQ-38133-10.4A.5.2.1-001"]
def rsrppRequirementsApply (requestReceived : Bool) : Bool := requestReceived

@[req "REQ-38133-10.4A.6.1.1-001" "REQ-38133-10.4A.6.1.1-002"]
def reportsAngles : List String := ["A-AoA", "Z-AoA"]

end FiveGLean.TS38133.SidelinkPositioningAccuracy
