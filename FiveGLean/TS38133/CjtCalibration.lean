/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.16: CJT calibration measurements

Delay and frequency offset measurements between TRPs for coherent joint transmission.
-/

namespace FiveGLean.TS38133.CjtCalibration

@[req "REQ-38133-9.16.1-001"]
def measuresCjt (quantity : String) : Bool := quantity = "cjtc-Dd" || quantity = "cjtc-F"

@[req "REQ-38133-9.16.1-002"]
def measuresAll (indicated measured : List Nat) : Bool := indicated.all fun r => measured.contains r

@[req "REQ-38133-9.16.1-003"]
def resourceSetsOk (nTrp : Nat) (allTrsInfo : Bool) : Bool :=
  decide (2 ≤ nTrp ∧ nTrp ≤ 4) && allTrsInfo

@[req "REQ-38133-9.16.1-004"]
def sendsAperiodicCsiReport (forActiveBwp : Bool) : Bool := forActiveBwp

@[req "REQ-38133-9.16.2-001" "REQ-38133-9.16.2-002"
  "REQ-38133-9.16.2-003"]
def measurable (sideConditions esIotAtLeastLevel : Bool) : Bool := sideConditions && esIotAtLeastLevel

@[req "REQ-38133-9.16.3-001"]
def sendsReport (forActiveBwp : Bool) : Bool := forActiveBwp

@[req "REQ-38133-9.16.3-002"]
def reportValueValid (n value : Nat) : Bool := decide (value < 2 ^ n)

@[req "REQ-38133-9.16.3.1-001"]
def accuracyClause : String := "10"

@[req "REQ-38133-9.16.3.1-002"]
def sendsAperiodic (dciTrigger : Bool) : Bool := dciTrigger

@[req "REQ-38133-9.16.4.1-001"]
def reportsMisalignment (configuredCsiRs : Bool) : Bool := configuredCsiRs

@[req "REQ-38133-9.16.5.1-001" "REQ-38133-9.16.5.1-002"
  "REQ-38133-9.16.5.1-003" "REQ-38133-9.16.5.1-004"]
def fr1Unrestricted (sameScs diffNumerology : Bool) : Bool := sameScs || diffNumerology

end FiveGLean.TS38133.CjtCalibration
