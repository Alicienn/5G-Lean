/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 11 and 13: NG-RAN side requirements
-/

namespace FiveGLean.TS38133.NetworkRequirements

@[req "REQ-38133-11.1.1.2-001"]
def rstdAccuracyClause : String := "10.1A.16.2"

/-! ## gNB measurements (clause 13) -/

@[req "REQ-38133-13.2.2.2-001" "REQ-38133-13.7.2.2-001"]
def withinSum (errorTc : Int) (x y : Nat) : Bool := decide (errorTc.natAbs ≤ x + y)

structure Conditions where
  awgn : Bool
  withinReferenceSensitivityDirections : Bool

@[req "REQ-38133-13.2.2.2-002" "REQ-38133-13.2.2.2-003"]
def measurementConditionsMet (c : Conditions) : Bool :=
  c.awgn && c.withinReferenceSensitivityDirections

@[req "REQ-38133-13.7.2.2-002" "REQ-38133-13.7.2.2-003"]
def pdcConditionsMet (c : Conditions) : Bool := measurementConditionsMet c

@[req "REQ-38133-13.3.1-001" "REQ-38133-13.6.1-001"]
def signalledRangeOk (signalLo signalHi accLo accHi : Int) : Bool :=
  decide (signalLo ≤ accLo ∧ accHi ≤ signalHi)

end FiveGLean.TS38133.NetworkRequirements
