/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 10.2, 10.2A and 10.3: inter-RAT measurement accuracy

E-UTRA accuracy and report mapping are those of TS 36.133, UTRA FDD those of TS 25.133.
-/

namespace FiveGLean.TS38133.InterRatAccuracy

@[req "REQ-38133-10.2.1-001" "REQ-38133-10.2A.1-001"
  "REQ-38133-10.3-001"]
def reportedValueIsPeriodAverage (samples : List Int) : Int := samples.sum / samples.length

@[req "REQ-38133-10.2.1-002" "REQ-38133-10.2.4-002"
  "REQ-38133-10.2A.1-002"]
def interRatGapClause (redCap : Bool) : String := if redCap then "9.1A.2" else "9.1.2"

/-! ## E-UTRA measurement accuracy, taken over from TS 36.133 -/

@[req "REQ-38133-10.2.2-001" "REQ-38133-10.2.6-001"
  "REQ-38133-10.2A.2-001" "REQ-38133-10.2A.2-002"]
def rsrpAccuracyClause : String := "36.133 9.1.3"

@[req "REQ-38133-10.2.2-002" "REQ-38133-10.2.6-002"
  "REQ-38133-10.2A.2-003"]
def rsrpMappingClause : String := "36.133 9.1.4"

@[req "REQ-38133-10.2.3-001" "REQ-38133-10.2.3-002"
  "REQ-38133-10.2.7-001"]
def rsrqAccuracyClause : String := "36.133 9.1.6"

@[req "REQ-38133-10.2A.3-001" "REQ-38133-10.2A.3-002"
  "REQ-38133-10.2A.3-003"]
def redCapRsrqAccuracyClause : String := rsrqAccuracyClause

@[req "REQ-38133-10.2.3-003" "REQ-38133-10.2.7-002"
  "REQ-38133-10.2A.3-004"]
def rsrqMappingClause : String := "36.133 9.1.7"

@[req "REQ-38133-10.2.4-001"]
def rstdAccuracyClause : String := "36.133 9.1.10.2"

@[req "REQ-38133-10.2.5-001" "REQ-38133-10.2A.4-001"]
def rsSinrAccuracyClause : String := "36.133"

@[req "REQ-38133-10.2.5-002" "REQ-38133-10.2A.4-002"]
def rsSinrMappingClause : String := "36.133 9.1.17.1"

/-! ## UTRA FDD measurement accuracy -/

@[req "REQ-38133-10.3.1-001"]
def rscpAccuracyTable : String := "10.3.1-1"

@[req "REQ-38133-10.3.1-002" "REQ-38133-10.3.1-003"]
def detectionConditionClause : String := "9.4.6"

@[req "REQ-38133-10.3.1-004" "REQ-38133-10.3.2-002"]
def gapClause (needsGaps : Bool) : Option String := if needsGaps then some "9.4.6" else none

@[req "REQ-38133-10.3.1-005" "REQ-38133-10.3.2-001"
  "REQ-38133-10.3.2-003"]
def utraSpecification : String := "25.133"

end FiveGLean.TS38133.InterRatAccuracy
