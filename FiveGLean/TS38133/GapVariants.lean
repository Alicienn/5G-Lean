/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.GapConfiguration
import FiveGLean.TS38133.MeasurementCapability

/-!
# TS 38.133 clauses 9.1A, 9.1C, 9.1D and 9.1E: measurement gaps in the CCA, satellite and
other variants

The rules of clause 9.1 restated for operation with shared spectrum (9.1A), satellite access
(9.1C and 9.1E) and the variant of clause 9.1D.
-/

namespace FiveGLean.TS38133.GapVariants

open GapConfiguration MeasurementCapability

@[req "REQ-38133-9.1A.1-001" "REQ-38133-9.1C.1-001" "REQ-38133-9.1D.1-001"
  "REQ-38133-9.1E.1-001"]
def ranMayUse : Bool := ranMayUseMeasurements

@[req "REQ-38133-9.1A.2-001" "REQ-38133-9.1C.2-001" "REQ-38133-9.1D.2-001"]
def variantSupportsPattern (relevant supported : Bool) : Bool := supportsPattern relevant supported

@[req "REQ-38133-9.1A.2-002" "REQ-38133-9.1C.2-002" "REQ-38133-9.1D.2-002"]
def variantGapStart (latestBeforeGapUs : List Nat) : Nat := gapStartReference latestBeforeGapUs

/-! ## Operation with CCA (clause 9.1A) -/

/-- The other side includes SSB based inter-frequency and inter-RAT E-UTRAN carriers. -/
@[req "REQ-38133-9.1A.2.1-001" "REQ-38133-9.1A.2.1-002"]
def ccaSharing (n : Needs) : Bool := n.intraSide && (n.interSide || n.interRatEutra)

@[req "REQ-38133-9.1A.2.1-003"]
def ccaFr2Sharing (n : Needs) : Bool := n.intraSide && n.interSide

@[req "REQ-38133-9.1A.2.1-004"]
def ccaScalingClause : String := "9.1A.5.2.1"

@[req "REQ-38133-9.1A.3.1-001"]
def ccaMeasurementsPerCell (configured : Bool) : Nat := measurementsPerCell configured

open Layer in
@[req "REQ-38133-9.1A.3.2-001" "REQ-38133-9.1A.3.2-002" "REQ-38133-9.1A.3.2-003"
  "REQ-38133-9.1A.3.2-004"]
def ccaSaMinima : List (Layer × Nat) :=
  [(nrSsbInterFreqPCell, 6), (eutraTddInterRat, 6), (eutraFddInterRat, 6)]

@[req "REQ-38133-9.1A.3.2-005"]
def ccaSaTotalOk (layers : Nat) : Bool := decide (10 ≤ layers)

@[req "REQ-38133-9.1A.4.1-001" "REQ-38133-9.1D.8.1-001"]
def variantOtherRequirementsMet (configured limit : Nat) : Bool :=
  otherRequirementsMet configured limit

@[req "REQ-38133-9.1A.4.1-002" "REQ-38133-9.1D.8.1-002"]
def variantLimitsCriteria : Bool := limitsParallelCriteria

@[req "REQ-38133-9.1A.4.2-001" "REQ-38133-9.1D.8.2-001"]
def variantCategoryOk (tracked eCat : Nat) : Bool := categoryOk tracked eCat

@[req "REQ-38133-9.1A.4.2-002" "REQ-38133-9.1D.8.2-002"]
def variantWithinTotal (tracked : List Nat) (total : Nat) : Bool := withinTotal tracked total

/-- The longer period applies when the SSB type or the frequency relation changes by a BWP
switch. -/
@[req "REQ-38133-9.1A.6-001" "REQ-38133-9.1A.6-003"]
def ccaIdentificationPeriod (first second : Nat) : Nat := transitionPeriod first second

@[req "REQ-38133-9.1A.6-002" "REQ-38133-9.1A.6-004"]
def ccaMeasurementPeriod (first second : Nat) : Nat := transitionPeriod first second

/-! ## Satellite access (clauses 9.1C and 9.1E) -/

@[req "REQ-38133-9.1C.8.3-001"]
def sanCollisionsMayOccur (sameFr : Bool) : Bool := collisionsMayOccur sameFr

/-- Not fully overlapping gaps follow priority; fully overlapping 160 ms gaps leave the
choice of occasion to the UE. -/
inductive Kept where
  | priority (gap : Nat)
  | ueChoice

@[req "REQ-38133-9.1C.8.3-002" "REQ-38133-9.1C.8.3-004"]
def sanCollision (fullyOverlapping : Bool) (mgrpMs p1 p2 : Nat) : Kept :=
  if fullyOverlapping && mgrpMs == 160 then .ueChoice else .priority (keptByPriority p1 p2)

@[req "REQ-38133-9.1C.8.3-003"]
def sanUsableSlot (interrupted : Bool) : Bool := usableSlot interrupted

@[req "REQ-38133-9.1C.9.2-001"]
def smtcGapCollisionPossible (overlaps : Bool) : Bool := overlaps

@[req "REQ-38133-9.1C.9.3-001"]
def smtcSmtcCollisionPossible (overlaps : Bool) : Bool := overlaps

@[req "REQ-38133-9.1E.2-001" "REQ-38133-9.1E.8.2-001" "REQ-38133-9.1E.8.3-001"
  "REQ-38133-9.1E.8.4-001"]
def inheritedClauses : List String := ["9.1C.2", "9.1C.8.2", "9.1C.8.3", "9.1C.8.4"]

@[req "REQ-38133-9.1E.9.2-001" "REQ-38133-9.1E.9.3-001"]
def inheritedSmtcClause : String := "9.1C.9.2"

/-! ## Clause 9.1D -/

@[req "REQ-38133-9.1D.2-003"]
def nineDSharing (n : Needs) : Bool := n.intraSide && n.interSide

@[req "REQ-38133-9.1D.2-004"]
def nineDScalingClause : String := "9.1D.5.2.2"

@[req "REQ-38133-9.1D.3.1-001"]
def nineDMeasurementsPerCell (configured : Bool) : Nat := measurementsPerCell configured

open Layer in
@[req "REQ-38133-9.1D.3.2-001" "REQ-38133-9.1D.3.2-002" "REQ-38133-9.1D.3.2-003"]
def nineDMinima : List (Layer × Nat) := [(nrSsbInterFreqPCell, 7), (nrAllInterFreqPCell, 8)]

@[req "REQ-38133-9.1D.5.1-001" "REQ-38133-9.1D.5.2-001"]
def nineDSsbLayers (mobility csiRsAssociated : Nat) : Nat := ssbLayers mobility csiRsAssociated

@[req "REQ-38133-9.1D.7.3.1-001" "REQ-38133-9.1D.7.3.1-002" "REQ-38133-9.1D.7.3.1-003"
  "REQ-38133-9.1D.7.3.1-004"]
def nineDTriggers : List Trigger := triggers

@[req "REQ-38133-9.1D.7.3.1-005"]
def nineDScellTrigger : Trigger := scellChangeTrigger

@[req "REQ-38133-9.1D.7.3.1-006" "REQ-38133-9.1D.7.3.1-007"]
def nineDPreMgStatus (needsGaps : List Bool) : PreMgStatus := preMgStatus needsGaps

end FiveGLean.TS38133.GapVariants
