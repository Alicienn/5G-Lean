/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 12.12: sidelink carrier aggregation and positioning measurements
-/

namespace FiveGLean.TS38133.SidelinkPositioning

/-! ## SyncRef UE search with carrier aggregation -/

@[req "REQ-38133-12.12-001"]
def syncRefDetectedInTime (delayMs detectMs : Nat) : Bool := decide (delayMs ≤ detectMs)

@[req "REQ-38133-12.12-003"]
def lostReferenceDetectMs (carriers detectMs : Nat) : Nat := carriers * detectMs

@[req "REQ-38133-12.12-002" "REQ-38133-12.12-004"]
def psbchCapability (identified : Nat) : Bool := decide (3 ≤ identified)

@[req "REQ-38133-12.12-004"]
def carrierAggregationPeriodMs (carriers measureMs : Nat) : Nat := carriers * measureMs

@[req "REQ-38133-12.12-006" "REQ-38133-12.12-007"]
def receptionDropsOk (perOccasion : List Nat) (dropped total : Nat) : Bool :=
  (perOccasion.all fun d => decide (d ≤ 2)) && decide (dropped * 1000 ≤ total * 3)

/-! ## Sidelink positioning measurements -/

@[req "REQ-38133-12.12-008"]
def mayNeedDiscovery (anchorsKnown : Bool) : Bool := !anchorsKnown

@[req "REQ-38133-12.12-009" "REQ-38133-12.12-017"
  "REQ-38133-12.12-024" "REQ-38133-12.12-031"]
def requirementsApply (requestReceived : Bool) : Bool := requestReceived

@[req "REQ-38133-12.12-042" "REQ-38133-12.12-049"]
def angleAndToaRequirementsApply (requestReceived : Bool) : Bool := requestReceived

inductive Quantity where
  | rstd
  | rsrp
  | rxTx
  | rsrpp
  | aoa
  | rtoa

@[req "REQ-38133-12.12-010" "REQ-38133-12.12-018"
  "REQ-38133-12.12-025" "REQ-38133-12.12-032"]
def mappingClause : Quantity → String
  | .rstd => "10.4A.2.1"
  | .rsrp => "10.4A.3.1"
  | .rxTx => "10.4A.4.1"
  | .rsrpp => "10.4A.5.1"
  | .aoa => "10.4A.6.1"
  | .rtoa => "10.4A.7.1"

@[req "REQ-38133-12.12-043" "REQ-38133-12.12-050"]
def angleAndToaMappingClauses : List String := [mappingClause .aoa, mappingClause .rtoa]

@[req "REQ-38133-12.12-011" "REQ-38133-12.12-019"
  "REQ-38133-12.12-026" "REQ-38133-12.12-033"]
def accuracyClause : Quantity → Option String
  | .rstd => some "10.4A.2.2"
  | .rsrp => some "10.4A.3.2"
  | .rxTx => some "10.4A.4.2"
  | .rsrpp => some "10.4A.5.2"
  | _ => none

@[req "REQ-38133-12.12-012" "REQ-38133-12.12-027"
  "REQ-38133-12.12-044" "REQ-38133-12.12-051"]
def anchorCountOk (anchors capability : Nat) : Bool := decide (anchors ≤ capability)

@[req "REQ-38133-12.12-020" "REQ-38133-12.12-034"]
def powerAnchorCountOk (anchors capability : Nat) : Bool := anchorCountOk anchors capability

@[req "REQ-38133-12.12-013" "REQ-38133-12.12-045"
  "REQ-38133-12.12-052"]
def measuredInPeriod (delayMs totalMs : Nat) : Bool := decide (delayMs ≤ totalMs)

/-- A power measurement uses the period of the mandatory measurement it is configured with. -/

@[req "REQ-38133-12.12-021" "REQ-38133-12.12-035"]
def mandatoryPeriodClause : Quantity → Option String
  | .rstd => some "12A.2.5"
  | .rxTx => some "12A.4.5"
  | .aoa => some "12A.6.5"
  | .rtoa => some "12A.7.5"
  | _ => none

@[req "REQ-38133-12.12-036" "REQ-38133-12.12-037"
  "REQ-38133-12.12-038" "REQ-38133-12.12-039"]
def mandatoryMeasurements : List Quantity := [.rstd, .rxTx, .aoa, .rtoa]

@[req "REQ-38133-12.12-014" "REQ-38133-12.12-022"
  "REQ-38133-12.12-028" "REQ-38133-12.12-040"]
def mayDropSamples (activeSlots maxSlots resourcesPerSlot maxResources : Nat) : Bool :=
  decide (maxSlots < activeSlots) || decide (maxResources < resourcesPerSlot)

@[req "REQ-38133-12.12-046" "REQ-38133-12.12-053"]
def mayDropAngleOrToaSamples (activeSlots maxSlots resourcesPerSlot maxResources : Nat) :
    Bool :=
  mayDropSamples activeSlots maxSlots resourcesPerSlot maxResources

@[req "REQ-38133-12.12-015" "REQ-38133-12.12-023"
  "REQ-38133-12.12-029" "REQ-38133-12.12-041"]
def mayMissWholeMeasurement (samples : Nat) : Bool := samples = 1

@[req "REQ-38133-12.12-047" "REQ-38133-12.12-054"]
def mayMissWholeAngleOrToa (samples : Nat) : Bool := mayMissWholeMeasurement samples

@[req "REQ-38133-12.12-016" "REQ-38133-12.12-030"
  "REQ-38133-12.12-055"]
def restartsOnSyncChange (changed : Bool) : Bool := changed

@[req "REQ-38133-12.12-048"]
def aoaContinuesOnSyncChange : Bool := true

end FiveGLean.TS38133.SidelinkPositioning
