/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 9.10 and 9.10D: CSI-RS based measurements for L3 mobility

Side conditions, UE capability minima, reporting rules and identification delays, for
ordinary and air-to-ground (9.10D) UEs. Times are in milliseconds.
-/

namespace FiveGLean.TS38133.CsiRsMobility

/-! ## Intra-frequency measurements without gaps (9.10.2, 9.10D.2) -/

@[req "REQ-38133-9.10.2.1-001" "REQ-38133-9.10D.2.1-001"]
def measuresWhenCarrierGiven (carrierFromSpCell : Bool) : Bool := carrierFromSpCell

@[req "REQ-38133-9.10.2.1-002" "REQ-38133-9.10D.2.1-002"]
def restrictionClause (atg : Bool) : String :=
  if atg then "9.10D.2.6" else "9.10.2.6"

/-- Side conditions of one relevant SSB of a cell or of one CSI-RS resource. -/
structure Conditions where
  rsrp : Bool
  rsrq : Bool
  sinr : Bool
  powerAndEsIot : Bool

@[req "REQ-38133-9.10.2.2-001" "REQ-38133-9.10.2.2-002"
  "REQ-38133-9.10.2.2-003" "REQ-38133-9.10.2.2-004"]
def cellDetectable (ssbs : List Conditions) : Bool :=
  ssbs.all fun c => c.rsrp && c.rsrq && c.sinr && c.powerAndEsIot

@[req "REQ-38133-9.10.2.2-005" "REQ-38133-9.10.2.2-006"
  "REQ-38133-9.10.2.2-007" "REQ-38133-9.10.2.2-008"]
def resourceMeasurable (resources : List Conditions) : Bool :=
  resources.all fun c => c.rsrp && c.rsrq && c.sinr && c.powerAndEsIot

@[req "REQ-38133-9.10.2.2-009" "REQ-38133-9.10.2.2-010"]
def oneResourceMeasurable (c : Conditions) : Bool := resourceMeasurable [c]

@[req "REQ-38133-9.10D.2.2-001" "REQ-38133-9.10D.2.2-002"
  "REQ-38133-9.10D.2.2-003" "REQ-38133-9.10D.2.2-004"]
def atgCellDetectable (ssbs : List Conditions) : Bool := cellDetectable ssbs

@[req "REQ-38133-9.10D.2.2-005" "REQ-38133-9.10D.2.2-006"
  "REQ-38133-9.10D.2.2-007" "REQ-38133-9.10D.2.2-008"]
def atgResourceMeasurable (resources : List Conditions) : Bool := resourceMeasurable resources

@[req "REQ-38133-9.10D.2.2-009" "REQ-38133-9.10D.2.2-010"]
def atgOneResourceMeasurable (c : Conditions) : Bool := oneResourceMeasurable c

/-- At least 32 CSI-RSs per layer period, and only cells also monitored on the associated SSB
layer. -/

@[req "REQ-38133-9.10.2.3.1-001" "REQ-38133-9.10.2.3.1-002"
  "REQ-38133-9.10.2.3.1-003" "REQ-38133-9.10D.2.3.1-001"]
def intraCapability (csiRsCount : Nat) (csiRsCells ssbCells : List Nat) : Bool :=
  decide (32 ≤ csiRsCount) && csiRsCells.all fun c => ssbCells.contains c

@[req "REQ-38133-9.10D.2.3.1-002" "REQ-38133-9.10D.2.3.1-003"]
def atgIntraCapability (csiRsCount : Nat) (csiRsCells ssbCells : List Nat) : Bool :=
  intraCapability csiRsCount csiRsCells ssbCells

/-- The component carriers of a band that may carry the single FR2 CSI-RS layer. -/
structure Carrier where
  isPcc : Bool
  isPscc : Bool
  csiRsrpReporting : Bool

@[req "REQ-38133-9.10.2.3.2-001" "REQ-38133-9.10.2.3.2-002"
  "REQ-38133-9.10.2.3.2-003" "REQ-38133-9.10.2.3.2-004"]
def fr2LayerCapability (csiRsCount : Nat) (csiRsCells ssbCells : List Nat) : Bool :=
  intraCapability csiRsCount csiRsCells ssbCells

@[req "REQ-38133-9.10.2.3.2-005" "REQ-38133-9.10.2.3.2-006"
  "REQ-38133-9.10.2.3.2-007"]
def singleLayerCarrier (carriers : List Carrier) : Option Carrier :=
  match carriers.find? (fun c => c.isPcc), carriers.find? (fun c => c.isPscc) with
  | some c, _ => some c
  | none, some c => some c
  | none, none =>
    match carriers.find? (fun c => c.csiRsrpReporting) with
    | some c => some c
    | none => carriers.head?

@[req "REQ-38133-9.10.2.3.2-008"]
def otherLayerServingCsiRsOk (count : Nat) : Bool := decide (2 ≤ count)

@[req "REQ-38133-9.10.2.4.1-001" "REQ-38133-9.10.2.4.2-001"
  "REQ-38133-9.10.2.4.3-001"]
def intraAccuracyClauses : List String :=
  ["10.1.2.3", "10.1.3.3", "10.1.7.2", "10.1.8.2", "10.1.12.2", "10.1.13.2"]

@[req "REQ-38133-9.10D.2.4.1-001" "REQ-38133-9.10D.2.4.2-001"
  "REQ-38133-9.10D.2.4.3-001"]
def atgIntraAccuracyClauses : List String := ["10.1.2.3", "10.1.7.2", "10.1.12.2"]

@[req "REQ-38133-9.10.2.4.2-002" "REQ-38133-9.10D.2.4.2-002"]
def firstReportClause (atg : Bool) : String :=
  if atg then "9.10D.2.4.3" else "9.10.2.4.3"

@[req "REQ-38133-9.10.2.4.3-002" "REQ-38133-9.10D.2.4.3-002"
  "REQ-38133-9.10.3.4.3-002" "REQ-38133-9.10D.3.4.3-002"]
def sendsEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.10.2.4.3-003" "REQ-38133-9.10D.2.4.3-003"]
def eventDelayOk (delayMs measurementPeriodMs : Nat) : Bool := decide (delayMs < measurementPeriodMs)

@[req "REQ-38133-9.10.2.5-001" "REQ-38133-9.10D.2.5-001"]
def intraIdentifyDelayMs (pssSssMs sfnMs measurementMs : Nat) : Nat :=
  pssSssMs + sfnMs + measurementMs

/-! ## Inter-frequency measurements with gaps (9.10.3, 9.10D.3) -/

@[req "REQ-38133-9.10.3.1-001" "REQ-38133-9.10D.3.1-001"]
def identifiesInterCells (mobilityConfigured associatedSsbConfigured : Bool) : Bool :=
  mobilityConfigured && associatedSsbConfigured

@[req "REQ-38133-9.10.3.1-002"]
def appliesWithConcurrentGaps (gapAssociatedToLayer : Bool) : Bool := gapAssociatedToLayer

@[req "REQ-38133-9.10.3.2-001" "REQ-38133-9.10.3.2-002"
  "REQ-38133-9.10.3.2-003" "REQ-38133-9.10.3.2-004"]
def interCellDetectable (ssbs : List Conditions) : Bool := cellDetectable ssbs

@[req "REQ-38133-9.10.3.2-005" "REQ-38133-9.10.3.2-006"
  "REQ-38133-9.10.3.2-007" "REQ-38133-9.10.3.2-008"]
def interResourceMeasurable (resources : List Conditions) : Bool := resourceMeasurable resources

@[req "REQ-38133-9.10.3.2-009" "REQ-38133-9.10.3.2-010"]
def interOneResourceMeasurable (c : Conditions) : Bool := resourceMeasurable [c]

@[req "REQ-38133-9.10D.3.2-001" "REQ-38133-9.10D.3.2-002"
  "REQ-38133-9.10D.3.2-003" "REQ-38133-9.10D.3.2-004"]
def atgInterCellDetectable (ssbs : List Conditions) : Bool := cellDetectable ssbs

@[req "REQ-38133-9.10D.3.2-005" "REQ-38133-9.10D.3.2-006"
  "REQ-38133-9.10D.3.2-007" "REQ-38133-9.10D.3.2-008"]
def atgInterResourceMeasurable (resources : List Conditions) : Bool :=
  resourceMeasurable resources

@[req "REQ-38133-9.10D.3.2-009" "REQ-38133-9.10D.3.2-010"]
def atgInterOneResourceMeasurable (c : Conditions) : Bool := resourceMeasurable [c]

@[req "REQ-38133-9.10.3.3.1-001" "REQ-38133-9.10.3.3.1-002"
  "REQ-38133-9.10.3.3.1-003" "REQ-38133-9.10D.3.3.1-001"]
def fr1InterCapability (csiRsCount : Nat) (csiRsCells ssbCells : List Nat) : Bool :=
  decide (14 ≤ csiRsCount) && csiRsCells.all fun c => ssbCells.contains c

@[req "REQ-38133-9.10D.3.3.1-002" "REQ-38133-9.10D.3.3.1-003"]
def atgInterCapability (csiRsCount : Nat) (csiRsCells ssbCells : List Nat) : Bool :=
  fr1InterCapability csiRsCount csiRsCells ssbCells

@[req "REQ-38133-9.10.3.3.2-001" "REQ-38133-9.10.3.3.2-002"
  "REQ-38133-9.10.3.3.2-003"]
def fr2InterCapability (csiRsCount : Nat) (csiRsCells ssbCells : List Nat) : Bool :=
  decide (24 ≤ csiRsCount) && csiRsCells.all fun c => ssbCells.contains c

@[req "REQ-38133-9.10.3.4.1-001" "REQ-38133-9.10.3.4.2-001"
  "REQ-38133-9.10.3.4.3-001"]
def interAccuracyClauses : List String :=
  ["10.1.4.2", "10.1.5.2", "10.1.9.2", "10.1.10.2", "10.1.14.2", "10.1.15.2"]

@[req "REQ-38133-9.10D.3.4.1-001" "REQ-38133-9.10D.3.4.2-001"
  "REQ-38133-9.10D.3.4.3-001"]
def atgInterAccuracyClauses : List String := ["10.1.4.2", "10.1.9.2", "10.1.14.2"]

@[req "REQ-38133-9.10.3.4.2-002" "REQ-38133-9.10D.3.4.2-002"]
def interFirstReportClause (atg : Bool) : String :=
  if atg then "9.10D.3.4.3" else "9.10.3.4.3"

@[req "REQ-38133-9.10.3.4.3-003" "REQ-38133-9.10D.3.4.3-003"]
def interEventDelayOk (delayMs measurementDelayMs : Nat) : Bool := decide (delayMs ≤ measurementDelayMs)

@[req "REQ-38133-9.10.3.5-001" "REQ-38133-9.10D.3.5-001"]
def interIdentifyDelayMs (pssSssMs measurementMs sfnMs : Nat) : Nat :=
  pssSssMs + measurementMs + sfnMs

end FiveGLean.TS38133.CsiRsMobility
