/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 9.1.1 to 9.1.4: UE measurement capabilities

The minimum numbers of carriers a UE monitors in each operation mode, the rules that count a
layer only once and the reporting criteria.
-/

namespace FiveGLean.TS38133.MeasurementCapability

/-! ## General -/

@[req "REQ-38133-9.1.1-001"]
def ranMayUseMeasurements : Bool := true

@[req "REQ-38133-9.1.1-002"]
def measuresUnderIdc (idcProvided clause9Met : Bool) : Bool := !idcProvided || clause9Met

/-- One measurement of the configured type of detected cells on all layers. -/
@[req "REQ-38133-9.1.3.1-001" "REQ-38133-9.1.3.1-002" "REQ-38133-9.1.3C-001"]
def measurementsPerCell (carriersConfigured : Bool) : Nat := if carriersConfigured then 1 else 0

/-- The same rule for the configurations of the other cell groups. -/
@[req "REQ-38133-9.1.3.1-003" "REQ-38133-9.1.3.1-004"]
def measurementsPerCellOtherGroup (carriersConfigured : Bool) : Nat :=
  measurementsPerCell carriersConfigured

/-- Higher layer (LPP) RSTD carriers and the other kinds of carrier layer. -/
inductive Layer where
  | nrSsbInterFreqPCell
  | nrAllInterFreqPCell
  | nrSsbInterFreqPSCell
  | nrAllInterFreqPSCell
  | nrInterFreqCcaPCell
  | nrInterFreqCcaPSCell
  | nrSsbInterRatPCell
  | nrInterRatPCell
  | eutraTddInterRat
  | eutraFddInterRat
  | eutraTddInterFreq
  | eutraFddInterFreq
  | utraFdd
  | utraTdd
  | gsm
  | rstdFdd
  | rstdTdd
  | sanCarriers
  | sanAndTnCarriers
  deriving DecidableEq

/-! ## EN-DC (clause 9.1.3.2) -/

open Layer in
@[req "REQ-38133-9.1.3.2-001" "REQ-38133-9.1.3.2-002" "REQ-38133-9.1.3.2-003"
  "REQ-38133-9.1.3.2-004"]
def endcNr : List (Layer × Nat) :=
  [(nrSsbInterFreqPSCell, 7), (nrAllInterFreqPSCell, 8), (nrSsbInterRatPCell, 7)]

open Layer in
@[req "REQ-38133-9.1.3.2-005" "REQ-38133-9.1.3.2-006" "REQ-38133-9.1.3.2-007"
  "REQ-38133-9.1.3.2-008"]
def endcLegacy : List (Layer × Nat) :=
  [(eutraTddInterFreq, 6), (eutraFddInterFreq, 6), (utraFdd, 3), (utraTdd, 3)]

/-- 32 GSM carriers make one GSM layer. -/
@[req "REQ-38133-9.1.3.2-009" "REQ-38133-9.1.3.2-010" "REQ-38133-9.1.3.2-011"]
def endcGsmAndRstd : List (Layer × Nat) := [(.gsm, 32), (.rstdFdd, 1), (.rstdTdd, 1)]

def gsmLayers (carriers : Nat) : Nat := (carriers + 31) / 32

@[req "REQ-38133-9.1.3.2-012"]
def endcTotalOk (layers : Nat) : Bool := decide (13 ≤ layers)

@[req "REQ-38133-9.1.3.2-013"]
def endcNrTotalMin (csiRsL3 : Bool) : Nat := 7 + if csiRsL3 then 1 else 0

/-! ## Standalone NR, NE-DC and NR-DC -/

open Layer in
@[req "REQ-38133-9.1.3.2-015" "REQ-38133-9.1.3.2-016" "REQ-38133-9.1.3.2-017"
  "REQ-38133-9.1.3.2-018"]
def saNr : List (Layer × Nat) :=
  [(nrSsbInterFreqPCell, 7), (nrAllInterFreqPCell, 8), (eutraTddInterRat, 7)]

open Layer in
@[req "REQ-38133-9.1.3.2-019" "REQ-38133-9.1.3.2-020" "REQ-38133-9.1.3.2-021"
  "REQ-38133-9.1.3.2-022"]
def saLegacy : List (Layer × Nat) :=
  [(eutraFddInterRat, 7), (utraFdd, 3), (rstdFdd, 1), (rstdTdd, 1)]

@[req "REQ-38133-9.1.3.2-023" "REQ-38133-9.1.3.2-034" "REQ-38133-9.1.3.2-046"]
def nrTotalOk (layers : Nat) : Bool := decide (13 ≤ layers)

open Layer in
@[req "REQ-38133-9.1.3.2-024" "REQ-38133-9.1.3.2-025" "REQ-38133-9.1.3.2-026"
  "REQ-38133-9.1.3.2-027"]
def nedcNr : List (Layer × Nat) :=
  [(nrSsbInterFreqPCell, 7), (nrAllInterFreqPCell, 8), (eutraTddInterRat, 6)]

open Layer in
@[req "REQ-38133-9.1.3.2-028" "REQ-38133-9.1.3.2-029" "REQ-38133-9.1.3.2-030"
  "REQ-38133-9.1.3.2-031"]
def nedcLegacy : List (Layer × Nat) :=
  [(eutraFddInterRat, 6), (eutraTddInterFreq, 6), (eutraFddInterFreq, 6), (utraFdd, 3)]

@[req "REQ-38133-9.1.3.2-032" "REQ-38133-9.1.3.2-033"]
def nedcRstd : List (Layer × Nat) := [(.rstdFdd, 1), (.rstdTdd, 1)]

/-- At least 6 E-UTRA layers, excluding serving carriers, in NE-DC. -/
@[req "REQ-38133-9.1.3.2-035"]
def nedcEutraTotalOk (layers : Nat) : Bool := decide (6 ≤ layers)

open Layer in
@[req "REQ-38133-9.1.3.2-036" "REQ-38133-9.1.3.2-037" "REQ-38133-9.1.3.2-038"
  "REQ-38133-9.1.3.2-039"]
def nrdcNr : List (Layer × Nat) :=
  [(nrSsbInterFreqPCell, 7), (nrAllInterFreqPCell, 8), (nrSsbInterFreqPSCell, 7)]

open Layer in
@[req "REQ-38133-9.1.3.2-040" "REQ-38133-9.1.3.2-041" "REQ-38133-9.1.3.2-042"
  "REQ-38133-9.1.3.2-043"]
def nrdcMore : List (Layer × Nat) :=
  [(nrAllInterFreqPSCell, 8), (eutraTddInterRat, 7), (eutraFddInterRat, 7), (utraFdd, 3)]

@[req "REQ-38133-9.1.3.2-044" "REQ-38133-9.1.3.2-045"]
def nrdcRstd : List (Layer × Nat) := [(.rstdFdd, 1), (.rstdTdd, 1)]

@[req "REQ-38133-9.1.3.2-047"]
def nrdcNrTotalMin (csiRsL3 : Bool) : Nat := 7 + if csiRsL3 then 1 else 0

/-! ## Counting a layer once -/

/-- A layer configured by both cell groups counts once only if frame and slot boundaries are
aligned and the layer parameters do not differ. -/
@[req "REQ-38133-9.1.3.2-014" "REQ-38133-9.1.3.2-048" "REQ-38133-9.1.3A.2-011"]
def countsOnce (sameFrequency aligned differingParameters : Bool) : Bool :=
  sameFrequency && aligned && !differingParameters

/-! ## Operation with CCA (clause 9.1.3A.2) -/

open Layer in
@[req "REQ-38133-9.1.3A.2-001" "REQ-38133-9.1.3A.2-002" "REQ-38133-9.1.3A.2-003"
  "REQ-38133-9.1.3A.2-004"]
def endcCcaNr : List (Layer × Nat) :=
  [(nrInterFreqCcaPSCell, 7), (nrInterRatPCell, 7), (eutraTddInterFreq, 6)]

open Layer in
@[req "REQ-38133-9.1.3A.2-005" "REQ-38133-9.1.3A.2-006" "REQ-38133-9.1.3A.2-007"
  "REQ-38133-9.1.3A.2-008"]
def endcCcaLegacy : List (Layer × Nat) :=
  [(eutraFddInterFreq, 6), (utraFdd, 3), (utraTdd, 3), (gsm, 32)]

@[req "REQ-38133-9.1.3A.2-009" "REQ-38133-9.1.3A.2-016"]
def ccaTotalOk (layers : Nat) : Bool := decide (13 ≤ layers)

@[req "REQ-38133-9.1.3A.2-010"]
def endcCcaNrTotalOk (layers : Nat) : Bool := decide (7 ≤ layers)

open Layer in
@[req "REQ-38133-9.1.3A.2-012" "REQ-38133-9.1.3A.2-013" "REQ-38133-9.1.3A.2-014"
  "REQ-38133-9.1.3A.2-015"]
def saCcaNr : List (Layer × Nat) :=
  [(nrInterFreqCcaPCell, 7), (eutraTddInterRat, 7), (eutraFddInterRat, 7)]

/-! ## Satellite access (clause 9.1.3C) -/

@[req "REQ-38133-9.1.3C-002" "REQ-38133-9.1.3C-003" "REQ-38133-9.1.3C-004"]
def sanMinima : List (Layer × Nat) := [(.sanCarriers, 3), (.sanAndTnCarriers, 7)]

/-- The total of SAN and TN carriers does not apply to VSAT UE. -/
@[req "REQ-38133-9.1.3C-005"]
def sanTnTotalApplies (vsat : Bool) : Bool := !vsat

/-- The number of effective layers for satellite access is left for further study. -/
@[req "REQ-38133-9.1.3C-006"]
def sanEffectiveLayers : Option Nat := none

/-! ## Reporting criteria (clause 9.1.4) -/

@[req "REQ-38133-9.1.4.1-001"]
def otherRequirementsMet (configuredCriteria limit : Nat) : Bool := decide (configuredCriteria ≤ limit)

@[req "REQ-38133-9.1.4.1-002"]
def limitsParallelCriteria : Bool := true

/-- Per category up to `Ecat` criteria in parallel, and at most the stated total over the
intra-frequency, inter-frequency and inter-RAT categories. -/
@[req "REQ-38133-9.1.4.2-001"]
def categoryOk (tracked eCat : Nat) : Bool := decide (tracked ≤ eCat)

@[req "REQ-38133-9.1.4.2-002"]
def withinTotal (trackedPerCategory : List Nat) (total : Nat) : Bool :=
  decide (trackedPerCategory.sum ≤ total)

example : gsmLayers 32 = 1 := by decide
example : gsmLayers 33 = 2 := by decide
example : endcNrTotalMin true = 8 := by decide

end FiveGLean.TS38133.MeasurementCapability
