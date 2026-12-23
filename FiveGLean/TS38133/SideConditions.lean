/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 annex B: conditions for requirements applicability

The side condition tables carry no requirement sentence and are cited by number.
-/

namespace FiveGLean.TS38133.SideConditions

/-! ## Side conditions of idle mode measurements (B.1) -/

@[req "REQ-38133-B.1.1-001" "REQ-38133-B.1.1-002"]
def b1ConditionsClause : String := "4"

/-- Inter-frequency cells use the conditions of the intra-frequency table. -/

@[req "REQ-38133-B.1.3-001" "REQ-38133-B.1.3-002"
  "REQ-38133-B.1.3A-001"]
def interFrequencyTable (fr2 cca : Bool) : String :=
  if cca then "B.1.2A-1" else if fr2 then "B.1.2-2" else "B.1.2-1"

@[req "REQ-38133-B.1.5-001" "REQ-38133-B.1.5-002"]
def redCapInterFrequencyTables (fr2 : Bool) : List String :=
  if fr2 then ["B.1.4-3"] else ["B.1.4-1", "B.1.4-2"]

@[req "REQ-38133-B.1.7-001"]
def satelliteInterFrequencyTable : String := "B.1.6-1"

/-! ## Side conditions of connected mode measurements (B.2) -/

@[req "REQ-38133-B.2.1.1-001" "REQ-38133-B.2.1.1-002"
  "REQ-38133-B.2.1.1-003" "REQ-38133-B.2.1.1-004"]
def b2ConditionClauses (performance : Bool) : String := if performance then "10" else "9"

/-- The antenna gain in a direction of the spherical coverage may be below the gain at the beam
peak by up to the difference between the EIS spherical coverage and the reference sensitivity. -/

@[req "REQ-38133-B.2.1.5.1-001" "REQ-38133-B.2.1.6.1-001"]
def gainRangeDb (eisSphericalDbm refSensDbm : Int) : Int := eisSphericalDbm - refSensDbm

@[req "REQ-38133-B.2.1.5.2-001"]
def gainMayDiffer (gainByFrequency : Nat → Int) (f1 f2 : Nat) : Prop :=
  gainByFrequency f1 ≠ gainByFrequency f2

/-- The best direction of a rough beam need not be the fine beam peak: the rough gain at the fine
peak is at most the best rough gain. -/

@[req "REQ-38133-B.2.1.5.3-001" "REQ-38133-B.2.1.5.3-002"]
def roughGainAtFinePeakBelowMax (roughGains : List Int) (finePeak : Nat) : Bool :=
  decide ((roughGains[finePeak]?).getD 0 ≤ roughGains.foldl max ((roughGains[finePeak]?).getD 0))

@[req "REQ-38133-B.2.17-001" "REQ-38133-B.2.18-001"]
def minimumSsbRpClause : String := "B.2.1.7"

/-! ## Relaxation of side conditions under carrier aggregation and SUL (B.3) -/

@[req "REQ-38133-B.3.2.1-001" "REQ-38133-B.3.2.1-002"
  "REQ-38133-B.3.2.2.1-001" "REQ-38133-B.3.2.2.1-002"]
def relaxedByDeltaRib (sideConditionDbm : Int) (deltaRibDb : Nat) : Int :=
  sideConditionDbm + deltaRibDb

@[req "REQ-38133-B.3.4.1-001"]
def sulRelaxedByDeltaRib (sideConditionDbm : Int) (deltaRibDb : Nat) : Int :=
  relaxedByDeltaRib sideConditionDbm deltaRibDb

@[req "REQ-38133-B.3.2.4.1-001" "REQ-38133-B.3.2.4.2-001"]
def fr2IntraBandRelaxed (sideConditionDbm : Int) (deltaRibDb : Nat) : Int :=
  relaxedByDeltaRib sideConditionDbm deltaRibDb

/-- `Δ = L2 - L1`, the difference of the reference sensitivity levels. -/

@[req "REQ-38133-B.3.2.2.2-001" "REQ-38133-B.3.2.2.3-001"
  "REQ-38133-B.3.4.2.1-001"]
def relaxedByRefSensDifference (sideConditionDbm l1Dbm l2Dbm : Int) : Int :=
  sideConditionDbm + (l2Dbm - l1Dbm)

/-- When the specific relaxation applies, the general one of B.3.2.1 (B.3.4.1 for SUL) is not
added on top of it. -/

@[req "REQ-38133-B.3.2.2.1-003" "REQ-38133-B.3.2.2.2-002"
  "REQ-38133-B.3.2.2.3-002" "REQ-38133-B.3.4.2.1-002"]
def relaxationDb (specific : Option Int) (general : Int) : Int := specific.getD general

/-! ## Test conditions for satellite access (B.5) -/

@[req "REQ-38133-B.5-001"]
def locationProvidedByAtCommand : Bool := true

@[req "REQ-38133-B.5-002"]
def elevationOk (elevationsDeg : List Nat) : Bool := elevationsDeg.all fun e => decide (30 ≤ e)

end FiveGLean.TS38133.SideConditions
