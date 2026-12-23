/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 4.3, 4.4 and 4.7: MDT logs, idle mode CA/DC measurements, validity

Time stamp drifts are in ms. Clauses 4.3C and 4.3D repeat clause 4.3 for satellite and
air-to-ground access.
-/

namespace FiveGLean.TS38133.IdleMdtCaDc

/-! ## Minimisation of drive tests (clause 4.3) -/

/-- What a UE supporting MDT in idle mode logs and reports. -/
inductive MdtLog | idleMeasurements | connectionEstablishmentFailure | radioLinkOrHandoverFailure
  deriving DecidableEq, Repr

@[req "REQ-38133-4.3.1-001" "REQ-38133-4.3.1-002" "REQ-38133-4.3.1-003"
  "REQ-38133-4.3.1-004"]
def requiredLogs : List MdtLog :=
  [.idleMeasurements, .connectionEstablishmentFailure, .radioLinkOrHandoverFailure]

@[req "REQ-38133-4.3C.1-001" "REQ-38133-4.3C.1-002" "REQ-38133-4.3C.1-003"
  "REQ-38133-4.3C.1-004"]
def requiredLogsNtn : List MdtLog := requiredLogs

/-- The measurement accuracy requirements also apply to values logged for MDT. -/
@[req "REQ-38133-4.3.2-001" "REQ-38133-4.3C.2-001" "REQ-38133-4.3D.2-002"]
def accuracyAppliesToLog (measurementRequirementApplies : Bool) : Bool :=
  measurementRequirementApplies

/-- Drift of the relative time stamp of logged measurements: at most 2 s per hour. -/
def loggedDriftOk (driftMs hours : Nat) : Bool := driftMs ≤ 2000 * hours

@[req "REQ-38133-4.3.3-001" "REQ-38133-4.3C.3-001"]
theorem loggedDriftOk_hour (d : Nat) : loggedDriftOk d 1 = true ↔ d ≤ 2000 := by
  simp [loggedDriftOk]

/-- Failure logs (RRC connection establishment, radio link, handover): at most 0.72 s per hour
and 10 s over 48 hours. -/
def failureDriftOk (driftMs hours : Nat) : Bool :=
  driftMs ≤ 720 * hours && (hours ≤ 48 → decide (driftMs ≤ 10000))

@[req "REQ-38133-4.3.4-002" "REQ-38133-4.3C.4-002" "REQ-38133-4.3.5-002"
  "REQ-38133-4.3C.5-002"]
theorem failureDriftOk_48h (d : Nat) (h : failureDriftOk d 48 = true) : d ≤ 10000 := by
  simp [failureDriftOk] at h
  omega

/-- The failure logs are reported meeting this accuracy. -/
@[req "REQ-38133-4.3.4-001" "REQ-38133-4.3C.4-001" "REQ-38133-4.3.5-001"
  "REQ-38133-4.3C.5-001"]
def failureReportOk (reported : Bool) (driftMs hours : Nat) : Bool :=
  reported && failureDriftOk driftMs hours

/-- The accuracy applies only without power off or detach until the log is time stamped. -/
@[req "REQ-38133-4.3.4-003" "REQ-38133-4.3.4-004" "REQ-38133-4.3C.4-003"
  "REQ-38133-4.3C.4-004"]
def establishmentAccuracyApplies (powerOff detach : Bool) : Bool := !powerOff && !detach

@[req "REQ-38133-4.3.5-003" "REQ-38133-4.3.5-004" "REQ-38133-4.3C.5-003"
  "REQ-38133-4.3C.5-004"]
def linkFailureAccuracyApplies : Bool → Bool → Bool := establishmentAccuracyApplies

/-- Clause 4.3D: the clauses of 4.3C with these replacements. -/
@[req "REQ-38133-4.3D.1-001" "REQ-38133-4.3D.1-002" "REQ-38133-4.3D.1-003"
  "REQ-38133-4.3D.1-004"]
def atgClause : String → String
  | "4.3C" => "4.3D"
  | "4.3C.2" => "4.3D.2"
  | "4.3C.3" => "4.3D.3"
  | "4.3C.4" => "4.3D.4"
  | c => c

/-- Clauses 4.3D.2 to 4.3D.5 apply 4.3C.2 to 4.3C.5. -/
@[req "REQ-38133-4.3D.1-005" "REQ-38133-4.3D.2-001" "REQ-38133-4.3D.3-001"
  "REQ-38133-4.3D.4-001"]
def atgBaseClause : String → String
  | "4.3D.2" => "4.3C.2"
  | "4.3D.3" => "4.3C.3"
  | "4.3D.4" => "4.3C.4"
  | "4.3D.5" => "4.3C.5"
  | c => c

@[req "REQ-38133-4.3D.5-001"]
theorem atgBaseClause_failure : atgBaseClause "4.3D.5" = "4.3C.5" := rfl

/-! ## Idle mode CA/DC measurements (clause 4.4) -/

/-- A capable UE measures the serving cell and the configured carriers while T331 runs. -/
@[req "REQ-38133-4.4.2-001"]
def supportsCaDcMeasurement (capability t331Running : Bool) : Bool := capability && t331Running

/-- Measurements are performed when the serving cell supports early measurement and the UE is in
the validity area. -/
@[req "REQ-38133-4.4.1-001" "REQ-38133-4.4.1-002"]
def performsEarlyMeasurement (capability servingSupports inValidityArea : Bool) : Bool :=
  capability && servingSupports && inValidityArea

/-- Conditions under which a cell detected in connected mode stays detected. -/
structure DetectedCell where
  listProvided : Bool
  cellOrCarrierListed : Bool
  t331Valid : Bool
  stillDetectable : Bool
  bandCombinationSupported : Bool
  deriving DecidableEq, Repr

@[req "REQ-38133-4.4.2.1-001" "REQ-38133-4.4.2.1-002" "REQ-38133-4.4.2.1-003"
  "REQ-38133-4.4.2.1-004"]
def remainsDetected (c : DetectedCell) : Bool :=
  c.listProvided && c.cellOrCarrierListed && c.t331Valid && c.stillDetectable &&
    c.bandCombinationSupported

@[req "REQ-38133-4.4.2.1-005" "REQ-38133-4.4.2.1-006"]
theorem remainsDetected_needs (c : DetectedCell) (h : remainsDetected c = true) :
    c.stillDetectable = true ∧ c.bandCombinationSupported = true := by
  simp [remainsDetected] at h
  exact ⟨h.1.2, h.2⟩

/-- Configured carriers are measured while T331 runs, within the UE capability. -/
@[req "REQ-38133-4.4.2.2-001" "REQ-38133-4.4.2.4-001"]
def measuredCarrier (t331Running configured withinCapability : Bool) : Bool :=
  t331Running && configured && withinCapability

/-- Carriers a UE supports for idle mode measurements. -/
structure CarrierSupport where
  alsoMobility : Nat
  notMobility : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- NR: 7 and 7, and at least 7 in total. -/
def nrMinimum : CarrierSupport := ⟨7, 7, 7⟩

/-- E-UTRAN: 7 and 1, and at least 7 in total. -/
def eutraMinimum : CarrierSupport := ⟨7, 1, 7⟩

@[req "REQ-38133-4.4.2.2-002" "REQ-38133-4.4.2.2-003" "REQ-38133-4.4.2.2-004"
  "REQ-38133-4.4.2.2-005"]
theorem nrMinimum_values : nrMinimum = ⟨7, 7, 7⟩ := rfl

@[req "REQ-38133-4.4.2.4-002" "REQ-38133-4.4.2.4-003" "REQ-38133-4.4.2.4-004"
  "REQ-38133-4.4.2.4-005"]
theorem eutraMinimum_values : eutraMinimum = ⟨7, 1, 7⟩ := rfl

/-- How the carriers are searched: the reselection requirements below the thresholds, else at
least every `T_higher_priority_search`. -/
inductive SearchRule | reselectionRequirements | everyHigherPrioritySearch
  deriving DecidableEq, Repr

def searchRule (srxlevAbove squalAbove : Bool) : SearchRule :=
  if srxlevAbove && squalAbove then .everyHigherPrioritySearch else .reselectionRequirements

@[req "REQ-38133-4.4.2.2-006" "REQ-38133-4.4.2.4-006"]
theorem searchRule_below (q : Bool) : searchRule false q = .reselectionRequirements := rfl

@[req "REQ-38133-4.4.2.2-007" "REQ-38133-4.4.2.4-007"]
theorem searchRule_above : searchRule true true = .everyHigherPrioritySearch := rfl

/-- Beam measurement: newly detected cells are measured and their SSB index acquired when
`beamMeasConfigIdle` is configured on the carrier. -/
structure BeamTasks where
  detectAndMeasure : Bool
  acquireSsbIndex : Bool
  deriving DecidableEq, Repr

@[req "REQ-38133-4.4.2.2-008" "REQ-38133-4.4.2.2-009" "REQ-38133-4.4.2.2-010"
  "REQ-38133-4.4.2.2-011"]
def beamTasks (capability configured : Bool) : BeamTasks :=
  ⟨capability && configured, capability && configured⟩

/-- Carrier measurements delivered to higher layers, with their accuracy clauses. -/
@[req "REQ-38133-4.4.2.2-012"]
def nrCarrierReport : List (String × String) :=
  [("SS-RSRP", "10.1.4B"), ("SS-RSRP", "10.1.5B"), ("SS-RSRQ", "10.1.9B"), ("SS-RSRQ", "10.1.10B")]

@[req "REQ-38133-4.4.2.4-008"]
def eutraCarrierReport : List (String × String) := [("RSRP", "9.1.3B.2"), ("RSRQ", "9.1.6B.2")]

/-- The measurements are reported when the network asks for them. -/
@[req "REQ-38133-4.4.2.2-013" "REQ-38133-4.4.2.4-009"]
def reportsIdleMeasurement (requested : Bool) : Bool := requested

/-- The serving cell is measured with the accuracy of these clauses. -/
@[req "REQ-38133-4.4.2.3-001"]
def servingAccuracyClauses : List String := ["10.1.2B", "10.1.3B", "10.1.7B", "10.1.8B"]

/-! ## Validity of reported measurements (clause 4.7) -/

/-- A UE with the validation capability reports idle mode or reselection measurements. -/
@[req "REQ-38133-4.7.1-001" "REQ-38133-4.7.1-002"]
def reportsValidated (emrCapability reselectionCapability : Bool) : Bool :=
  emrCapability || reselectionCapability

/-- With a configured validity duration only measurements young enough are valid; without one
no check is required. -/
def mayReport (validityDurationS : Option Nat) (ageS : Nat) : Bool :=
  match validityDurationS with
  | some d => ageS ≤ d
  | none => true

@[req "REQ-38133-4.7.3-001" "REQ-38133-4.7.3-002"]
theorem mayReport_invalid (d a : Nat) (h : d < a) : mayReport (some d) a = false := by
  simp [mayReport]; omega

@[req "REQ-38133-4.7.3-003" "REQ-38133-4.7.3-004"]
theorem mayReport_unconfigured (a : Nat) : mayReport none a = true := rfl

@[req "REQ-38133-4.7.3-005"]
def reportAccuracyClauses : List String :=
  ["10.1.2B", "10.1.3B", "10.1.4B", "10.1.5B", "10.1.7B", "10.1.8B", "10.1.9B", "10.1.10B"]

/-! ## Examples -/

example : failureDriftOk 10000 48 = true := by decide
example : failureDriftOk 10001 48 = false := by decide

end FiveGLean.TS38133.IdleMdtCaDc
