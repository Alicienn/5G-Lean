/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.SrsArea

/-!
# TS 38.305 clause 8.1: network assisted GNSS

The assistance data of the LMF (Table 8.1.2.1.0-1), the high accuracy service levels
(Tables 8.1.2.1a-1 to -6), the reports of the UE (Table 8.1.2.2.0-1) and the rules on time,
reference frame, unhealthy signals and the validity of RTK corrections.

Main properties: `services_within_table` (every service level uses only data of the assistance
table), `mac_needs_auxiliary`, `ue_report_modes` and `dnu_iff_unhealthy`.
-/

namespace FiveGLean.TS38305.Gnss

open FiveGLean.Spec

/-- The GNSSs, global, regional and augmentation. -/
inductive Constellation where
  | gps
  | galileo
  | glonass
  | sbas
  | qzss
  | bds
  | navic
  deriving DecidableEq, Repr

/-- The two assisted modes and the autonomous one. -/
inductive Mode where
  | ueAssisted
  | ueBased
  | standalone
  deriving DecidableEq, Repr

/-- The information that may be transferred from the LMF to the UE (Table 8.1.2.1.0-1). -/
inductive Assistance where
  | referenceTime
  | referenceLocation
  | ionosphericModels
  | earthOrientation
  | timeOffsets
  | differentialCorrections
  | ephemerisAndClock
  | realTimeIntegrity
  | dataBitAssistance
  | acquisitionAssistance
  | almanac
  | utcModels
  | rtkReferenceStation
  | rtkAuxiliaryStation
  | rtkObservations
  | rtkCommonObservation
  | glonassRtkBias
  | rtkMacDifferences
  | rtkResiduals
  | rtkFkpGradients
  | ssrOrbit
  | ssrClock
  | ssrCodeBias
  | ssrPhaseBias
  | ssrStec
  | ssrGridded
  | ssrUra
  | ssrCorrectionPoints
  | integrityServiceParameters
  | integrityAlerts
  | ssrIodUpdate
  | ssrPcvResiduals
  deriving DecidableEq, Repr

/-- The whole table, in order. -/
@[req "REQ-38305-8.1.2.1.0-001" "REQ-38305-8.1.2.1.0-002" "REQ-38305-8.1.2.0-001"]
def assistanceTable : List Assistance :=
  [.referenceTime, .referenceLocation, .ionosphericModels, .earthOrientation, .timeOffsets,
    .differentialCorrections, .ephemerisAndClock, .realTimeIntegrity, .dataBitAssistance,
    .acquisitionAssistance, .almanac, .utcModels, .rtkReferenceStation, .rtkAuxiliaryStation,
    .rtkObservations, .rtkCommonObservation, .glonassRtkBias, .rtkMacDifferences,
    .rtkResiduals, .rtkFkpGradients, .ssrOrbit, .ssrClock, .ssrCodeBias, .ssrPhaseBias,
    .ssrStec, .ssrGridded, .ssrUra, .ssrCorrectionPoints, .integrityServiceParameters,
    .integrityAlerts, .ssrIodUpdate, .ssrPcvResiduals]

/-- The table lists every data element once. -/
theorem table_complete (a : Assistance) : a ∈ assistanceTable := by
  cases a <;> decide

/-- The data may vary with the mode: ephemerides and models are needed to compute the position
in the UE, acquisition assistance to measure. -/
@[req "REQ-38305-8.1.1-001"]
def relevant : Mode → Assistance → Bool
  | .standalone, _ => false
  | .ueAssisted, a => a = .acquisitionAssistance || a = .referenceTime || a = .referenceLocation
  | .ueBased, _ => true

/-- A UE with GNSS capability may work alone, with no assistance data at all. -/
@[req "REQ-38305-8.1.1-002"]
theorem standalone_needs_nothing (a : Assistance) : relevant .standalone a = false := rfl

/-! ## Service levels (8.1.2.1a) -/

/-- The high accuracy GNSS services. -/
inductive Service where
  | singleBaseRtk
  | nonPhysicalStationRtk
  | macRtk
  | fkpRtk
  | ssrPpp
  | ssrPppRtk
  deriving DecidableEq, Repr

/-- The data elements recommended for each service (Tables 8.1.2.1a-1 to -6). Ephemerides are
listed only for a UE that did not acquire the navigation message, and the GLONASS bias only
when GLONASS data is sent. -/
def serviceData : Service → List Assistance
  | .singleBaseRtk =>
    [.rtkReferenceStation, .rtkObservations, .rtkCommonObservation, .glonassRtkBias,
      .ephemerisAndClock]
  | .nonPhysicalStationRtk =>
    [.rtkReferenceStation, .rtkObservations, .rtkCommonObservation, .glonassRtkBias,
      .rtkResiduals, .rtkFkpGradients, .ephemerisAndClock]
  | .macRtk =>
    [.rtkReferenceStation, .rtkAuxiliaryStation, .rtkObservations, .rtkCommonObservation,
      .glonassRtkBias, .rtkMacDifferences, .rtkResiduals, .ephemerisAndClock]
  | .fkpRtk =>
    [.rtkReferenceStation, .rtkObservations, .rtkCommonObservation, .glonassRtkBias,
      .rtkResiduals, .rtkFkpGradients, .ephemerisAndClock]
  | .ssrPpp =>
    [.ssrOrbit, .ssrClock, .ssrCodeBias, .ephemerisAndClock, .ssrIodUpdate, .ssrPcvResiduals]
  | .ssrPppRtk =>
    [.ssrOrbit, .ssrClock, .ssrCodeBias, .ephemerisAndClock, .ssrPhaseBias, .ssrStec,
      .ssrGridded, .ssrUra, .ssrCorrectionPoints, .ssrIodUpdate, .ssrPcvResiduals]

/-- Every service uses only data of the assistance table. -/
theorem services_within_table (s : Service) : ∀ a ∈ serviceData s, a ∈ assistanceTable :=
  fun a _ => table_complete a

/-- The single base and non physical reference station services (Tables -1 and -2). -/
@[req "REQ-38305-8.1.2.1.32-002" "REQ-38305-8.1.2.1.32-003"]
theorem non_physical_adds :
    ∀ a ∈ serviceData .singleBaseRtk, a ∈ serviceData .nonPhysicalStationRtk := by
  decide

/-- Only the MAC service needs the auxiliary station data and correction differences. -/
@[req "REQ-38305-8.1.2.1.32-004"]
theorem mac_needs_auxiliary (s : Service) :
    .rtkAuxiliaryStation ∈ serviceData s ↔ s = .macRtk := by
  cases s <;> decide

/-- The FKP gradients serve the FKP and non physical station services; the target UE may use
them to compute the distance dependent errors at its own position (Table -4). -/
@[req "REQ-38305-8.1.2.1.32-005" "REQ-38305-8.1.2.1.32-006"]
theorem gradients_services (s : Service) :
    .rtkFkpGradients ∈ serviceData s ↔ s = .fkpRtk ∨ s = .nonPhysicalStationRtk := by
  cases s <;> decide

/-- The SSR PPP and PPP-RTK tables (-5 and -6): PPP-RTK adds phase bias, ionosphere, grid and
accuracy data to PPP. -/
@[req "REQ-38305-8.1.2.1.32-007" "REQ-38305-8.1.2.1.32-008"]
theorem pppRtk_extends_ppp : ∀ a ∈ serviceData .ssrPpp, a ∈ serviceData .ssrPppRtk := by
  decide

/-! ## Rules on time, frame and health (8.1.2.1) -/

/-- A GNSS system time, always tagged with its GNSS identity. -/
@[req "REQ-38305-8.1.2.1.1-001"]
structure ReferenceTime where
  constellation : Constellation
  timeSec : Int
  deriving DecidableEq, Repr

/-- The coarse time accuracy: within three seconds of the true time, including the delay. -/
@[req "REQ-38305-8.1.2.1.1-002"]
def coarseTimeAccurate (stated actual : Int) : Bool := decide ((stated - actual).natAbs ≤ 3)

/-- A delay correction keeps the accuracy when the error of the estimate and of the delay
compensation add up to at most three seconds. -/
theorem delay_budget (g t d : Int) (h : (g - t).natAbs + (d).natAbs ≤ 3) :
    coarseTimeAccurate (g + d) t = true := by
  simp only [coarseTimeAccurate, decide_eq_true_eq]
  omega

/-- The geodetic reference frame of a reference location. -/
@[req "REQ-38305-8.1.2.1.2-001"]
inductive Frame where
  | wgs84
  deriving DecidableEq, Repr

/-- The reference location is always in WGS-84. -/
theorem frame_is_wgs84 (f : Frame) : f = .wgs84 := by cases f; rfl

/-- The constellations whose ionospheric model parameters may be given. -/
@[req "REQ-38305-8.1.2.1.3-001"]
def ionosphericSources : List Constellation := [.gps, .galileo, .qzss, .bds, .navic]

/-- The constellations whose GNSS to GNSS time offsets may be given. -/
@[req "REQ-38305-8.1.2.1.5-001"]
def timeOffsetSources : List Constellation := [.gps, .galileo, .glonass, .qzss, .bds, .navic]

/-- A satellite signal. -/
structure Signal where
  satellite : Nat
  signal : Nat
  deriving DecidableEq, Repr

/-- A signal is marked Do Not Use for integrity when it is listed as unhealthy. No real time
integrity data means nothing is marked. -/
@[req "REQ-38305-8.1.2.1.8-001"]
def dnu (unhealthy : Option (List Signal)) (s : Signal) : Bool :=
  match unhealthy with
  | none => false
  | some l => l.contains s

/-- A signal is marked exactly when it is listed. -/
theorem dnu_iff_unhealthy (l : List Signal) (s : Signal) : dnu (some l) s = true ↔ s ∈ l := by
  simp [dnu]

/-- Data bit assistance serves data wipe-off and time recovery. -/
@[req "REQ-38305-8.1.2.1.9-001"]
inductive DataBitUse where
  | dataWipeOff
  | timeRecovery
  deriving DecidableEq, Repr

/-- The RTK residual error estimates: a priori values the UE may use to optimise its RTK
solution, or refine with enough tracking data. -/
@[req "REQ-38305-8.1.2.1.19-001" "REQ-38305-8.1.2.1.19-002"]
def residualEstimate (apriori : Nat) (measured : Option Nat) : Nat := measured.getD apriori

/-- The transmission interval recommended for RTK residuals and gradients: 10 to 60 seconds. -/
@[req "REQ-38305-8.1.2.1.19-003" "REQ-38305-8.1.2.1.20-001"]
def rtkIntervalOk (seconds : Nat) : Bool := decide (10 ≤ seconds) && decide (seconds ≤ 60)

/-- If an integrity service alert is issued with a false DNU flag, the data may serve the
computation of integrity. -/
@[req "REQ-38305-8.1.2.1.30-001"]
def usableForIntegrity (alert : Option Bool) : Bool := alert.all (fun doNotUse => !doNotUse)

/-- An alert that says Do Not Use excludes the data; no alert does not. -/
theorem alert_blocks : usableForIntegrity (some true) = false ∧ usableForIntegrity none = true :=
  ⟨rfl, rfl⟩

/-- The SSR satellite PCV residuals may include residual phase centre offset errors that the
orbit and phase bias corrections did not correct. -/
@[req "REQ-38305-8.1.2.1.32-001"]
def pcvResidual (antennaVariation uncorrectedOffset : Int) : Int :=
  antennaVariation + uncorrectedOffset

/-! ## Reports of the UE (8.1.2.2) -/

/-- The information of Table 8.1.2.2.0-1. -/
inductive Report where
  | position
  | velocity
  | referenceTime
  | usedMethods
  | codePhase
  | doppler
  | carrierPhase
  | carrierToNoise
  | measurementQuality
  | otherMeasurements
  | protectionLevel
  deriving DecidableEq, Repr

/-- Whether a report item is sent in a mode. The UE-based and standalone modes share a column
of the table. -/
@[req "REQ-38305-8.1.2.2.0-001" "REQ-38305-8.1.2.2.0-002"]
def reportedIn : Mode → Report → Bool
  | _, .referenceTime => true
  | .ueAssisted, r =>
    r = .codePhase || r = .doppler || r = .carrierPhase || r = .carrierToNoise ||
      r = .measurementQuality || r = .otherMeasurements
  | _, r => r = .position || r = .velocity || r = .usedMethods || r = .protectionLevel

/-- Positions go only with UE-based or standalone modes, raw measurements only with
UE-assisted. -/
theorem ue_report_modes (m : Mode) :
    (reportedIn m .position = true → m ≠ .ueAssisted) ∧
      (reportedIn m .codePhase = true → m = .ueAssisted) := by
  cases m <;> decide

/-- What a UE reports, given what was asked and what it supports: the optional items only when
requested and supported; in the computing modes it should say which systems and methods gave
the fix. -/
@[req "REQ-38305-8.1.2.2.1.1-001" "REQ-38305-8.1.2.2.1.1-002" "REQ-38305-8.1.2.2.1.2-001"
  "REQ-38305-8.1.2.2.1.2-002"]
def optionalReports (requested supported : List Report) : List Report :=
  requested.filter supported.contains

/-- Nothing optional is sent without request and support. -/
theorem optional_needs_both (r s : List Report) (x : Report) (h : x ∈ optionalReports r s) :
    x ∈ r ∧ x ∈ s := by
  simpa [optionalReports] using h

/-- The indication of the systems and methods used in a fix. -/
@[req "REQ-38305-8.1.2.2.1.1-004"]
structure FixSources where
  constellations : List Constellation
  otherMethods : List String := []
  deriving DecidableEq, Repr

/-- The LMF may use the relation between GNSS time and NG-RAN timing to assist other UEs. -/
@[req "REQ-38305-8.1.2.2.1.1-003" "REQ-38305-8.1.2.2.1.2-003"]
def shareTiming (reports : List (Nat × Int)) (other : Nat) : List (Nat × Int) :=
  reports.filter (fun r => r.1 != other)

/-- Additional non-GNSS measurements (e.g. OTDOA, pathloss, signal strength) may be used by the
LMF or the UE to calculate or check a location estimate. -/
@[req "REQ-38305-8.1.2.2.2-001" "REQ-38305-8.1.2.2.2-002"]
def checkEstimate (estimate : Int) (other : List Int) (tolerance : Nat) : Bool :=
  other.all (fun m => decide ((m - estimate).natAbs ≤ tolerance))

/-- Without additional measurements there is nothing that contradicts the estimate. -/
theorem checkEstimate_nil (e : Int) (t : Nat) : checkEstimate e [] t = true := rfl

end FiveGLean.TS38305.Gnss
