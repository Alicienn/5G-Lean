/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.288: common vocabulary

Network functions, analytics types (one per "Analytics ID" of clause 6), the object an
analytics request is about and the time period it covers. The names that the stage 3
API (TS 29.520) gives to the analytics types are related to these in
`FiveGLean.TS23288.Conformance`.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- The network functions that take part in data analytics. -/
inductive Nf where
  | amf | smf | upf | pcf | udm | udr | nrf | nef | af | nsacf | scp | oam | lmf | gmlc
  | nssf | bsf | nwdaf | dccf | mfaf | adrf | dcaf | mdaf | udsf
  deriving DecidableEq, Repr

/-- The analytics of clause 6 (Table 7.1-2 lists their "Analytics ID" values). -/
inductive AnalyticsId where
  | sliceLoadLevel
  | serviceExperience
  | nfLoad
  | networkPerformance
  | ueMobility
  | ueCommunication
  | abnormalBehaviour
  | userDataCongestion
  | qosSustainability
  | dispersion
  | wlanPerformance
  | smCongestion
  | redundantTransmission
  | dnPerformance
  | pfdDetermination
  | locationAccuracy
  | e2eDataVolumeTime
  | relativeProximity
  | pduSessionTraffic
  | movementBehaviour
  | signallingStorm
  | qosPolicyAssistance
  deriving DecidableEq, Repr

/-- Every analytics type. -/
def AnalyticsId.all : List AnalyticsId :=
  [.sliceLoadLevel, .serviceExperience, .nfLoad, .networkPerformance, .ueMobility,
    .ueCommunication, .abnormalBehaviour, .userDataCongestion, .qosSustainability, .dispersion,
    .wlanPerformance, .smCongestion, .redundantTransmission, .dnPerformance, .pfdDetermination,
    .locationAccuracy, .e2eDataVolumeTime, .relativeProximity, .pduSessionTraffic,
    .movementBehaviour, .signallingStorm, .qosPolicyAssistance]

theorem AnalyticsId.mem_all (a : AnalyticsId) : a ∈ AnalyticsId.all := by
  cases a <;> decide

/-- The object of an analytics request or of a data collection
("Target of Analytics Reporting" / "Target of Event Reporting"). -/
inductive Target where
  | anyUe
  | ues (supis : List String)
  | groups (ids : List String)
  | nfInstances (ids : List String)
  deriving DecidableEq, Repr

def Target.isAnyUe : Target → Bool
  | .anyUe => true
  | _ => false

/-- An "Analytics target period": instants are seconds, `now` separates statistics
(entirely in the past) from predictions (entirely in the future). -/
structure Period where
  start : Int
  stop : Int
  deriving DecidableEq, Repr

/-- The period lies entirely in the past: statistics. -/
def Period.isStatistics (now : Int) (p : Period) : Bool := p.start ≤ p.stop && p.stop ≤ now

/-- The period lies entirely in the future: predictions. -/
def Period.isPrediction (now : Int) (p : Period) : Bool := p.start ≤ p.stop && now ≤ p.start

/-- The period starts in the past and ends in the future. -/
def Period.straddles (now : Int) (p : Period) : Bool := decide (p.start < now) && decide (now < p.stop)

/-- A period that starts in the past and ends in the future is neither a request for
statistics nor one for predictions. -/
theorem Period.straddles_neither (now : Int) (p : Period) (h : p.straddles now = true) :
    p.isStatistics now = false ∧ p.isPrediction now = false := by
  simp only [Period.straddles, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Period.isStatistics, Period.isPrediction, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

end FiveGLean.TS23288
