/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Idle

/-!
# TS 36.300 clauses 10.1.3, 10.6 and 12: measurements and DRX in RRC_CONNECTED

Which measurements a UE makes without gaps, and the DRX timers: the inactivity timer restarts
only on a first transmission and the UE sleeps only when neither timer runs.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Measurement configuration (10.1.3.0) -/

inductive ConfigSource where | broadcast | rrcDedicated
  deriving DecidableEq, Repr

/-- Idle UEs follow the reselection parameters of broadcast information, connected UEs the
configuration RRC gives them. -/
@[req "REQ-36300-10.1.3.0-001" "REQ-36300-10.1.3.0-002"]
def measurementSource : RrcState → ConfigSource
  | .idle _ => .broadcast
  | .connected _ => .rrcDedicated

theorem idle_from_broadcast (i : Nat) : measurementSource (.idle i) = .broadcast := rfl

/-- Some carriers may be monitored with reduced performance requirements. -/
@[req "REQ-36300-10.1.3.0-003"]
def carrierRequirement (reduced : List Nat) (carrier : Nat) : Bool := reduced.contains carrier

/-- NB-IoT, BL and coverage-enhanced UEs may further limit intra and inter frequency
measurements under relaxed monitoring, and NB-IoT may measure on the non-anchor paging
carrier. -/
@[req "REQ-36300-10.1.3.0-004" "REQ-36300-10.1.3.0-005"]
def relaxedMeasurement (nbOrBlOrCe criterionFulfilled enabledOnNonAnchor : Bool) : Bool × Bool :=
  (nbOrBlOrCe && criterionFulfilled, nbOrBlOrCe && criterionFulfilled && enabledOnNonAnchor)

/-- With CSI-RS discovery signals a "cell" of the measurement descriptions is a transmission
point. -/
@[req "REQ-36300-10.1.3.0-006"]
def measurementTarget (csiRsDiscovery : Bool) (cell transmissionPoint : Nat) : Nat :=
  if csiRsDiscovery then transmissionPoint else cell

/-- The scenarios of measurements with and without gaps. -/
inductive GapScenario where | nonGapAssisted | gapAssisted
  deriving DecidableEq, Repr

/-- Whether the UE has to be able to measure without gaps: always in non gap assisted
scenarios; in gap assisted ones it may not be able to. -/
@[req "REQ-36300-10.1.3.0-007" "REQ-36300-10.1.3.0-012" "REQ-36300-10.1.3.0-016"]
def mustMeasureWithoutGaps : GapScenario → Bool
  | .nonGapAssisted => true
  | .gapAssisted => false

@[req "REQ-36300-10.1.3.0-008" "REQ-36300-10.1.3.0-013" "REQ-36300-10.1.3.0-017"]
def mayNeedGaps (s : GapScenario) : Bool := !mustMeasureWithoutGaps s

theorem gaps_only_when_assisted (s : GapScenario) : mayNeedGaps s = true ↔ s = .gapAssisted := by
  cases s <;> decide

/-- Inter-RAT NR measurements may need gaps, depending on the need for gap capability and on
independent frequency range measurement. -/
@[req "REQ-36300-10.1.3.0-009" "REQ-36300-10.1.3.0-010" "REQ-36300-10.1.3.0-011"]
def nrGapsNeeded (needForGap independentFrMeasurement nrFr2 servingFr1 : Bool) : Bool :=
  needForGap && !(independentFrMeasurement && nrFr2 && servingFr1)

theorem independent_fr_no_gap (n : Bool) : nrGapsNeeded n true true true = false := by
  cases n <;> rfl

/-- A radio link failure in the SeNB does not change how the SeNB serving cells are
measured. -/
@[req "REQ-36300-10.1.3.0-014"]
def senbMeasurementsAfterRlf (_rlf : Bool) (cells : List Nat) : List Nat := cells

/-- With hidden nodes the UE may get one RMTC per frequency and report the average RSSI and the
channel occupancy (share of samples above the threshold). -/
structure RssiReport where
  averageRssi : Int
  occupancyPercent : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.3.0-015"]
def rssiReport (samples : List Int) (threshold : Int) : RssiReport :=
  let n := max samples.length 1
  { averageRssi := samples.sum / (n : Int),
    occupancyPercent := 100 * (samples.filter (threshold < ·)).length / n }

theorem occupancy_le_100 (s : List Int) (t : Int) : (rssiReport s t).occupancyPercent ≤ 100 := by
  simp only [rssiReport]
  have h := List.length_filter_le (fun x => decide (t < x)) s
  apply Nat.div_le_of_le_mul
  have : (s.filter (fun x => decide (t < x))).length ≤ max s.length 1 := by omega
  omega

/-- Neighbour cells may have to be measured in the idle periods of DRX or scheduling, or in the
guard periods of an IoT NTN TDD serving cell. -/
inductive IdlePeriod where | drx | scheduling | iotNtnGuard
  deriving DecidableEq, Repr

@[req "REQ-36300-10.1.3.0-018" "REQ-36300-10.1.3.2-001"]
def measurementOpportunities (ntnTdd : Bool) : List IdlePeriod :=
  [.drx, .scheduling] ++ if ntnTdd then [.iotNtnGuard] else []

/-- The network may ask idle or inactive UEs to measure inter-frequency carriers, through system
information or the dedicated configuration of the release message. The UE may announce at setup
or resume that a report is available, and the network may ask for it after security
activation. -/
structure IdleMeasurement where
  carriers : List Nat
  results : List (Nat × Int) := []
  deriving Repr

@[req "REQ-36300-10.1.3.2-002" "REQ-36300-10.1.3.2-003"]
def IdleMeasurement.availability (m : IdleMeasurement) : Bool := !m.results.isEmpty

@[req "REQ-36300-10.1.3.2-004"]
def IdleMeasurement.report (m : IdleMeasurement) (securityActivated : Bool) :
    Option (List (Nat × Int)) := if securityActivated then some m.results else none

theorem no_report_before_security (m : IdleMeasurement) : m.report false = none := rfl

/-! ## Measurement model (10.6) -/

/-- The UE evaluates the reporting criteria each time a new result arrives after filtering. -/
@[req "REQ-36300-10.6-001"]
def evaluate (criterion : Int → Bool) (results : List Int) : List Bool := results.map criterion

theorem evaluate_each (c : Int → Bool) (r : List Int) : (evaluate c r).length = r.length := by
  simp [evaluate]

/-! ## DRX (clause 12) -/

structure DrxState where
  onDuration : Nat := 0
  inactivity : Nat := 0
  deriving DecidableEq, Repr

structure DrxConfig where
  onDurationLength : Nat
  inactivityLength : Nat
  deriving DecidableEq, Repr

inductive DrxEvent where
  /-- A new cycle starts. -/
  | wakeUp
  /-- A PDCCH decoded in the subframe; `first` when it is for a first transmission. -/
  | pdcch (first : Bool)
  /-- A MAC control element asks the UE to re-enter DRX. -/
  | drxCommand
  /-- A subframe passes without a PDCCH. -/
  | tick
  deriving DecidableEq, Repr

/-- The UE is awake while a timer runs. -/
def DrxState.awake (s : DrxState) : Bool := 0 < s.onDuration || 0 < s.inactivity

/-- The DRX operation: an on duration at wake-up, the inactivity timer restarted by a first
transmission (also in a subframe with a predefined allocation), the MAC command ends both. -/
@[req "REQ-36300-12-003" "REQ-36300-12-005" "REQ-36300-12-007" "REQ-36300-12-008"]
def DrxState.step (c : DrxConfig) (s : DrxState) : DrxEvent → DrxState
  | .wakeUp => { s with onDuration := c.onDurationLength }
  | .pdcch first =>
    { onDuration := s.onDuration - 1,
      inactivity := if first then c.inactivityLength else s.inactivity - 1 }
  | .drxCommand => { onDuration := 0, inactivity := 0 }
  | .tick => { onDuration := s.onDuration - 1, inactivity := s.inactivity - 1 }

/-- The inactivity timer restarts only for a first transmission, not for a retransmission. -/
@[req "REQ-36300-12-004" "REQ-36300-15.3.2-001"]
theorem retransmission_no_restart (c : DrxConfig) (s : DrxState) :
    (s.step c (.pdcch false)).inactivity ≤ s.inactivity ∧
      (s.step c (.pdcch true)).inactivity = c.inactivityLength := by
  refine ⟨?_, rfl⟩
  simp [DrxState.step]

/-- Without a PDCCH in the on duration the UE follows the DRX configuration and may sleep. -/
@[req "REQ-36300-12-006"]
theorem sleeps_after_on_duration (c : DrxConfig) (s : DrxState) (h : s.onDuration ≤ 1)
    (hi : s.inactivity = 0) : (s.step c .tick).awake = false := by
  have h1 : s.onDuration - 1 = 0 := by omega
  simp [DrxState.step, DrxState.awake, h1, hi]

/-- Measurement requirements and reporting may be relaxed for long DRX cycles. -/
@[req "REQ-36300-12-001"]
def measurementPeriodMs (basePeriod longDrxCycle : Nat) : Nat := max basePeriod longDrxCycle

/-- A measurement report may use the first available RACH opportunity whatever the DRX
state. -/
@[req "REQ-36300-12-002"]
def mayUseRachForReport (_asleep reportPending : Bool) : Bool := reportPending

theorem report_not_held_by_drx (a : Bool) : mayUseRachForReport a true = true := rfl

end FiveGLean.TS36300
