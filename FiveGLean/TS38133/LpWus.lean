/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# TS 38.133 clause 4.8: idle mode requirements with a low power wake-up receiver

The low power receiver (LR) monitors LP-WUS and may offload serving cell measurements; the main
radio (MR) relaxes its measurements. The entry and exit criteria of TS 38.304 are inputs.
-/

namespace FiveGLean.TS38133.LpWus

open CellReselection

/-! ## Capabilities (clause 4.8.1) -/

/-- OOK receivers measure LP-SS only; OFDM receivers measure LP-SS or SSB. -/
inductive Receiver | ook | ofdm
  deriving DecidableEq, Repr

inductive Signal | lpSs | ssb
  deriving DecidableEq, Repr

def lrSignals : Receiver → List Signal
  | .ook => [.lpSs]
  | .ofdm => [.lpSs, .ssb]

structure Criteria where
  offloading : Bool
  relaxation : Bool
  monitoring : Bool
  deriving DecidableEq, Repr

inductive Mode | offload | relax | none
  deriving DecidableEq, Repr

/-- Offloading takes precedence over relaxation. -/
def mode (c : Criteria) : Mode :=
  if c.offloading then .offload else if c.relaxation then .relax else .none

@[req "REQ-38133-4.8.1-001" "REQ-38133-4.8.1-002" "REQ-38133-4.8.1-003"
  "REQ-38133-4.8.1-004"]
def ookCapabilities (c : Criteria) : Mode × Bool := (mode c, c.monitoring)

@[req "REQ-38133-4.8.1-005" "REQ-38133-4.8.1-006" "REQ-38133-4.8.1-007"
  "REQ-38133-4.8.1-008"]
def ofdmCapabilities (c : Criteria) : Mode × Bool := (mode c, c.monitoring)

@[req "REQ-38133-4.8.2.1.1-001"]
def monitorsServingCell (servingMonitored : Bool) : Bool := servingMonitored

/-! ## Serving cell measurements by the low power receiver (clause 4.8.2.2) -/

/-- The LP-SS requirements apply only to an LP-SS on the serving cell carrier. -/
@[req "REQ-38133-4.8.2.2.1-001"]
def lpSsRequirementsApply (configured transmitted sameCarrier : Bool) : Bool :=
  configured && transmitted && sameCarrier

/-- While offloading or relaxing, the serving cell is measured on LP-SS or PSS/SSS. -/
@[req "REQ-38133-4.8.2.2.1-002"]
def mustMeasureOnLr (m : Mode) : Bool := m != .none

/-- Each configured LR entry criterion must have been met once before the LR evaluates. -/
@[req "REQ-38133-4.8.2.2.1-003" "REQ-38133-4.8.2.2.1-004" "REQ-38133-4.8.2.2.1-005"
  "REQ-38133-4.8.2.2.1-006"]
def mayEvaluateOnLr (monitoringEntry relaxationEntry offloadingEntry : Option Bool) : Bool :=
  [monitoringEntry, relaxationEntry, offloadingEntry].all (·.getD true)

/-- Margins in tenths of dB by which a criterion must be met. -/
structure Margin where
  rsrp : Nat
  rsrq : Nat
  deriving DecidableEq, Repr

def pssSssMargin (fr2 : Bool) : Margin := if fr2 then ⟨75, 35⟩ else ⟨60, 35⟩

/-- Defined for FR1 only. -/
def lpSsMargin : Margin := ⟨60, 35⟩

/-- `T_evaluate` for PSS/SSS in ms: four LO cycles (the DRX cycle) per `N_LP-WUS`. -/
def evaluatePssSssMs (fr2 : Bool) (d : Drx) : Nat :=
  4 * d.ms * (n1 (if fr2 then .fr2_1 else .fr1) d)

@[req "REQ-38133-4.8.2.2.2-001" "REQ-38133-4.8.2.2.2-002"]
theorem evaluatePssSssMs_fr1 :
    evaluatePssSssMs false .ms320 = 1280 ∧ evaluatePssSssMs false .ms2560 = 10240 := by decide

/-- At least two samples, two of them half an LO period apart. -/
@[req "REQ-38133-4.8.2.2.2-003" "REQ-38133-4.8.2.2.2-004"]
def pssSssFilterOk (samplesMs : List Nat) (loPeriodMs : Nat) : Bool :=
  spacedOk samplesMs loPeriodMs

/-- A criterion is met by the margin, for RSRP or RSRQ (both in tenths of dB). -/
def metByMargin (m : Margin) (rsrpExcess rsrqExcess : Int) : Bool :=
  (m.rsrp : Int) ≤ rsrpExcess || (m.rsrq : Int) ≤ rsrqExcess

@[req "REQ-38133-4.8.2.2.2-005"]
theorem pssSssMargin_fr2 : pssSssMargin true = ⟨75, 35⟩ := rfl

/-- `T_evaluate` for LP-SS in ms: six LP-SS cycles. -/
def evaluateLpSsMs (periodMs : Nat) : Nat := 6 * periodMs

@[req "REQ-38133-4.8.2.2.3-001" "REQ-38133-4.8.2.2.3-002"]
theorem evaluateLpSsMs_values : evaluateLpSsMs 160 = 960 ∧ evaluateLpSsMs 320 = 1920 := by decide

@[req "REQ-38133-4.8.2.2.3-003"]
def lpSsFilterOk (samples : Nat) : Bool := 2 ≤ samples

@[req "REQ-38133-4.8.2.2.3-004"]
theorem lpSsMargin_value : lpSsMargin = ⟨60, 35⟩ := rfl

/-- On a fulfilled entry or exit condition the actions of TS 38.304 are performed. -/
@[req "REQ-38133-4.8.2.2.3-005"]
def performsActions (conditionFulfilled : Bool) : Bool := conditionFulfilled

/-! ## Serving cell measurements by the main radio (clause 4.8.2.3) -/

/-- `N1` in relaxed mode: FR2-1 power classes 1 and 5 use 8 for every DRX cycle. -/
def n1Lp (fr2 highPowerClass : Bool) (d : Drx) : Nat :=
  if fr2 && highPowerClass then 8 else n1 (if fr2 then .fr2_1 else .fr1) d

/-- `N_serv` in units of 16 DRX cycles. -/
def nServLp (fr2 highPowerClass : Bool) (d : Drx) : Nat :=
  n1Lp fr2 highPowerClass d * (if d.ms ≤ 640 then 4 else 2)

/-- Without relaxation clause 4.2.2.2 applies. -/
@[req "REQ-38133-4.8.2.3.1-001"]
def servingClause (relaxed : Bool) : String := if relaxed then "4.8.2.3" else "4.2.2.2"

/-- The serving cell is evaluated at least once every `N1 * 16` DRX cycles. -/
def evaluatedInTime (fr2 highPowerClass : Bool) (d : Drx) (sinceCycles : Nat) : Bool :=
  sinceCycles ≤ n1Lp fr2 highPowerClass d * 16

@[req "REQ-38133-4.8.2.3.1-002" "REQ-38133-4.8.2.3.2-002"]
theorem evaluatedInTime_fr1 (p : Bool) (d : Drx) : evaluatedInTime false p d 16 = true := by
  cases d <;> rfl

/-- At least two measurements, two of them at least 8 DRX cycles apart. -/
@[req "REQ-38133-4.8.2.3.1-003" "REQ-38133-4.8.2.3.1-004" "REQ-38133-4.8.2.3.2-003"
  "REQ-38133-4.8.2.3.2-004"]
def relaxedFilterOk (samplesMs : List Nat) (d : Drx) : Bool := spacedOk samplesMs (16 * d.ms)

/-- After `16 * N_serv` consecutive cycles without the cell selection criterion S, all
indicated neighbour cells are measured. -/
@[req "REQ-38133-4.8.2.3.1-005"]
def mustMeasureNeighbours (fr2 highPowerClass : Bool) (d : Drx) (failedCycles : Nat) : Bool :=
  16 * nServLp fr2 highPowerClass d ≤ failedCycles

/-- Cell selection starts after 10 s without a new suitable cell. -/
@[req "REQ-38133-4.8.2.3.1-006"]
def startCellSelection (noCellForMs : Nat) : Bool := 10000 ≤ noCellForMs

/-- After `16 * N_serv` consecutive cycles fulfilling the exit condition, act on it. -/
@[req "REQ-38133-4.8.2.3.2-005"]
def mustExitRelaxation (fr2 highPowerClass : Bool) (d : Drx) (exitCycles : Nat) : Bool :=
  mustMeasureNeighbours fr2 highPowerClass d exitCycles

/-- After offloading ends, the legacy clauses apply again. -/
@[req "REQ-38133-4.8.2.3.2-001"]
def clausesAfterOffloading : List String := ["4.2.2.3", "4.2.2.4", "4.2.2.5"]

/-- RedCap: the clauses with their RedCap replacements. -/
@[req "REQ-38133-4.8.2.3A-001" "REQ-38133-4.8.2.3A.1-001" "REQ-38133-4.8.2.3A.2-001"]
def redCapClause : String → String
  | "4.2.2.2" => "4.2B.2.2"
  | "4.8.2.3" => "4.2B.1"
  | c => c

/-! ## Relaxed neighbour cell measurements (clauses 4.8.2.4 to 4.8.2.6A) -/

/-- Relaxation factor of the neighbour cell periods. -/
def kLpw : Nat := 16

/-- A period of clause 4.2.2 under relaxation. -/
def relaxed (periodMs : Nat) : Nat := kLpw * periodMs

/-- A newly detectable intra-frequency cell is evaluated within `K_LPW * T_detect`. -/
@[req "REQ-38133-4.8.2.4-001" "REQ-38133-4.8.2.4A-001"]
def detectOk (elapsedMs detectMs : Nat) : Bool := elapsedMs ≤ relaxed detectMs

@[req "REQ-38133-4.8.2.4-002" "REQ-38133-4.8.2.4A-002"]
def measureOk (sinceMs measureMs : Nat) : Bool := sinceMs ≤ relaxed measureMs

@[req "REQ-38133-4.8.2.4-003" "REQ-38133-4.8.2.4-004" "REQ-38133-4.8.2.4A-003"
  "REQ-38133-4.8.2.4A-004"]
def intraFilterOk (samplesMs : List Nat) (measureMs : Nat) : Bool :=
  spacedOk samplesMs (relaxed measureMs)

/-- A detected cell meeting the ranking margins is evaluated within `K_LPW * T_evaluate`. -/
@[req "REQ-38133-4.8.2.4-005" "REQ-38133-4.8.2.4A-005"]
def evaluateOk (elapsedMs evaluateMs : Nat) : Bool := elapsedMs ≤ relaxed evaluateMs

/-- Carriers configured for idle mode CA/DC are not relaxed while T331 runs. -/
@[req "REQ-38133-4.8.2.5.2-001" "REQ-38133-4.8.2.5.3-001" "REQ-38133-4.8.2.6.2-001"
  "REQ-38133-4.8.2.6.3-001"]
def mayRelax (idleCaDcCarrier t331Running : Bool) : Bool := !(idleCaDcCarrier && t331Running)

/-- Search interval of higher priority layers, as a multiple of `T_higher_priority_search`. -/
def searchFactor (t331Running : Bool) : Nat := if t331Running then 1 else 60

@[req "REQ-38133-4.8.2.5.2-002" "REQ-38133-4.8.2.5.3-003" "REQ-38133-4.8.2.6.2-002"
  "REQ-38133-4.8.2.6.3-003"]
theorem searchFactor_running : searchFactor true = 1 := rfl

@[req "REQ-38133-4.8.2.5.2-003" "REQ-38133-4.8.2.5.3-002" "REQ-38133-4.8.2.6.2-003"
  "REQ-38133-4.8.2.6.3-002"]
theorem searchFactor_stopped : searchFactor false = 60 := rfl

/-- RedCap has no idle mode CA/DC: the factor is always 60. -/
@[req "REQ-38133-4.8.2.5A.2-001" "REQ-38133-4.8.2.5A.3-001" "REQ-38133-4.8.2.6A.2-001"
  "REQ-38133-4.8.2.6A.3-001"]
def redCapSearchFactor : Nat := searchFactor false

/-! ## Examples -/

example : mustMeasureNeighbours false false .ms320 64 = true := by decide
example : mustMeasureNeighbours true true .ms2560 255 = false := by decide

end FiveGLean.TS38133.LpWus
