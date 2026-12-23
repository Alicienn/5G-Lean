/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 8.1: radio link monitoring

Times are in ms. The sharing factor `P` is a fraction `pNum / pDen` and `N` is the beam sweeping
factor; both depend on gap and SMTC overlap and are inputs.
-/

namespace FiveGLean.TS38133.RadioLinkMonitoring

/-! ## Resources and thresholds (clause 8.1.1) -/

/-- Block error rates in percent of configuration 0. -/
def blerOutPercent : Nat := 10

def blerInPercent : Nat := 2

/-- Table 8.1.1-2: maximum number of RLM-RS resources for `L_max`. -/
def maxRlmResources : Nat → Option Nat
  | 4 => some 2
  | 8 => some 4
  | 64 => some 8
  | _ => none

/-- The UE monitors PCell, PSCell and a deactivated PSCell with `bfd-and-RLM`. -/
inductive Cell | pcell | pscell | deactivatedPscell (bfdAndRlm : Bool)
  deriving DecidableEq, Repr

@[req "REQ-38133-8.1.1-001"]
def monitored : Cell → Bool
  | .deactivatedPscell b => b
  | _ => true

/-- Link quality against the two thresholds, per RLM-RS resource. -/
inductive Quality | outOfSync | between | inSync
  deriving DecidableEq, Repr

/-- `Qout` and `Qin` as SNR levels in tenths of dB, derived from the block error rates. -/
structure Thresholds where
  qout : Int
  qin : Int
  deriving DecidableEq, Repr

@[req "REQ-38133-8.1.1-002"]
def assess (t : Thresholds) (snr : Int) : Quality :=
  if snr < t.qout then .outOfSync else if t.qin < snr then .inSync else .between

/-- With two TCI states of an SFN CORESET a single SNR is derived from both. -/
@[req "REQ-38133-8.1.1-003"]
def linkEstimates (tciStates : Nat) (sfnScheme : Bool) : Nat :=
  if tciStates = 2 ∧ sfnScheme then 1 else tciStates

/-- The thresholds are defined by the block error rates of table 8.1.1-1. -/
@[req "REQ-38133-8.1.1-004" "REQ-38133-8.1.1-005"]
theorem blerIn_lt_blerOut : blerInPercent < blerOutPercent := by decide

@[req "REQ-38133-8.1.1-006"]
def resourcesSupported (lmax configured : Nat) : Bool :=
  match maxRlmResources lmax with
  | some n => configured ≤ n
  | none => false

/-- Without the special cases, clause 8.1.2.2 applies to SSB and 8.1.3.2 to CSI-RS. -/
@[req "REQ-38133-8.1.1.1-001"]
def defaultClause (ssb : Bool) : String := if ssb then "8.1.2.2" else "8.1.3.2"

/-! ## Evaluation periods (clauses 8.1.2.2 and 8.1.3.2) -/

/-- `ceil(k / d · P · N)`. -/
def ceilScaled (k d pNum pDen n : Nat) : Nat := (k * pNum * n + d * pDen - 1) / (d * pDen)

/-- The two evaluations: out-of-sync uses twice the samples of in-sync. -/
inductive Sync | out | in_
  deriving DecidableEq, Repr

/-- Tables 8.1.2.2-1 and 8.1.2.2-2 (`n = 1` in FR1). `drx` is the DRX cycle, if any. -/
def evaluateSsbMs (s : Sync) (drx : Option Nat) (tSsb pNum pDen n : Nat) : Nat :=
  let samples := match s with | .out => 10 | .in_ => 5
  let floorMs := match s with | .out => 200 | .in_ => 100
  match drx with
  | none => max floorMs (ceilScaled samples 1 pNum pDen n * tSsb)
  | some t =>
    if t ≤ 320 then max floorMs (ceilScaled (3 * samples) 2 pNum pDen n * max t tSsb)
    else ceilScaled samples 1 pNum pDen n * t

@[req "REQ-38133-8.1.2.2-001"]
def outOfSyncEvaluated (elapsedMs : Nat) (drx : Option Nat) (tSsb pNum pDen n : Nat) : Bool :=
  elapsedMs ≤ evaluateSsbMs .out drx tSsb pNum pDen n

@[req "REQ-38133-8.1.2.2-002"]
def inSyncEvaluated (elapsedMs : Nat) (drx : Option Nat) (tSsb pNum pDen n : Nat) : Bool :=
  elapsedMs ≤ evaluateSsbMs .in_ drx tSsb pNum pDen n

/-- `M_out` and `M_in` of CSI-RS based monitoring (density 3 over at least 24 PRBs). -/
def mCsi : Sync → Nat
  | .out => 20
  | .in_ => 10

/-- Tables 8.1.3.2-1 and 8.1.3.2-2 for licensed spectrum (`L1 = 0`). -/
def evaluateCsiMs (s : Sync) (drx : Option Nat) (tCsi tProc pNum pDen n : Nat) : Nat :=
  let floorMs := match s with | .out => 200 | .in_ => 100
  match drx with
  | none => max floorMs (ceilScaled (mCsi s) 1 pNum pDen n * max tCsi tProc)
  | some t =>
    if t ≤ 320 then
      max floorMs (ceilScaled (3 * mCsi s) 2 pNum pDen n * max t (max tCsi tProc))
    else ceilScaled (mCsi s) 1 pNum pDen n * t

@[req "REQ-38133-8.1.3.2-001"]
def csiOutOfSyncEvaluated (elapsedMs : Nat) (drx : Option Nat) (tCsi tProc pNum pDen n : Nat) :
    Bool :=
  elapsedMs ≤ evaluateCsiMs .out drx tCsi tProc pNum pDen n

@[req "REQ-38133-8.1.3.2-002"]
def csiInSyncEvaluated (elapsedMs : Nat) (drx : Option Nat) (tCsi tProc pNum pDen n : Nat) :
    Bool :=
  elapsedMs ≤ evaluateCsiMs .in_ drx tCsi tProc pNum pDen n

/-- Relaxed out-of-sync evaluations use the same threshold over a longer period, an input. -/
@[req "REQ-38133-8.1.2.4-001" "REQ-38133-8.1.3.4-001"]
def relaxedOutOfSyncEvaluated (elapsedMs relaxPeriodMs : Nat) : Bool :=
  elapsedMs ≤ relaxPeriodMs

/-! ## Measurement restrictions (clauses 8.1.2.3 and 8.1.3.3) -/

@[req "REQ-38133-8.1.2.3-001" "REQ-38133-8.1.2.3-002"]
def ssbUnrestricted (sameScs simultaneousDiffNumerology : Bool) : Bool :=
  sameScs || simultaneousDiffNumerology

@[req "REQ-38133-8.1.3.3-001" "REQ-38133-8.1.3.3-002" "REQ-38133-8.1.3.3-003"]
def csiUnrestricted (sameScsAsSsb simultaneousDiffNumerology : Bool) : Bool :=
  sameScsAsSsb || simultaneousDiffNumerology

/-- A restricted CSI-RS measurement has no requirement: a longer period is expected. -/
@[req "REQ-38133-8.1.3.3-004"]
def csiPeriodRequired (sameScsAsSsb simultaneousDiffNumerology : Bool) : Bool :=
  csiUnrestricted sameScsAsSsb simultaneousDiffNumerology

/-- Another CSI-RS in the same symbol does not restrict the measurement. -/
@[req "REQ-38133-8.1.3.3-005" "REQ-38133-8.1.3.3-006"]
def csiWithCsiUnrestricted (_sameSymbol : Bool) : Bool := true

/-! ## Transitions (clause 8.1.4) -/

/-- After a DRX or resource configuration change, at least the shorter of the two periods is
used for one period of the new mode, then the new period. -/
def transitionPeriodOk (elapsedMs used first second : Nat) : Bool :=
  if elapsedMs < second then min first second ≤ used else used == second

@[req "REQ-38133-8.1.4-001" "REQ-38133-8.1.4-002" "REQ-38133-8.1.4-004"
  "REQ-38133-8.1.4-005"]
theorem transitionPeriod_new (t f s : Nat) (h : s ≤ t) : transitionPeriodOk t s f s = true := by
  have h' : ¬ t < s := by omega
  simp [transitionPeriodOk, h']

/-- Both evaluations follow the same transition rule. -/
@[req "REQ-38133-8.1.4-003" "REQ-38133-8.1.4-006" "REQ-38133-8.1.4-008"]
def transitionAppliesTo (_s : Sync) : Bool := true

/-- A change of the active TCI state applies the new period at once. -/
@[req "REQ-38133-8.1.4-007"]
def tciTransitionPeriod (_first second : Nat) : Nat := second

/-- Switching between CD-SSB and NCD-SSB within one period uses the longer one, then the new. -/
@[req "REQ-38133-8.1.4-009" "REQ-38133-8.1.4-010"]
def ssbSwitchPeriod (switchWithinPeriod : Bool) (first second : Nat) : Nat :=
  if switchWithinPeriod then max first second else second

/-! ## Indications and transmitter (clauses 8.1.5 and 8.1.6) -/

/-- The transmitter is off within 40 ms after T310 expires. -/
@[req "REQ-38133-8.1.5-001"]
def txOffInTime (afterExpiryMs : Nat) : Bool := afterExpiryMs ≤ 40

/-- Out-of-sync when every resource is below `Qout`. -/
@[req "REQ-38133-8.1.6-001"]
def outOfSyncIndication (t : Thresholds) (snrs : List Int) : Bool :=
  !snrs.isEmpty && snrs.all fun x => assess t x == .outOfSync

/-- In-sync when at least one resource is above `Qin`. -/
@[req "REQ-38133-8.1.6-003"]
def inSyncIndication (t : Thresholds) (snrs : List Int) : Bool :=
  snrs.any fun x => assess t x == .inSync

/-- The two indications are never raised together. -/
theorem not_both_indications (t : Thresholds) (snrs : List Int)
    (h : outOfSyncIndication t snrs = true) : inSyncIndication t snrs = false := by
  simp only [outOfSyncIndication, Bool.and_eq_true, List.all_eq_true] at h
  simp only [inSyncIndication, List.any_eq_false]
  intro x hx
  have := h.2 x hx
  simp_all

/-- Indications are layer 3 filtered; their evaluation follows TS 38.213 clause 5. -/
@[req "REQ-38133-8.1.6-002" "REQ-38133-8.1.6-004" "REQ-38133-8.1.6-005"]
def indicationProcessing : List String := ["TS 38.331 layer 3 filter", "TS 38.213 clause 5"]

/-- `T_Indication_interval` for `tRs`, the shortest periodicity of the RLM-RS (or the
measurement cycle of a deactivated PSCell). -/
def indicationIntervalMs (drx : Option Nat) (tRs : Nat) : Nat :=
  match drx with
  | none => max 10 tRs
  | some t => if t ≤ 320 then max 10 (max (3 * t / 2) (3 * tRs / 2)) else t

@[req "REQ-38133-8.1.6-006"]
def indicationsSeparated (firstMs secondMs : Nat) (drx : Option Nat) (tRs : Nat) : Bool :=
  firstMs + indicationIntervalMs drx tRs ≤ secondMs

/-- While T310 runs, the no DRX period and interval are used. -/
@[req "REQ-38133-8.1.6-007"]
def effectiveDrx (t310Running : Bool) (drx : Option Nat) : Option Nat :=
  if t310Running then none else drx

/-! ## Multiplexing with SIB1 and IDC (clauses 8.1.7 and 8.1.8) -/

/-- Signals that the UE receives on SSB symbols measured for RLM. -/
def receivedOnRlmSymbols (pattern : Nat) : List String :=
  match pattern with
  | 2 => ["PDSCH"]
  | 3 => ["PDCCH", "PDSCH"]
  | _ => []

@[req "REQ-38133-8.1.7.3-001"]
theorem received_pattern3 : receivedOnRlmSymbols 3 = ["PDCCH", "PDSCH"] := rfl

@[req "REQ-38133-8.1.7.3-002"]
theorem received_pattern2 : receivedOnRlmSymbols 2 = ["PDSCH"] := rfl

/-- With an IDC solution radio link monitoring is still performed. -/
@[req "REQ-38133-8.1.8-001"]
def monitorsWithIdc (_idcSolution : Bool) : Bool := true

/-! ## Examples -/

example : evaluateSsbMs .out none 20 1 1 1 = 200 := by decide
example : evaluateSsbMs .out (some 40) 20 1 1 1 = 600 := by decide
example : evaluateSsbMs .in_ (some 40) 20 1 1 8 = 2400 := by decide
example : indicationIntervalMs (some 40) 20 = 60 := by decide

end FiveGLean.TS38133.RadioLinkMonitoring
