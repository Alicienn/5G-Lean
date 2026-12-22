/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 7.6: radio link monitoring of the PCell and PSCell

Qout and Qin evaluation periods, Layer 1 indication interval and the parameters of the
hypothetical PDCCH transmission that defines the thresholds. Times are in ms; block error
rates in units of 0.1 %. The radio measurement itself (mapping of the link to a hypothetical
block error rate) is implementation defined and is an input.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- The two thresholds. -/
inductive RlmThreshold where
  | qout
  | qin
  deriving Repr, DecidableEq

/-- Block error rate (0.1 %) of the hypothetical PDCCH transmission that defines a
threshold: 10 % for Qout, 2 % for Qin. -/
@[req "REQ-36133-7.6.1-004" "REQ-36133-7.6.1-005"]
def thresholdBler : RlmThreshold → Nat
  | .qout => 100
  | .qin => 20

/-- A Layer 1 indication. -/
inductive RlmIndication where
  | outOfSync
  | inSync
  deriving Repr, DecidableEq

/-- The indication for an estimated hypothetical block error rate: out-of-sync if the link is
worse than Qout, in-sync if it is better than Qin, nothing in between. -/
@[req "REQ-36133-7.6.1-003"]
def rlmIndication (bler : Nat) : Option RlmIndication :=
  if thresholdBler .qout < bler then some .outOfSync
  else if bler < thresholdBler .qin then some .inSync
  else none

/-- Channel bandwidth classes of the Table 7.6.1-1 rows. -/
inductive RlmBandwidth where
  /-- 1.4 MHz. -/
  | bw1_4
  /-- From 3 MHz, below 10 MHz. -/
  | bw3to10
  /-- 10 MHz and above. -/
  | bw10up
  deriving Repr, DecidableEq

/-- Parameters of the hypothetical PDCCH/PCFICH transmission of a threshold. Energy ratios are
relative to the reference signal energy, in dB. -/
structure PdcchHypothesis where
  dciFormat : String
  controlSymbols : Nat
  aggregationLevel : Nat
  pdcchRatioDb : Int
  pcfichRatioDb : Int
  deriving Repr, DecidableEq

/-- Tables 7.6.1-1 and 7.6.1-2. `singlePort` is true when one antenna port carries the
cell-specific reference signals (otherwise two or four). The bandwidth limits of the control
symbol rows are read as in AMB-3613308. -/
def pdcchHypothesis (th : RlmThreshold) (bw : RlmBandwidth) (singlePort : Bool) :
    PdcchHypothesis :=
  let symbols := match bw with
    | .bw1_4 => 4
    | .bw3to10 => 3
    | .bw10up => 2
  match th with
  | .qout =>
    ⟨"1A", symbols, if bw = .bw1_4 then 4 else 8,
      if singlePort then 4 else 1, if singlePort then 4 else 1⟩
  | .qin =>
    ⟨"1C", symbols, 4, if singlePort then 0 else -3, if singlePort then 4 else 1⟩

/-- DRX mode of the monitored cell group (MCG for the PCell, SCG for the PSCell). -/
inductive DrxMode where
  | noDrx
  | drx (cycleMs : Nat)
  | edrxConn (cycleMs : Nat)
  deriving Repr, DecidableEq

/-- Non-DRX evaluation periods: 200 ms for Qout, 100 ms for Qin. -/
@[req "REQ-36133-7.6.2.1-001" "REQ-36133-7.6.2.1-003"]
def noDrxPeriodMs : RlmThreshold → Nat
  | .qout => 200
  | .qin => 100

/-- Table 7.6.2.2-1: the number of DRX cycles of the evaluation period for a cycle above
10 ms and at most 2560 ms. -/
def drxCycles (cycleMs : Nat) : Option Nat :=
  if cycleMs ≤ 40 then some 20
  else if cycleMs ≤ 640 then some 10
  else if cycleMs ≤ 2560 then some 5
  else none

/-- Table 7.6.2.2-2 (restricted measurement subframes). -/
def restrictedDrxCycles (cycleMs : Nat) : Option Nat :=
  if cycleMs ≤ 40 then some 40
  else if cycleMs ≤ 160 then some 20
  else if cycleMs ≤ 640 then some 10
  else if cycleMs ≤ 2560 then some 5
  else none

/-- Evaluation period of a threshold (ms), `none` for a cycle outside the tables. A DRX cycle
of at most 10 ms uses the non-DRX values; `restricted` selects Table 7.6.2.2-2. -/
@[req "REQ-36133-7.6.2.2-002" "REQ-36133-7.6.2.2-004"]
def evaluationPeriodMs (th : RlmThreshold) (restricted : Bool) : DrxMode → Option Nat
  | .noDrx => some (noDrxPeriodMs th)
  | .drx c =>
    if c ≤ 10 then some (noDrxPeriodMs th)
    else ((if restricted then restrictedDrxCycles c else drxCycles c).map (· * c))
  | .edrxConn c => if 2560 < c ∧ c ≤ 10240 then some (5 * c) else none

/-- While T310 (PCell) or T313 (PSCell) runs, recovery is monitored with the non-DRX
period. -/
@[req "REQ-36133-7.6.2.2-010"]
def periodWithRecoveryTimer (timerRunning : Bool) (th : RlmThreshold) (restricted : Bool)
    (m : DrxMode) : Option Nat :=
  if timerRunning then some (noDrxPeriodMs th) else evaluationPeriodMs th restricted m

/-- Minimum spacing (ms) of two successive Layer 1 indications: 10 ms, or the DRX or eDRX
cycle of the cell group if longer. -/
@[req "REQ-36133-7.6.2.1-007" "REQ-36133-7.6.2.2-007" "REQ-36133-7.6.2.2-008"
  "REQ-36133-7.6.2.2-009"]
def minIndicationIntervalMs : DrxMode → Nat
  | .noDrx => 10
  | .drx c => max 10 c
  | .edrxConn c => max 10 c

/-- Shortest evaluation period allowed `elapsedMs` after a change of DRX mode or cycle: during
one evaluation period of the new mode it is at least the minimum of the old and new periods,
then the new one applies (`oldMs`, `newMs` are the two periods). -/
@[req "REQ-36133-7.6.2.3-001" "REQ-36133-7.6.2.3-002"]
def minPeriodAfterTransitionMs (oldMs newMs elapsedMs : Nat) : Nat :=
  if elapsedMs < newMs then min oldMs newMs else newMs

/-- Latest instant (ms) at which the transmitter of the cell group is off after expiry of its
timer (T310 for the PCell, T313 for the PSCell). -/
@[req "REQ-36133-7.6.2.1-008"]
def txOffDeadlineMs (expiryMs : Nat) : Nat := expiryMs + 40

/-- The PSCell requirements apply when T313, N313 and N314 are configured. -/
@[req "REQ-36133-7.6.1-001"]
def pscellRlmApplies (t313 n313 n314 : Bool) : Bool := t313 && n313 && n314

/-- Condition for radio link monitoring during SRS carrier based switching: at least one
downlink subframe is available in the PCell, and in the PSCell if configured. -/
@[req "REQ-36133-7.6.1-009" "REQ-36133-7.6.1-010" "REQ-36133-7.6.1-011"]
def srsSwitchingRlmApplies (pcellSubframes : Nat) (pscellSubframes : Option Nat) : Bool :=
  decide (0 < pcellSubframes) &&
    match pscellSubframes with
    | some n => decide (0 < n)
    | none => true

/-! ## Properties -/

/-- No estimate is both out-of-sync and in-sync: between the two thresholds there is no
indication. -/
theorem no_indication_between (b : Nat) (h1 : 20 ≤ b) (h2 : b ≤ 100) :
    rlmIndication b = none := by
  have ho : ¬ thresholdBler .qout < b := by simp only [thresholdBler]; omega
  have hi : ¬ b < thresholdBler .qin := by simp only [thresholdBler]; omega
  simp [rlmIndication, ho, hi]

/-- DRX never shortens an evaluation period below the non-DRX one. -/
theorem noDrx_le_evaluationPeriod (th : RlmThreshold) (r : Bool) (c p : Nat)
    (h : evaluationPeriodMs th r (.drx c) = some p) : noDrxPeriodMs th ≤ p := by
  have hb : noDrxPeriodMs th ≤ 200 := by cases th <;> decide
  by_cases hc : c ≤ 10
  · simp [evaluationPeriodMs, hc] at h
    omega
  · simp only [evaluationPeriodMs, ite_eq_right hc, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    have h20 : 200 ≤ k * c := by
      cases r <;> simp only [drxCycles, restrictedDrxCycles, Bool.false_eq_true, ite_true,
        ite_false] at hk <;> (repeat' split at hk) <;> simp at hk <;> subst hk <;> omega
    omega

/-- With restricted measurement subframes the period is never shorter. -/
theorem restricted_not_shorter (c a b : Nat) (ha : drxCycles c = some a)
    (hb : restrictedDrxCycles c = some b) : a ≤ b := by
  unfold drxCycles at ha
  unfold restrictedDrxCycles at hb
  repeat' split at ha
  all_goals repeat' split at hb
  all_goals simp at ha hb <;> omega

/-- The period is not monotone in the DRX cycle: at 40 ms it is longer than at 41 ms. -/
theorem period_drops_above_40ms :
    (evaluationPeriodMs .qout false (.drx 41)).getD 0 <
      (evaluationPeriodMs .qout false (.drx 40)).getD 0 := by decide

#guard evaluationPeriodMs .qout false (.drx 40) = some 800
#guard evaluationPeriodMs .qin true (.drx 160) = some 3200
#guard evaluationPeriodMs .qout false (.drx 10) = some 200
#guard evaluationPeriodMs .qout false (.edrxConn 5120) = some 25600
#guard rlmIndication 101 = some .outOfSync
#guard rlmIndication 19 = some .inSync
#guard (pdcchHypothesis .qin .bw10up false).pdcchRatioDb = -3

end FiveGLean.TS36133
