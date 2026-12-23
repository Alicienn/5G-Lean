/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.5.1: which signals decide the QCL of an aperiodic CSI-RS

When an aperiodic CSI-RS is scheduled below the beam switching threshold, the UE receives it
with the QCL assumption of another DL signal in the same symbols. This module says which signals
count as such, and the restrictions on aperiodic triggering.
-/

namespace FiveGLean.TS38214.CsiQclSignals

/-! ### The other DL signal -/

/-- The resource set of an aperiodic CSI-RS, as far as the beam switching rules look at it. -/
inductive SetKind where
  | trs | repetitionOff | repetitionOn | plain
  deriving DecidableEq, Repr

/-- The capability values reported by the UE. -/
structure Capability where
  /-- `beamSwitchTiming`, one of `{14, 28, 48, 224, 336} · 2^max(0, μ-3)` symbols. -/
  beamSwitchTiming : Nat
  /-- `beamSwitchTiming-r16` when `enableBeamSwitchTiming` is provided. -/
  r16 : Option Nat
  enabled : Bool
  deriving DecidableEq, Repr

/-- A DL signal in the symbols of the CSI-RS. -/
inductive Signal where
  | pdsch (offset pool : Nat)
  | aperiodicCsiRs (offset : Nat) (set : SetKind) (pool : Nat)
  | periodicCsiRs
  | semiPersistentCsiRs
  deriving DecidableEq, Repr

/-- The scheduling threshold of another aperiodic CSI-RS with `scale = 2^max(0, μ-3)`: the
reported value without `enableBeamSwitchTiming` (or for a tracking set); with it, `48 · scale`
for repetition off or neither parameter, and the reported `r16` value for repetition on. -/
def apThreshold (c : Capability) (scale : Nat) : SetKind → Nat
  | .trs => c.beamSwitchTiming
  | .repetitionOn => if c.enabled then c.r16.getD c.beamSwitchTiming else c.beamSwitchTiming
  | .repetitionOff | .plain => if c.enabled then 48 * scale else c.beamSwitchTiming

/-- A signal decides the QCL assumption when it is not itself below its threshold: PDSCH at or
above `timeDurationForQCL`, aperiodic CSI-RS at or above the beam switching threshold, and any
periodic or semi-persistent CSI-RS. -/
@[req "REQ-38214-5.2.1.5.1-030" "REQ-38214-5.2.1.5.1-035" "REQ-38214-5.2.1.5.1-039"
  "REQ-38214-5.2.1.5.1-077"]
def qualifies (c : Capability) (scale timeDurationForQcl : Nat) : Signal → Bool
  | .pdsch offset _ => decide (timeDurationForQcl ≤ offset)
  | .aperiodicCsiRs offset set _ => decide (apThreshold c scale set ≤ offset)
  | .periodicCsiRs | .semiPersistentCsiRs => true

/-- With two `coresetPoolIndex` values only signals of the pool of the triggering PDCCH count. -/
@[req "REQ-38214-5.2.1.5.1-026"]
def qualifiesInPool (c : Capability) (scale t triggerPool : Nat) (s : Signal) : Bool :=
  qualifies c scale t s &&
    match s with
    | .pdsch _ p | .aperiodicCsiRs _ _ p => p == triggerPool
    | _ => true

/-- A later scheduled signal qualifies if an earlier one did. -/
theorem qualifies_mono (c : Capability) (scale t a b : Nat) (p : Nat) (h : a ≤ b)
    (e : qualifies c scale t (.pdsch a p) = true) : qualifies c scale t (.pdsch b p) = true := by
  simp only [qualifies, decide_eq_true_eq] at e ⊢
  omega

/-- Of two TCI states of an overlapping PDSCH the first one applies. -/
@[req "REQ-38214-5.2.1.5.1-031"]
def appliedState (states : List Nat) : Option Nat := states.head?

/-! ### Restrictions -/

/-- Aperiodic CSI-RS is not multiplexed with PDSCH or aperiodic CSI-RS of another
`coresetPoolIndex`, nor with periodic or semi-persistent CSI-RS of another `typeD`. -/
@[req "REQ-38214-5.2.1.5.1-051" "REQ-38214-5.2.1.5.1-052"]
def overlapAllowed (pool otherPool : Nat) (typeD otherTypeD : Option Nat)
    (otherPeriodic : Bool) : Bool :=
  if otherPeriodic then typeD == otherTypeD else pool == otherPool

/-- At most one aperiodic CSI report request per slot of the cell group. -/
@[req "REQ-38214-5.2.1.5.1-005" "REQ-38214-5.2.1.5.1-008"]
def oneRequestPerSlot (slots : List Nat) : Bool := decide slots.Nodup

/-- A CSI report for a non-active DL BWP needs the capability. -/
@[req "REQ-38214-5.2.1.5.1-009" "REQ-38214-5.2.1.5.1-011"]
def triggerAllowed (bwpActive capability : Bool) : Bool := bwpActive || capability

/-- A BWP switch needed for the CSI-RS is indicated no later than the CSI trigger, with no other
switch between the trigger and the first CSI-RS symbol. -/
@[req "REQ-38214-5.2.1.5.1-013" "REQ-38214-5.2.1.5.1-014"]
def bwpSwitchAllowed (switchEnd triggerEnd csiRsStart : Nat) (otherSwitches : List Nat) : Bool :=
  decide (switchEnd ≤ triggerEnd) &&
    otherSwitches.all fun s => !decide (triggerEnd < s ∧ s < csiRsStart)

/-- One aperiodic CSI-RS resource has one TCI state across the resource sets with the same
triggering offset in one trigger state. -/
@[req "REQ-38214-5.2.1.5.1-006"]
def tciConsistent (entries : List (Nat × Nat × Nat)) : Bool :=
  entries.all fun a => entries.all fun b =>
    !(a.1 == b.1 && a.2.1 == b.2.1) || a.2.2 == b.2.2

/-- With several aperiodic resource sets in a resource setting, each trigger state selects
one. -/
@[req "REQ-38214-5.2.1.5.1-055"]
def selectedSet (sets : List Nat) (selection : Nat) : Option Nat := sets[selection]?

/-! ### Aperiodic CLI measurement resources -/

/-- Where the QCL assumption of an aperiodic CLI measurement resource comes from. -/
inductive CliQcl where
  /-- `qcl-Info` of the CSI triggering state. -/
  | qclInfo
  /-- The indicated DL or joint TCI state. -/
  | indicatedTci
  /-- One of the latest received PDSCH and the latest monitored CORESET. -/
  | latestPdschOrCoreset
  deriving DecidableEq, Repr

/-- `listed`: TCI states are configured in `CSI-AssociatedReportConfigInfo`; `unified`:
`unifiedTCI-StateType` is configured. A list without unified TCI states is not covered. -/
@[req "REQ-38214-5.2.1.5.1-048" "REQ-38214-5.2.1.5.1-049" "REQ-38214-5.2.1.5.1-050"]
def cliQcl (listed unified : Bool) : Option CliQcl :=
  match listed, unified with
  | true, true => some .qclInfo
  | false, true => some .indicatedTci
  | false, false => some .latestPdschOrCoreset
  | true, false => none

/-- A list of TCI states is only used with unified TCI states. -/
theorem cliQcl_qclInfo_iff (listed unified : Bool) :
    cliQcl listed unified = some .qclInfo ↔ listed = true ∧ unified = true := by
  cases listed <;> cases unified <;> simp [cliQcl]

/-- The scheduling offset of aperiodic CLI resources, in CLI symbols, is at least the beam
switching threshold `base` plus `d · 2^μCLI / 2^μPDCCH` (compared exactly). -/
@[req "REQ-38214-5.2.1.5.1-099"]
def cliOffsetAllowed (offset base d muCli muPdcch : Nat) : Bool :=
  decide (base * 2 ^ muPdcch + d * 2 ^ muCli ≤ offset * 2 ^ muPdcch)

/-- Without the additional delay only the threshold remains. -/
theorem cliOffsetAllowed_noDelay (offset base muCli muPdcch : Nat) :
    cliOffsetAllowed offset base 0 muCli muPdcch = decide (base ≤ offset) := by
  simp only [cliOffsetAllowed, Nat.zero_mul, Nat.add_zero, decide_eq_decide]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)

/-! ### Tests -/

example : apThreshold ⟨224, some 224, true⟩ 1 .repetitionOff = 48 := by decide
example : qualifies ⟨14, none, false⟩ 1 14 (.aperiodicCsiRs 13 .plain 0) = false := by decide
example : bwpSwitchAllowed 5 6 20 [30] = true := by decide
example : bwpSwitchAllowed 5 6 20 [10] = false := by decide

end FiveGLean.TS38214.CsiQclSignals
