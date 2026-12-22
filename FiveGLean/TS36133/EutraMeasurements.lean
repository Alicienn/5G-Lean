/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Tactic.SplitIfs

/-!
# TS 36.133 clause 8.1.2: E-UTRA intra-frequency and inter-frequency measurements

Cell identification time, measurement period and number of cells to measure, for E-UTRA FDD
and TDD (the intra-frequency requirements are the same for both). Times are in ms.

The expressions for the identification times and for the number of cells measured with gaps are
equation objects that the text conversion leaves blank; they were read from the rendered
document (with libreoffice-math). The DRX tables for non-uniform gap patterns are not modelled.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-! ## Intra-frequency, no DRX -/

/-- Basic intra-frequency identification time. -/
def intraBasicIdentifyMs : Nat := 800

/-- Intra-frequency measurement period in RRC_CONNECTED without DRX. -/
def intraPeriodMs : Nat := 200

/-- Identification time of a new intra-frequency cell without DRX:
`800 * 200 / T_intra`, where `tIntraMs` is the time available for intra-frequency measurements
in each measurement period (200 without gaps). It includes one measurement. -/
@[req "REQ-36133-8.1.2.2.1.1-001" "REQ-36133-8.1.2.2.1.1-003" "REQ-36133-8.1.2.2.2.1-001"
  "REQ-36133-8.1.2.2.2.1-003"]
def intraIdentifyMs (tIntraMs : Nat) : Nat := intraBasicIdentifyMs * intraPeriodMs / tIntraMs

/-- Number of identified intra-frequency cells the UE measures: 8 without gaps,
`floor (8 * T_intra / 200)` with gaps activated. -/
@[req "REQ-36133-8.1.2.2.1.1-004" "REQ-36133-8.1.2.2.1.1-005" "REQ-36133-8.1.2.2.2.1-004"
  "REQ-36133-8.1.2.2.2.1-005"]
def intraCells (gaps : Bool) (tIntraMs : Nat) : Nat :=
  if gaps then 8 * tIntraMs / intraPeriodMs else 8

/-- With gaps the UE still measures at least 8 of the identified cells, at a possibly lower
reporting rate, when more cells than the guaranteed number are identified. -/
@[req "REQ-36133-8.1.2.2.1.1-006" "REQ-36133-8.1.2.2.2.1-006"]
def intraMeasuredCells (identified : Nat) : Nat := min identified 8

/-- Without interruption by gaps, identification takes the basic 800 ms. -/
theorem intraIdentifyMs_no_gap : intraIdentifyMs 200 = 800 := by decide

/-! ## Intra-frequency, DRX and eDRX -/

/-- High-speed configuration of the UE. -/
inductive HighSpeedFlag
  | none
  /-- `highSpeedEnhancedMeasFlag`. -/
  | enhanced
  /-- `highSpeedEnhMeasFlag2-r16`. -/
  | enhanced2

/-- Intra-frequency identification time with a DRX cycle of at most 2.56 s. -/
@[req "REQ-36133-8.1.2.2.1.2-001" "REQ-36133-8.1.2.2.1.2-003" "REQ-36133-8.1.2.2.1.2-004"]
def intraIdentifyDrxMs (flag : HighSpeedFlag) (drxMs : Nat) : Option Nat :=
  if drxMs ≤ 40 then some 800
  else if 2560 < drxMs then none
  else match flag with
    | .none =>
      if drxMs ≤ 80 then some (40 * drxMs)
      else if drxMs = 128 then some 3200
      else some (20 * drxMs)
    | .enhanced =>
      if drxMs ≤ 80 then some (15 * drxMs)
      else if drxMs ≤ 1280 then some (10 * drxMs)
      else some (20 * drxMs)
    | .enhanced2 =>
      if drxMs ≤ 80 then some (15 * drxMs)
      else if drxMs < 1280 then some (10 * drxMs)
      else if drxMs = 1280 then some (8 * drxMs)
      else some (20 * drxMs)

/-- TDD has the same DRX identification table as FDD. -/
@[req "REQ-36133-8.1.2.2.2.2-001" "REQ-36133-8.1.2.2.2.2-003" "REQ-36133-8.1.2.2.2.2-004"]
def tddIntraIdentifyDrxMs (flag : HighSpeedFlag) (drxMs : Nat) : Option Nat :=
  intraIdentifyDrxMs flag drxMs

/-- Intra-frequency identification time with an eDRX cycle of more than 2.56 s and at most
10.24 s: 20 cycles. -/
@[req "REQ-36133-8.1.2.2.1.2-002" "REQ-36133-8.1.2.2.2.2-002"]
def intraIdentifyEdrxMs (edrxMs : Nat) : Option Nat :=
  if 2560 < edrxMs ∧ edrxMs ≤ 10240 then some (20 * edrxMs) else none

/-- Intra-frequency measurement period in DRX (up to 2.56 s) or eDRX (up to 10.24 s): 200 ms
up to a 40 ms cycle, 5 cycles beyond; fewer cycles for high-speed UEs. -/
@[req "REQ-36133-8.1.2.2.1.2-006" "REQ-36133-8.1.2.2.2.2-006"]
def intraMeasurePeriodDrxMs (highSpeed : Bool) (cycleMs : Nat) : Option Nat :=
  if cycleMs ≤ 40 then some 200
  else if 10240 < cycleMs then none
  else if 2560 < cycleMs then some (5 * cycleMs)
  else if !highSpeed then some (5 * cycleMs)
  else if cycleMs ≤ 80 then some (4 * cycleMs)
  else if cycleMs ≤ 1280 then some (3 * cycleMs)
  else some (5 * cycleMs)

/-- A high-speed UE never measures more slowly than a normal one. -/
theorem intraMeasurePeriodDrxMs_highSpeed_le (cycle : Nat) :
    ∀ h ∈ intraMeasurePeriodDrxMs true cycle, ∀ n ∈ intraMeasurePeriodDrxMs false cycle,
      h ≤ n := by
  intro h hh n hn
  simp only [intraMeasurePeriodDrxMs, Bool.not_true, Bool.not_false, ite_true] at hh hn
  split_ifs at hh hn <;> simp at hh hn <;> omega

/-! ## Inter-frequency, no DRX -/

/-- Performance group of a frequency layer: the scaling `K` and the number of layers in the
group (`K_n N_freq,n` for normal, `K_r N_freq,r` for reduced performance). -/
structure InterLayers where
  /-- Scaling factor `K` of the group. -/
  k : Nat
  /-- Number of frequency layers monitored in the group. -/
  nFreq : Nat

/-- A per-CC gap or parallel-measurement UE reports the effective number of layers, which may
not exceed the configured number. -/
@[req "REQ-36133-8.1.2.3.1.1-005" "REQ-36133-8.1.2.3.2.1-005"]
def effectiveLayersValid (effective configured : Nat) : Bool := effective ≤ configured

/-- Identification time of a new FDD inter-frequency cell without non-uniform gaps:
`480 * 480 / T_inter1 * N_freq * K`. `tInter1Ms` is the gap time of `tinter1`. -/
@[req "REQ-36133-8.1.2.3.1.1-001" "REQ-36133-8.1.2.3.1.1-003"]
def interIdentifyMs (tInter1Ms : Nat) (l : InterLayers) : Nat :=
  480 * 480 / tInter1Ms * l.nFreq * l.k

/-- Identification time of a new FDD inter-frequency cell with non-uniform gaps:
`8 * T_burst * N_freq`. -/
@[req "REQ-36133-8.1.2.3.1.1-002"]
def fddInterIdentifyNonUniformMs (tBurstMs nFreq : Nat) : Nat := 8 * tBurstMs * nFreq

/-- Inter-frequency measurement period of an FDD UE without non-uniform gaps: 480 ms per layer
with a 6 resource block measurement bandwidth, 240 ms with 50 resource blocks. A category
1bis UE needs twice as long. -/
@[req "REQ-36133-8.1.2.3.1.1-016" "REQ-36133-8.1.2.3.1.1-017" "REQ-36133-8.1.2.3.1.1-018"
  "REQ-36133-8.1.2.3.1.1-019"]
def fddInterPeriodMs (cat1bis wideband : Bool) (l : InterLayers) : Nat :=
  (if wideband then 240 else 480) * (if cat1bis then 2 else 1) * l.k * l.nFreq

/-- TDD measurement configurations of table 8.1.2.3.2.1-1 (rows 0 to 3). -/
inductive TddInterConfig
  | cfg0
  | cfg1
  | cfg2
  | cfg3

/-- Whether a TDD configuration is 2 or 3, which takes longer to identify a cell. -/
def TddInterConfig.isLong : TddInterConfig → Bool
  | .cfg2 | .cfg3 => true
  | .cfg0 | .cfg1 => false

/-- Identification time of a new TDD inter-frequency cell without non-uniform gaps:
`480 * 480 / T_inter1 * N_freq`, plus `240 * N_freq` with configuration 2 or 3. The factor `K`
of the performance group appears only in the per-CC gap and parallel measurement expression
(`perCc`, see AMB-3613311). -/
@[req "REQ-36133-8.1.2.3.2.1-001" "REQ-36133-8.1.2.3.2.1-003"]
def tddInterIdentifyMs (perCc : Bool) (cfg : TddInterConfig) (tInter1Ms : Nat)
    (l : InterLayers) : Nat :=
  480 * 480 / tInter1Ms * l.nFreq * (if perCc then l.k else 1) +
    if cfg.isLong then 240 * l.nFreq else 0

/-- Identification time of a new TDD inter-frequency cell with non-uniform gaps:
`8 * T_burst * N_freq`, plus half a burst per layer with configuration 2 or 3. -/
@[req "REQ-36133-8.1.2.3.2.1-002"]
def tddInterIdentifyNonUniformMs (cfg : TddInterConfig) (tBurstMs nFreq : Nat) : Nat :=
  8 * tBurstMs * nFreq + if cfg.isLong then tBurstMs * nFreq / 2 else 0

/-- Configurations 2 and 3 cost exactly `240 * N_freq` more. -/
theorem tddInterIdentifyMs_long (perCc : Bool) (t : Nat) (l : InterLayers) :
    tddInterIdentifyMs perCc .cfg2 t l = tddInterIdentifyMs perCc .cfg0 t l + 240 * l.nFreq := by
  simp [tddInterIdentifyMs, TddInterConfig.isLong]

/-- Inter-frequency measurement period of a TDD UE; a category 1bis UE needs twice as long. -/
@[req "REQ-36133-8.1.2.3.2.1-017" "REQ-36133-8.1.2.3.2.1-018" "REQ-36133-8.1.2.3.2.1-019"
  "REQ-36133-8.1.2.3.2.1-020"]
def tddInterPeriodMs (cat1bis : Bool) (cfg : TddInterConfig) (l : InterLayers) : Nat :=
  let base := match cfg with
    | .cfg0 => 480
    | .cfg1 => 240
    | .cfg2 => 720
    | .cfg3 => 480
  base * (if cat1bis then 2 else 1) * l.k * l.nFreq

/-- Gap pattern 1 (30 ms of gap time per 480 ms) takes twice as long as pattern 0 (60 ms). -/
theorem interIdentifyMs_gp (l : InterLayers) :
    interIdentifyMs 30 l = 2 * interIdentifyMs 60 l := by
  simp only [interIdentifyMs, Nat.mul_assoc]; omega

/-! ## Inter-frequency, DRX and eDRX -/

/-- Inter-frequency identification time with DRX from 0.256 s: cycles per layer depend on the
gap repetition period (80 ms or shorter). Up to 0.16 s the requirement without DRX applies. -/
@[req "REQ-36133-8.1.2.3.1.2-001" "REQ-36133-8.1.2.3.2.2-001"]
def interIdentifyDrxMs (gap80 : Bool) (drxMs : Nat) (l : InterLayers) : Option Nat :=
  if drxMs ≤ 160 ∨ 2560 < drxMs then none
  else
    let cycles :=
      if drxMs = 256 ∧ gap80 then 30 else if drxMs = 320 ∧ gap80 then 24 else 20
    some (cycles * drxMs * l.k * l.nFreq)

/-- Inter-frequency identification time with eDRX up to 10.24 s: 20 cycles per layer. -/
@[req "REQ-36133-8.1.2.3.1.2-001" "REQ-36133-8.1.2.3.2.2-001"]
def interIdentifyEdrxMs (edrxMs : Nat) (l : InterLayers) : Option Nat :=
  if 2560 < edrxMs ∧ edrxMs ≤ 10240 then some (20 * edrxMs * l.k * l.nFreq) else none

/-- Number of cycles per layer of the inter-frequency measurement period in DRX or eDRX.
A category 1bis UE needs 10 cycles; in eDRX its reduced performance table gives 5, as written
(see AMB-3613310). -/
def interMeasureCycles (cat1bis edrx reduced : Bool) : Nat :=
  if !cat1bis then 5
  else if edrx && reduced then 5
  else 10

/-- Inter-frequency measurement period in DRX from above 0.08 s to 2.56 s, or in eDRX up to
10.24 s. Up to 0.08 s the period without DRX applies (`none`). -/
@[req "REQ-36133-8.1.2.3.1.2-013" "REQ-36133-8.1.2.3.1.2-015"]
def fddInterMeasurePeriodDrxMs (cat1bis reduced : Bool) (cycleMs : Nat) (l : InterLayers) :
    Option Nat :=
  if cycleMs ≤ 80 ∨ 10240 < cycleMs then none
  else some (interMeasureCycles cat1bis (2560 < cycleMs) reduced * cycleMs * l.k * l.nFreq)

/-- TDD measurement period in DRX: as FDD, except that with configuration 2 the period
without DRX still applies at a 128 ms cycle. -/
@[req "REQ-36133-8.1.2.3.2.2-013" "REQ-36133-8.1.2.3.2.2-015"]
def tddInterMeasurePeriodDrxMs (cat1bis reduced : Bool) (cfg : TddInterConfig)
    (cycleMs : Nat) (l : InterLayers) : Option Nat :=
  match cfg with
  | .cfg2 =>
    if cycleMs = 128 then none else fddInterMeasurePeriodDrxMs cat1bis reduced cycleMs l
  | _ => fddInterMeasurePeriodDrxMs cat1bis reduced cycleMs l

/-- Every UE that reports a DRX inter-frequency period reports at least 5 cycles per layer. -/
theorem interMeasureCycles_ge (cat1bis edrx reduced : Bool) :
    5 ≤ interMeasureCycles cat1bis edrx reduced := by
  cases cat1bis <;> cases edrx <;> cases reduced <;> decide

end FiveGLean.TS36133
