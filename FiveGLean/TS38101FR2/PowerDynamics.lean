/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Channel

/-!
# TS 38.101-2 clauses 6.3 and 6.3A: output power dynamics

How low the UE can go, what it may still emit when off, and how accurately it
follows power control, for one carrier and for carrier aggregation.

The measurement bandwidth of each channel bandwidth is not an arbitrary number:
it is the transmission bandwidth of the widest configuration of any subcarrier
spacing plus one subcarrier (`measurementBandwidth_eq`).
-/

namespace FiveGLean.TS38101FR2

/-! ## Minimum output power (6.3.1) -/

/-- Minimum output power in dBm, tenths (Tables 6.3.1.x-1). -/
def minPower : PowerClass → Band → Bandwidth → Option Db
  | pc, b, bw =>
    let inBand : Bool :=
      match pc with
      | .pc1 => b != .n259
      | .pc2 | .pc3 | .pc4 => true
      | .pc5 | .pc6 => b == .n257 || b == .n258 || b == .n259 || b == .n261
      | .pc7 => b == .n257 || b == .n258 || b == .n261
    let inBandwidth : Bool :=
      if b = .n263 then bw != .b50 && bw != .b200
      else if pc = .pc7 then bw == .b50 || bw == .b100
      else bw.mhz ≤ 400
    if inBand && inBandwidth then
      some (match pc with
        | .pc1 => 40
        | .pc5 | .pc6 => -60
        | _ => -130)
    else none

/-- The measurement bandwidth in kHz of the minimum and OFF power. -/
def measurementBandwidth (b : Band) : Bandwidth → Nat
  | .b50 => 47580
  | .b100 => 95160
  | .b200 => 190200
  | .b400 => if b = .n263 then 381120 else 380280
  | .b800 => 715200
  | .b1600 => 1429440
  | .b2000 => 1705920

/-- Subcarrier spacings of the carriers of a band. -/
def bandScs (b : Band) : List Scs :=
  if b = .n263 then [.k120, .k480, .k960] else [.k60, .k120]

/-- Widest transmission bandwidth plus one subcarrier, over the spacings of the
band, in kHz. -/
def widestOccupied (b : Band) (bw : Bandwidth) : Nat :=
  (bandScs b).foldl (fun m s => match nrb s bw with
    | some n => max m (n * 12 * s.khz + s.khz)
    | none => m) 0

/-- The measurement bandwidth is the widest transmission bandwidth of the band plus
one subcarrier. -/
theorem measurementBandwidth_eq (b : Band) (bw : Bandwidth)
    (h : (b ≠ .n263 ∧ bw.mhz ≤ 400) ∨ (b = .n263 ∧ bw ≠ .b50 ∧ bw ≠ .b200)) :
    measurementBandwidth b bw = widestOccupied b bw := by
  cases b <;> cases bw <;> simp [Bandwidth.mhz] at h <;> decide

/-- A measured minimum output power (EIRP, beam locked) does not exceed the
table value of the class. -/
@[req "REQ-38101-2-6.3.1.1-001" "REQ-38101-2-6.3.1.2-001" "REQ-38101-2-6.3.1.3-001"
  "REQ-38101-2-6.3.1.4-001"]
def minPowerOk (pc : PowerClass) (b : Band) (bw : Bandwidth) (measured : Db) : Bool :=
  (minPower pc b bw).any fun l => decide (measured ≤ l)

/-! ## Transmit OFF power (6.3.2) and time masks (6.3.3) -/

/-- The transmit OFF power (TRP) does not exceed −35 dBm, in every band and
channel bandwidth. -/
@[req "REQ-38101-2-6.3.2-001"]
def offPowerOk (measured : Db) : Bool := decide (measured ≤ -350)

/-- A UE indicating `ul-GapFR2-r17` also meets the OFF power in a band whose uplink
is stopped in the activated gap. -/
@[req "REQ-38101-2-6.3.2-002"]
def ulGapOffOk (indicatesGap : Bool) (stopped : List Band) (measured : Band → Db) : Bool :=
  !indicatesGap || stopped.all fun b => offPowerOk (measured b)

/-- Consecutive short subslot transmissions share the transient period equally. -/
@[req "REQ-38101-2-6.3.3.9-001"]
def transientShared (before after : Nat) : Bool := before == after

/-! ## Carrier aggregation (6.3A) -/

/-- Minimum output power of each component carrier of intra-band carrier
aggregation; inter-band aggregation applies the single carrier values per
carrier. -/
@[req "REQ-38101-2-6.3A.1.1-001" "REQ-38101-2-6.3A.1.2-001" "REQ-38101-2-6.3A.1.3-001"]
def caMinPowerOk (pc : PowerClass) (carriers : List (Band × Bandwidth × Db)) : Bool :=
  carriers.all fun c => minPowerOk pc c.1 c.2.1 c.2.2

/-- OFF power per component carrier. -/
@[req "REQ-38101-2-6.3A.2-001"]
def caOffPowerOk (perCarrier : List Db) : Bool := perCarrier.all offPowerOk

/-- The OFF period of the ON/OFF mask applies to a carrier only while all the
carriers are off. -/
@[req "REQ-38101-2-6.3A.3-001"]
def offPeriodApplies (carriersOn : List Bool) : Bool := carriersOn.all (!·)

theorem offPeriodApplies_iff (carriersOn : List Bool) :
    offPeriodApplies carriersOn = true ↔ true ∉ carriersOn := by
  simp [offPeriodApplies, List.all_eq_true]

/-! ## Power control (6.3.4) -/

/-- The intermediate power point `P_int = P_max − 12 dB`. -/
def pInt (pMax : Db) : Db := pMax - 120

/-- Absolute power tolerance (Table 6.3.4.2-1): 14 dB from `P_min` to `P_int`,
12 dB above up to `P_max`. -/
def absoluteTolerance (p pMin pMax : Db) : Option Db :=
  if pMin ≤ p ∧ p ≤ pInt pMax then some 140
  else if pInt pMax < p ∧ p ≤ pMax then some 120
  else none

/-- Relative power tolerance for a step `∆P` (Tables 6.3.4.3-1 and -2); `low`
selects the range up to `P_int`. -/
def relativeTolerance (low : Bool) (step : Db) : Db :=
  if step < 20 then (if low then 50 else 30)
  else if step < 30 then (if low then 60 else 40)
  else if step < 40 then (if low then 70 else 50)
  else if step < 100 then (if low then 80 else 60)
  else if step < 150 then (if low then 100 else 80)
  else (if low then 110 else 90)

/-- A larger step never has a smaller tolerance. -/
theorem relativeTolerance_mono (low : Bool) (a b : Int) (h : a ≤ b) :
    relativeTolerance low a ≤ relativeTolerance low b := by
  unfold relativeTolerance
  repeat' split
  all_goals omega

/-- The upper range is tighter than the lower one. -/
theorem relativeTolerance_high_le (step : Int) :
    relativeTolerance false step ≤ relativeTolerance true step := by
  unfold relativeTolerance
  simp only [Bool.false_eq_true, ite_false, ite_true]
  repeat' split
  all_goals omega

/-- A monotonic power sweep, as `(step, measured error)`: at most 3 errors exceed
the tolerance of their step, and those stay within 11 dB. -/
def sweepOk (low : Bool) (samples : List (Db × Db)) : Bool :=
  let exceptions := samples.filter fun s => decide (relativeTolerance low s.1 < s.2)
  decide (exceptions.length ≤ 3) && exceptions.all fun s => decide (s.2 ≤ 110)

/-- Aggregate power tolerance over 21 ms with 0 dB power control commands
(Tables 6.3.4.4-1 and -2): 5.5 dB in the lower range, 3.5 dB in the upper one. -/
def aggregateTolerance (low : Bool) : Db := if low then 55 else 35

/-! ## Power control in carrier aggregation (6.3A.4) -/

/-- A transmitted subframe of one component carrier. -/
structure CcSample where
  /-- Average power spectral density, linear units. -/
  psd : Nat
  /-- Power step from the reference subframe and measured error of it. -/
  step : Db
  error : Db
  deriving Repr

/-- The average power spectral densities of the carriers are aligned. -/
def psdsAligned (cc : List CcSample) : Bool := cc.all fun a => cc.all fun b => a.psd == b.psd

/-- With aligned densities in the reference subframe, every carrier meets the
relative tolerance of the single carrier tables for its step. -/
@[req "REQ-38101-2-6.3A.4.1-001"]
def caRelativePowerMet (low : Bool) (reference : List CcSample) : Bool :=
  !psdsAligned reference ||
    reference.all fun c => decide (c.error ≤ relativeTolerance low c.step)

/-- The power step is set by a TPC command and/or an uplink scheduling grant. -/
structure PowerStep where
  byTpc : Bool
  byGrant : Bool
  deriving DecidableEq, Repr

@[req "REQ-38101-2-6.3A.4.1-002"]
def powerStepSetOk (p : PowerStep) : Bool := p.byTpc || p.byGrant

/-- The densities are aligned before the aggregate tolerance test starts. -/
@[req "REQ-38101-2-6.3A.4.1-003"]
def aggregateTestStartOk (initial : List CcSample) : Bool := psdsAligned initial

end FiveGLean.TS38101FR2
