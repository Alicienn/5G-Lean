/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Log
import FiveGLean.TS38101FR2.Channel

/-!
# TS 38.101-2 clauses 6.4 and 6.4A: transmit signal quality

Frequency error, error vector magnitude, carrier leakage, in-band emissions,
equalizer flatness and phase continuity.

Powers and ratios that the specification combines linearly (error power, in-band
power sum, impulse response) are natural numbers in an arbitrary linear unit, so
every comparison is exact.
-/

namespace FiveGLean.TS38101FR2

/-! ## Frequency error (6.4.1) -/

/-- UL slots in one millisecond. -/
def slotsPerMs : Scs → Nat
  | .k60 => 4
  | .k120 => 8
  | .k480 => 32
  | .k960 => 64

/-- The mean of the basic measurements (one per UL slot, `offsets` in Hz against
the reference carrier) over 1 ms is within ±0.1 ppm of `carrierHz`. -/
@[req "REQ-38101-2-6.4.1-001"]
def frequencyErrorOk (s : Scs) (carrierHz : Nat) (offsets : List Int) : Bool :=
  decide (offsets.length = slotsPerMs s) &&
    decide (offsets.sum.natAbs * 10000000 ≤ carrierHz * offsets.length)

/-- In carrier aggregation the reference of every band is the carrier of the
primary component carrier received from the gNB. -/
@[req "REQ-38101-2-6.4A.1-001"]
def caFrequencyErrorOk (pccHz : Nat) (bands : List (Scs × List Int)) : Bool :=
  bands.all fun b => frequencyErrorOk b.1 pccHz b.2

/-! ## Waived carrier leakage measurements (6.4.2.0 and 6.4A.2.0) -/

/-- `txDirectCurrentLocation` values 3300 and 3301 report that the DC carrier is
outside the transmission or undetermined. -/
def dcLocationUnknown (loc : Option Nat) : Bool := loc == some 3300 || loc == some 3301

/-- What the modulation quality measurement does about the DC carrier. -/
structure DcHandling where
  /-- Carrier leakage is measured against its requirement. -/
  leakageMeasured : Bool
  /-- The measured waveform is corrected for the carrier leakage. -/
  leakageCorrected : Bool
  /-- A requirement is relaxed to accommodate the IQ image. -/
  imageRelaxed : Bool
  deriving DecidableEq, Repr

/-- Single carrier: with location 3300 or 3301 the leakage requirement is waived
and no RF correction for leakage or image is made. -/
@[req "REQ-38101-2-6.4.2.0-001"]
def dcHandling (loc : Option Nat) : DcHandling :=
  let w := dcLocationUnknown loc
  { leakageMeasured := !w, leakageCorrected := !w, imageRelaxed := !w }

theorem dcHandling_waived :
    dcHandling (some 3300) = ⟨false, false, false⟩ ∧
      dcHandling (some 3301) = ⟨false, false, false⟩ := by decide

/-- Carrier aggregation: what the UE indicates about its leakage frequency. -/
structure CaDcReport where
  /-- The reported location; `none` when no DC location parameter is indicated. -/
  location : Option Nat
  /-- The leakage frequency lies outside the configured UL and DL carriers. -/
  outsideCarriers : Bool
  deriving DecidableEq, Repr

/-- Waived when no location is indicated, when it is 3300 or 3301, or when the
leakage frequency is outside the configured carriers. The uplink is then left
uncorrected, and no relaxation for the IQ image is made. -/
@[req "REQ-38101-2-6.4A.2.0-001" "REQ-38101-2-6.4A.2.0-002" "REQ-38101-2-6.4A.2.0-003"
  "REQ-38101-2-6.4A.2.0-004"]
def caDcHandling (r : CaDcReport) : DcHandling :=
  let w := r.location == none || dcLocationUnknown r.location || r.outsideCarriers
  { leakageMeasured := !w, leakageCorrected := !w, imageRelaxed := false }

theorem caDcHandling_no_image_relaxation (r : CaDcReport) :
    (caDcHandling r).imageRelaxed = false := rfl

theorem caDcHandling_unindicated (o : Bool) :
    (caDcHandling ⟨none, o⟩).leakageMeasured = false := by
  simp [caDcHandling]

/-! ## Error vector magnitude (6.4.2.1) -/

/-- A baseband sample. -/
structure Sample where
  i : Int
  q : Int
  deriving DecidableEq, Repr

/-- Squared distance of a measured sample, after removing the carrier leakage
`leak`, from its reference. -/
def errorEnergy (leak measured reference : Sample) : Nat :=
  (measured.i - leak.i - reference.i).natAbs ^ 2 +
    (measured.q - leak.q - reference.q).natAbs ^ 2

/-- Error power of a measurement interval: the carrier leakage is removed from the
measured waveform before the error vector is formed. -/
@[req "REQ-38101-2-6.4.2.1-001"]
def errorPower (leak : Sample) (waveform : List (Sample × Sample)) : Nat :=
  (waveform.map fun p => errorEnergy leak p.1 p.2).sum

/-- A waveform that differs from its reference only by the carrier leakage has no
error. -/
theorem errorPower_leakage_only (leak : Sample) (reference : List Sample) :
    errorPower leak (reference.map fun r => (⟨r.i + leak.i, r.q + leak.q⟩, r)) = 0 := by
  have h : ∀ r : Sample, errorEnergy leak ⟨r.i + leak.i, r.q + leak.q⟩ r = 0 := by
    intro r
    simp [errorEnergy]
  induction reference with
  | nil => rfl
  | cons r rs ih => simpa [errorPower, h] using ih

/-- Maximum EVM in tenths of percent (Table 6.4.2.1-1). -/
def evmLimit : Modulation → Nat
  | .pi2Bpsk => 300
  | .qpsk => 175
  | .qam16 => 125
  | .qam64 => 80
  | .qam256 => 35

/-- A higher order modulation never allows a larger EVM. -/
theorem evmLimit_ordered :
    evmLimit .qam256 < evmLimit .qam64 ∧ evmLimit .qam64 < evmLimit .qam16 ∧
      evmLimit .qam16 < evmLimit .qpsk ∧ evmLimit .qpsk < evmLimit .pi2Bpsk := by decide

/-- The RMS average of basic EVM measurements, given as squared EVM in parts per
million, is at most the limit of the modulation. -/
def rmsEvmMet (m : Modulation) (squaredPpm : List Nat) : Bool :=
  decide (squaredPpm.sum ≤ squaredPpm.length * evmLimit m ^ 2)

/-- Average EVM is taken over 10 subframes and reference signal EVM over 60. -/
def evmSubframes (referenceSignal : Bool) : Nat := if referenceSignal then 60 else 10

/-- If every basic measurement is within the limit, so is their RMS average. -/
theorem rmsEvmMet_of_all (m : Modulation) (l : List Nat)
    (h : ∀ x ∈ l, x ≤ evmLimit m ^ 2) : rmsEvmMet m l = true := by
  refine decide_eq_true ?_
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The offset of the minimum EIRP of a modulation above the one of QPSK. -/
def evmModulationStep : Modulation → Db
  | .pi2Bpsk | .qpsk => 0
  | .qam16 => 30
  | .qam64 => 70
  | .qam256 => 140

/-- The offset of the minimum EIRP of an FR2-2 channel bandwidth above 100 MHz. -/
def evmBandwidthStep : Bandwidth → Option Db
  | .b100 => some 0
  | .b400 => some 20
  | .b800 => some 50
  | .b1600 => some 80
  | .b2000 => some 90
  | .b50 | .b200 => none

/-- UE EIRP (dBm, tenths) from which the EVM requirement applies (Tables
6.4.2.1-2 to -4); `none` when no table covers the case. -/
def evmMinEirp (pc : PowerClass) (b : Band) (bw : Bandwidth) (m : Modulation) : Option Db :=
  let base : Option Db :=
    match pc with
    | .pc1 => some 40
    | .pc2 | .pc3 => some (-130)
    | .pc4 | .pc7 => if b = .n263 then none else some (-130)
    | .pc5 => if b = .n263 then none else some (-60)
    | .pc6 => none
  if b = .n263 then
    if m = .qam256 then none
    else base.bind fun x => (evmBandwidthStep bw).map fun s => x + s + evmModulationStep m
  else base.map fun x => x + evmModulationStep m

/-- The formula reproduces the table entries. -/
theorem evmMinEirp_table :
    evmMinEirp .pc1 .n257 .b100 .qam256 = some 180 ∧
    evmMinEirp .pc1 .n263 .b2000 .qam64 = some 200 ∧
    evmMinEirp .pc3 .n260 .b400 .qam16 = some (-100) ∧
    evmMinEirp .pc3 .n263 .b1600 .qam64 = some 20 ∧
    evmMinEirp .pc2 .n263 .b400 .qpsk = some (-110) ∧
    evmMinEirp .pc5 .n258 .b200 .qam256 = some 80 := by decide

/-- One EVM test: the requirement binds only when the UE transmits at or above the
minimum EIRP of the parameter table of its power class. -/
@[req "REQ-38101-2-6.4.2.1-002"]
def evmMet (pc : PowerClass) (b : Band) (bw : Bandwidth) (m : Modulation) (eirp : Db)
    (referenceSignal : Bool) (subframes : Nat) (squaredPpm : List Nat) : Bool :=
  (evmMinEirp pc b bw m).all fun e =>
    decide (eirp < e) ||
      (decide (evmSubframes referenceSignal ≤ subframes) && rmsEvmMet m squaredPpm)

/-! ## Carrier leakage (6.4.2.2 and 6.4A.2.2) -/

/-- The EIRP thresholds `(upper, lower)` of the carrier leakage tables. Power
class 6 uses the ones of class 5, power class 7 the ones of class 3. -/
def leakageThresholds (pc : PowerClass) (fr22 : Bool) : Option (Db × Db) :=
  match pc, fr22 with
  | .pc1, false => some (170, 40)
  | .pc1, true => some (134, 4)
  | .pc2, false => some (60, -130)
  | .pc2, true => some (58, -132)
  | .pc3, false => some (0, -130)
  | .pc3, true => some (-19, -149)
  | .pc7, false => some (0, -130)
  | .pc4, false => some (110, -130)
  | .pc5, false | .pc6, false => some (70, -60)
  | _, _ => none

/-- Relative carrier leakage limit in dBc (tenths) at a given EIRP. -/
def leakageLimit (pc : PowerClass) (fr22 : Bool) (eirp : Db) : Option Db :=
  (leakageThresholds pc fr22).bind fun t =>
    if t.1 < eirp then some (-250) else if t.2 ≤ eirp then some (-200) else none

/-- Leakage contained in the spectrum of the configured uplink and downlink
carriers stays below the limit. -/
@[req "REQ-38101-2-6.4.2.2.2-001" "REQ-38101-2-6.4.2.2.3-001" "REQ-38101-2-6.4.2.2.4-001"
  "REQ-38101-2-6.4.2.2.5-001"]
def leakageMet (pc : PowerClass) (fr22 : Bool) (eirp relative : Db) (contained : Bool) : Bool :=
  !contained || (leakageLimit pc fr22 eirp).all fun l => decide (relative ≤ l)

/-- Power class 5 (and 6): −25 dBc above 7 dBm, −20 dBc from −6 to 7 dBm. -/
@[req "REQ-38101-2-6.4.2.2.6-001"]
theorem leakageLimit_pc5 (eirp : Int) :
    leakageLimit .pc5 false eirp =
      (if 70 < eirp then some (-250) else if -60 ≤ eirp then some (-200) else none) ∧
    leakageLimit .pc6 false eirp = leakageLimit .pc5 false eirp := ⟨rfl, rfl⟩

/-- The same limits apply in carrier aggregation, except that the FR2-2 table of
power class 3 does not apply to non-contiguous aggregation. -/
def caLeakageLimit (pc : PowerClass) (fr22 nonContiguous : Bool) (eirp : Db) : Option Db :=
  if pc = .pc3 ∧ fr22 = true ∧ nonContiguous = true then none else leakageLimit pc fr22 eirp

@[req "REQ-38101-2-6.4A.2.2.2-001" "REQ-38101-2-6.4A.2.2.3-001" "REQ-38101-2-6.4A.2.2.4-001"
  "REQ-38101-2-6.4A.2.2.5-001"]
def caLeakageMet (pc : PowerClass) (fr22 nonContiguous : Bool) (eirp relative : Db)
    (contained : Bool) : Bool :=
  !contained || (caLeakageLimit pc fr22 nonContiguous eirp).all fun l => decide (relative ≤ l)

@[req "REQ-38101-2-6.4A.2.2.6-001"]
theorem caLeakageLimit_pc5 (nonContiguous : Bool) (eirp : Int) :
    caLeakageLimit .pc5 false nonContiguous eirp = leakageLimit .pc5 false eirp := by
  simp [caLeakageLimit]

/-! ## In-band emissions (6.4.2.3 and 6.4A.2.3) -/

/-- The IQ image threshold of each power class. -/
def imageThreshold (pc : PowerClass) (fr22 : Bool) : Option Db :=
  match pc, fr22 with
  | .pc1, false => some 270
  | .pc1, true => some 234
  | .pc2, false => some 160
  | .pc2, true => some 158
  | .pc3, false | .pc7, false => some 100
  | .pc3, true => some 81
  | .pc4, false => some 210
  | .pc5, false | .pc6, false => some 170
  | _, _ => none

/-- IQ image limit in dB (tenths). -/
def imageLimit (pc : PowerClass) (fr22 : Bool) (eirp : Db) : Option Db :=
  (imageThreshold pc fr22).map fun t => if t < eirp then -250 else -200

/-- The general limit is the largest of three terms, so a measurement (dB,
tenths) meets it when it meets one of them:
`−25 − 10 log10(NRB / LCRB)`, `20 log10(EVM) − 5 (|∆RB| − 1) / LCRB` and
`−55.1 dBm − PRB`. -/
def generalEmissionMet (nrb lcrb deltaRb : Nat) (m : Modulation) (psdPerRb measured : Db) :
    Bool :=
  leLog10 (measured + 250) lcrb nrb 100 ||
    leLog10 (measured * lcrb + 50 * ((deltaRb : Int) - 1)) (evmLimit m) 1000 (200 * lcrb) ||
    decide (measured ≤ -551 - psdPerRb)

/-- The third term makes the limit 4.9 dB looser for every 4.9 dB of output power
per resource block given up. -/
theorem generalEmissionMet_low_power (nrb lcrb deltaRb : Nat) (m : Modulation)
    (psdPerRb measured : Int) (h : measured ≤ -551 - psdPerRb) :
    generalEmissionMet nrb lcrb deltaRb m psdPerRb measured = true := by
  simp [generalEmissionMet, h]

/-- Combined limit of a non-allocated resource block, in linear units: the higher
of the −25 dB floor and the power sum of the limits that apply. -/
def combinedEmissionLimit (floor : Nat) (terms : List Nat) : Nat := max floor terms.sum

/-- The combined limit is at least as lenient as the floor and as each term. -/
theorem le_combinedEmissionLimit (floor : Nat) (terms : List Nat) :
    floor ≤ combinedEmissionLimit floor terms ∧
      ∀ t ∈ terms, t ≤ combinedEmissionLimit floor terms := by
  refine ⟨Nat.le_max_left _ _, fun t ht => Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
  induction terms with
  | nil => cases ht
  | cons a l ih =>
    rw [List.sum_cons]
    cases List.mem_cons.mp ht with
    | inl h => omega
    | inr h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- The average over at least 10 subframes of the emission in one non-allocated
block stays within the combined limit; the terms are the general limit and the IQ
image and carrier leakage limits that apply at the block's frequency. -/
def averageEmissionMet (floor : Nat) (terms : List Nat) (perSubframe : List Nat) : Bool :=
  decide (10 ≤ perSubframe.length) &&
    decide (perSubframe.sum ≤ perSubframe.length * combinedEmissionLimit floor terms)

/-- The in-band emission requirement of one power class: the applicable relative
limits and the averaged measurement. `linear` turns a relative limit in dB into
the linear unit of the measurement. -/
@[req "REQ-38101-2-6.4.2.3.2-001" "REQ-38101-2-6.4.2.3.3-001" "REQ-38101-2-6.4.2.3.4-001"
  "REQ-38101-2-6.4.2.3.5-001"]
def inBandEmissionMet (pc : PowerClass) (fr22 : Bool) (eirp : Db) (linear : Db → Nat)
    (general : Nat) (image leakage : Bool) (perSubframe : List Nat) : Bool :=
  let img := if image then (imageLimit pc fr22 eirp).toList.map linear else []
  let lk := if leakage then (leakageLimit pc fr22 eirp).toList.map linear else []
  averageEmissionMet (linear (-250)) (general :: (img ++ lk)) perSubframe

/-- Power class 5 (and 6): the image is limited to −25 dB above 17 dBm and to
−20 dB otherwise. -/
@[req "REQ-38101-2-6.4.2.3.6-001"]
theorem imageLimit_pc5 (eirp : Int) :
    imageLimit .pc5 false eirp = some (if 170 < eirp then -250 else -200) ∧
    imageLimit .pc6 false eirp = imageLimit .pc5 false eirp := ⟨rfl, rfl⟩

/-- Carrier aggregation reuses the thresholds; the measured emission and the
general limit are evaluated over the aggregated allocation. -/
@[req "REQ-38101-2-6.4A.2.3.2-001" "REQ-38101-2-6.4A.2.3.3-001" "REQ-38101-2-6.4A.2.3.4-001"
  "REQ-38101-2-6.4A.2.3.5-001"]
def caInBandEmissionMet (pc : PowerClass) (fr22 nonContiguous : Bool) (eirp : Db)
    (linear : Db → Nat) (general : Nat) (image leakage : Bool) (perSubframe : List Nat) : Bool :=
  let img := if image then (imageLimit pc fr22 eirp).toList.map linear else []
  let lk := if leakage then (caLeakageLimit pc fr22 nonContiguous eirp).toList.map linear else []
  averageEmissionMet (linear (-250)) (general :: (img ++ lk)) perSubframe

@[req "REQ-38101-2-6.4A.2.3.6-001"]
theorem caInBandEmissionMet_pc5 (nc : Bool) (eirp : Int) (linear : Int → Nat) (general : Nat)
    (image leakage : Bool) (perSubframe : List Nat) :
    caInBandEmissionMet .pc5 false nc eirp linear general image leakage perSubframe =
      inBandEmissionMet .pc5 false eirp linear general image leakage perSubframe := by
  simp [caInBandEmissionMet, inBandEmissionMet, caLeakageLimit]

/-! ## Equalizer spectrum flatness (6.4.2.4) -/

/-- An equalizer coefficient: distance of its subcarrier from the centre
frequency in kHz, and its value in dB (tenths). -/
structure EqCoefficient where
  offsetKhz : Int
  value : Db
  deriving Repr

/-- Range 1 is within `percent` of the bandwidth from the centre. -/
def inRange1 (percent bwKhz : Nat) (c : EqCoefficient) : Bool :=
  decide (c.offsetKhz.natAbs * 100 ≤ percent * bwKhz)

/-- Allowed excess of coefficient `a` over coefficient `b`, from their ranges:
6 dB within range 1, 9 dB within range 2, 7 dB from range 1 to range 2 and 8 dB
from range 2 to range 1. -/
def rippleAllowed : Bool → Bool → Db
  | true, true => 60
  | false, false => 90
  | true, false => 70
  | false, true => 80

/-- Flatness of the equalizer over the allocation of a CC of `bwKhz`; range 1
ends at 30 % of the CC bandwidth. -/
@[req "REQ-38101-2-6.4.2.4-001" "REQ-38101-2-6.4.2.4-002"]
def flatnessMet (bwKhz : Nat) (cs : List EqCoefficient) : Bool :=
  cs.all fun a => cs.all fun b =>
    decide (a.value - b.value ≤ rippleAllowed (inRange1 30 bwKhz a) (inRange1 30 bwKhz b))

/-- No two coefficients of a flat allocation differ by more than 9 dB. -/
theorem flatnessMet_total (bwKhz : Nat) (cs : List EqCoefficient)
    (h : flatnessMet bwKhz cs = true) (a b : EqCoefficient) (ha : a ∈ cs) (hb : b ∈ cs) :
    a.value - b.value ≤ (90 : Int) := by
  have h1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)
  have h2 : ∀ x y, rippleAllowed x y ≤ (90 : Int) := by
    intro x y
    cases x <;> cases y <;> decide
  exact Int.le_trans h1 (h2 _ _)

/-! ## Pi/2 BPSK: mask and spectral shaping (6.4.2.5) -/

/-- Upper edge of the mask above its lower edge: `X1 = 6 dB` in range 1 and
`X2 = 14 dB` in range 2, with a common lower edge (Figure 6.4.2.5-1). -/
def maskRipple (range1 : Bool) : Db := if range1 then 60 else 140

/-- A coefficient modified to fit a mask of lower edge `low`. -/
def fitMask (low : Db) (range1 : Bool) (v : Db) : Db :=
  max low (min v (low + maskRipple range1))

/-- The modified coefficient lies inside the mask. -/
@[req "REQ-38101-2-6.4.2.5-001"]
theorem fitMask_inside (low v : Int) (range1 : Bool) :
    low ≤ fitMask low range1 v ∧ fitMask low range1 v ≤ low + maskRipple range1 := by
  have : (0 : Int) ≤ maskRipple range1 := by cases range1 <;> decide
  unfold fitMask
  omega

/-- A coefficient already inside the mask is not changed. -/
theorem fitMask_of_inside (low v : Int) (range1 : Bool) (h1 : low ≤ v)
    (h2 : v ≤ low + maskRipple range1) : fitMask low range1 v = v := by
  unfold fitMask
  omega

/-- Sum of squared changes made by placing the mask at `low`; range 1 ends at 25 %
of the allocation bandwidth. -/
def maskCost (bwKhz : Nat) (cs : List EqCoefficient) (low : Db) : Nat :=
  (cs.map fun c => (fitMask low (inRange1 25 bwKhz c) c.value - c.value).natAbs ^ 2).sum

/-- The placement of least cost among the `n + 1` positions from `start` upwards,
in steps of 0.1 dB. -/
def bestPlacement (bwKhz : Nat) (cs : List EqCoefficient) (start : Int) : Nat → Int
  | 0 => start
  | n + 1 =>
    if maskCost bwKhz cs (start + (n + 1 : Int)) <
        maskCost bwKhz cs (bestPlacement bwKhz cs start n) then start + (n + 1 : Int)
    else bestPlacement bwKhz cs start n

/-- The chosen mask position minimizes the change in the sum of squares sense over
all the positions searched. -/
@[req "REQ-38101-2-6.4.2.5-002"]
theorem maskCost_bestPlacement (bwKhz : Nat) (cs : List EqCoefficient) (start : Int)
    (n k : Nat) (hk : k ≤ n) :
    maskCost bwKhz cs (bestPlacement bwKhz cs start n) ≤ maskCost bwKhz cs (start + k) := by
  induction n generalizing k with
  | zero =>
    have h0 : k = 0 := by omega
    subst h0
    simp [bestPlacement]
  | succ n ih =>
    unfold bestPlacement
    split
    · rename_i hlt
      cases Nat.lt_or_ge k (n + 1) with
      | inl h => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih k (by omega)))
      | inr h =>
        have he : k = n + 1 := by omega
        subst he
        exact Nat.le_refl _
    · rename_i hge
      cases Nat.lt_or_ge k (n + 1) with
      | inl h => exact ih k (by omega)
      | inr h =>
        have he : k = n + 1 := by omega
        subst he
        exact Nat.le_of_not_lt hge

/-- The UE may shape the spectrum of Pi/2 BPSK, and of no other modulation. -/
@[req "REQ-38101-2-6.4.2.5-003"]
def shapingAllowed (m : Modulation) : Bool := m == .pi2Bpsk

/-- The shaping filter restriction on the magnitudes `|a(t,τ)|`, `τ = 0 .. M−1`,
of the impulse response: no tap exceeds tap 0, and every tap with
`1 < τ < M − 1` is more than 15 dB below it (`20 log10(a/a0) < −15` is
`1000 a⁴ < a0⁴`). -/
@[req "REQ-38101-2-6.4.2.5-004"]
def shapingFilterOk : List Nat → Bool
  | [] => true
  | a0 :: rest =>
    rest.all (fun a => decide (a ≤ a0)) &&
      (rest.dropLast.drop 1).all fun a => decide (1000 * a ^ 4 < a0 ^ 4)

/-- A single tap (no shaping) always passes. -/
theorem shapingFilterOk_impulse (a0 M : Nat) (h : 0 < a0) :
    shapingFilterOk (a0 :: List.replicate M 0) = true := by
  simp only [shapingFilterOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp [List.eq_of_mem_replicate ha]
  · have := List.eq_of_mem_replicate ((List.dropLast_sublist _).subset (List.mem_of_mem_drop ha))
    subst this
    exact decide_eq_true (Nat.pow_pos h)

/-! ## Phase continuity for DMRS bundling (6.4.2.6) -/

/-- Every slot differs from the previous one by at most 25 degrees; phases are in
tenths of a degree. -/
def phaseStepsOk : List Int → Bool
  | a :: b :: rest => decide ((b - a).natAbs ≤ 250) && phaseStepsOk (b :: rest)
  | _ => true

/-- The requirement holds in a measurement window limited by the UE capability
`maxDurationDMRS-Bundling-r17`, for bundling of at most 8 slots. -/
@[req "REQ-38101-2-6.4.2.6-001"]
def phaseContinuityMet (supportsBundling : Bool) (maxDuration : Nat) (phases : List Int) : Bool :=
  !supportsBundling || decide (min maxDuration 8 < phases.length) || phaseStepsOk phases

/-- The drift over a window is at most 25 degrees per slot step. -/
theorem phaseStepsOk_drift (a : Int) (l : List Int) (h : phaseStepsOk (a :: l) = true)
    (b : Int) (hb : b ∈ l) : (b - a).natAbs ≤ 250 * l.length := by
  induction l generalizing a with
  | nil => cases hb
  | cons c t ih =>
    simp only [phaseStepsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.length_cons]
    cases List.mem_cons.mp hb with
    | inl he =>
      subst he
      omega
    | inr ht =>
      have := ih c h.2 ht
      omega

end FiveGLean.TS38101FR2
