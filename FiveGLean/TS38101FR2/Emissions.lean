/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.PowerDynamics
import FiveGLean.TS38101FR2.SignalQuality
import FiveGLean.TS38101FR2.AMpr

/-!
# TS 38.101-2 clauses 6.5 and 6.5A: output spectrum emissions

Occupied bandwidth, spectrum emission mask, adjacent channel leakage and
spurious emissions, for one carrier and for carrier aggregation. Levels are
total radiated power.

Both masks have one shape: −5 dBm up to 10 % of the channel (or aggregated)
bandwidth, −13 dBm up to twice that bandwidth, and the spurious limits beyond.
-/

namespace FiveGLean.TS38101FR2

/-! ## Occupied bandwidth (6.5.1 and 6.5A.1) -/

/-- Total power of a spectrum given in bins of equal width, in a linear unit. -/
def windowPower (spectrum : List Nat) (start width : Nat) : Nat :=
  ((spectrum.drop start).take width).sum

/-- Some window of `width` bins holds at least 99 % of the total power. -/
def holds99 (spectrum : List Nat) (width : Nat) : Bool :=
  (List.range (spectrum.length + 1)).any fun s =>
    decide (99 * spectrum.sum ≤ 100 * windowPower spectrum s width)

/-- The bandwidth holding 99 % of the power is below `limitKhz`: some window of
bins narrower than the limit holds it. -/
def occupiedBelow (binKhz limitKhz : Nat) (spectrum : List Nat) : Bool :=
  (List.range (spectrum.length + 1)).any fun w =>
    decide (w * binKhz < limitKhz) && holds99 spectrum w

/-- The occupied bandwidth is below the channel bandwidth, for every transmission
bandwidth configuration. -/
@[req "REQ-38101-2-6.5.1-001"]
def occupiedBandwidthOk (bw : Bandwidth) (binKhz : Nat) (spectrum : List Nat) : Bool :=
  occupiedBelow binKhz (bw.mhz * 1000) spectrum

/-- For contiguous uplink aggregation the limit is the aggregated channel
bandwidth. -/
@[req "REQ-38101-2-6.5A.1.1-001"]
def caOccupiedBandwidthOk (aggregatedKhz binKhz : Nat) (spectrum : List Nat) : Bool :=
  occupiedBelow binKhz aggregatedKhz spectrum

/-- A spectrum that fits a limit fits every larger limit. -/
theorem occupiedBelow_mono (binKhz a b : Nat) (spectrum : List Nat) (hab : a ≤ b)
    (h : occupiedBelow binKhz a spectrum = true) : occupiedBelow binKhz b spectrum = true := by
  simp only [occupiedBelow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨w, hw, hlt, h99⟩ := h
  exact ⟨w, hw, Nat.lt_of_lt_of_le hlt hab, h99⟩

/-! ## Spectrum emission mask (6.5.2.1 and 6.5A.2) -/

/-- Mask limit in dBm (tenths) at `dfKhz` from the edge of a bandwidth of
`bwKhz`; `none` beyond the out-of-band domain. -/
def maskLimit (bwKhz dfKhz : Nat) : Option Db :=
  if 10 * dfKhz ≤ bwKhz then some (-50)
  else if dfKhz ≤ 2 * bwKhz then some (-130)
  else none

/-- A list of measurements `(∆f, level)` stays under the mask. -/
def maskMet (bwKhz : Nat) (samples : List (Nat × Db)) : Bool :=
  samples.all fun s => (maskLimit bwKhz s.1).all fun l => decide (s.2 ≤ l)

/-- Single carrier mask (Table 6.5.2.1-1). -/
@[req "REQ-38101-2-6.5.2.1-001"]
def semMet (bw : Bandwidth) (samples : List (Nat × Db)) : Bool :=
  maskMet (bw.mhz * 1000) samples

/-- Rows of Table 6.5.2.1-1: the edges of the −5 dBm region and of the mask. -/
theorem maskLimit_table :
    maskLimit 50000 5000 = some (-50) ∧ maskLimit 50000 10000 = some (-130) ∧
    maskLimit 50000 100000 = some (-130) ∧ maskLimit 50000 160000 = none ∧
    maskLimit 2000000 200000 = some (-50) ∧ maskLimit 2000000 400000 = some (-130) ∧
    maskLimit 2000000 4000000 = some (-130) := by decide

/-- Further from the channel the mask is never looser. -/
theorem maskLimit_antitone (bwKhz a b : Nat) (hab : a ≤ b) (x y : Int)
    (ha : maskLimit bwKhz a = some x) (hb : maskLimit bwKhz b = some y) : y ≤ x := by
  unfold maskLimit at ha hb
  repeat' split at ha
  all_goals repeat' split at hb
  all_goals simp_all <;> omega

/-- The mask of contiguous uplink aggregation is the same shape on the aggregated
channel bandwidth, for every CA bandwidth class. -/
@[req "REQ-38101-2-6.5A.2.1.1-001"]
def caSemMet (aggregatedKhz : Nat) (samples : List (Nat × Db)) : Bool :=
  maskMet aggregatedKhz samples

/-- The clauses on CA out of band emissions apply to intra-band operation with CA
in either direction, or one carrier with different UL and DL bandwidths. -/
@[req "REQ-38101-2-6.5A.2.1.0-001"]
def caOobApplies (ulCarriers dlCarriers ulKhz dlKhz : Nat) : Bool :=
  decide (1 < ulCarriers) || decide (1 < dlCarriers) ||
    (ulCarriers == 1 && dlCarriers == 1 && ulKhz != dlKhz)

/-- What one sub-block of non-contiguous aggregation says at a frequency: whether
the frequency is inside its bandwidth, and its mask limit there. -/
structure SubBlockAt where
  inside : Bool
  limit : Option Db
  deriving Repr

/-- Composite mask: the mask of a sub-block does not apply inside another
sub-block, and where several apply the most lenient one holds. -/
def compositeLimit (blocks : List SubBlockAt) : Option Db :=
  if blocks.any (·.inside) then none
  else (blocks.filterMap (·.limit)).max?

/-- Where the composite mask applies, meeting the mask of any one sub-block is
enough. -/
theorem le_compositeLimit (blocks : List SubBlockAt) (l c : Int)
    (hc : compositeLimit blocks = some c) (hl : some l ∈ blocks.map (·.limit)) : l ≤ c := by
  unfold compositeLimit at hc
  split at hc
  · cases hc
  · have hm : l ∈ blocks.filterMap (·.limit) := by
      rw [List.mem_filterMap]
      rw [List.mem_map] at hl
      exact hl
    exact (List.max?_eq_some_iff.mp hc).2 l hm

/-- What lands at a frequency inside the configured carriers. -/
inductive EmissionSpot
  | carrierLeakage
  | iqImage
  | other
  deriving DecidableEq, Repr

/-- Exceptions of the composite mask: at the carrier leakage the requirement of
6.4A.2.2 applies, at the IQ image the one of 6.4A.2.3. -/
@[req "REQ-38101-2-6.5A.2.1.2-001" "REQ-38101-2-6.5A.2.1.2-002"]
def ncEmissionMet (spot : EmissionSpot) (leakageOk imageOk : Bool) (blocks : List SubBlockAt)
    (level : Db) : Bool :=
  match spot with
  | .carrierLeakage => leakageOk
  | .iqImage => imageOk
  | .other => (compositeLimit blocks).all fun l => decide (level ≤ l)

/-! ## Adjacent channel leakage ratio (6.5.2.3 and 6.5A.2.3) -/

/-- Minimum ACLR in dB (tenths) of each band (Tables 6.5.2.3-1 and -2). -/
def aclrLimit : Band → Db
  | .n257 | .n258 | .n261 => 170
  | .n259 | .n260 | .n262 => 160
  | .n263 => 150

/-- The ratio is required above the limit only when the adjacent channel power
exceeds −35 dBm. -/
def aclrOk (limit assigned adjacent : Db) : Bool :=
  decide (adjacent ≤ -350) || decide (limit < assigned - adjacent)

/-- Single carrier ACLR; the channel powers are measured in
`measurementBandwidth` at offsets of one channel bandwidth. -/
@[req "REQ-38101-2-6.5.2.3-001"]
def aclrMet (b : Band) (assigned adjacent : Db) : Bool :=
  aclrOk (aclrLimit b) assigned adjacent

/-- Contiguous uplink aggregation: the same ratios for any CA bandwidth class,
measured in `BWChannel_CA − 2 BWGB` at offsets of `± BWChannel_CA`. -/
@[req "REQ-38101-2-6.5A.2.3.1-001"]
def caAclrMet (b : Band) (assigned adjacent : Db) : Bool :=
  aclrOk (aclrLimit b) assigned adjacent

/-- Measurement bandwidth of contiguous aggregation, in kHz. -/
def caAclrMeasurementKhz (aggregatedKhz guardKhz : Nat) : Nat := aggregatedKhz - 2 * guardKhz

/-- Ratios of non-contiguous uplink aggregation (Table 6.5A.2.3.1-2). -/
def ncAclrLimit : Band → Option Db
  | .n257 | .n258 | .n261 => some 170
  | .n260 => some 160
  | .n263 => some 150
  | .n259 | .n262 => none

/-- Measurement bandwidth and adjacent offset, in kHz, of one sub-block: a single
component carrier keeps the values of the single carrier clause 6.5.2.3, several
use the sub-block bandwidth. -/
@[req "REQ-38101-2-6.5A.2.3.2-001"]
def subBlockMeasurement (b : Band) (carriers : List Bandwidth) (blockKhz : Nat) : Nat × Nat :=
  match carriers with
  | [bw] => (measurementBandwidth b bw, bw.mhz * 1000)
  | _ => (blockKhz, blockKhz)

/-- Non-contiguous ratio: the sum of the sub-block powers (`assigned`) over the
adjacent sub-block power. -/
@[req "REQ-38101-2-6.5A.2.3.2-002"]
def ncAclrMet (b : Band) (assigned adjacent : Db) : Bool :=
  (ncAclrLimit b).all fun l => aclrOk l assigned adjacent

/-- A quiet adjacent channel passes whatever the ratio. -/
theorem aclrOk_quiet (limit assigned adjacent : Int) (h : adjacent ≤ -350) :
    aclrOk limit assigned adjacent = true := by
  simp [aclrOk, h]

/-! ## Spurious emissions (6.5.3 and 6.5A.3) -/

/-- A resolution bandwidth smaller than the measurement bandwidth is allowed. -/
@[req "REQ-38101-2-6.5.3-001"]
def resolutionBandwidthAllowed (rbwKhz mbwKhz : Nat) : Bool := decide (rbwKhz ≤ mbwKhz)

/-- The level in the measurement bandwidth: the powers of the resolution
bandwidth bins that cover it, integrated (summed in linear units). -/
@[req "REQ-38101-2-6.5.3-002"]
def integratedPower (rbwKhz mbwKhz : Nat) (bins : List Nat) : Option Nat :=
  if resolutionBandwidthAllowed rbwKhz mbwKhz && decide (bins.length * rbwKhz = mbwKhz) then
    some bins.sum
  else none

/-- How the bins are grouped does not change the integrated power. -/
theorem sum_groups (groups : List (List Nat)) :
    groups.flatten.sum = (groups.map List.sum).sum := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [ih]

/-- A requirement over a frequency range: lowest frequency, highest one (`none`
stands for the second harmonic of the uplink band's upper edge), level in dBm
(tenths) and measurement bandwidth. All frequencies in kHz. -/
structure SpuriousRange where
  low : Nat
  high : Option Nat
  level : Db
  mbwKhz : Nat
  deriving DecidableEq, Repr

/-- Whether a frequency is inside the range, for a band with upper edge `ulHigh`. -/
def SpuriousRange.covers (r : SpuriousRange) (ulHigh f : Nat) : Bool :=
  decide (r.low ≤ f) && decide (f ≤ r.high.getD (2 * ulHigh))

/-- Spurious requirements apply beyond the out-of-band domain of twice the
channel bandwidth. -/
def spuriousDomain (bwKhz dfKhz : Nat) : Bool := decide (2 * bwKhz < dfKhz)

/-- Mask and spurious domains share out the frequency offsets. -/
theorem spuriousDomain_iff_maskLimit (bwKhz dfKhz : Nat) :
    spuriousDomain bwKhz dfKhz = true ↔ maskLimit bwKhz dfKhz = none := by
  unfold spuriousDomain maskLimit
  repeat' split
  all_goals simp <;> omega

/-- The additional requirements of each network signalling value (Tables
6.5.3.2.3-1 to 6.5.3.2.6-1). `NS_200` and `NS_201` add none. -/
def additionalRanges : NsValue → List SpuriousRange
  | .ns202 =>
    [⟨7250000, none, -100, 100000⟩, ⟨23600000, some 24000000, -50, 200000⟩]
  | .ns203 => [⟨23600000, some 24000000, 10, 200000⟩]
  | .ns204 =>
    [⟨12750000, none, -100, 100000⟩, ⟨87500, some 118000, -540, 100⟩,
      ⟨174000, some 230000, -540, 100⟩, ⟨470000, some 694000, -540, 100⟩]
  | .ns205 => [⟨23600000, some 24000000, -50, 200000⟩]
  | .ns200 | .ns201 => []

/-- With a label indicated in the cell, every measurement (frequency, level in
the measurement bandwidth of the range) inside a range of that label stays under
its level. -/
@[req "REQ-38101-2-6.5.3.2.3-001" "REQ-38101-2-6.5.3.2.4-001" "REQ-38101-2-6.5.3.2.5-001"
  "REQ-38101-2-6.5.3.2.6-001"]
def additionalSpuriousMet (ns : NsValue) (ulHigh : Nat) (samples : List (Nat × Db)) : Bool :=
  (additionalRanges ns).all fun r => samples.all fun s =>
    !r.covers ulHigh s.1 || decide (s.2 ≤ r.level)

/-- The additional requirement binds exactly when the network signals it. -/
@[req "REQ-38101-2-6.5.3.2.1-001" "REQ-38101-2-6.5A.3.2.1-001"]
def signalledSpuriousMet (signalled : Option NsValue) (ulHigh : Nat)
    (samples : List (Nat × Db)) : Bool :=
  signalled.all fun ns => additionalSpuriousMet ns ulHigh samples

/-- The single carrier table that a CA label points to. -/
def CaNsValue.table : CaNsValue → NsValue
  | .caNs200 => .ns200
  | .caNs201 => .ns201
  | .caNs202 => .ns202
  | .caNs203 => .ns203
  | .caNs205 => .ns205

/-- `CA_NS_202`, `CA_NS_203` and `CA_NS_205` use the single carrier tables. -/
@[req "REQ-38101-2-6.5A.3.2.3-001" "REQ-38101-2-6.5A.3.2.4-001" "REQ-38101-2-6.5A.3.2.6-001"]
def caAdditionalSpuriousMet (ns : CaNsValue) (ulHigh : Nat) (samples : List (Nat × Db)) : Bool :=
  additionalSpuriousMet ns.table ulHigh samples

/-- The passive band below 24 GHz is protected more tightly by `NS_202` and
`NS_205` than by `NS_203`. -/
theorem protectedBand_levels :
    (additionalRanges .ns202).any (fun r => r.covers 27500000 23800000 && r.level == -50) ∧
    (additionalRanges .ns205).any (fun r => r.covers 27500000 23800000 && r.level == -50) ∧
    (additionalRanges .ns203).any (fun r => r.covers 27500000 23800000 && r.level == 10) := by
  decide

end FiveGLean.TS38101FR2
