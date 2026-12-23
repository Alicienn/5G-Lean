/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Annexes

/-!
# TS 38.101-1 clause 5: channel bandwidths, guard bands, raster, spacing and
band combinations

Frequencies are in tenths of kHz (100 Hz) unless the name says otherwise, so the
half subcarrier of the guard band formula stays exact.
-/

namespace FiveGLean.TS38101

/-! ## Transmission bandwidth and guard bands (clause 5.3) -/

/-- The UE channel bandwidths (MHz) of Tables 5.3.2-1 and 5.3.3-1. -/
def ueBandwidths : List Nat :=
  [3, 5, 7, 10, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70, 80, 90, 100]

/-- Table 5.3.2-1: maximum transmission bandwidth configuration `N_RB`, by
subcarrier spacing and bandwidth (`none` for N/A). -/
def maxNrbRow (scs : Nat) : List (Option Nat) :=
  if scs = 15 then
    [some 15, some 25, some 35, some 52, some 79, some 106, some 133, some 160, some 188,
      some 216, some 242, some 270, none, none, none, none, none]
  else if scs = 30 then
    [none, some 11, none, some 24, some 38, some 51, some 65, some 78, some 92, some 106,
      some 119, some 133, some 162, some 189, some 217, some 245, some 273]
  else if scs = 60 then
    [none, none, none, some 11, some 18, some 24, some 31, some 38, some 44, some 51, some 58,
      some 65, some 79, some 93, some 107, some 121, some 135]
  else []

/-- `N_RB` of a channel bandwidth. -/
def maxNrb (scs bw : Nat) : Option Nat :=
  (ueBandwidths.zip (maxNrbRow scs)).find? (·.1 = bw) |>.bind (·.2)

/-- Table 5.3.3-1: minimum guard band (tenths of kHz), in the order of
`ueBandwidths`. -/
def minGuardbandRow (scs : Nat) : List (Option Nat) :=
  if scs = 15 then
    [some 1425, some 2425, some 3425, some 3125, some 3825, some 4525, some 5225, some 5925,
      some 5725, some 5525, some 7125, some 6925, none, none, none, none, none]
  else if scs = 30 then
    [none, some 5050, none, some 6650, some 6450, some 8050, some 7850, some 9450, some 9250,
      some 9050, some 10650, some 10450, some 8250, some 9650, some 9250, some 8850, some 8450]
  else if scs = 60 then
    [none, none, none, some 10100, some 9900, some 13300, some 13100, some 12900, some 16300,
      some 16100, some 15900, some 15700, some 15300, some 14900, some 14500, some 14100,
      some 13700]
  else []

/-- Minimum guard band of a channel bandwidth (tenths of kHz). -/
def minGuardband (scs bw : Nat) : Option Nat :=
  (ueBandwidths.zip (minGuardbandRow scs)).find? (·.1 = bw) |>.bind (·.2)

/-- Table 5.3.3-1 is the formula `(BW - N_RB SCS 12) / 2 - SCS / 2` of its note
with the `N_RB` of Table 5.3.2-1. -/
theorem minGuardband_formula :
    [15, 30, 60].all (fun scs => ueBandwidths.all fun bw =>
      match maxNrb scs bw, minGuardband scs bw with
      | some n, some g => g == (bw * 10000 - n * scs * 120) / 2 - scs * 5
      | none, none => true
      | _, _ => false) = true := by
  decide

/-- The configured resource blocks leave the minimum guard band. -/
@[req "REQ-38101-1-5.3.3-001"]
def configuredRbsOk (scs bw nrb : Nat) : Bool :=
  (maxNrb scs bw).any fun n => decide (nrb ≤ n)

/-- With multiplexed numerologies and a channel above 50 MHz, the guard band next
to 15 kHz is that of 30 kHz. -/
@[req "REQ-38101-1-5.3.3-002"]
def guardbandNextTo (scs bw : Nat) : Option Nat :=
  if 50 < bw ∧ scs = 15 then minGuardband 30 bw else minGuardband scs bw

/-- Every configured channel bandwidth supports the transmission bandwidth of
Table 5.3.2-1. -/
@[req "REQ-38101-1-5.3.5-001"]
def supportsBandwidthConfig (scs bw supportedNrb : Nat) : Bool :=
  (maxNrb scs bw).any fun n => decide (n ≤ supportedNrb)

/-- A RedCap UE supports the configurations up to 20 MHz. -/
@[req "REQ-38101-1-5.3I-001"]
def redCapSupportsBandwidth (scs bw supportedNrb : Nat) : Bool :=
  !decide (bw ≤ 20) || supportsBandwidthConfig scs bw supportedNrb

/-- Different UE bandwidths can share a BS channel, each entirely within it
(frequency intervals `[lo, hi]`). -/
@[req "REQ-38101-1-5.3.1-001"]
def ueWithinBsChannel (bs : Nat × Nat) (ue : List (Nat × Nat)) : Bool :=
  ue.all fun c => decide (bs.1 ≤ c.1) && decide (c.2 ≤ bs.2)

/-- In asymmetric operation the narrower carrier stays inside the frequency range
of the wider one. -/
@[req "REQ-38101-1-5.3.6-001"]
def asymmetricConfined (wide narrow : Nat × Nat) : Bool := ueWithinBsChannel wide [narrow]

/-! ### Wideband operation (clause 5.3.3) -/

/-- Table 5.3.3-2: nominal intra-cell guard bands, `TBW0, GB0, TBW1, ...` in
resource blocks. -/
def intraCellPattern (scs bw : Nat) : List Nat :=
  if scs = 15 then (if bw = 40 then [105, 6, 105] else [])
  else if scs = 30 then
    if bw = 40 then [50, 6, 50] else if bw = 60 then [50, 6, 50, 6, 50]
    else if bw = 80 then [50, 6, 50, 5, 50, 6, 50]
    else if bw = 100 then [50, 6, 50, 6, 49, 6, 50, 6, 50] else []
  else if scs = 60 then
    if bw = 40 then [23, 5, 23] else if bw = 60 then [23, 5, 23, 5, 23]
    else if bw = 80 then [23, 5, 23, 5, 23, 5, 23]
    else if bw = 100 then [23, 5, 23, 5, 23, 5, 23, 5, 23] else []
  else []

/-- Every pattern covers exactly the transmission bandwidth of Table 5.3.2-1. -/
theorem intraCellPattern_sum :
    [15, 30, 60].all (fun scs => [40, 60, 80, 100].all fun bw =>
      (intraCellPattern scs bw).isEmpty ||
        some (intraCellPattern scs bw).sum == maxNrb scs bw) = true := by
  decide

/-- With intra-cell guard bands configured or of zero width, the carrier still
follows clause 5.3.2 and keeps the inter-cell guard band of Table 5.3.3-1. -/
@[req "REQ-38101-1-5.3.3-003" "REQ-38101-1-5.3.3-004"]
def widebandCarrierOk (scs bw : Nat) (rbSetsAndGuards : List Nat) (interCellGuard : Nat) : Bool :=
  configuredRbsOk scs bw rbSetsAndGuards.sum &&
    (minGuardband scs bw).any fun g => decide (g ≤ interCellGuard)

/-! ## Raster and channel spacing (clauses 5.4, 5.4A) -/

/-- The channel raster of a band: every `step`-th point of the global raster from
`first` to `last`, so its granularity `step ΔF_Global` is at least
`ΔF_Global`. -/
@[req "REQ-38101-1-5.4.2.1-001"]
def channelRaster (first last step : Nat) : List Nat :=
  if step = 0 then [] else (List.range ((last - first) / step + 1)).map fun k => first + k * step

/-- All raster points are global raster points at or above the first one. -/
theorem channelRaster_on_global (first last step n : Nat) (h : n ∈ channelRaster first last step) :
    first ≤ n ∧ step ∣ n - first := by
  unfold channelRaster at h
  split at h
  · simp at h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_mul_left _ _⟩

/-- Nominal spacing (tenths of kHz) of two contiguous carriers of bandwidths
`bw1`, `bw2` and guard bands `g1`, `g2`, for bands with a 100 kHz or 10 kHz
raster. -/
def nominalSpacing100k (bw1 bw2 g1 g2 : Nat) : Nat :=
  (bw1 + bw2 - 2 * ((g1 - g2) + (g2 - g1))) / 6000 * 3000

/-- Nominal spacing without a 100 kHz raster, with `n = μ0`. -/
def nominalSpacingScs (bw1 bw2 g1 g2 n : Nat) : Nat :=
  (bw1 + bw2 - 2 * ((g1 - g2) + (g2 - g1))) / (150 * 2 ^ (n + 1)) * (150 * 2 ^ n)

/-- Two equal carriers are spaced by their bandwidth rounded down to the raster
step. -/
theorem nominalSpacingScs_equal (bw g n : Nat) :
    nominalSpacingScs bw bw g g n = bw / (150 * 2 ^ n) * (150 * 2 ^ n) := by
  unfold nominalSpacingScs
  have h1 : bw + bw - 2 * ((g - g) + (g - g)) = 2 * bw := by omega
  have h2 : 150 * 2 ^ (n + 1) = 2 * (150 * 2 ^ n) := by
    rw [Nat.pow_succ]
    omega
  rw [h1, h2, Nat.mul_div_mul_left _ _ (by omega)]

/-- Non-contiguous carriers in different sub-blocks are spaced by more than the
nominal spacing. -/
@[req "REQ-38101-1-5.4A.1-001"]
def nonContiguousSpacingOk (spacing nominal : Nat) : Bool := decide (nominal < spacing)

/-! ## Band combinations (clauses 5.5A, 5.5C) -/

/-- BCS5 alone carries the minimum and maximum aggregated bandwidth indications,
and it is never indicated together with BCS4. -/
@[req "REQ-38101-1-5.5A.0-001" "REQ-38101-1-5.5C-001"]
def bcsIndicationOk (bcs : List Nat) (bandwidthLimits : Bool) : Bool :=
  !(bcs.contains 4 && bcs.contains 5) && (!bandwidthLimits || bcs.contains 5)

/-- In a combination with intra-band and inter-band CA, the higher power classes
of the inter-band uplink without the intra-band part may be supported. -/
@[req "REQ-38101-1-5.5A.0-002"]
def mixedCaPowerClasses (interBandSame : List Nat) : List Nat := interBandSame

/-- A higher power class may be supported (for single carrier or inter-band
uplink) only when every fallback combination of the given size specifies it. -/
@[req "REQ-38101-1-5.5A.0-003" "REQ-38101-1-5.5A.0-004" "REQ-38101-1-5.5A.0-005"]
def higherPowerAllowed (fallbackClasses : List (List Nat)) (powerClass : Nat) : Bool :=
  !fallbackClasses.isEmpty && fallbackClasses.all fun cs => cs.contains powerClass

/-- Adding a fallback combination can only remove allowed power classes. -/
theorem higherPowerAllowed_antitone (f : List Nat) (fs : List (List Nat)) (pc : Nat)
    (h : higherPowerAllowed (f :: fs) pc = true) (hne : fs ≠ []) :
    higherPowerAllowed fs pc = true := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons a t => simp_all [higherPowerAllowed]

/-- A UE that supports a power class for a CA configuration meets the transmitter
(clause 6) and receiver (clause 7) requirements. -/
@[req "REQ-38101-1-5.5A.0-006"]
def caPowerClassCompliant (supported txMet rxMet : Bool) : Bool := !supported || (txMet && rxMet)

/-- With `supportedBandPairListNR`, 3 or 4 uplink bands can be configured with at
most two transmitting at once. -/
@[req "REQ-38101-1-5.5A.3.0-001" "REQ-38101-1-5.5C-002"]
def uplinkBandPairsOk (configured transmitting : Nat) : Bool :=
  (configured == 3 || configured == 4) && decide (transmitting ≤ 2)

/-- `switchedUL`: one of the two bands of the pair transmits, with the one-uplink
requirements; `dualUL`: both at once, with the uplink CA requirements. -/
@[req "REQ-38101-1-5.5A.3.0-002" "REQ-38101-1-5.5A.3.0-003" "REQ-38101-1-5.5C-003"
  "REQ-38101-1-5.5C-004"]
def uplinkPairMode (switchedUl dualUl : Bool) (transmitting : Nat) : Bool :=
  (switchedUl && transmitting == 1) || (dualUl && transmitting == 2)

end FiveGLean.TS38101
