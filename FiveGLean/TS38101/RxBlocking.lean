/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Refsens

/-!
# TS 38.101-1 clauses 7.4 to 7.9: maximum input level, selectivity, blocking,
spurious response, intermodulation and receiver spurious emissions

Power levels are in tenths of dBm, offsets and frequencies in kHz, bandwidths in
MHz. A test sets a wanted signal relative to the reference sensitivity
(`aboveRefsens`, tenths of dB) together with interferers, and the throughput of
the wanted signal must still be at least 95 % of the maximum.
-/

namespace FiveGLean.TS38101

/-! ## Rounding `10 log10 (BW / 20)` to half decibels -/

/-- The least `k` with `10 log10 (bw / 20) ≤ k/2` (searched up to 40 dB). -/
def ceilHalfSteps (bw : Nat) : Nat :=
  ((List.range 80).find? fun k => bw ^ 20 ≤ 10 ^ k * 20 ^ 20).getD 80

/-- The greatest `k` with `k/2 ≤ 10 log10 (bw / 20)`, for `bw ≥ 20`. -/
def floorHalfSteps (bw : Nat) : Nat :=
  ((List.range 80).filter fun k => 10 ^ k * 20 ^ 20 ≤ bw ^ 20).getLast?.getD 0

/-- The multiple of 0.5 dB nearest to `10 log10 (bw / 20)` (steps of 0.5 dB),
for `bw ≥ 20`: the greatest `k` with `(k - 1/2)/2 ≤ 10 log10`. -/
def nearestHalfSteps (bw : Nat) : Nat :=
  ((List.range 80).filter fun k => k = 0 ∨ 10 ^ (2 * k - 1) * 20 ^ 40 ≤ bw ^ 40).getLast?.getD 0

/-- The channel bandwidths of the blocking tables from 20 MHz. -/
def wideBandwidths : List Nat := [20, 25, 30, 35, 40, 45, 50, 60, 70, 80, 90, 100]

theorem ceilHalfSteps_wide :
    wideBandwidths.map ceilHalfSteps = [0, 2, 4, 5, 7, 8, 8, 10, 11, 13, 14, 14] := by
  decide

theorem nearestHalfSteps_wide :
    wideBandwidths.map nearestHalfSteps = [0, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14] := by
  decide

/-! ## Maximum input level (clause 7.4) -/

/-- Table 7.4-1: the maximum input level for 64QAM, or for 256QAM and 1024QAM. -/
def maxInputLevel (highOrder : Bool) (bw : Nat) : Int :=
  let base : Int := if highOrder then -270 else -250
  if bw ≤ 20 then base
  else if bw ≤ 50 then base + 5 * nearestHalfSteps bw
  else base + 50

/-- The maximum input level is where the throughput of the reference channel
still reaches 95 % of the maximum. -/
@[req "REQ-38101-1-7.4-001"]
def maxInputMet (highOrder : Bool) (bw : Nat) (power : Db) (throughput maximum : Nat) : Bool :=
  !decide (power ≤ maxInputLevel highOrder bw) || throughputMet throughput maximum

/-- Higher order modulation allows a 2 dB lower input. -/
theorem maxInputLevel_highOrder (bw : Nat) : maxInputLevel true bw = maxInputLevel false bw - 20 := by
  simp only [maxInputLevel, Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split <;> omega

/-! ## Adjacent channel selectivity (clause 7.5) -/

/-- The minimum ACS (tenths of dB): bands below 2700 MHz (Table 7.5-1), or bands
from 3300 MHz (Table 7.5-2). -/
def acsMinimum (below2700 : Bool) (bw : Nat) : Int :=
  if !below2700 then 330
  else if bw ≤ 10 then 330
  else if bw = 15 then 300
  else 270 - 5 * floorHalfSteps bw

/-- The UE has at least the minimum ACS of its band type. -/
@[req "REQ-38101-1-7.5-001"]
def acsMet (below2700 : Bool) (bw : Nat) (acs : Int) : Bool :=
  decide (acsMinimum below2700 bw ≤ acs)

/-- A test case of Tables 7.5-3 and 7.5-4: wanted and interferer relative to the
reference sensitivity (case 1) or absolute (case 2), in tenths. -/
structure AcsCase where
  wanted : Int
  interferer : Int
  deriving DecidableEq, Repr, Inhabited

/-- Table 7.5-3 (relative to REFSENS). -/
def acsCase1 (bw : Nat) : AcsCase :=
  ⟨140, if bw ≤ 10 then 455 else if bw = 15 then 425 else 395 - 5 * floorHalfSteps bw⟩

/-- Table 7.5-4 (absolute). -/
def acsCase2 (bw : Nat) : AcsCase :=
  ⟨if bw ≤ 10 then -565 else if bw = 15 then -535 else -505 + 5 * floorHalfSteps bw, -250⟩

/-- In both test cases the interferer exceeds the wanted signal by the minimum
ACS minus 1.5 dB, for every channel bandwidth. -/
theorem acs_cases_margin (bw : Nat) :
    (acsCase1 bw).interferer - (acsCase1 bw).wanted - acsMinimum true bw = -15 ∧
    (acsCase2 bw).interferer - (acsCase2 bw).wanted - acsMinimum true bw = -15 := by
  unfold acsCase1 acsCase2 acsMinimum
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split <;> omega

/-! ## Interferer offsets -/

/-- The interferer offset adjusted to `(⌈|F| / SCS⌉ + 0.5) SCS` (kHz). -/
def adjustedOffset (f scs : Nat) : Nat := (f + scs - 1) / scs * scs + scs / 2

theorem adjustedOffset_ge (f scs : Nat) (h : 0 < scs) : f ≤ adjustedOffset f scs := by
  unfold adjustedOffset
  have h1 := Nat.div_add_mod (f + scs - 1) scs
  have h2 := Nat.mod_lt (f + scs - 1) h
  rw [Nat.mul_comm] at h1
  omega

/-! ## Blocking (clause 7.6) -/

/-- The blocking requirements apply at all frequencies but those of spurious
responses. -/
@[req "REQ-38101-1-7.6.1-001"]
def blockingApplies (spuriousResponses : List Nat) (f : Nat) : Bool :=
  !spuriousResponses.contains f

/-- The wanted level above REFSENS of in-band blocking below 2700 MHz (Table
7.6.2-1): 6 dB up to 10 MHz, 7 dB at 15 MHz, then `9 + 10 log10 (BW / 20)`
rounded to the next higher 0.5 dB. -/
def ibbLowWanted (bw : Nat) : Int :=
  if bw ≤ 10 then 60 else if bw = 15 then 70 else 90 + 5 * ceilHalfSteps bw

/-- Table 7.6.3-1: the wanted level above REFSENS of out-of-band blocking below
2700 MHz. -/
def oobLowWanted (bw : Nat) : Int :=
  if bw ≤ 10 then 60 else if bw = 15 then 70 else 90 + 5 * nearestHalfSteps bw

/-- The two tables differ only at 40, 45, 80 and 90 MHz, where Table 7.6.3-1
rounds the logarithm down by 0.5 dB compared with Table 7.6.2-1. -/
theorem ibb_oob_wanted_differ :
    ([3, 5, 7, 10, 15] ++ wideBandwidths).filter (fun b => ibbLowWanted b != oobLowWanted b) =
      [40, 45, 80, 90] := by
  decide

/-- Interferer bandwidth and offsets of in-band blocking below 2700 MHz: the
bandwidth is 3 MHz for 3 MHz channels and 5 MHz otherwise; case 1 and case 2
offsets are `3/2` and `5/2` of it from the channel edge. -/
def ibbInterfererKHz (bw : Nat) : Nat × Nat × Nat :=
  let i := if bw = 3 then 3000 else 5000
  (i, 3 * i / 2, 5 * i / 2)

/-- The five cases of Table 7.6.2-2 (interferer power in tenths of dBm), for a
band: cases 3 to 5 belong to `n71`, `n30` and `n105` only; note 4 changes case
5 for `n105` channels overlapping 612-617 MHz. -/
def ibbInterfererPower (band case : Nat) (overlaps612 : Bool) : Option Int :=
  if case = 1 then some (-560)
  else if case = 2 then some (-440)
  else if case = 3 ∧ band = 71 then some (-150)
  else if case = 4 ∧ band = 30 then some (-380)
  else if case = 5 ∧ band = 105 then some (if overlaps612 then -340 else -220)
  else none

/-- Relative throughput of the wanted signal with the in-band blocker of a band
below 2700 MHz at the wanted level of Table 7.6.2-1. -/
@[req "REQ-38101-1-7.6.2-001"]
def ibbLowMet (bw : Nat) (refsens wanted : Db) (throughput maximum : Nat) : Bool :=
  !decide (refsens + ibbLowWanted bw ≤ wanted) || throughputMet throughput maximum

/-- The same from 3300 MHz: REFSENS + 6 dB (9 dB in band n104). -/
@[req "REQ-38101-1-7.6.2-003"]
def ibbHighMet (band : Nat) (refsens wanted : Db) (throughput maximum : Nat) : Bool :=
  !decide (refsens + (if band = 104 then 90 else 60) ≤ wanted) || throughputMet throughput maximum

/-- Interferer offsets from 3300 MHz (Table 7.6.2-3): the channel bandwidth,
with case offsets `3/2` and `5/2` of it. -/
def ibbHighOffsetsKHz (bw : Nat) : Nat × Nat := (3 * bw * 1000 / 2, 5 * bw * 1000 / 2)

/-- The in-band requirement is met for every subcarrier spacing of the channel
bandwidth of the wanted signal. -/
@[req "REQ-38101-1-7.6.2-002" "REQ-38101-1-7.6.2-004" "REQ-38101-1-7.6.3-002"
  "REQ-38101-1-7.6.3-004"]
def metForEveryScs (scsList : List Nat) (met : Nat → Bool) : Bool := scsList.all met

/-- The same for spurious response and wide band intermodulation. -/
@[req "REQ-38101-1-7.7-002" "REQ-38101-1-7.8.2-002"]
def metForEveryScsOther (scsList : List Nat) (met : Nat → Bool) : Bool := metForEveryScs scsList met

/-- Table 7.6.3-2: the CW interferer power below 2700 MHz, from the distance `d`
(kHz) outside the receive band and the interferer frequency. `none` inside the
in-band region. -/
def oobLowInterferer (d f : Nat) : Option Int :=
  if d ≤ 15000 then none
  else if d < 60000 then some (-440)
  else if d < 85000 then some (-300)
  else some (if 6000000 < f then -200 else -150)

/-- Table 7.6.3-4 for `n77` and `n78`. -/
def oobHighInterferer77 (bw d f : Nat) : Option Int :=
  if d < 3 * bw * 1000 then none
  else if d < 60000 then some (-440)
  else if d < max 200000 (3 * bw * 1000) then some (-300)
  else some (if 6000000 < f then -200 else -150)

/-- Table 7.6.3-4 for `n79` and `n104`, which have no range 1. -/
def oobHighInterferer79 (bw d f : Nat) : Option Int :=
  if d < max 60000 (3 * bw * 1000) then none
  else if d < max 150000 (3 * bw * 1000) then some (-300)
  else some (if 6000000 < f then -200 else -150)

/-- Below 6 GHz the interferer only gets stronger farther from the band. -/
theorem oobLowInterferer_monotone (d e f : Nat) (hf : f ≤ 6000000) (h : d ≤ e) (a b : Int)
    (ha : oobLowInterferer d f = some a) (hb : oobLowInterferer e f = some b) : a ≤ b := by
  unfold oobLowInterferer at ha hb
  have h6 : ¬ 6000000 < f := by omega
  simp only [h6, ↓reduceIte] at ha hb
  split at ha <;> (try split at ha) <;> (try split at ha) <;>
    split at hb <;> (try split at hb) <;> (try split at hb) <;> simp_all <;> omega

/-- Out-of-band blocking below 2700 MHz at the wanted level of Table 7.6.3-1. -/
@[req "REQ-38101-1-7.6.3-001"]
def oobLowMet (bw : Nat) (refsens wanted : Db) (throughput maximum : Nat) : Bool :=
  !decide (refsens + oobLowWanted bw ≤ wanted) || throughputMet throughput maximum

/-- Out-of-band blocking from 3300 MHz (Table 7.6.3-3). -/
@[req "REQ-38101-1-7.6.3-003"]
def oobHighMet (bw : Nat) (refsens wanted : Db) (throughput maximum : Nat) : Bool :=
  !decide (refsens + (if bw ≤ 10 then 60 else if bw = 15 then 70 else 90) ≤ wanted) ||
    throughputMet throughput maximum

/-- Table 7.6.4-1: the wanted level above REFSENS for narrow band blocking. -/
def nbbWanted (bw : Nat) : Int :=
  if bw = 3 then 180 else if bw = 5 then 160 else if bw = 7 then 140
  else if bw = 10 then 130 else if bw = 15 then 140 else 160

/-- The CW interferer offset (kHz) of narrow band blocking:
`(⌊(BW/2 + margin)/SCS + 0.5⌋ + 0.5) SCS`, with `margin` 200 kHz at 15 kHz
spacing for narrow channels and the guard band otherwise. -/
def nbbOffsetKHz (bwKHz margin scs : Nat) : Nat :=
  ((bwKHz / 2 + margin) * 2 + scs) / (2 * scs) * scs + scs / 2

/-- Narrow band blocking with a -55 dBm CW interferer. -/
@[req "REQ-38101-1-7.6.4-001"]
def nbbMet (bw : Nat) (refsens wanted : Db) (throughput maximum : Nat) : Bool :=
  !decide (refsens + nbbWanted bw ≤ wanted) || throughputMet throughput maximum

/-! ## Spurious response (clause 7.7) -/

/-- Tables 7.7-1 and 7.7.1-1a: the wanted level above REFSENS. -/
def spuriousResponseWanted (below2700 : Bool) (bw : Nat) : Int :=
  if below2700 then ibbLowWanted bw
  else if bw ≤ 10 then 60 else if bw = 15 then 70 else 90

/-- The CW interferer of spurious response frequencies is at -44 dBm
(Table 7.7-2). -/
def spuriousResponseInterferer : Int := -440

/-- Spurious response requirement. -/
@[req "REQ-38101-1-7.7-001"]
def spuriousResponseMet (below2700 : Bool) (bw : Nat) (refsens wanted interferer : Db)
    (throughput maximum : Nat) : Bool :=
  !(decide (refsens + spuriousResponseWanted below2700 bw ≤ wanted) &&
      decide (interferer ≤ spuriousResponseInterferer)) || throughputMet throughput maximum

/-! ## Wide band intermodulation (clause 7.8) -/

/-- Wanted level above REFSENS (Tables 7.8.2-1 and -2). -/
def intermodWanted (below2700 : Bool) (bw : Nat) : Int :=
  if !below2700 then 60
  else if bw = 3 then 80 else if bw ≤ 10 then 60 else if bw = 15 then 70
  else 90 + 5 * ceilHalfSteps bw

/-- Offsets (kHz) of the CW and the modulated interferer on one side. -/
def intermodOffsetsKHz (below2700 : Bool) (bw : Nat) : Int × Int :=
  let f1 : Int :=
    if !below2700 then 2 * bw * 1000
    else if bw = 3 then 1500 + 4500 else bw * 500 + 7500
  (f1, 2 * f1)

/-- The third order product `2 f1 - f2` falls on the wanted channel centre. -/
theorem intermod_product_on_channel (l : Bool) (bw : Nat) :
    2 * (intermodOffsetsKHz l bw).1 - (intermodOffsetsKHz l bw).2 = 0 := by
  simp [intermodOffsetsKHz]

/-- Wide band intermodulation with a -46 dBm CW and a -46 dBm modulated
interferer. -/
@[req "REQ-38101-1-7.8.2-001"]
def wbIntermodMet (below2700 : Bool) (bw : Nat) (refsens wanted : Db)
    (throughput maximum : Nat) : Bool :=
  !decide (refsens + intermodWanted below2700 bw ≤ wanted) || throughputMet throughput maximum

/-! ## Receiver spurious emissions (clause 7.9) -/

/-- A row of Table 7.9-1: frequency range (kHz, `[lo, hi)`), measurement
bandwidth (Hz) and level. -/
structure RxSpuriousRow where
  lo : Nat
  hi : Nat
  mbwHz : Nat
  limit : Int
  deriving DecidableEq, Repr, Inhabited

/-- Table 7.9-1 for a band with the given upper downlink edge (kHz): the range
up to the fifth harmonic only above 2.69 GHz, the range up to 26 GHz only above
5.2 GHz. -/
def rxSpuriousTable (dlHigh : Nat) : List RxSpuriousRow :=
  [⟨30000, 1000000, 100000, -570⟩, ⟨1000000, 12750000, 1000000, -470⟩] ++
    (if 2690000 < dlHigh then [⟨12750000, 5 * dlHigh, 1000000, -470⟩] else []) ++
    (if 5200000 < dlHigh then [⟨12750000, 26000000, 1000000, -470⟩] else [])

/-- A narrow band CW spurious emission does not exceed the level of any row that
covers its frequency. -/
@[req "REQ-38101-1-7.9-001"]
def rxSpuriousMet (dlHigh f : Nat) (power : Db) : Bool :=
  (rxSpuriousTable dlHigh).all fun r =>
    !(decide (r.lo ≤ f) && decide (f < r.hi)) || decide (power ≤ r.limit)

/-- Inter-band CA with a downlink only band: the requirement of clause 7.9 on
each component carrier with all downlink carriers active. Each element is the
upper downlink edge, the frequency and the power. -/
@[req "REQ-38101-1-7.9A.3-001" "REQ-38101-1-7.9J.1A.1-001"]
def rxSpuriousCaMet (carriers : List (Nat × Nat × Db)) : Bool :=
  carriers.all fun c => rxSpuriousMet c.1 c.2.1 c.2.2

end FiveGLean.TS38101
