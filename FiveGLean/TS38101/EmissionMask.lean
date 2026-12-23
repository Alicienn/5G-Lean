/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Spurious

/-!
# TS 38.101-1 clauses 6.5.1 and 6.5.2: occupied bandwidth, emission masks, ACLR

A spectrum emission mask is a list of segments `[lo, hi)` of the offset from the
channel edge (kHz), each with a level (tenths of dBm) and a measurement
bandwidth. `masks_reach_spurious_boundary` checks that every general and
additional mask is contiguous from the channel edge to the start of the
spurious domain of Table 6.5.3.1-1.

The additional masks were transcribed from the Word source, where several
values of Tables 6.5.2.3.4-1 (`NS_06`) and 6.5.2.3.2-3 (`NS_04`) span rows with
hidden borders.
-/

namespace FiveGLean.TS38101

/-! ## Occupied bandwidth (clause 6.5.1) -/

/-- The smallest window of adjacent bins that contains 99 % of the power is at
most as wide as the channel: some window of `bwBins` bins holds at least 99 % of
the total. -/
def occupiedWithin (bwBins : Nat) (power : List Nat) : Bool :=
  (List.range (power.length + 1)).any fun start =>
    decide (99 * power.sum ≤ 100 * ((power.drop start).take bwBins).sum)

/-- The occupied bandwidth is at most the channel bandwidth of Table 6.5.1-1,
which is the NR channel bandwidth. -/
@[req "REQ-38101-1-6.5.1-001"]
def occupiedBandwidthMet (channelBins : Nat) (power : List Nat) : Bool :=
  occupiedWithin channelBins power

theorem occupiedWithin_whole (power : List Nat) (n : Nat) (h : power.length ≤ n) :
    occupiedWithin n power = true := by
  simp only [occupiedWithin, List.any_eq_true]
  refine ⟨0, by simp, ?_⟩
  simp only [List.drop_zero, List.take_of_length_le h, decide_eq_true_eq]
  omega

/-! ## Measurement bandwidth integration -/

/-- A measurement made with resolution bandwidth narrower than the measurement
bandwidth is integrated: the result is the sum of the linear powers of the
`mbw / rbw` bins (Hz). `none` when the bins do not cover the measurement
bandwidth. -/
def integrate (L : Linear) (rbwHz mbwHz : Nat) (bins : List Db) : Option Nat :=
  if bins.length * rbwHz = mbwHz then some (L.sum bins) else none

/-- Integration rule of the out-of-band, ACLR and spurious measurements. -/
@[req "REQ-38101-1-6.5.2.1-001" "REQ-38101-1-6.5.2.1-002" "REQ-38101-1-6.5.2.4-001"
  "REQ-38101-1-6.5.2.4-002"]
def integratedEmission : Linear → Nat → Nat → List Db → Option Nat := integrate

theorem integrate_ge (L : Linear) (rbw mbw : Nat) (bins : List Db) (x : Db) (v : Nat)
    (hx : x ∈ bins) (h : integrate L rbw mbw bins = some v) : L.lin x ≤ v := by
  unfold integrate at h
  split at h
  · cases h
    exact lin_le_sum L hx
  · cases h

/-! ## Spectrum emission masks (clause 6.5.2) -/

/-- One segment of a mask: offsets `[lo, hi)` from the channel edge in kHz, the
level in tenths of dBm and the measurement bandwidth in Hz (`0` means 1 % or
2 % of the channel bandwidth). -/
structure MaskSegment where
  lo : Nat
  hi : Nat
  limit : Db
  mbwHz : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A measured level at an offset respects every segment that contains it. -/
def maskMet (mask : List MaskSegment) (offsetKHz : Nat) (power : Db) : Bool :=
  mask.all fun s => !(decide (s.lo ≤ offsetKHz) && decide (offsetKHz < s.hi)) ||
    decide (power ≤ s.limit)

/-- Segments follow each other from the channel edge without gap or overlap. -/
def contiguousFrom : Nat → List MaskSegment → Bool
  | _, [] => true
  | at_, s :: rest => decide (s.lo = at_) && decide (s.lo < s.hi) && contiguousFrom s.hi rest

/-- The offset where a mask ends. -/
def maskExtent (mask : List MaskSegment) : Nat := (mask.map (·.hi)).foldr max 0

/-- The `±5 to BW` and `BW to BW+5` part of the masks of the wider channels. -/
def outerSegments (bw : Nat) : List MaskSegment :=
  [⟨5000, bw * 1000, -130, 1000000⟩, ⟨bw * 1000, (bw + 5) * 1000, -250, 1000000⟩]

/-- Table 6.5.2.2-1: the general mask of a channel bandwidth (MHz). -/
def generalMask (bw : Nat) : List MaskSegment :=
  if bw = 3 then
    [⟨0, 1000, -130, 0⟩, ⟨1000, 5000, -100, 1000000⟩, ⟨5000, 6000, -250, 1000000⟩]
  else if bw = 5 then
    [⟨0, 1000, -130, 0⟩, ⟨1000, 5000, -100, 1000000⟩, ⟨5000, 6000, -130, 1000000⟩,
      ⟨6000, 10000, -250, 1000000⟩]
  else if bw ≤ 45 then
    [⟨0, 1000, -130, 0⟩, ⟨1000, 5000, -100, 1000000⟩] ++ outerSegments bw
  else
    [⟨0, 1000, -240, 30000⟩, ⟨1000, 5000, -100, 1000000⟩] ++ outerSegments bw

/-- No emission exceeds the general mask of the channel bandwidth. -/
@[req "REQ-38101-1-6.5.2.2-001"]
def generalMaskMet (bw offsetKHz : Nat) (power : Db) : Bool :=
  maskMet (generalMask bw) offsetKHz power

/-- The offset from the (possibly extended) channel edge: with
`mprReductionExtensionRatio` the mask starts `ratio·BW` farther out (ratio in
thousandths, offsets in kHz). -/
@[req "REQ-38101-1-6.5.2.2-002"]
def extendedOffset (offsetKHz ratio bw : Nat) : Nat := offsetKHz - ratio * bw

/-- Extending the edge never makes the mask stricter at a given frequency: the
offset seen by the mask only shrinks. -/
theorem extendedOffset_le (o r bw : Nat) : extendedOffset o r bw ≤ o := Nat.sub_le _ _

/-- The network signalling values with an additional spectrum emission mask. -/
inductive NsMask
  | ns35
  | ns04
  | ns03
  | ns06
  | ns27
  | ns21
  deriving DecidableEq, Repr, Inhabited

/-- Maximum transmission bandwidths of Table 6.5.2.3.2-1 (CP-OFDM) in kHz, by
subcarrier spacing and channel bandwidth. -/
def ns04CpBandwidths : List (Nat × List (Nat × Nat)) :=
  [(15, [(5, 4500), (10, 9360), (15, 14220), (20, 19080), (25, 23940), (30, 28800),
          (35, 33840), (40, 38880), (45, 43560), (50, 48600)]),
   (30, [(10, 8640), (15, 13680), (20, 18360), (25, 23400), (30, 28080), (35, 33120),
          (40, 38160), (45, 42840), (50, 47880), (60, 58320), (70, 68040), (80, 78120),
          (90, 88020), (100, 98280)]),
   (60, [(10, 7920), (15, 12960), (20, 17280), (25, 22320), (30, 27360), (35, 31680),
          (40, 36720), (45, 41760), (50, 46800), (60, 56880), (70, 66960), (80, 77040),
          (90, 87120), (100, 97200)])]

/-- Table 6.5.2.3.2-2 (DFT-s-OFDM). -/
def ns04DftBandwidths : List (Nat × List (Nat × Nat)) :=
  [(15, [(5, 4500), (10, 9000), (15, 13500), (20, 18000), (25, 23040), (30, 28800),
          (35, 32400), (40, 38880), (45, 43200), (50, 48600)]),
   (30, [(10, 8640), (15, 12960), (20, 18000), (25, 23040), (30, 27000), (35, 32400),
          (40, 36000), (45, 38880), (50, 46080), (60, 58320), (70, 64800), (80, 77760),
          (90, 87480), (100, 97200)]),
   (60, [(10, 7200), (15, 12960), (20, 17280), (25, 21600), (30, 25920), (35, 28800),
          (40, 36000), (45, 38880), (50, 46080), (60, 54000), (70, 64800), (80, 72000),
          (90, 86400), (100, 97200)])]

/-- Every CP-OFDM entry is a whole number of resource blocks `12·SCS`, except one:
90 MHz at 30 kHz reads 88.02 MHz, while the 245 blocks of the maximum
transmission bandwidth make 88.20 MHz. See AMB-3810109. -/
theorem ns04Cp_whole_blocks :
    (ns04CpBandwidths.flatMap fun r =>
      (r.2.filter fun e => e.2 % (12 * r.1) != 0).map fun e => (r.1, e)) =
        [(30, (90, 88020))] ∧ 245 * (12 * 30) = 88200 := by
  decide

/-- Removes the factors 2, 3 and 5 of a number (with a fuel bound). -/
def strip235 : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n =>
    if n % 2 = 0 ∧ n ≠ 0 then strip235 f (n / 2)
    else if n % 3 = 0 ∧ n ≠ 0 then strip235 f (n / 3)
    else if n % 5 = 0 ∧ n ≠ 0 then strip235 f (n / 5)
    else n

/-- Every DFT-s-OFDM entry is a whole number of resource blocks whose count has
only the factors 2, 3 and 5, as transform precoding requires (TS 38.211). -/
theorem ns04Dft_precoding_sizes :
    ns04DftBandwidths.all (fun r => r.2.all fun e =>
      e.2 % (12 * r.1) == 0 && strip235 20 (e.2 / (12 * r.1)) == 1) = true := by
  decide

/-- The transition point `X = max(6 MHz, maximum transmission bandwidth)`
(kHz). -/
def ns04X (maxTxKHz : Nat) : Nat := max 6000 maxTxKHz

/-- The additional mask of a signalling value for a channel bandwidth; `none`
where the table has no column. `txKHz` is the maximum transmission bandwidth
used by `NS_04`. -/
def nsMask : NsMask → Nat → Nat → Option (List MaskSegment)
  | .ns35, bw, _ =>
    let first : List (Nat × Int) :=
      [(5, -150), (10, -180), (15, -200), (20, -210), (25, -220), (30, -230), (35, -235)]
    (first.find? (·.1 == bw)).map fun p =>
      [⟨0, 100, p.2, 30000⟩, ⟨100, 6000, -130, 100000⟩] ++
        (if bw = 5 then [⟨6000, 10000, -250, 1000000⟩]
         else [⟨6000, bw * 1000, -130, 100000⟩, ⟨bw * 1000, (bw + 5) * 1000, -250, 1000000⟩])
  | .ns04, bw, txKHz =>
    if bw ∈ [5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70, 80, 90, 100] then
      some [⟨0, 1000, -100, if bw ≤ 45 then 0 else 1000000⟩, ⟨1000, 5000, -100, 1000000⟩,
        ⟨5000, ns04X txKHz, -130, 1000000⟩, ⟨ns04X txKHz, (bw + 5) * 1000, -250, 1000000⟩]
    else none
  | .ns03, bw, _ =>
    if bw = 5 then
      some [⟨0, 1000, -130, 0⟩, ⟨1000, 6000, -130, 1000000⟩, ⟨6000, 10000, -250, 1000000⟩]
    else if bw ∈ [10, 15, 20, 25, 30, 35, 40, 45] then
      some [⟨0, 1000, -130, 0⟩, ⟨1000, bw * 1000, -130, 1000000⟩,
        ⟨bw * 1000, (bw + 5) * 1000, -250, 1000000⟩]
    else none
  | .ns06, bw, _ =>
    let first : List (Nat × Int) := [(3, -130), (5, -150), (10, -180), (15, -200)]
    (first.find? (·.1 == bw)).map fun p =>
      [⟨0, 100, p.2, 30000⟩, ⟨100, 1000, -130, 100000⟩, ⟨1000, 5000, -130, 1000000⟩] ++
        (if bw = 3 then [⟨5000, 6000, -250, 1000000⟩]
         else if bw = 5 then [⟨5000, 6000, -130, 1000000⟩, ⟨6000, 10000, -250, 1000000⟩]
         else [⟨5000, bw * 1000, -130, 1000000⟩,
           ⟨bw * 1000, (bw + 5) * 1000, -250, 1000000⟩])
  | .ns27, bw, _ =>
    if bw ∈ [5, 10, 15, 20, 30, 40, 50, 60, 70, 80, 90, 100] then
      some [⟨0, 1000, -130, 0⟩, ⟨1000, bw * 1000, -130, 1000000⟩,
        ⟨bw * 1000, (bw + 5) * 1000, -250, 1000000⟩]
    else none
  | .ns21, bw, _ =>
    if bw = 5 then
      some [⟨0, 1000, -130, 1000000⟩, ⟨1000, 6000, -130, 1000000⟩,
        ⟨6000, 10000, -250, 1000000⟩]
    else if bw = 10 then
      some [⟨0, 1000, -130, 1000000⟩, ⟨1000, 6000, -130, 1000000⟩,
        ⟨6000, 10000, -130, 1000000⟩, ⟨10000, 15000, -250, 1000000⟩]
    else none

/-- The emission respects the additional mask of a signalled value: `NS_35`,
`NS_04`, `NS_03` (and `NS_03U`), `NS_06` (and `NS_07`). -/
@[req "REQ-38101-1-6.5.2.3.1-002" "REQ-38101-1-6.5.2.3.2-002" "REQ-38101-1-6.5.2.3.3-002"
  "REQ-38101-1-6.5.2.3.4-002"]
def nsMaskMet (ns : NsMask) (bw txKHz offsetKHz : Nat) (power : Db) : Bool :=
  match nsMask ns bw txKHz with
  | some m => maskMet m offsetKHz power
  | none => false

/-- The same for `NS_27` and `NS_21`. -/
@[req "REQ-38101-1-6.5.2.3.8-002" "REQ-38101-1-6.5.2.3.9-002"]
def nsMaskMetLate (ns : NsMask) (bw offsetKHz : Nat) (power : Db) : Bool :=
  nsMaskMet ns bw 0 offsetKHz power

/-- Additional masks are signalled by the network in a handover or broadcast
message; a UE applies the one that was signalled. -/
@[req "REQ-38101-1-6.5.2.3.1-001" "REQ-38101-1-6.5.2.3.2-001" "REQ-38101-1-6.5.2.3.3-001"
  "REQ-38101-1-6.5.2.3.4-001"]
def signalledMask (signalled : Option NsMask) (bw txKHz offsetKHz : Nat) (power : Db) : Bool :=
  generalMaskMet bw offsetKHz power &&
    match signalled with
    | some ns => nsMaskMet ns bw txKHz offsetKHz power
    | none => true

/-- The same signalling carries `NS_27` and `NS_21`. -/
@[req "REQ-38101-1-6.5.2.3.8-001" "REQ-38101-1-6.5.2.3.9-001"]
def signalledMaskLate (ns : NsMask) (bw txKHz offsetKHz : Nat) (power : Db) : Bool :=
  signalledMask (some ns) bw txKHz offsetKHz power

/-- An additional mask never relaxes the general one. -/
theorem signalledMask_general (s : Option NsMask) (bw tx o : Nat) (p : Db)
    (h : signalledMask s bw tx o p = true) : generalMaskMet bw o p = true := by
  simp only [signalledMask, Bool.and_eq_true] at h
  exact h.1

/-- The channel bandwidths of FR1 (MHz). -/
def channelBandwidths : List Nat :=
  [3, 5, 7, 10, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70, 80, 90, 100]

/-- A mask is contiguous from the channel edge and ends where the spurious domain
starts. -/
def reachesBoundary (bw : Nat) (m : List MaskSegment) : Bool :=
  contiguousFrom 0 m && decide (maskExtent m = oobBoundaryKHz bw)

/-- Every general mask reaches the spurious boundary of Table 6.5.3.1-1, and so
does every additional mask (`NS_04` with the CP-OFDM transmission bandwidths at
30 kHz, or 6 MHz at least). -/
theorem masks_reach_spurious_boundary :
    channelBandwidths.all (fun bw => reachesBoundary bw (generalMask bw)) = true ∧
    [NsMask.ns35, .ns03, .ns06, .ns27, .ns21].all (fun ns =>
      channelBandwidths.all fun bw =>
        match nsMask ns bw 0 with
        | some m => reachesBoundary bw m
        | none => true) = true ∧
    (ns04CpBandwidths.all fun r => r.2.all fun e =>
      match nsMask .ns04 e.1 e.2 with
      | some m => reachesBoundary e.1 m
      | none => false) = true := by
  decide

/-! ## Adjacent channel leakage ratio (clause 6.5.2.4) -/

/-- Table 6.5.2.4.1-2: the NR ACLR limit (tenths of dB), and Table 6.5.2.4.1-3
for band n104. -/
def nrAclr (band : Nat) : PowerClass → Option Nat
  | .pc1 => if band = 104 then none else some 370
  | .pc1_5 => if band = 104 then none else some 310
  | .pc2 => if band = 104 then none else some 310
  | .pc3 => some (if band = 104 then 260 else 300)
  | .pc5 => none

/-- A stronger power class needs at least as much adjacent channel rejection. -/
theorem nrAclr_order (b : Nat) (x y z : Nat) (h1 : nrAclr b .pc1 = some x)
    (h2 : nrAclr b .pc2 = some y) (h3 : nrAclr b .pc3 = some z) : z ≤ y ∧ y ≤ x := by
  unfold nrAclr at h1 h2 h3
  split at h1 <;> simp_all <;> omega

/-- Adjacent channel power above -50 dBm requires the ratio between the assigned
and the adjacent channel power to be higher than the limit. -/
def aclrOk (limit : Nat) (assigned adjacent : Db) : Bool :=
  decide (adjacent ≤ -500) || decide ((limit : Int) < assigned - adjacent)

theorem aclrOk_quiet (limit : Nat) (a adj : Db) (h : adj ≤ -500) : aclrOk limit a adj = true := by
  simp [aclrOk, h]

/-- NR ACLR requirement. -/
@[req "REQ-38101-1-6.5.2.4.1-003"]
def nrAclrMet (band : Nat) (pc : PowerClass) (assigned adjacent : Db) : Bool :=
  match nrAclr band pc with
  | some l => aclrOk l assigned adjacent
  | none => false

/-- With `mprReductionExtensionRatio` the lower adjacent channel moves down and
the upper one up by `ratio·BW` (kHz, ratios in thousandths). -/
@[req "REQ-38101-1-6.5.2.4.1-001" "REQ-38101-1-6.5.2.4.1-002"]
def adjacentCentre (upper : Bool) (centreKHz spacingKHz ratio bw : Nat) : Nat :=
  if upper then centreKHz + spacingKHz + ratio * bw else centreKHz - spacingKHz - ratio * bw

/-- Table 6.5.2.4.2-1: UTRA ACLR1 is 33 dB and ACLR2 36 dB (power classes 2
and 3). -/
def utraAclr (second : Bool) : Nat := if second then 360 else 330

/-- The UTRA adjacent channels: centres 2.5 and 7.5 MHz from the NR channel
edge. -/
def utraOffsetKHz (second : Bool) : Nat := if second then 7500 else 2500

/-- UTRA ACLR applies when `NS_03U`, `NS_05U`, `NS_43U` or `NS_100` is
signalled. -/
def utraAclrApplies (ns : String) : Bool := ns ∈ ["NS_03U", "NS_05U", "NS_43U", "NS_100"]

/-- UTRA ACLR1 and ACLR2 requirement. -/
@[req "REQ-38101-1-6.5.2.4.2-001"]
def utraAclrMet (ns : String) (assigned adjacent1 adjacent2 : Db) : Bool :=
  !utraAclrApplies ns ||
    (aclrOk (utraAclr false) assigned adjacent1 && aclrOk (utraAclr true) assigned adjacent2)

end FiveGLean.TS38101
