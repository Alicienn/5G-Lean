/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.EmissionSidelink

/-!
# TS 38.101-1 clause 6.5F: emissions with shared spectrum channel access

Frequencies and offsets are in kHz, levels in tenths of dBm (or dBr, relative to
the largest power density in 1 MHz inside the channel). Tables were transcribed
from the Word source and compared with the rendered specification.
-/

namespace FiveGLean.TS38101

/-! ## Measurement integration and measurement positions -/

/-- A narrower resolution bandwidth is integrated over the measurement
bandwidth, for the out-of-band and ACLR measurements. -/
@[req "REQ-38101-1-6.5F.2.1-001" "REQ-38101-1-6.5F.2.1-002" "REQ-38101-1-6.5F.2.4.0-001"
  "REQ-38101-1-6.5F.2.4.0-002"]
def sharedOobIntegrated : Linear → Nat → Nat → List Db → Option Nat := integrate

/-- The same for the spurious domain. -/
@[req "REQ-38101-1-6.5F.3.0-001" "REQ-38101-1-6.5F.3.0-002" "REQ-38101-1-6.5F.3A.0-001"
  "REQ-38101-1-6.5F.3A.0-002"]
def sharedSpuriousIntegrated : Linear → Nat → Nat → List Db → Option Nat := integrate

/-- The lowest measurement position of a frequency range: its lower boundary
plus half the measurement bandwidth. -/
@[req "REQ-38101-1-6.5F.2.2.0-002"]
def lowestPosition (rangeLo mbw : Nat) : Nat := rangeLo + mbw / 2

/-- The highest position: the upper boundary minus half the measurement
bandwidth. -/
@[req "REQ-38101-1-6.5F.2.2.0-003"]
def highestPosition (rangeHi mbw : Nat) : Nat := rangeHi - mbw / 2

/-- The measurement window at any position between the two stays inside the
range. -/
theorem window_inside (lo hi mbw c : Nat) (h1 : lowestPosition lo mbw ≤ c)
    (h2 : c ≤ highestPosition hi mbw) : lo ≤ c - mbw / 2 ∧ c + mbw / 2 ≤ hi := by
  unfold lowestPosition highestPosition at *
  omega

/-- CA with shared spectrum access places the measurement the same way. -/
@[req "REQ-38101-1-6.5F.2A.1.2.1-002" "REQ-38101-1-6.5F.2A.1.2.1-003"]
def caPositions (rangeLo rangeHi mbw : Nat) : Nat × Nat :=
  (lowestPosition rangeLo mbw, highestPosition rangeHi mbw)

/-! ## Spectrum emission mask (clause 6.5F.2.2) -/

/-- A level relative to the reference density (tenths of dBr) respects Table
6.5F.2.2.0-1 at `o` kHz from the edge of a channel of `bw` kHz:
`-20Δ` dB up to 1 MHz, then linear to -28 dB at `bw/2`, then
`-16 - 24Δ/bw` dB up to `bw`, then -40 dB. -/
def sharedMaskAllows (bw o : Nat) (rel : Db) : Bool :=
  if o < 1000 then decide (rel * 1000 ≤ -200 * (o : Int))
  else if o < bw / 2 then
    decide (rel * ((bw / 2 : Nat) - 1000 : Int) ≤
      -200 * ((bw / 2 : Nat) - 1000 : Int) - 80 * ((o : Int) - 1000))
  else if o < bw then decide (rel * (bw : Int) ≤ -160 * (bw : Int) - 240 * (o : Int))
  else decide (rel ≤ -400)

/-- The pieces of the mask join: at 1 MHz both give -20 dB, at `bw/2` both give
-28 dB and at `bw` both give -40 dB. -/
theorem sharedMask_continuous (bw : Int) :
    (-200 * (1000 : Int)) = (-200) * 1000 ∧
    (-200 * (bw / 2 - 1000) - 80 * (bw / 2 - 1000)) = -280 * (bw / 2 - 1000) ∧
    (-160 * bw - 240 * bw) = -400 * bw ∧
    (bw % 2 = 0 → -160 * bw - 240 * (bw / 2) = -280 * bw) := by
  refine ⟨by omega, by omega, by omega, fun _ => by omega⟩

/-- Spectrum emission mask of a UE with shared spectrum access: the relative
level of the mask or -30 dBm/MHz, whichever is the greatest. -/
@[req "REQ-38101-1-6.5F.2.2.0-001"]
def sharedMaskMet (bw o : Nat) (reference power : Db) : Bool :=
  decide (power ≤ -300) || sharedMaskAllows bw o (power - reference)

theorem sharedMaskMet_floor (bw o : Nat) (ref p : Db) (h : p ≤ -300) :
    sharedMaskMet bw o ref p = true := by
  simp [sharedMaskMet, h]

/-- The mask of non-transmitted channels: the mask of the remaining bandwidth,
floored at -28 dBr. -/
def nonTransmittedAllows (txBw o : Nat) (rel : Db) : Bool :=
  decide (rel ≤ -280) || sharedMaskAllows txBw o rel

/-- With non-transmitted channels at an edge of the channel the most stringent
of the full channel mask and the mask of the transmitted channels applies. -/
@[req "REQ-38101-1-6.5F.2.2.1-001"]
def sharedNonTxMaskAllows (bw txBw o : Nat) (rel : Db) : Bool :=
  sharedMaskAllows bw o rel && nonTransmittedAllows txBw o rel

theorem sharedNonTx_stricter (bw txBw o : Nat) (rel : Db)
    (h : sharedNonTxMaskAllows bw txBw o rel = true) : sharedMaskAllows bw o rel = true := by
  simp only [sharedNonTxMaskAllows, Bool.and_eq_true] at h
  exact h.1

/-- Intra-band contiguous CA uses the same shape over the aggregated bandwidth
(Table 6.5F.2A.1.2-1, printed as 6.5F.2A.1.1-1 in the text). -/
@[req "REQ-38101-1-6.5F.2A.1.2.1-001"]
def sharedCaMaskMet (aggregated o : Nat) (reference power : Db) : Bool :=
  sharedMaskMet aggregated o reference power

/-- The non-transmitted channel rule of CA over the aggregated bandwidth. -/
@[req "REQ-38101-1-6.5F.2A.1.2.2-001"]
def sharedCaNonTxMaskAllows (aggregated txBw o : Nat) (rel : Db) : Bool :=
  sharedNonTxMaskAllows aggregated txBw o rel

/-! ## Adjacent channel leakage (clause 6.5F.2.4) -/

/-- Adjacent channel power above -47 dBm requires the ratio between the assigned
and the adjacent power to be higher than the limit (tenths of dB). -/
def sharedAclrOk (limit : Nat) (assigned adjacent : Db) : Bool :=
  decide (adjacent ≤ -470) || decide ((limit : Int) < assigned - adjacent)

/-- Table 6.5F.2.4.1-1: 27 dB for power classes 3 and 5. -/
@[req "REQ-38101-1-6.5F.2.4.1-001"]
def sharedAclrMet (pc : PowerClass) (assigned adjacent : Db) : Bool :=
  (pc == .pc3 || pc == .pc5) && sharedAclrOk 270 assigned adjacent

/-- Table 6.5F.2.4.2-1 (`NS_29`, power class 5): the second adjacent channel,
40 dB for 20 and 40 MHz channels, measured in the channel bandwidth at twice the
channel bandwidth; no requirement for 60 and 80 MHz. -/
@[req "REQ-38101-1-6.5F.2.4.2-001"]
def ns29Aclr2Met (bwMHz : Nat) (assigned second : Db) : Bool :=
  if bwMHz = 20 ∨ bwMHz = 40 then sharedAclrOk 400 assigned second else true

/-- Table 6.5F.3.3.10-2 (the number printed in clause 6.5F.3.3.8): ACLR1 25 dB
and ACLR2 40 dB, instead of the general ratios. -/
@[req "REQ-38101-1-6.5F.3.3.8-002"]
def ns63AclrMet (assigned first second : Db) : Bool :=
  sharedAclrOk 250 assigned first && sharedAclrOk 400 assigned second

/-- Table 6.5F.2A.2.2-1: intra-band contiguous CA, 27 dB. -/
@[req "REQ-38101-1-6.5F.2A.2.2-001"]
def sharedCaAclrMet (assigned adjacent : Db) : Bool := sharedAclrOk 270 assigned adjacent

/-! ## Additional spurious emissions (clause 6.5F.3.3) -/

/-- A row whose limit is interpolated linearly between `atLo` at `lo` and
`atHi` at `hi` (equal values give a flat limit). `hi = none` is unbounded. -/
structure InterpRow where
  lo : Nat
  hi : Option Nat
  loStrict : Bool := false
  hiStrict : Bool := false
  atLo : Int
  atHi : Int
  mbwHz : Nat := 1000000
  deriving DecidableEq, Repr, Inhabited

/-- A flat row. -/
def InterpRow.flat (lo : Nat) (hi : Option Nat) (level : Int) : InterpRow :=
  { lo, hi, atLo := level, atHi := level }

/-- The frequency lies in the row. -/
def InterpRow.covers (r : InterpRow) (f : Nat) : Bool :=
  (if r.loStrict then decide (r.lo < f) else decide (r.lo ≤ f)) &&
  (match r.hi with
   | some h => if r.hiStrict then decide (f < h) else decide (f ≤ h)
   | none => true)

/-- The level respects the interpolated limit of the row (without division). -/
def InterpRow.allows (r : InterpRow) (f : Nat) (power : Db) : Bool :=
  match r.hi with
  | some h =>
    decide (power * ((h - r.lo : Nat) : Int) ≤
      r.atLo * ((h - r.lo : Nat) : Int) + (r.atHi - r.atLo) * ((f : Int) - r.lo))
  | none => decide (power ≤ r.atLo)

/-- A level meets rows when it respects every row covering its frequency. -/
def interpMet (rows : List InterpRow) (f : Nat) (power : Db) : Bool :=
  rows.all fun r => !r.covers f || r.allows f power

/-- Consecutive sloped pieces agree where they meet. -/
def continuousRows : List InterpRow → Bool
  | a :: b :: rest =>
    (a.hi != some b.lo || decide (a.atHi = b.atLo)) && continuousRows (b :: rest)
  | _ => true

/-- Table 6.5F.3.3.1-1, `NS_28`. -/
def ns28Rows : List InterpRow :=
  [{ InterpRow.flat 47000 (some 74000) (-540) with mbwHz := 100000 },
    { InterpRow.flat 87500 (some 118000) (-540) with mbwHz := 100000 },
    { InterpRow.flat 174000 (some 230000) (-540) with mbwHz := 100000 },
    { InterpRow.flat 470000 (some 862000) (-540) with mbwHz := 100000 },
    InterpRow.flat 1000000 (some 5150000) (-300),
    InterpRow.flat 5350000 (some 5470000) (-300),
    InterpRow.flat 5725000 (some 26000000) (-300)]

/-- A table of Table 6.5F.3.3.2-1 to -3: channel bandwidths, range of the centre
frequency and rows. -/
structure Ns29Block where
  bandwidths : List Nat
  fcLo : Nat
  fcHi : Nat
  rows : List InterpRow
  deriving Repr, Inhabited

private abbrev seg (lo hi : Nat) (a b : Int) (ls hs : Bool := false) : InterpRow :=
  { lo, hi := some hi, atLo := a, atHi := b, loStrict := ls, hiStrict := hs }

/-- Tables 6.5F.3.3.2-1 to -3, `NS_29`. -/
def ns29Blocks : List Ns29Block :=
  [⟨[20], 5179980, 5239980,
      [seg 5135000 5142000 (-260) (-260), seg 5142000 5150000 (-180) (-180) true,
        seg 5250000 5250200 30 (-20) false true, seg 5250200 5251000 (-20) (-100) false true,
        seg 5251000 5260000 (-100) (-180) false true,
        seg 5260000 5266700 (-180) (-260) false true,
        seg 5266700 5365000 (-260) (-260)]⟩,
    ⟨[20], 5260020, 5320020,
      [seg 5135000 5233300 (-260) (-260), seg 5233300 5240000 (-260) (-180) true,
        seg 5240000 5249000 (-180) (-100) true, seg 5249000 5249800 (-100) (-20) true,
        seg 5249800 5250000 (-20) 30 true, seg 5350000 5365000 (-260) (-260)]⟩,
    ⟨[20], 5500020, 5719980,
      [seg 5420000 5460000 (-260) (-260), seg 5460000 5470000 (-190) (-190) true,
        seg 5745000 5765000 (-190) (-190) false true,
        seg 5765000 5800000 (-260) (-260)]⟩,
    ⟨[40], 5190000, 5230020,
      [seg 5100000 5141600 (-260) (-260), seg 5141600 5150000 (-180) (-180) true,
        seg 5250000 5251000 (-30) (-130) false true,
        seg 5251000 5270000 (-130) (-210) false true,
        seg 5270000 5278400 (-210) (-260) false true,
        seg 5278400 5400000 (-260) (-260)]⟩,
    ⟨[40], 5269980, 5310000,
      [seg 5210000 5221600 (-260) (-260) true, seg 5221600 5230000 (-260) (-210) true,
        seg 5230000 5249000 (-210) (-130) true, seg 5249000 5250000 (-130) (-30),
        seg 5350000 5358400 (-180) (-180), seg 5358400 5400000 (-260) (-260) true]⟩,
    ⟨[40], 5509980, 5670000,
      [seg 5420000 5460000 (-190) (-190), seg 5460000 5470000 (-130) (-130) true,
        seg 5770000 5800000 (-190) (-190)]⟩,
    ⟨[60, 80], 5200020, 5220000,
      [seg 5020000 5123200 (-260) (-260), seg 5123200 5150000 (-180) (-180) true,
        seg 5250000 5251000 (-60) (-160) false true,
        seg 5251000 5290000 (-160) (-240) false true,
        seg 5290000 5296700 (-240) (-260) false true,
        seg 5296700 5480000 (-260) (-260)]⟩,
    ⟨[60, 80], 5280000, 5299980,
      [seg 5020000 5203300 (-260) (-260), seg 5203300 5210000 (-260) (-240) true,
        seg 5210000 5249000 (-240) (-160) true, seg 5249000 5250000 (-160) (-60) true,
        seg 5350000 5376800 (-180) (-180) false true,
        seg 5376800 5480000 (-260) (-260)]⟩,
    ⟨[60, 80], 5520000, 5689980,
      [seg 5340000 5460000 (-190) (-190), seg 5460000 5469500 (-130) (-130) true,
        seg 5469500 5470000 (-130) (-130) true, seg 5770000 5800000 (-190) (-190)]⟩]

/-- Every block of `NS_29` joins continuously where its pieces meet, except at
the steps between flat limits. -/
theorem ns29_sloped_pieces_join :
    ns29Blocks.all (fun b =>
      (b.rows.zip b.rows.tail).all fun p =>
        p.1.hi != some p.2.lo || decide (p.1.atLo = p.1.atHi) && decide (p.2.atLo = p.2.atHi) ||
          decide (p.1.atHi = p.2.atLo) || decide (p.1.atLo = p.1.atHi) ||
          decide (p.2.atLo = p.2.atHi)) = true := by
  decide

/-- Table 6.5F.3.3.3-1, `NS_30` for channels in 5150-5350 MHz. -/
def ns30LowRows : List InterpRow :=
  [InterpRow.flat 4500000 (some 5150000) (-410), InterpRow.flat 5350000 (some 5460000) (-410)]

/-- Table 6.5F.3.3.3-2, `NS_30` for channels in 5470-5725 MHz. -/
def ns30MidRows : List InterpRow :=
  [InterpRow.flat 4500000 (some 5150000) (-410), InterpRow.flat 5350000 (some 5460000) (-410),
    { InterpRow.flat 5460000 (some 5470000) (-270) with loStrict := true },
    InterpRow.flat 5725000 none (-270)]

/-- Table 6.5F.3.3.3-3, `NS_30` for channels in 5725-5850 MHz (sloped). -/
def ns30HighRows : List InterpRow :=
  [{ InterpRow.flat 0 (some 5650000) (-270) with hiStrict := true },
    seg 5650000 5700000 (-270) 100 false true, seg 5700000 5720000 100 156 false true,
    seg 5720000 5725000 156 270 true, seg 5850000 5855000 270 156,
    seg 5855000 5875000 156 100 true, seg 5875000 5925000 100 (-270) true,
    { InterpRow.flat 5925000 none (-270) with loStrict := true }]

/-- The sloped mask of `NS_30` above 5725 MHz is continuous. -/
theorem ns30High_continuous : continuousRows ns30HighRows = true := by decide

/-- 5720 MHz belongs to no row of Table 6.5F.3.3.3-3, see AMB-3810112. -/
theorem ns30High_gap : ns30HighRows.all (fun r => !r.covers 5720000) = true := by decide

/-- Table 6.5F.3.3.4-1 to -4, `NS_31`: -27 dBm/MHz outside the channel's
range. -/
def ns31Rows (lower upper : Nat) : List InterpRow :=
  [InterpRow.flat 0 (some lower) (-270), InterpRow.flat upper none (-270)]

/-- The four ranges of `NS_31`: (lower limit, upper limit) in kHz. -/
def ns31Ranges : List (Nat × Nat) :=
  [(5150000, 5250000), (5250000, 5350000), (5470000, 5725000), (5725000, 5850000)]

/-- Table 6.5F.3.3.5-1, also 6.5F.3A.3.1-1: `NS_53`, `NS_54`, `NS_60`,
`NS_66`, `NS_67`, `NS_71`, `CA_NS_53`, `CA_NS_54`. -/
def ns53Rows : List InterpRow :=
  [InterpRow.flat 0 (some 5925000) (-270), InterpRow.flat 7125000 none (-270)]

/-- Tables 6.5F.3.3.6-1 (`NS_58`, -22 dBm) and 6.5F.3.3.9-1 (`NS_64`,
-45 dBm): the broadcast bands and the level below 5935 MHz. -/
def ns58Rows (below5935 : Int) : List InterpRow :=
  [{ InterpRow.flat 87500 (some 118000) (-540) with mbwHz := 100000 },
    { InterpRow.flat 174000 (some 230000) (-540) with mbwHz := 100000 },
    { InterpRow.flat 470000 (some 694000) (-540) with mbwHz := 100000 },
    InterpRow.flat 0 (some 5935000) below5935]

/-- Table 6.5F.3.3.7-1, `NS_61`. -/
def ns61Rows : List InterpRow :=
  [InterpRow.flat 0 (some 5925000) (-340), InterpRow.flat 6445000 none (-340)]

/-- Notes 1 and 2 of Table 6.5F.3.3.8-1: the frequency `X` (kHz) of `NS_63`
and `NS_69` per channel bandwidth. -/
def ns63X (ns69 : Bool) (bwMHz : Nat) : Option Nat :=
  if bwMHz = 20 then some (if ns69 then 6425500 else 6435900)
  else if bwMHz = 40 then some (if ns69 then 6425400 else 6440100)
  else if bwMHz = 80 then some (if ns69 then 6425200 else 6440400)
  else none

/-- Table 6.5F.3.3.8-1, `NS_63` and `NS_69`. -/
def ns63Rows (x : Nat) : List InterpRow :=
  [InterpRow.flat 0 (some 5925000) (-270), InterpRow.flat 6425000 (some x) (-130),
    InterpRow.flat x none (-190)]

/-- The 6 GHz limits of `NS_63` are looser than the -27 dBm below the band, and
`NS_69` moves its `X` closer to the band edge than `NS_63`. -/
theorem ns69_tighter (b x y : Nat) (h1 : ns63X true b = some x) (h2 : ns63X false b = some y) :
    x < y := by
  unfold ns63X at h1 h2
  split at h1 <;> (try split at h1) <;> (try split at h1) <;> simp_all <;> omega

/-- The additional spurious requirements are signalled by the network; the rows
of the signalled table apply. -/
@[req "REQ-38101-1-6.5F.3.3.0-001" "REQ-38101-1-6.5F.3A.3.0-001"]
def sharedSignalledMet (signalled : Option (List InterpRow)) (f : Nat) (power : Db) : Bool :=
  match signalled with
  | some rows => interpMet rows f power
  | none => true

/-- `NS_28` requirement. -/
@[req "REQ-38101-1-6.5F.3.3.1-001"]
def ns28Met (f : Nat) (power : Db) : Bool := interpMet ns28Rows f power

/-- `NS_29` requirement for a channel bandwidth (MHz) and centre frequency
(kHz). -/
@[req "REQ-38101-1-6.5F.3.3.2-001"]
def ns29Met (bwMHz fc f : Nat) (power : Db) : Bool :=
  ns29Blocks.all fun b =>
    !(b.bandwidths.contains bwMHz && decide (b.fcLo ≤ fc) && decide (fc ≤ b.fcHi)) ||
      interpMet b.rows f power

/-- `NS_30` requirement; `rows` are those of the range where the channel is
assigned. -/
@[req "REQ-38101-1-6.5F.3.3.3-001"]
def ns30Met (rows : List InterpRow) (f : Nat) (power : Db) : Bool := interpMet rows f power

/-- `NS_31` requirement for the range of the assigned channel. -/
@[req "REQ-38101-1-6.5F.3.3.4-001"]
def ns31Met (lower upper f : Nat) (power : Db) : Bool := interpMet (ns31Rows lower upper) f power

/-- `NS_53`, `NS_54`, `NS_60`, `NS_66`, `NS_67` and `NS_71` requirement. -/
@[req "REQ-38101-1-6.5F.3.3.5-001" "REQ-38101-1-6.5F.3A.3.1-001"]
def ns53Met (f : Nat) (power : Db) : Bool := interpMet ns53Rows f power

/-- `NS_58` requirement. -/
@[req "REQ-38101-1-6.5F.3.3.6-001"]
def ns58Met (f : Nat) (power : Db) : Bool := interpMet (ns58Rows (-220)) f power

/-- `NS_64` requirement. -/
@[req "REQ-38101-1-6.5F.3.3.9-001"]
def ns64Met (f : Nat) (power : Db) : Bool := interpMet (ns58Rows (-450)) f power

/-- `NS_64` is stricter than `NS_58`: meeting it meets `NS_58`. -/
theorem ns64_implies_ns58 (f : Nat) (p : Db) (h : ns64Met f p = true) : ns58Met f p = true := by
  simp only [ns64Met, ns58Met, interpMet, ns58Rows, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  simp only [InterpRow.flat, InterpRow.covers, InterpRow.allows, Bool.or_eq_true,
    Bool.not_eq_true'] at h4 ⊢
  rcases h4 with h4 | h4
  · exact Or.inl h4
  · right
    simp at h4 ⊢
    omega

/-- `NS_61` requirement. -/
@[req "REQ-38101-1-6.5F.3.3.7-001"]
def ns61Met (f : Nat) (power : Db) : Bool := interpMet ns61Rows f power

/-- `NS_63` and `NS_69` requirement. -/
@[req "REQ-38101-1-6.5F.3.3.8-001"]
def ns63Met (ns69 : Bool) (bwMHz f : Nat) (power : Db) : Bool :=
  match ns63X ns69 bwMHz with
  | some x => interpMet (ns63Rows x) f power
  | none => false

end FiveGLean.TS38101
