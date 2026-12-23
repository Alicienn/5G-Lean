/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Emissions
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Ring

/-!
# TS 38.104 clause 6.6.4: operating band unwanted emissions

A mask is a list of segments over `f_offset`, the offset of the centre of the measurement filter,
in kHz. Levels are in tenths of dB (`ddB`). A level that depends on `f_offset` is a rational
number, kept as the numerator over `100 * den`, so that every comparison is exact.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## Masks -/

/-- A basic limit as a function of the rated power `P` and of `f_offset`:
`base - num/den * (f_offset - ref)/MHz` (plus `P` when `rel`), bounded above by `cap` and below
by `floor`. `base`, `cap`, `floor` and `P` are in `ddB`, `ref` in kHz. -/
structure Mask where
  /-- Level at `ref`. -/
  base : Int
  /-- The level is relative to the rated power. -/
  rel : Bool := false
  /-- Slope numerator, in dB per MHz; positive when the limit decreases. -/
  num : Int := 0
  /-- Slope denominator. -/
  den : Nat := 1
  /-- Frequency offset at which the slope starts, in kHz. -/
  ref : Nat := 0
  /-- Upper bound `Min(…)`. -/
  cap : Option Int := none
  /-- Lower bound `Max(…)`. -/
  floor : Option Int := none
  deriving DecidableEq, Repr

/-- The scale of the numerator returned by `Mask.value`. -/
def Mask.scale (m : Mask) : Int := (m.den : Int) * 100

/-- The level before the bounds, times `Mask.scale`. -/
def Mask.raw (m : Mask) (p : Int) (f : Nat) : Int :=
  (m.base + if m.rel then p else 0) * m.scale - m.num * ((f : Int) - m.ref)

/-- The level, times `Mask.scale`. -/
def Mask.value (m : Mask) (p : Int) (f : Nat) : Int :=
  let capped := (m.cap.map fun c => min (m.raw p f) (c * m.scale)).getD (m.raw p f)
  (m.floor.map fun c => max capped (c * m.scale)).getD capped

/-- A segment of a mask: `lo ≤ f_offset < hi` (`hi = none` means up to `f_offsetmax`), the lower
bound `df` of `Δf`, and the measurement bandwidth. -/
structure Seg where
  /-- Lower bound of `Δf`, the offset of the -3 dB point, in kHz. -/
  df : Nat
  /-- Lower bound of `f_offset` in kHz. -/
  lo : Nat
  /-- Excluded upper bound of `f_offset` in kHz. -/
  hi : Option Nat
  /-- Basic limit. -/
  mask : Mask
  /-- Measurement bandwidth in kHz. -/
  mbw : Nat
  deriving DecidableEq, Repr

/-- The segment contains the filter centre `f`. -/
def Seg.Covers (s : Seg) (f : Nat) : Prop := s.lo ≤ f ∧ ∀ h ∈ s.hi.toList, f < h

instance (s : Seg) (f : Nat) : Decidable (s.Covers f) := by unfold Seg.Covers; infer_instance

/-- A measured level `m` (`ddB`), in the measurement bandwidth of the segment, respects every
segment of the mask that contains `f`. -/
def Meets (t : List Seg) (p : Int) (f : Nat) (m : Int) : Prop :=
  ∀ s ∈ t, s.Covers f → m * s.mask.scale ≤ s.mask.value p f

instance (t : List Seg) (p : Int) (f : Nat) (m : Int) : Decidable (Meets t p f m) := by
  unfold Meets; infer_instance

/-! ### Properties of masks -/

/-- A constant level. -/
def flat (v : Int) : Mask := { base := v }

/-- A level relative to the rated power. -/
def relFlat (v : Int) : Mask := { base := v, rel := true }

/-- A constant level relative to the rated power, at most `cap`. -/
def relMin (v cap : Int) : Mask := { base := v, rel := true, cap := some cap }

/-- A sloped level: `v` at `ref`, decreasing by `num/den` dB per MHz. -/
def ramp (v num : Int) (den ref : Nat) : Mask := { base := v, num := num, den := den, ref := ref }

/-- A sloped level relative to the rated power. -/
def relRamp (v num : Int) (den ref : Nat) : Mask :=
  { base := v, rel := true, num := num, den := den, ref := ref }

/-- Two sloped or constant masks meet at `f`, in a way that does not depend on the rated power. -/
def JoinsAt (a b : Mask) (f : Nat) : Prop :=
  a.rel = b.rel ∧ a.cap = b.cap ∧ a.floor = b.floor ∧ a.raw 0 f * b.scale = b.raw 0 f * a.scale

instance (a b : Mask) (f : Nat) : Decidable (JoinsAt a b f) := by unfold JoinsAt; infer_instance

private theorem Mask.raw_eq (m : Mask) (p : Int) (f : Nat) :
    m.raw p f = m.raw 0 f + (if m.rel then p else 0) * m.scale := by
  unfold Mask.raw
  cases m.rel <;> simp; ring

private theorem Mask.scale_nonneg (m : Mask) : (0 : Int) ≤ m.scale := by
  unfold Mask.scale; omega

/-- Masks that join at `f` take the same value there, whatever the rated power. -/
theorem JoinsAt.value_eq {a b : Mask} {f : Nat} (h : JoinsAt a b f) (p : Int) :
    a.value p f * b.scale = b.value p f * a.scale := by
  obtain ⟨hr, hc, hf, h0⟩ := h
  have hraw : a.raw p f * b.scale = b.raw p f * a.scale := by
    rw [a.raw_eq, b.raw_eq, hr, Int.add_mul, Int.add_mul, h0]
    ring
  have hcap : ∀ o : Option Int,
      ((o.map fun c => min (a.raw p f) (c * a.scale)).getD (a.raw p f)) * b.scale =
        ((o.map fun c => min (b.raw p f) (c * b.scale)).getD (b.raw p f)) * a.scale := by
    intro o
    cases o with
    | none => exact hraw
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      rw [min_mul_of_nonneg _ _ b.scale_nonneg, min_mul_of_nonneg _ _ a.scale_nonneg, hraw,
        Int.mul_right_comm]
  unfold Mask.value
  rw [hc, hf]
  cases b.floor with
  | none => exact hcap _
  | some c =>
    simp only [Option.map_some, Option.getD_some]
    rw [max_mul_of_nonneg _ _ b.scale_nonneg, max_mul_of_nonneg _ _ a.scale_nonneg, hcap,
      Int.mul_right_comm c]

/-- Every sloped segment of the mask joins the next one. -/
def RampsJoin (t : List Seg) : Prop :=
  ∀ x ∈ t.zip t.tail, x.1.mask.num ≠ 0 → JoinsAt x.1.mask x.2.mask x.2.lo

instance (t : List Seg) : Decidable (RampsJoin t) := by unfold RampsJoin; infer_instance

/-- `a` is nowhere less strict than `b`: same shape and a lower base level. -/
def Mask.Below (a b : Mask) : Prop :=
  a.rel = b.rel ∧ a.num = b.num ∧ a.den = b.den ∧ a.ref = b.ref ∧ a.cap = none ∧ b.cap = none ∧
    a.floor = none ∧ b.floor = none ∧ a.base ≤ b.base

instance (a b : Mask) : Decidable (a.Below b) := by unfold Mask.Below; infer_instance

theorem Mask.Below.value_le {a b : Mask} (h : a.Below b) (p : Int) (f : Nat) :
    a.value p f ≤ b.value p f ∧ a.scale = b.scale := by
  obtain ⟨hr, hn, hd, href, hca, hcb, hfa, hfb, hb⟩ := h
  have hs : a.scale = b.scale := by unfold Mask.scale; rw [hd]
  refine ⟨?_, hs⟩
  simp only [Mask.value, hca, hcb, hfa, hfb, Option.map_none, Option.getD_none, Mask.raw, hr, hn,
    href, hs]
  have := Int.mul_le_mul_of_nonneg_right (Int.add_le_add_right hb (if b.rel then p else 0))
    b.scale_nonneg
  omega

/-- Segment by segment, the mask `a` is at least as strict as `b`. -/
def Stricter (a b : List Seg) : Prop :=
  List.Forall₂ (fun x y => x.lo = y.lo ∧ x.hi = y.hi ∧ x.mask.Below y.mask) a b

instance (a b : List Seg) : Decidable (Stricter a b) := by
  unfold Stricter; infer_instance

/-- An emission that meets the stricter mask meets the other one. -/
theorem Stricter.meets {a b : List Seg} (h : Stricter a b) {p : Int} {f : Nat} {m : Int}
    (ha : Meets a p f m) : Meets b p f m := by
  unfold Stricter at h
  induction h with
  | nil => exact ha
  | @cons x y a b hxy _ ih =>
    intro s hs hc
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨hlo, hhi, hm⟩ := hxy
      have hx := ha x List.mem_cons_self (by unfold Seg.Covers at hc ⊢; rw [hlo, hhi]; exact hc)
      obtain ⟨hv, hsc⟩ := hm.value_le p f
      rw [← hsc]
      exact Int.le_trans hx hv
    · exact ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)) s hs hc

/-! ## Wide Area BS, Category A (clause 6.6.4.2.1) -/

/-- Bands below 1 GHz of the Category A tables. -/
def catABelow1GHz : List Nat :=
  [5, 8, 12, 13, 14, 18, 26, 28, 29, 31, 68, 71, 72, 85, 87, 88, 105, 106]

/-- Bands above 1 GHz of the Category A tables. -/
def catAAbove1GHz : List Nat :=
  [1, 2, 3, 7, 24, 25, 30, 34, 38, 39, 40, 41, 48, 50, 54, 65, 66, 70, 74, 75, 77, 78, 79, 90, 92, 94,
    109, 110]

/-- Table 6.6.4.2.1-1. -/
def waABelow : List Seg :=
  [⟨0, 50, some 5050, ramp (-70) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, flat (-140), 100⟩,
    ⟨10000, 10050, none, flat (-130), 100⟩]

/-- Table 6.6.4.2.1-1a (3 MHz channel). -/
def waABelow3 : List Seg :=
  [⟨0, 50, some 3050, ramp (-50) 10 3 50, 100⟩, ⟨3000, 3050, some 6050, flat (-150), 100⟩,
    ⟨6000, 6050, none, flat (-130), 100⟩]

/-- Table 6.6.4.2.1-2. -/
def waAAbove : List Seg :=
  [⟨0, 50, some 5050, ramp (-70) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, flat (-140), 100⟩,
    ⟨10000, 10500, none, flat (-130), 1000⟩]

/-- Table 6.6.4.2.1-2a (3 MHz channel). Its last segment starts at 6.05 MHz although its
measurement bandwidth is 1 MHz. -/
def waAAbove3 : List Seg :=
  [⟨0, 50, some 3050, ramp (-50) 10 3 50, 100⟩, ⟨3000, 3050, some 6050, flat (-150), 100⟩,
    ⟨6000, 6050, none, flat (-130), 1000⟩]

/-! ## Wide Area BS, Category B (clause 6.6.4.2.2) -/

/-- Bands of the Category B option 1 tables below 1 GHz. -/
def catBBelow1GHz : List Nat := [5, 8, 12, 20, 26, 28, 29, 31, 67, 68, 71, 72, 85, 87, 88, 105]

/-- Bands of the Category B option 1 table above 1 GHz. -/
def catBAbove1GHz : List Nat :=
  [1, 2, 3, 7, 25, 34, 38, 39, 40, 41, 48, 50, 65, 66, 70, 75, 77, 78, 79, 90, 92, 94, 109]

/-- Table 6.6.4.2.2.1-1. -/
def waBBelow : List Seg :=
  [⟨0, 50, some 5050, ramp (-70) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, flat (-140), 100⟩,
    ⟨10000, 10050, none, flat (-160), 100⟩]

/-- Table 6.6.4.2.2.1-1a (3 MHz channel). -/
def waBBelow3 : List Seg :=
  [⟨0, 50, some 3050, ramp (-50) 10 3 50, 100⟩, ⟨3000, 3050, some 6050, flat (-150), 100⟩,
    ⟨6000, 6050, none, flat (-160), 100⟩]

/-- Table 6.6.4.2.2.1-2. -/
def waBAbove : List Seg :=
  [⟨0, 50, some 5050, ramp (-70) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, flat (-140), 100⟩,
    ⟨10000, 10500, none, flat (-150), 1000⟩]

/-- Table 6.6.4.2.2.1-2a: band n104, BS type 1-C. -/
def waBn104C : List Seg :=
  [⟨0, 50, some 20050, ramp (-70) 7 20 50, 100⟩, ⟨20000, 20050, some 40050, flat (-140), 100⟩,
    ⟨40000, 40500, none, flat (-150), 1000⟩]

/-- Table 6.6.4.2.2.1-2b: band n104, BS type 1-H. -/
def waBn104H : List Seg :=
  [⟨0, 50, some 50050, ramp (-70) 7 50 50, 100⟩, ⟨50000, 50050, some 100050, flat (-140), 100⟩,
    ⟨100000, 100500, none, flat (-150), 1000⟩]

/-- Table 6.6.4.2.2.2-1: regional (European) option 2. -/
def waB2 : List Seg :=
  [⟨0, 15, some 215, flat (-140), 30⟩, ⟨200, 215, some 1015, ramp (-140) 15 1 215, 30⟩,
    ⟨1000, 1015, some 1500, flat (-260), 30⟩, ⟨1000, 1500, some 10500, flat (-130), 1000⟩,
    ⟨10000, 10500, none, flat (-150), 1000⟩]

/-- Table 6.6.4.2.2.2-1a: regional option 2 for a 3 MHz channel. -/
def waB23 : List Seg :=
  [⟨0, 15, some 65, ramp 50 60 1 15, 30⟩, ⟨50, 65, some 165, ramp 20 160 1 65, 30⟩,
    ⟨150, 165, some 215, flat (-140), 30⟩, ⟨200, 215, some 1015, ramp (-140) 15 1 215, 30⟩,
    ⟨1000, 1015, some 1500, flat (-260), 30⟩, ⟨1000, 1500, some 6500, flat (-130), 1000⟩,
    ⟨6000, 6500, none, flat (-150), 1000⟩]

/-- Bands for which option 2 is intended: n1, n3, n8 and n65 for either BS type; n7, n38, n100 and
n101 for BS type 1-C only. -/
@[req "REQ-38104-6.6.4.2.2.2-001"]
def Option2Applies (t : BsType) (band : Nat) : Prop :=
  band ∈ [1, 3, 8, 65] ∨ (t = .c1 ∧ band ∈ [7, 38, 100, 101])

instance (t : BsType) (band : Nat) : Decidable (Option2Applies t band) := by
  unfold Option2Applies; infer_instance

/-! ## Medium Range BS (clause 6.6.4.2.3) -/

/-- Medium Range, `31 < P ≤ 38 dBm` (tables 6.6.4.2.3-1 and -1aa). -/
def mrHigh : List Seg :=
  [⟨0, 50, some 5050, relRamp (-530) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, relFlat (-600), 100⟩,
    ⟨10000, 10050, none, relMin (-600) (-250), 100⟩]

/-- Medium Range, 3 MHz channel, `31 < P ≤ 38 dBm`. -/
def mrHigh3 : List Seg :=
  [⟨0, 50, some 3050, relRamp (-490) 10 3 50, 100⟩, ⟨3000, 3050, some 6050, relFlat (-590), 100⟩,
    ⟨6000, 6050, none, relMin (-590) (-250), 100⟩]

/-- Medium Range, `P ≤ 31 dBm` (tables 6.6.4.2.3-2 and -2aa). -/
def mrLow : List Seg :=
  [⟨0, 50, some 5050, ramp (-220) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, flat (-290), 100⟩,
    ⟨10000, 10050, none, flat (-290), 100⟩]

/-- Medium Range, 3 MHz channel, `P ≤ 31 dBm`. -/
def mrLow3 : List Seg :=
  [⟨0, 50, some 3050, ramp (-180) 10 3 50, 100⟩, ⟨3000, 3050, some 6050, flat (-280), 100⟩,
    ⟨6000, 6050, none, flat (-280), 100⟩]

/-- Medium Range, band n104 with `31 < P ≤ 38 dBm`: the slope is 7/20 dB/MHz for BS type 1-C and
7/50 for 1-H. -/
def mrHighN104 (den end1 end2 : Nat) : List Seg :=
  [⟨0, 50, some end1, relRamp (-530) 7 den 50, 100⟩,
    ⟨end1 - 50, end1, some end2, relFlat (-600), 100⟩,
    ⟨end2 - 50, end2, none, relMin (-600) (-250), 100⟩]

/-- Medium Range, band n104 with `P ≤ 31 dBm`. -/
def mrLowN104 (den end1 end2 : Nat) : List Seg :=
  [⟨0, 50, some end1, ramp (-220) 7 den 50, 100⟩, ⟨end1 - 50, end1, some end2, flat (-290), 100⟩,
    ⟨end2 - 50, end2, none, flat (-290), 100⟩]

/-! ## Local Area BS (clause 6.6.4.2.4) -/

/-- Local Area (table 6.6.4.2.4-1). -/
def laTable1 : List Seg :=
  [⟨0, 50, some 5050, ramp (-300) 7 5 50, 100⟩, ⟨5000, 5050, some 10050, flat (-370), 100⟩,
    ⟨10000, 10050, none, flat (-370), 100⟩]

/-- Local Area, 3 MHz channel (table 6.6.4.2.4-1aa). -/
def laTable3 : List Seg :=
  [⟨0, 50, some 3050, ramp (-250) 10 3 50, 100⟩, ⟨3000, 3050, some 6050, flat (-350), 100⟩,
    ⟨6000, 6050, none, flat (-350), 100⟩]

/-- Local Area, band n104. -/
def laTableN104 (den end1 end2 : Nat) : List Seg :=
  [⟨0, 50, some end1, ramp (-300) 7 den 50, 100⟩, ⟨end1 - 50, end1, some end2, flat (-370), 100⟩,
    ⟨end2 - 50, end2, none, flat (-370), 100⟩]

/-! ## Bands n46, n96 and n102, Medium Range and Local Area (clause 6.6.4.2.4A)

`P` in table A-1 is the rated power; in tables A-2 to A-5 it is the rated power per 100 kHz,
`P_rated,x - 10 log10 (BW_Channel / 100 kHz)`. -/

/-- A sloped level relative to the rated power with the floor of -40 dBm. -/
def floorRamp (v num : Int) (den ref : Nat) : Mask :=
  { base := v, rel := true, num := num, den := den, ref := ref, floor := some (-400) }

/-- Table 6.6.4.2.4A-1: 10 MHz channel of band n46. -/
def sharedA1 : List Seg :=
  [⟨0, 50, some 550, floorRamp (-195) 20 1 50, 100⟩,
    ⟨500, 550, some 5050, floorRamp (-295) 16 9 550, 100⟩,
    ⟨5000, 5050, some 10050, floorRamp (-375) 12 5 5050, 100⟩,
    ⟨10000, 10050, some 85050, floorRamp (-595) 0 1 0, 100⟩,
    ⟨85000, 85050, some 103050, floorRamp (-615) 0 1 0, 100⟩,
    ⟨103000, 103050, none, floorRamp (-665) 0 1 0, 100⟩]

/-- Table 6.6.4.2.4A-2: channel of `n` MHz, `n` from 20 to 100. The slope `8/(0.5 n - 1)` is
`16/(n - 2)` and `12/(0.5 n)` is `24/n`. -/
def sharedA2 (n : Nat) : List Seg :=
  [⟨0, 50, some 1050, floorRamp 0 20 1 50, 100⟩,
    ⟨1000, 1050, some (500 * n + 50), floorRamp (-200) 16 (n - 2) 1050, 100⟩,
    ⟨500 * n, 500 * n + 50, some (1000 * n + 50), floorRamp (-280) 24 n (500 * n + 50), 100⟩,
    ⟨1000 * n, 1000 * n + 50, some (8500 * n + 50), floorRamp (-400) 0 1 0, 100⟩,
    ⟨8500 * n, 8500 * n + 50, some (10300 * n + 50), floorRamp (-420) 0 1 0, 100⟩,
    ⟨10300 * n, 10300 * n + 50, none, floorRamp (-470) 0 1 0, 100⟩]

/-- Table 6.6.4.2.4A-3: one non-transmitted 20 MHz channel. -/
def sharedGap1 : List Seg :=
  [⟨0, 50, some 1050, relRamp 0 20 1 50, 100⟩, ⟨1000, 1050, some 10050, relRamp (-200) 1 3 1050, 100⟩,
    ⟨10000, 10050, some 19050, relRamp (-230) (-1) 3 10050, 100⟩,
    ⟨19000, 19050, some 19950, relRamp (-200) (-20) 1 19050, 100⟩]

/-- Table 6.6.4.2.4A-4: two non-transmitted 20 MHz channels. -/
def sharedGap2 : List Seg :=
  [⟨0, 50, some 1050, relRamp 0 20 1 50, 100⟩, ⟨1000, 1050, some 10050, relRamp (-200) 5 9 1050, 100⟩,
    ⟨10000, 10050, some 30050, relFlat (-250), 100⟩,
    ⟨30000, 30050, some 39050, relRamp (-250) (-5) 9 30050, 100⟩,
    ⟨39000, 39050, some 39950, relRamp (-200) (-20) 1 39050, 100⟩]

/-- Table 6.6.4.2.4A-5: three non-transmitted 20 MHz channels. -/
def sharedGap3 : List Seg :=
  [⟨0, 50, some 1050, relRamp 0 20 1 50, 100⟩, ⟨1000, 1050, some 10050, relRamp (-200) 5 9 1050, 100⟩,
    ⟨10000, 10050, some 50050, relFlat (-250), 100⟩,
    ⟨50000, 50050, some 59050, relRamp (-250) (-5) 9 50050, 100⟩,
    ⟨59000, 59050, some 59950, relRamp (-200) (-20) 1 59050, 100⟩]

/-- The emission meets every mask that applies: the most stringent level. -/
def MeetsAll (ts : List (List Seg)) (p : Int) (f : Nat) (m : Int) : Prop := ∀ t ∈ ts, Meets t p f m

/-- With non-transmitted channels between transmitted ones, the most stringent of the gap masks
applies. -/
@[req "REQ-38104-6.6.4.2.4A-001"]
def MeetsInnerGap (p : Int) (f : Nat) (m : Int) (nonTransmitted : List Nat) : Prop :=
  MeetsAll (nonTransmitted.filterMap fun k =>
    [(1, sharedGap1), (2, sharedGap2), (3, sharedGap3)].lookup k) p f m

/-- With non-transmitted channels at the edge of the assigned bandwidth, the most stringent of the
general mask with the full bandwidth and of the additional one with the transmitted bandwidth
(floored at `P - 28 dB`) applies. -/
@[req "REQ-38104-6.6.4.2.4A-002"]
def MeetsEdge (full additional : List Seg) (p : Int) (f : Nat) (m : Int) : Prop :=
  Meets full p f m ∧ (m - p ≤ -280 ∨ Meets additional p f m)

/-! ## Selection of the mask (clause 6.6.4.1) -/

/-- The two regional options of the Category B limits. -/
inductive CatBOption where
  | one | two
  deriving DecidableEq, Repr

/-- The Category B mask of a Wide Area BS, for the option applied by the region. -/
@[req "REQ-38104-6.6.4.2.2-001" "REQ-38104-6.6.4.2.2-002"]
def waCatB (o : CatBOption) (t : BsType) (band : Nat) (bw3 : Bool) : Option (List Seg) :=
  match o with
  | .two => if Option2Applies t band then some (if bw3 then waB23 else waB2) else none
  | .one =>
    if band = 104 then
      match t with
      | .c1 => some waBn104C
      | .h1 => some waBn104H
      | _ => none
    else if band ∈ catBBelow1GHz then some (if bw3 then waBBelow3 else waBBelow)
    else if band ∈ catBAbove1GHz then some waBAbove
    else none

/-- The Category A mask of a Wide Area BS. -/
def waCatA (band : Nat) (bw3 : Bool) : Option (List Seg) :=
  if band ∈ catABelow1GHz then some (if bw3 then waABelow3 else waABelow)
  else if band ∈ catAAbove1GHz then some (if bw3 then waAAbove3 else waAAbove)
  else none

/-- The Medium Range mask; `p` is `P_rated,x` in `ddB`. Bands n46, n96 and n102 use the masks of
clause 6.6.4.2.4A. -/
def mrTable (t : BsType) (band : Nat) (p : Int) (bw3 : Bool) : Option (List Seg) :=
  if SharedSpectrumBand band ∨ 380 < p then none
  else if band = 104 then
    let s := if t = .h1 then (50, 50050, 100050) else (20, 20050, 40050)
    some (if 310 < p then mrHighN104 s.1 s.2.1 s.2.2 else mrLowN104 s.1 s.2.1 s.2.2)
  else if 310 < p then some (if bw3 then mrHigh3 else mrHigh)
  else some (if bw3 then mrLow3 else mrLow)

/-- The Local Area mask. -/
def laTable (t : BsType) (band : Nat) (bw3 : Bool) : Option (List Seg) :=
  if SharedSpectrumBand band then none
  else if band = 104 then
    some (if t = .h1 then laTableN104 50 50050 100050 else laTableN104 20 20050 40050)
  else some (if bw3 then laTable3 else laTable1)

/-- The mask of a BS: Wide Area follows Category A or Category B, Medium Range and Local Area have
one set of limits for both categories. -/
@[req "REQ-38104-6.6.4.1-006" "REQ-38104-6.6.4.1-007" "REQ-38104-6.6.4.1-008"]
def obueTable (cls : BsClass) (cat : Category) (o : CatBOption) (t : BsType) (band : Nat)
    (p : Int) (bw3 : Bool) : Option (List Seg) :=
  match cls, cat with
  | .wideArea, .a => waCatA band bw3
  | .wideArea, .b => waCatB o t band bw3
  | .mediumRange, _ => mrTable t band p bw3
  | .localArea, _ => laTable t band bw3

/-- The same category applies to the operating band unwanted emissions and to the spurious
emissions. -/
@[req "REQ-38104-6.6.4.1-011" "REQ-38104-6.6.5.2.1-002"]
def SameCategory (obue spurious : Category) : Prop := obue = spurious

/-- The operating band unwanted emission requirements apply whatever the transmitter and mode,
also with NB-IoT or LP-WUS. -/
@[req "REQ-38104-6.6.4.1-001" "REQ-38104-6.6.4.1-009" "REQ-38104-6.6.4.1-010"]
def ObueInEveryConfig (supported : List TxConfig) (ok : TxConfig → Prop) : Prop :=
  InEveryConfig supported ok

/-! ## Theorems on the masks -/

/-- The masks of clauses 6.6.4.2.1 to 6.6.4.2.4. -/
def generalMasks : List (List Seg) :=
  [waABelow, waABelow3, waAAbove, waAAbove3, waBBelow, waBBelow3, waBAbove, waBn104C, waBn104H,
    waB2, waB23, mrHigh, mrHigh3, mrLow, mrLow3, mrHighN104 20 20050 40050,
    mrHighN104 50 50050 100050, mrLowN104 20 20050 40050, mrLowN104 50 50050 100050, laTable1,
    laTable3, laTableN104 20 20050 40050, laTableN104 50 50050 100050]

/-- Every slope ends where the next segment starts, for any rated power. -/
theorem generalMasks_join : ∀ t ∈ generalMasks, RampsJoin t := by decide +kernel

/-- The gap masks and table A-2 are also continuous, for every channel bandwidth of the table. -/
theorem sharedMasks_join :
    ∀ t ∈ [sharedGap1, sharedGap2, sharedGap3] ++ [20, 40, 60, 80, 100].map sharedA2, RampsJoin t := by
  decide +kernel

/-- Table A-1 is not continuous: at 10.05 MHz its limit drops by 10 dB. -/
theorem sharedA1_step : ¬RampsJoin sharedA1 := by decide +kernel

/-- Every segment of the general masks starts half a measurement bandwidth after its `Δf`, except
the last one of table 6.6.4.2.1-2a. -/
theorem segment_start :
    ∀ t ∈ generalMasks, ∀ s ∈ t, s.lo = s.df + s.mbw / 2 ∨ s = ⟨6000, 6050, none, flat (-130), 1000⟩ := by
  decide +kernel

/-- Category B (option 1) is at least as strict as Category A. -/
theorem catB_stricter_than_catA :
    Stricter waBBelow waABelow ∧ Stricter waBBelow3 waABelow3 ∧ Stricter waBAbove waAAbove := by
  decide

/-- Local Area is stricter than low power Medium Range, itself stricter than Wide Area
Category A. -/
theorem localArea_stricter :
    Stricter laTable1 mrLow ∧ Stricter mrLow waABelow ∧ Stricter laTable3 mrLow3 ∧
      Stricter mrLow3 waABelow3 := by
  decide

/-- At `P_rated,x = 31 dBm` the two Medium Range tables give the same limits. -/
theorem mr_tables_agree_at_31dBm (f : Nat) :
    (∀ x ∈ mrHigh.zip mrLow, x.1.mask.value 310 f = x.2.mask.value 0 f) ∧
      ∀ x ∈ mrHigh3.zip mrLow3, x.1.mask.value 310 f = x.2.mask.value 0 f := by
  constructor <;>
    simp [mrHigh, mrLow, mrHigh3, mrLow3, Mask.value, Mask.raw, Mask.scale, relRamp, relFlat,
      relMin, ramp, flat]

/-- The bands of the tables "below 1 GHz" are below 1 GHz and the others above. -/
theorem catA_bands_split :
    (∀ b ∈ fr1Bands, b.num ∈ catABelow1GHz → ∀ r ∈ b.dl.toList, r.2 ≤ 1000000) ∧
      (∀ b ∈ fr1Bands, b.num ∈ catAAbove1GHz → ∀ r ∈ b.dl.toList, 1000000 ≤ r.1) := by
  decide +kernel

/-! ## Gaps between sub-blocks and between bands (clause 6.6.4.1) -/

/-- Inside a sub-block gap or an Inter RF Bandwidth gap the basic limit is the sum, in linear
units, of the basic limits of the two sides. -/
@[req "REQ-38104-6.6.4.1-005"]
def combinedBasicLimit (lower upper : Nat) : Nat := lower + upper

/-- In an Inter RF Bandwidth gap of a multi-band connector the combined basic limit applies only
when `Wgap < 2·ΔfOBUE`. -/
@[req "REQ-38104-6.6.4.1-002"]
def interRfGapBasicLimit (wgap dfObue lower upper : Nat) : Option Nat :=
  if wgap < 2 * dfObue then some (combinedBasicLimit lower upper) else none

#guard interRfGapBasicLimit 19 10 1 2 == some 3
#guard interRfGapBasicLimit 20 10 1 2 == none

/-- The combined limit is never stricter than either side. -/
theorem le_combinedBasicLimit (a b : Nat) :
    a ≤ combinedBasicLimit a b ∧ b ≤ combinedBasicLimit a b := by
  unfold combinedBasicLimit; omega

/-- The frequency intervals (kHz) over which the masks of a transmitting downlink band `a` apply
when another supported downlink band `b` above it carries nothing. -/
@[req "REQ-38104-6.6.4.1-003"]
def obueCoverage (a b : Nat × Nat) (delta : Nat) : List (Nat × Nat) :=
  if b.1 - a.2 < 2 * delta then [(a.1 - delta, b.2 + delta)]
  else [(a.1 - delta, a.2 + delta), (b.1 - delta, b.2 + delta)]

/-- In both cases every frequency of the idle band is covered. -/
theorem idleBand_covered {a b : Nat × Nat} {delta f : Nat} (hab : a.1 ≤ a.2 ∧ a.2 ≤ b.1)
    (hf : b.1 ≤ f ∧ f ≤ b.2) : ∃ i ∈ obueCoverage a b delta, i.1 ≤ f ∧ f ≤ i.2 := by
  unfold obueCoverage
  split
  · exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
  · exact ⟨(b.1 - delta, b.2 + delta), by simp, by omega, by omega⟩

/-- Otherwise the limit of the largest offset `fmax` of the transmitting band applies over the
whole idle band. -/
@[req "REQ-38104-6.6.4.1-004"]
def MeetsInIdleBand (t : List Seg) (p : Int) (fmax : Nat) (measured : List Int) : Prop :=
  ∀ m ∈ measured, Meets t p fmax m

/-! ## Additional regional limits (clause 6.6.4.2.5) -/

/-- A limit established regionally (FCC Title 47, or shared spectrum rules) is met when the BS is
deployed where it applies, under the declared conditions. -/
@[req "REQ-38104-6.6.4.2.5.1-001" "REQ-38104-6.6.4.2.5.5-001" "REQ-38104-4.5-011"
  "REQ-38104-4.5-012"]
def RegionalEmissionOk (deployedWhereApplicable declaredConditions : Bool) (ok : Prop) : Prop :=
  deployedWhereApplicable = true → declaredConditions = true → ok

/-- The forms a regional limit of shared spectrum operation may take. -/
@[req "REQ-38104-6.6.4.2.5.5-002"]
inductive RegionalLimitForm where
  | conductedPower | powerSpectralDensity | eirp | other
  deriving DecidableEq, Repr

/-- DTT protection (band n20, BS types 1-C and 1-H): in the 8 MHz channel centred on
`8 N + 306 MHz`, `21 ≤ N ≤ 60`, the emission stays below the declared `P_EM,N`. -/
@[req "REQ-38104-6.6.4.2.5.2-001" "REQ-38104-4.5-013"]
def DttOk (t : BsType) (declared measured : Nat → Int) : Prop :=
  t.Conducted → ∀ n, 21 ≤ n ∧ n ≤ 60 → measured n ≤ declared n

/-- The DTT channels span 470 to 790 MHz. -/
theorem dtt_channels (n : Nat) (h : 21 ≤ n ∧ n ≤ 60) :
    470 ≤ 8 * n + 306 - 4 ∧ 8 * n + 306 + 4 ≤ 790 := by omega

/-- Band n48 (table 6.6.4.2.5.3-1): -13 dBm in 1 MHz within 10 MHz of the channel. -/
@[req "REQ-38104-6.6.4.2.5.3-001" "REQ-38104-6.6.4.2.5.3-002"]
def N48Ok (applied : Bool) (fOffsetKHz : Nat) (psd : Int) : Prop :=
  applied = true → 500 ≤ fOffsetKHz ∧ fOffsetKHz < 9500 → psd ≤ -130

/-- A row of table 6.6.4.2.5.4-1: the channel bandwidth (`none` for all), the frequency range in
kHz and the level in `ddB` per MHz. -/
structure N53Row where
  /-- Channel bandwidth in MHz. -/
  bwMHz : Option Nat
  /-- Lower end of the frequency range. -/
  lo : Nat
  /-- Upper end of the frequency range. -/
  hi : Nat
  /-- Maximum level. -/
  level : Int
  deriving DecidableEq, Repr

/-- Table 6.6.4.2.5.4-1. -/
def n53Rows : List N53Row :=
  [⟨some 5, 2400000, 2477500, -250⟩, ⟨some 10, 2400000, 2473500, -250⟩,
    ⟨some 5, 2477500, 2478500, -130⟩, ⟨some 10, 2473500, 2478500, -130⟩,
    ⟨none, 2478500, 2483500, -100⟩, ⟨some 5, 2495000, 2501000, -130⟩,
    ⟨some 10, 2495000, 2505000, -130⟩, ⟨some 5, 2501000, 2690000, -250⟩,
    ⟨some 10, 2505000, 2690000, -250⟩]

/-- Band n53 additional emission limits. -/
@[req "REQ-38104-6.6.4.2.5.4-001" "REQ-38104-6.6.4.2.5.4-002"]
def N53Ok (applied : Bool) (bwMHz : Nat) (measured : N53Row → Int) : Prop :=
  applied = true → ∀ r ∈ n53Rows, (∀ b ∈ r.bwMHz.toList, b = bwMHz) → measured r ≤ r.level

/-- For each channel bandwidth the ranges cover 2400 to 2690 MHz without overlap, except for the
band itself (2483.5 to 2495 MHz). -/
theorem n53_ranges_contiguous :
    ∀ bw ∈ [5, 10],
      let rows := n53Rows.filter fun r => r.bwMHz = some bw ∨ r.bwMHz = none
      rows.map (·.lo) = 2400000 :: ((rows.map (·.hi)).dropLast.map
        fun h => if h = 2483500 then 2495000 else h) := by
  decide

/-- The declared emission levels of band n24 (table 6.6.4.2.5.6-1). -/
structure N24Declared where
  /-- 1541 to 1559 MHz. -/
  a : Int
  /-- 1559 to 1610 MHz. -/
  b : Int
  /-- 1610 to 1650 MHz. -/
  c : Int
  /-- Narrow discrete emissions, 1559 to 1610 MHz. -/
  d : Int
  /-- Narrow discrete emissions, 1610 to 1650 MHz. -/
  e : Int
  /-- Narrow discrete emissions, 1541 to 1559 MHz. -/
  f : Int
  deriving DecidableEq, Repr

/-- The broadband and narrow discrete emission limits of band n24 at a frequency in kHz. -/
def N24Declared.levels (x : N24Declared) (freqKHz : Nat) : Option (Int × Int) :=
  if 1541000 ≤ freqKHz ∧ freqKHz < 1559000 then some (x.a, x.f)
  else if 1559000 ≤ freqKHz ∧ freqKHz < 1610000 then some (x.b, x.d)
  else if 1610000 ≤ freqKHz ∧ freqKHz ≤ 1650000 then some (x.c, x.e)
  else none

/-- Band n24: the emissions between 1541 and 1650 MHz stay below the declared levels. -/
@[req "REQ-38104-6.6.4.2.5.6-001"]
def N24Ok (x : N24Declared) (broadband narrow : Nat → Int) : Prop :=
  ∀ freq l, x.levels freq = some l → broadband freq ≤ l.1 ∧ narrow freq ≤ l.2

/-! ## Minimum requirements (clauses 6.6.4.3 and 6.6.4.4) -/

/-- BS type 1-C: below the basic limit at each antenna connector. -/
@[req "REQ-38104-6.6.4.3-001"]
def ObueOk1C (limit : Nat) (powers : List Nat) : Prop := ∀ p ∈ powers, p ≤ limit

/-- In Japan, for bands n41 and n90, the limit applies to the sum over all antenna connectors. -/
@[req "REQ-38104-6.6.4.3-002" "REQ-38104-4.5-014"]
def ObueJapan1C (band limit : Nat) (powers : List Nat) : Prop :=
  band ∈ [41, 90] → GroupSumWithin 1 limit powers

/-- BS type 1-H: for every TX min cell group, the summed power stays within the basic limit `+ X`,
or each connector within it scaled by `X - 10 log10 n`. -/
@[req "REQ-38104-6.6.4.4-001" "REQ-38104-6.6.4.4-002" "REQ-38104-6.6.4.4-003"]
def ObueOk1H (x limit : Nat) (groups : List (List Nat)) : Prop :=
  ∀ g ∈ groups, GroupSumWithin x limit g ∨ EachScaledWithin x limit g

end FiveGLean.TS38104
