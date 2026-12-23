/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Types

/-!
# TS 38.101-2 clauses 4 and 5: applicability and channel arrangement

Operating bands, channel bandwidths, transmission bandwidth configurations and
guardbands, the channel and synchronization rasters, the nominal channel
spacing of carrier aggregation and the applicability rules for fallback
combinations. Frequencies are integers in kHz.

The main results check the tables against each other and against the formulas
of the specification:

* `minGuard_eq_formula`: every guardband of Table 5.3.3-1 is the value of the
  formula given in the note of the table.
* `nrb_maximal`: each transmission bandwidth configuration is the largest number
  of resource blocks that keeps the guardband.
* `rasterFreq_in_band`, `n263Channel_in_band`, `syncFreq_in_band`: every raster
  point lies inside its operating band, with the whole carrier for band n263.
-/

namespace FiveGLean.TS38101FR2

/-! ## Frequency ranges and operating bands -/

/-- Frequency range 2-1, in kHz (Table 5.1-1). -/
def inFr21 (f : Nat) : Bool := decide (24250000 ≤ f) && decide (f ≤ 52600000)

/-- Frequency range 2-2, in kHz (Table 5.1-1). -/
def inFr22 (f : Nat) : Bool := decide (52600000 < f) && decide (f ≤ 71000000)

/-- A frequency is in FR2 if it is in FR2-1 or in FR2-2: both sub-ranges count
when FR2 is referred to. -/
@[req "REQ-38101-2-5.1-001"]
def inFr2 (f : Nat) : Bool := inFr21 f || inFr22 f

theorem inFr2_iff (f : Nat) : inFr2 f = true ↔ 24250000 ≤ f ∧ f ≤ 71000000 := by
  simp only [inFr2, inFr21, inFr22, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Lower edge of an operating band in kHz (uplink and downlink, TDD). -/
def Band.low : Band → Nat
  | .n257 => 26500000
  | .n258 => 24250000
  | .n259 => 39500000
  | .n260 => 37000000
  | .n261 => 27500000
  | .n262 => 47200000
  | .n263 => 57000000

/-- Upper edge of an operating band in kHz. -/
def Band.high : Band → Nat
  | .n257 => 29500000
  | .n258 => 27500000
  | .n259 => 43500000
  | .n260 => 40000000
  | .n261 => 28350000
  | .n262 => 48200000
  | .n263 => 71000000

/-- Every band lies in FR2, and only n263 lies in FR2-2. -/
theorem band_range (b : Band) :
    inFr2 b.low = true ∧ inFr2 b.high = true ∧ (inFr22 b.high = true ↔ b = .n263) := by
  cases b <;> decide

/-! ## Channel bandwidths and transmission bandwidth configuration -/

/-- Channel bandwidths of a band for a subcarrier spacing (Table 5.3.5-1). Some
of them are optional for the UE. -/
def bandBandwidths : Band → Scs → List Bandwidth
  | .n263, .k60 => []
  | .n263, .k120 => [.b100, .b400]
  | .n263, .k480 => [.b400, .b800, .b1600]
  | .n263, .k960 => [.b400, .b800, .b1600, .b2000]
  | _, .k60 => [.b50, .b100, .b200]
  | _, .k120 => [.b50, .b100, .b200, .b400]
  | _, _ => []

/-- Maximum transmission bandwidth configuration `N_RB` (Table 5.3.2-1). -/
def nrb : Scs → Bandwidth → Option Nat
  | .k60, .b50 => some 66
  | .k60, .b100 => some 132
  | .k60, .b200 => some 264
  | .k120, .b50 => some 32
  | .k120, .b100 => some 66
  | .k120, .b200 => some 132
  | .k120, .b400 => some 264
  | .k480, .b400 => some 66
  | .k480, .b800 => some 124
  | .k480, .b1600 => some 248
  | .k960, .b400 => some 33
  | .k960, .b800 => some 62
  | .k960, .b1600 => some 124
  | .k960, .b2000 => some 148
  | _, _ => none

/-- Minimum guardband in kHz (Table 5.3.3-1). -/
def minGuard : Scs → Bandwidth → Option Nat
  | .k60, .b50 => some 1210
  | .k60, .b100 => some 2450
  | .k60, .b200 => some 4930
  | .k120, .b50 => some 1900
  | .k120, .b100 => some 2420
  | .k120, .b200 => some 4900
  | .k120, .b400 => some 9860
  | .k480, .b400 => some 9680
  | .k480, .b800 => some 42640
  | .k480, .b1600 => some 85520
  | .k960, .b400 => some 9440
  | .k960, .b800 => some 42400
  | .k960, .b1600 => some 85280
  | .k960, .b2000 => some 147040
  | _, _ => none

/-- Minimum guardband in kHz of the 240 kHz SS/PBCH block of the base station in
FR2-1 (Table 5.3.3-2), applicable when the block is next to the channel edge. -/
def ssbGuard : Bandwidth → Option Nat
  | .b100 => some 3800
  | .b200 => some 7720
  | .b400 => some 15560
  | _ => none

/-- The guardband of `n` resource blocks centred in a channel: half of the unused
bandwidth, less half a subcarrier. -/
def guardOf (s : Scs) (w : Bandwidth) (n : Nat) : Nat :=
  (w.mhz * 1000 - n * s.khz * 12) / 2 - s.khz / 2

/-- Table 5.3.3-1 equals `(BW - N_RB * SCS * 12) / 2 - SCS / 2`. -/
theorem minGuard_eq_formula (s : Scs) (w : Bandwidth) :
    minGuard s w = (nrb s w).map (guardOf s w) := by
  cases s <;> cases w <;> decide

/-- A configuration of `n` resource blocks meets the minimum guardband. -/
def guardMet (s : Scs) (w : Bandwidth) (n : Nat) : Bool :=
  match minGuard s w with
  | some g => decide (g ≤ guardOf s w n) && decide (n * s.khz * 12 ≤ w.mhz * 1000)
  | none => false

/-- The number of resource blocks configured in a channel bandwidth ensures that
the minimum guardband is met. -/
@[req "REQ-38101-2-5.3.3-001"]
def configuredRbsAllowed (s : Scs) (w : Bandwidth) (n : Nat) : Bool := guardMet s w n

/-- The configurations up to `N_RB` meet the guardband, and `N_RB + 1` does not. -/
theorem nrb_maximal (s : Scs) (w : Bandwidth) (n : Nat) (h : nrb s w = some n) :
    guardMet s w n = true ∧ guardMet s w (n + 1) = false := by
  cases s <;> cases w <;> simp only [nrb, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> decide

theorem configuredRbsAllowed_of_le (s : Scs) (w : Bandwidth) (n m : Nat) (h : nrb s w = some m)
    (hn : n ≤ m) : configuredRbsAllowed s w n = true := by
  have hm := (nrb_maximal s w m h).1
  unfold configuredRbsAllowed guardMet guardOf at *
  cases hg : minGuard s w with
  | none => simp [hg] at hm
  | some g =>
    rw [hg] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    have hmul : n * s.khz * 12 ≤ m * s.khz * 12 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    omega

/-- The guardband next to a numerology when several are multiplexed in a symbol.
Above 200 MHz, a 60 kHz numerology uses the guardband of 120 kHz; otherwise the
guardband of the numerology that is transmitted next to the edge applies. -/
@[req "REQ-38101-2-5.3.3-002"]
def adjacentGuard (w : Bandwidth) (adjacent : Scs) : Option Nat :=
  if adjacent = .k60 ∧ 200 < w.mhz then minGuard .k120 w else minGuard adjacent w

/-- The 60 kHz guardband of a wide channel is the 120 kHz one. -/
theorem adjacentGuard_wide (w : Bandwidth) (h : 200 < w.mhz) :
    adjacentGuard w .k60 = adjacentGuard w .k120 := by
  simp [adjacentGuard, h]

/-- A UE supports the transmission bandwidth configuration of every channel
bandwidth specified for a band: `supported s w n` says that it supports `n`
resource blocks of spacing `s` in the bandwidth `w`. -/
@[req "REQ-38101-2-5.3.4-001"]
def supportsBandConfigurations (b : Band) (supported : Scs → Bandwidth → Nat → Bool) : Bool :=
  [Scs.k60, .k120, .k480, .k960].all fun s =>
    (bandBandwidths b s).all fun w =>
      match nrb s w with
      | some n => supported s w n
      | none => false

/-- Every specified channel bandwidth has a transmission bandwidth
configuration, so a UE that supports all of them satisfies the requirement. -/
theorem supportsBandConfigurations_all (b : Band) :
    supportsBandConfigurations b (fun _ _ _ => true) = true := by
  cases b <;> decide

/-! ## Base station view -/

/-- A carrier given by its centre and width in kHz. -/
structure Carrier where
  centre : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The UE carrier lies completely within the base station carrier. -/
def Carrier.inside (ue bs : Carrier) : Bool :=
  decide (bs.centre + ue.width / 2 ≤ ue.centre + bs.width / 2) &&
  decide (ue.centre + ue.width / 2 ≤ bs.centre + bs.width / 2)

/-- From the base station side, a set of UE carriers is served on one spectrum:
each lies within the base station carrier, whatever its width. -/
@[req "REQ-38101-2-5.3.1-001"]
def servedWithin (bs : Carrier) (ues : List Carrier) : Bool := ues.all (·.inside bs)

/-- Different UE bandwidths may share the same spectrum. -/
theorem servedWithin_mixed :
    servedWithin ⟨28000000, 400000⟩ [⟨27850000, 100000⟩, ⟨28100000, 200000⟩] = true := by
  decide

/-! ## Carrier aggregation -/

/-- Frequency separation classes of non-contiguous intra-band operation
(Table 5.3A.4-2), maximum span in MHz. -/
def fsClassMhz : List (String × Nat) :=
  [("I", 800), ("II", 1200), ("III", 1400), ("IV", 1000), ("V", 1600), ("VI", 1800),
   ("VII", 2000), ("VIII", 2200), ("IX", 2400), ("X", 400), ("XI", 600)]

/-- A UE may configure DL-only spectrum only if the combined downlink spectrum
(the frequency separation `fs` plus the DL-only separation `fsd`, in MHz)
exceeds 1400 MHz. -/
@[req "REQ-38101-2-5.3A.4-001"]
def mayConfigureDlOnly (fs fsd : Nat) : Bool := decide (1400 < fs + fsd)

/-- Limits of the declared DL-only class: it does not exceed the separation
class, and the combined downlink spectrum does not exceed 2400 MHz. -/
def dlOnlyClassValid (fs fsd : Nat) : Bool := decide (fsd ≤ fs) && decide (fs + fsd ≤ 2400)

/-- With a valid declaration, DL-only spectrum requires a separation of more than
700 MHz. -/
theorem dlOnly_needs_wide_fs (fs fsd : Nat) (hv : dlOnlyClassValid fs fsd = true)
    (hm : mayConfigureDlOnly fs fsd = true) : 700 < fs := by
  simp only [dlOnlyClassValid, mayConfigureDlOnly, Bool.and_eq_true, decide_eq_true_eq] at hv hm
  omega

/-- A component carrier `[low, high]` is not expected across the boundary between
the bidirectional spectrum and the DL-only spectrum, at frequency `boundary`. -/
@[req "REQ-38101-2-5.3A.4-002"]
def ccRespectsDlOnlyBoundary (boundary low high : Nat) : Bool :=
  decide (high ≤ boundary) || decide (boundary ≤ low)

/-! ## Channel raster -/

/-- First NR-ARFCN of the global raster in FR2 and its frequency in kHz. -/
def arfcnOffset : Nat := 2016667

/-- The RF reference frequency of an NR-ARFCN in kHz (Table 5.4.2.1-1):
`24250.08 MHz + 60 kHz * (N - 2016667)`. -/
def rfReference (n : Nat) : Nat := 24250080 + 60 * (n - arfcnOffset)

/-- A channel raster of a band: first NR-ARFCN, step (in global raster steps) and
last NR-ARFCN. -/
structure Raster where
  first : Nat
  step : Nat
  last : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Channel raster of the FR2-1 bands (Table 5.4.2.3-1) for a raster spacing. The
step `I` is 1 for 60 kHz and 2 for 120 kHz. -/
def bandRaster : Band → Scs → Option Raster
  | .n257, .k60 => some ⟨2054166, 1, 2104165⟩
  | .n257, .k120 => some ⟨2054167, 2, 2104165⟩
  | .n258, .k60 => some ⟨2016667, 1, 2070832⟩
  | .n258, .k120 => some ⟨2016667, 2, 2070831⟩
  | .n259, .k60 => some ⟨2270833, 1, 2337499⟩
  | .n259, .k120 => some ⟨2270833, 2, 2337499⟩
  | .n260, .k60 => some ⟨2229166, 1, 2279165⟩
  | .n260, .k120 => some ⟨2229167, 2, 2279165⟩
  | .n261, .k60 => some ⟨2070833, 1, 2084999⟩
  | .n261, .k120 => some ⟨2070833, 2, 2084999⟩
  | .n262, .k60 => some ⟨2399166, 1, 2415832⟩
  | .n262, .k120 => some ⟨2399167, 2, 2415831⟩
  | _, _ => none

/-- An NR-ARFCN is on a raster. -/
def Raster.contains (r : Raster) (n : Nat) : Bool :=
  decide (r.first ≤ n) && decide (n ≤ r.last) && decide ((n - r.first) % r.step = 0)

/-- The channel raster of a band is a subset of the global raster whose
granularity `ΔF_Raster = I * ΔF_Global` is at least `ΔF_Global`: every raster
point is a global raster point, and the step is one or two global steps. -/
@[req "REQ-38101-2-5.4.2.1-001"]
def onChannelRaster (b : Band) (s : Scs) (n : Nat) : Bool :=
  match bandRaster b s with
  | some r => r.contains n
  | none => false

theorem bandRaster_step (b : Band) (s : Scs) (r : Raster) (h : bandRaster b s = some r) :
    1 ≤ r.step ∧ r.step ≤ 2 ∧ (r.last - r.first) % r.step = 0 ∧ arfcnOffset ≤ r.first := by
  cases b <;> cases s <;> simp only [bandRaster, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> decide

/-- Every channel raster frequency of a band lies inside the band. -/
theorem rasterFreq_in_band (b : Band) (s : Scs) (n : Nat) (h : onChannelRaster b s n = true) :
    b.low ≤ rfReference n ∧ rfReference n ≤ b.high := by
  unfold onChannelRaster at h
  cases hr : bandRaster b s with
  | none => simp [hr] at h
  | some r =>
    rw [hr] at h
    simp only [Raster.contains, Bool.and_eq_true, decide_eq_true_eq] at h
    have key : b.low ≤ rfReference r.first ∧ rfReference r.last ≤ b.high := by
      cases b <;> cases s <;> simp only [bandRaster, reduceCtorEq, Option.some.injEq] at hr <;>
        subst hr <;> decide
    unfold rfReference at key ⊢
    omega

/-- A channel raster position in band n263 (Table 5.4.2.3-2): the NR-ARFCN of the
`k`-th carrier of a bandwidth, and `none` past the last one. -/
def n263Arfcn : Bandwidth → Nat → Option Nat
  | .b100, k => if k ≤ 137 then some (2564083 + 1680 * k) else none
  | .b400, k => if k ≤ 33 then some (2566603 + 6720 * k) else none
  | .b800, k => if k ≤ 32 then some (2569963 + 6720 * k) else none
  | .b1600, k => if k ≤ 30 then some (2576683 + 6720 * k) else none
  | .b2000, k =>
    if k ≤ 29 then some (2580043 + 6720 * k)
    else [2585083, 2655643, 2692603, 2764843][k - 30]?
  | _, _ => none

/-- A whole carrier of band n263 lies inside the band. -/
theorem n263Channel_in_band (w : Bandwidth) (k n : Nat) (h : n263Arfcn w k = some n) :
    Band.n263.low + w.mhz * 500 ≤ rfReference n ∧
      rfReference n + w.mhz * 500 ≤ Band.n263.high := by
  have aux : ∀ m, m < 4 → ∀ v, [2585083, 2655643, 2692603, 2764843][m]? = some v →
      2580043 ≤ v ∧ v ≤ 2774923 := by
    intro m hm v hv
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hv
      omega
  cases w <;> simp only [n263Arfcn, reduceCtorEq] at h
  all_goals
    simp only [Band.low, Band.high, rfReference, arfcnOffset, Bandwidth.mhz]
  case b2000 =>
    split at h
    · simp only [Option.some.injEq] at h
      omega
    · by_cases hk : k - 30 < 4
      · have := aux (k - 30) hk n h
        omega
      · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)] at h
        exact absurd h (by simp)
  all_goals
    split at h
    · simp only [Option.some.injEq] at h
      omega
    · exact absurd h (by simp)

/-! ## Synchronization raster -/

/-- Frequency in kHz of a global synchronization channel number (Table
5.4.3.1-1): `24250.08 MHz + (GSCN - 22256) * 17.28 MHz`. -/
def ssReference (gscn : Nat) : Nat := 24250080 + 17280 * (gscn - 22256)

/-- The synchronization raster of an FR2-1 band for the SS block subcarrier
spacings 120 kHz (`false`) and 240 kHz (`true`) (Table 5.4.3.3-1). -/
def syncRaster : Band → Bool → Option Raster
  | .n257, false => some ⟨22388, 1, 22558⟩
  | .n257, true => some ⟨22390, 2, 22556⟩
  | .n258, false => some ⟨22257, 1, 22443⟩
  | .n258, true => some ⟨22258, 2, 22442⟩
  | .n259, false => some ⟨23140, 1, 23369⟩
  | .n259, true => some ⟨23142, 2, 23368⟩
  | .n260, false => some ⟨22995, 1, 23166⟩
  | .n260, true => some ⟨22996, 2, 23164⟩
  | .n261, false => some ⟨22446, 1, 22492⟩
  | .n261, true => some ⟨22446, 2, 22490⟩
  | .n262, false => some ⟨23586, 1, 23641⟩
  | .n262, true => some ⟨23588, 2, 23640⟩
  | .n263, _ => none

/-- Allowed GSCN of the `k`-th position of band n263 for a 120 kHz SS block
(`k ≤ 137`, Table 5.4.3.3-2). -/
def n263Gscn120 (k : Nat) : Nat := 24156 + 6 * k - 3 * ((k + 5) / 18)

/-- Allowed GSCN of the `k`-th position of band n263 for a 480 kHz SS block
(`k ≤ 33`). -/
def n263Gscn480 (k : Nat) : Nat := 24162 + 24 * k - 12 * ((k + 4) / 18)

/-- Allowed GSCN of band n263 for a 960 kHz SS block: 24162 to 24954 in steps of
6. -/
def n263Raster960 : Raster := ⟨24162, 6, 24954⟩

theorem n263Gscn_strictMono (k : Nat) :
    n263Gscn120 k < n263Gscn120 (k + 1) ∧ n263Gscn480 k < n263Gscn480 (k + 1) := by
  unfold n263Gscn120 n263Gscn480
  omega

/-- Every synchronization raster frequency of an FR2-1 band lies inside it. -/
theorem syncFreq_in_band (b : Band) (wide : Bool) (r : Raster) (n : Nat)
    (hr : syncRaster b wide = some r) (hn : r.contains n = true) :
    b.low ≤ ssReference n ∧ ssReference n ≤ b.high := by
  have key : b.low ≤ ssReference r.first ∧ ssReference r.last ≤ b.high ∧ 22256 ≤ r.first := by
    cases b <;> cases wide <;> simp only [syncRaster, reduceCtorEq, Option.some.injEq] at hr <;>
      subst hr <;> decide
  simp only [Raster.contains, Bool.and_eq_true, decide_eq_true_eq] at hn
  unfold ssReference at key ⊢
  exact ⟨Nat.le_trans key.1 (by omega), Nat.le_trans (by omega) key.2.1⟩

theorem n263Sync_in_band (k : Nat) :
    (k ≤ 137 → Band.n263.low ≤ ssReference (n263Gscn120 k) ∧
      ssReference (n263Gscn120 k) ≤ Band.n263.high) ∧
    (k ≤ 33 → Band.n263.low ≤ ssReference (n263Gscn480 k) ∧
      ssReference (n263Gscn480 k) ≤ Band.n263.high) := by
  have mono : ∀ a b : Nat, a ≤ b → ssReference a ≤ ssReference b := by
    intro a b h
    unfold ssReference
    omega
  have within : ∀ g : Nat, 24156 ≤ g → g ≤ 24957 →
      Band.n263.low ≤ ssReference g ∧ ssReference g ≤ Band.n263.high := fun g h1 h2 =>
    ⟨Nat.le_trans (by decide) (mono _ _ h1), Nat.le_trans (mono _ _ h2) (by decide)⟩
  constructor
  · intro hk
    apply within <;> (unfold n263Gscn120; omega)
  · intro hk
    apply within <;> (unfold n263Gscn480; omega)

/-! ## Nominal channel spacing -/

/-- Nominal spacing in kHz of two component carriers of an intra-band contiguous
CA configuration on a 60 kHz raster (clause 5.4A.1), with `n = μ0 - 2`, `bw` the
channel bandwidths and `gb` the minimum guardbands, all in kHz:
`floor((BW1 + BW2 - 2 |GB1 - GB2|) / (60 * 2^(n+1))) * 60 * 2^n`. -/
def caSpacing (n bw1 bw2 gb1 gb2 : Nat) : Nat :=
  (bw1 + bw2 - 2 * (max gb1 gb2 - min gb1 gb2)) / (60 * 2 ^ (n + 1)) * (60 * 2 ^ n)

/-- Nominal spacing in kHz of two carriers in band n263:
`ceil((BW1 + BW2) / 100.8 MHz) * 50.4 MHz`. -/
def caSpacingN263 (bw1 bw2 : Nat) : Nat := (bw1 + bw2 + 100799) / 100800 * 50400

/-- The 60 kHz raster spacing never exceeds the mean of the two bandwidths. -/
theorem caSpacing_le_mean (n bw1 bw2 gb1 gb2 : Nat) :
    2 * caSpacing n bw1 bw2 gb1 gb2 ≤ bw1 + bw2 := by
  have h := Nat.div_mul_le_self (bw1 + bw2 - 2 * (max gb1 gb2 - min gb1 gb2))
    (60 * 2 ^ (n + 1))
  have e : 2 * caSpacing n bw1 bw2 gb1 gb2 =
      (bw1 + bw2 - 2 * (max gb1 gb2 - min gb1 gb2)) / (60 * 2 ^ (n + 1)) * (60 * 2 ^ (n + 1)) := by
    unfold caSpacing
    rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_left_comm 60 2]
  omega

/-- In band n263 the nominal spacing is at least the mean of the bandwidths, so
adjacent carriers never overlap. -/
theorem caSpacingN263_ge_mean (bw1 bw2 : Nat) : bw1 + bw2 ≤ 2 * caSpacingN263 bw1 bw2 := by
  unfold caSpacingN263
  omega

/-- For two component carriers in different sub-blocks of an intra-band
non-contiguous CA, the spacing is larger than the nominal one. -/
@[req "REQ-38101-2-5.4A.1-001"]
def nonContiguousSpacingValid (nominal spacing : Nat) : Bool := decide (nominal < spacing)

/-! ## Fallback combinations (clause 4.2) -/

/-- A CA configuration of one band: the number of contiguous component carriers
of each sub-block, from the lowest one. -/
abbrev CaConfig := List Nat

/-- `low` is obtained from `high` by removing carriers and sub-blocks. -/
def subConfig : CaConfig → CaConfig → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: h => (decide (a ≤ b) && subConfig l h) || subConfig (a :: l) h

/-- A fallback combination of lower order. -/
def isFallback (low high : CaConfig) : Bool := !low.isEmpty && low != high && subConfig low high

/-- What a UE must meet for a fallback configuration `low` of the highest
configuration `high`. -/
structure FallbackDuty where
  /-- All applicable UE RF requirements. -/
  allRf : Bool
  /-- All DL out-of-gap requirements. -/
  dlOutOfGap : Bool
  /-- The in-gap requirements of the highest configuration apply as equivalent. -/
  inGapEquivalent : Bool
  deriving DecidableEq, Repr

/-- Without `partialFR2-FallbackRX-Req`, the UE meets all applicable RF
requirements of the highest order configuration and of all its fallbacks. -/
@[req "REQ-38101-2-4.2-001"]
def fallbackWithoutField (low high : CaConfig) : Bool := low == high || isFallback low high

/-- With the field, the UE meets all applicable RF requirements for the fallback
configurations with fewer sub-blocks. -/
@[req "REQ-38101-2-4.2-002"]
def fallbackFewerSubBlocks (low high : CaConfig) : Bool :=
  isFallback low high && decide (low.length < high.length)

/-- Whatever the field, the DL out-of-gap requirements apply to every lower
order fallback. -/
@[req "REQ-38101-2-4.2-003"]
def fallbackOutOfGap (low high : CaConfig) : Bool := isFallback low high

/-- The duty of the UE for the fallback `low` of `high`, depending on the field. -/
def fallbackDuty (fieldPresent : Bool) (low high : CaConfig) : FallbackDuty :=
  if fieldPresent then
    { allRf := fallbackFewerSubBlocks low high
      dlOutOfGap := fallbackOutOfGap low high
      inGapEquivalent := isFallback low high && decide (low.length = high.length) &&
        low.any (1 < ·) }
  else
    { allRf := fallbackWithoutField low high
      dlOutOfGap := fallbackOutOfGap low high
      inGapEquivalent := false }

/-- The field only removes duties: a UE with it meets no requirement that it
would not meet without it. -/
theorem fallbackDuty_field_weaker (low high : CaConfig)
    (h : (fallbackDuty true low high).allRf = true) :
    (fallbackDuty false low high).allRf = true := by
  simp only [fallbackDuty, ite_true, Bool.false_eq_true, ite_false, fallbackFewerSubBlocks,
    fallbackWithoutField, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact Or.inr h.1

end FiveGLean.TS38101FR2
