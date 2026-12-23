/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.BeamCorrespondence
import FiveGLean.TS38101FR2.Channel
import FiveGLean.TS38101FR2.Log

/-!
# TS 38.101-2 clause 7.3: reference sensitivity and EIS spherical coverage

Reference sensitivity (REFSENS) is the lowest downlink level, over the air, at
which the UE still reaches 95 % of the maximum throughput. The specification
states it in the beam peak direction and on a percentile of the sphere.

Two structural facts hold over every table and are proved here. The levels of a
power class and band differ between bandwidths only by the noise bandwidth
(`bwStep`). The gap between the spherical and the peak sensitivity equals the gap
between peak and spherical EIRP, as antenna reciprocity suggests, with a single
exception of 0.1 dB (power class 3, band n259).
-/

namespace FiveGLean.TS38101FR2

/-- REFSENS at 100 MHz channel bandwidth (Tables 7.3.2.x-1). -/
def refSens100 : PowerClass → Band → Option Db
  | .pc1, .n257 => some (-945)
  | .pc1, .n258 => some (-945)
  | .pc1, .n260 => some (-915)
  | .pc1, .n261 => some (-945)
  | .pc1, .n262 => some (-895)
  | .pc1, .n263 => some (-850)
  | .pc2, .n257 => some (-890)
  | .pc2, .n258 => some (-890)
  | .pc2, .n259 => some (-857)
  | .pc2, .n261 => some (-890)
  | .pc2, .n262 => some (-838)
  | .pc2, .n263 => some (-863)
  | .pc3, .n257 => some (-853)
  | .pc3, .n258 => some (-853)
  | .pc3, .n259 => some (-817)
  | .pc3, .n260 => some (-827)
  | .pc3, .n261 => some (-853)
  | .pc3, .n262 => some (-798)
  | .pc3, .n263 => some (-780)
  | .pc4, .n257 => some (-940)
  | .pc4, .n258 => some (-940)
  | .pc4, .n260 => some (-920)
  | .pc4, .n261 => some (-940)
  | .pc4, .n262 => some (-880)
  | .pc5, .n257 => some (-896)
  | .pc5, .n258 => some (-898)
  | .pc5, .n259 => some (-867)
  | .pc6, .n257 => some (-896)
  | .pc6, .n258 => some (-898)
  | .pc6, .n261 => some (-896)
  | .pc7, .n257 => some (-823)
  | .pc7, .n258 => some (-823)
  | .pc7, .n261 => some (-823)
  | _, _ => none

/-- Maximum EIS at the spherical coverage percentile for 100 MHz
(Tables 7.3.4.x-1; power class 6 states it over evaluation areas). -/
def eisSpherical100 : PowerClass → Band → Option Db
  | .pc1, .n257 => some (-865)
  | .pc1, .n258 => some (-865)
  | .pc1, .n260 => some (-835)
  | .pc1, .n261 => some (-865)
  | .pc1, .n262 => some (-813)
  | .pc1, .n263 => some (-735)
  | .pc2, .n257 => some (-780)
  | .pc2, .n258 => some (-780)
  | .pc2, .n259 => some (-732)
  | .pc2, .n261 => some (-780)
  | .pc2, .n262 => some (-719)
  | .pc2, .n263 => some (-712)
  | .pc3, .n257 => some (-744)
  | .pc3, .n258 => some (-744)
  | .pc3, .n259 => some (-689)
  | .pc3, .n260 => some (-701)
  | .pc3, .n261 => some (-744)
  | .pc3, .n262 => some (-667)
  | .pc3, .n263 => some (-662)
  | .pc4, .n257 => some (-850)
  | .pc4, .n258 => some (-850)
  | .pc4, .n260 => some (-800)
  | .pc4, .n261 => some (-850)
  | .pc4, .n262 => some (-759)
  | .pc5, .n257 => some (-816)
  | .pc5, .n258 => some (-818)
  | .pc5, .n259 => some (-787)
  | .pc6, .n257 => some (-796)
  | .pc6, .n258 => some (-798)
  | .pc6, .n261 => some (-796)
  | .pc7, .n257 => some (-714)
  | .pc7, .n258 => some (-714)
  | .pc7, .n261 => some (-714)
  | _, _ => none

/-- Level change of a bandwidth relative to 100 MHz: the noise bandwidth step,
rounded to whole decibels as the tables do. -/
def bwStep : Bandwidth → Db
  | .b50 => -30
  | .b100 => 0
  | .b200 => 30
  | .b400 => 60
  | .b800 => 90
  | .b1600 => 120
  | .b2000 => 130

/-- `bwStep` is `10 log10(bandwidth / 100 MHz)` within half a decibel. -/
theorem bwStep_noise (bw : Bandwidth) :
    leLog10 (bwStep bw - 5) bw.mhz 100 100 = true ∧
      tenLogLe bw.mhz 100 (bwStep bw + 5) = true := by
  cases bw <;> decide

/-- Channel bandwidths for which the sensitivity tables give a value. -/
def refSensBandwidths (pc : PowerClass) (b : Band) : List Bandwidth :=
  if (refSens100 pc b).isNone then []
  else if b = .n263 then [.b100, .b400, .b800, .b1600, .b2000]
  else if pc = .pc7 then [.b50, .b100]
  else [.b50, .b100, .b200, .b400]

/-- Peak REFSENS of a power class, band and channel bandwidth. -/
def refSens (pc : PowerClass) (b : Band) (bw : Bandwidth) : Option Db :=
  if bw ∈ refSensBandwidths pc b then (refSens100 pc b).map (· + bwStep bw) else none

/-- EIS spherical coverage limit of a power class, band and bandwidth. -/
def eisSpherical (pc : PowerClass) (b : Band) (bw : Bandwidth) : Option Db :=
  if bw ∈ refSensBandwidths pc b then (eisSpherical100 pc b).map (· + bwStep bw) else none

/-- Spherical minus peak sensitivity equals peak minus spherical EIRP, except for
power class 3 in band n259 where the sensitivity gap is 0.1 dB smaller. -/
theorem sensitivity_reciprocity (pc : PowerClass) (b : Band) (e r p s : Int)
    (he : eisSpherical100 pc b = some e) (hr : refSens100 pc b = some r)
    (hp : minPeakEirp pc b = some p) (hs : minSpherical pc b = some s) :
    e - r = p - s - (if pc = .pc3 ∧ b = .n259 then 1 else 0) := by
  cases pc <;> cases b <;> simp [eisSpherical100, refSens100, minPeakEirp, minSpherical]
    at he hr hp hs ⊢ <;> omega

/-! ## Multi-band relaxation -/

/-- The sensitivity relaxation: only power class 3 states one, and it reuses the
transmit relaxations `(∆MB_P, ∆MB_S)`. -/
def rxRelaxation (pc : PowerClass) (supported : List Band) (b : Band) : Db × Db :=
  if pc = .pc3 then relaxation pc supported b else (0, 0)

/-- The peak REFSENS that applies to a UE supporting the given bands: the table
value raised by `∆MB_P`. -/
@[req "REQ-38101-2-7.3.2.3-002"]
def requiredRefSens (pc : PowerClass) (supported : List Band) (b : Band)
    (bw : Bandwidth) : Option Db :=
  (refSens pc b bw).map (· + (rxRelaxation pc supported b).1)

/-- The EIS spherical coverage limit that applies: the table value raised by
`∆MB_S`. -/
@[req "REQ-38101-2-7.3.4.3-002"]
def requiredEisSpherical (pc : PowerClass) (supported : List Band) (b : Band)
    (bw : Bandwidth) : Option Db :=
  (eisSpherical pc b bw).map (· + (rxRelaxation pc supported b).2)

/-- What the transmit side loses in peak EIRP the receive side gains in
allowance: the applicable limits move by the same amount in opposite senses. -/
theorem rx_tx_relaxation (supported : List Band) (b : Band) (bw : Bandwidth)
    (r q p t : Int) (hr : requiredRefSens .pc3 supported b bw = some r)
    (hq : refSens .pc3 b bw = some q) (hp : minPeakEirp .pc3 b = some p)
    (ht : requiredPeak .pc3 supported b .connected = some t) : r - q = p - t := by
  unfold requiredRefSens rxRelaxation at hr
  unfold requiredPeak at ht
  rw [hq] at hr
  rw [hp] at ht
  simp only [ite_true, Option.map_some, Option.some.injEq] at hr ht
  omega

/-! ## Throughput criterion and sensitivity -/

/-- At least 95 % of the maximum throughput of the reference measurement
channel. -/
def throughputOk (measured max : Nat) : Bool := decide (0 < max ∧ 95 * max ≤ 100 * measured)

/-- The effective isotropic sensitivity found on a list of tested levels: the
lowest level at which the throughput requirement is met. -/
@[req "REQ-38101-2-7.3.1-001"]
def eis (throughput : Db → Nat) (max : Nat) (levels : List Db) : Option Db :=
  (levels.filter fun l => throughputOk (throughput l) max).min?

/-- A receiver that passes at a tested level has a sensitivity no higher than
that level. -/
theorem eis_le (throughput : Int → Nat) (max : Nat) (levels : List Int) (l : Int)
    (hl : l ∈ levels) (h : throughputOk (throughput l) max = true) :
    ∃ e, eis throughput max levels = some e ∧ e ≤ l := by
  have hmem : l ∈ levels.filter fun l => throughputOk (throughput l) max :=
    List.mem_filter.2 ⟨hl, h⟩
  unfold eis
  cases hm : (levels.filter fun l => throughputOk (throughput l) max).min? with
  | none =>
    rw [List.min?_eq_none_iff] at hm
    rw [hm] at hmem
    exact absurd hmem List.not_mem_nil
  | some e => exact ⟨e, rfl, (List.min?_eq_some_iff.1 hm).2 l hmem⟩

/-- Peak REFSENS test: the throughput is met with the downlink at the applicable
level. -/
@[req "REQ-38101-2-7.3.2.1-001" "REQ-38101-2-7.3.2.2-001" "REQ-38101-2-7.3.2.3-001"
  "REQ-38101-2-7.3.2.4-001"]
def refSensMet (throughput : Db → Nat) (max : Nat) (pc : PowerClass)
    (supported : List Band) (b : Band) (bw : Bandwidth) : Bool :=
  (requiredRefSens pc supported b bw).any fun l => throughputOk (throughput l) max

/-- The test passes exactly when the level of the tables, relaxed, carries 95 % of
the maximum throughput (power classes 5, 6 and 7 included). -/
@[req "REQ-38101-2-7.3.2.5-001" "REQ-38101-2-7.3.2.6-001" "REQ-38101-2-7.3.2.7-001"]
theorem refSensMet_iff (throughput : Int → Nat) (max : Nat) (pc : PowerClass)
    (supported : List Band) (b : Band) (bw : Bandwidth) :
    refSensMet throughput max pc supported b bw = true ↔
      ∃ l, requiredRefSens pc supported b bw = some l ∧
        0 < max ∧ 95 * max ≤ 100 * throughput l := by
  unfold refSensMet throughputOk
  rw [Option.any_eq_true]
  simp only [decide_eq_true_eq]

/-! ## Uplink configuration -/

/-- Uplink resource blocks of the sensitivity test (Table 7.3.2.1-2). The table
has no row for band n259; the value of the other FR2-1 bands is used (see
AMB-3810202). -/
def ulRbs : Band → Scs → Bandwidth → Option Nat
  | .n263, .k120, .b100 => some 64
  | .n263, .k120, .b400 => some 256
  | .n263, .k480, .b400 => some 64
  | .n263, .k480, .b800 => some 120
  | .n263, .k480, .b1600 => some 240
  | .n263, .k960, .b400 => some 32
  | .n263, .k960, .b800 => some 60
  | .n263, .k960, .b1600 => some 120
  | .n263, .k960, .b2000 => some 144
  | .n263, _, _ => none
  | _, .k120, .b50 => some 32
  | _, .k120, .b100 => some 64
  | _, .k120, .b200 => some 128
  | _, .k120, .b400 => some 256
  | _, _, _ => none

/-- The test never asks for more resource blocks than the channel bandwidth
configures. -/
theorem ulRbs_le_nrb (b : Band) (s : Scs) (bw : Bandwidth) (u : Nat)
    (h : ulRbs b s bw = some u) : ∃ n, nrb s bw = some n ∧ u ≤ n := by
  cases b <;> cases s <;> cases bw <;> simp [ulRbs] at h <;> subst h <;>
    exact ⟨_, rfl, by decide⟩

/-- Network signalling value with which sensitivity is verified. -/
def refSensNs : Nat := 200

/-- Uplink settings of a sensitivity test. -/
structure RefSensUplink where
  waveform : Waveform
  modulation : Modulation
  scs : Scs
  rbs : Nat
  ns : Nat
  deriving DecidableEq, Repr

/-- The uplink of a sensitivity test: QPSK DFT-s-OFDM, at most the resource
blocks of the table, with `NS_200` configured. -/
@[req "REQ-38101-2-7.3.2.1-002" "REQ-38101-2-7.3.2.2-002" "REQ-38101-2-7.3.2.3-003"
  "REQ-38101-2-7.3.2.4-002"]
def refSensUplinkOk (b : Band) (bw : Bandwidth) (u : RefSensUplink) : Bool :=
  decide (u.waveform = .dftS) && decide (u.modulation = .qpsk) &&
    (ulRbs b u.scs bw).any (fun m => decide (u.rbs ≤ m)) && decide (u.ns = refSensNs)

/-- The conditions of an accepted uplink, as used by power classes 5 to 7. -/
@[req "REQ-38101-2-7.3.2.5-002" "REQ-38101-2-7.3.2.6-002"]
theorem refSensUplinkOk_iff (b : Band) (bw : Bandwidth) (u : RefSensUplink) :
    refSensUplinkOk b bw u = true ↔
      u.waveform = .dftS ∧ u.modulation = .qpsk ∧
        (∃ m, ulRbs b u.scs bw = some m ∧ u.rbs ≤ m) ∧ u.ns = 200 := by
  unfold refSensUplinkOk refSensNs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, and_assoc]

/-- Power class 7 has sensitivity values, hence test uplinks, for 50 and 100 MHz
only. -/
@[req "REQ-38101-2-7.3.2.7-002"]
theorem refSens_pc7_bandwidth (b : Band) (bw : Bandwidth) (r : Int)
    (h : refSens .pc7 b bw = some r) : bw = .b50 ∨ bw = .b100 := by
  cases b <;> cases bw <;> simp [refSens, refSensBandwidths, refSens100] at h ⊢

/-- `NS_200` is configured for every power class. -/
@[req "REQ-38101-2-7.3.2.1-003" "REQ-38101-2-7.3.2.2-003" "REQ-38101-2-7.3.2.3-004"
  "REQ-38101-2-7.3.2.4-003"]
theorem refSensUplinkOk_ns (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : refSensUplinkOk b bw u = true) : u.ns = refSensNs := by
  simp [refSensUplinkOk] at h
  exact h.2

/-- The same network signalling value holds for power classes 5 to 7. -/
@[req "REQ-38101-2-7.3.2.5-003" "REQ-38101-2-7.3.2.6-003" "REQ-38101-2-7.3.2.7-003"]
theorem refSensUplinkOk_not_other_ns (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : u.ns ≠ 200) : refSensUplinkOk b bw u = false := by
  simp [refSensUplinkOk, refSensNs, h]

/-! ## EIS spherical coverage -/

/-- The percentile, counted on the CDF of EIS, that corresponds to the
percentile of the CCDF of the sensitivity clauses (AMB-3810201). -/
def eisCdfPercentile (pc : PowerClass) : Option Nat :=
  (sphericalPercentile pc).map (100 - ·)

/-- Grid EIS samples meet spherical coverage: a percentile bound, or for power
class 6 a bound on every sample of the evaluation areas. -/
def eisSphericalMet (pc : PowerClass) (supported : List Band) (b : Band)
    (bw : Bandwidth) (grid : List GridSample) : Bool :=
  match requiredEisSpherical pc supported b bw with
  | none => false
  | some l =>
    match eisCdfPercentile pc with
    | some p => percentileAtMost p l (grid.map (·.eirp))
    | none =>
      !(grid.filter inEvalArea).isEmpty &&
        (grid.filter inEvalArea).all fun g => decide (g.eirp ≤ l)

/-- For a percentile based class: at least the stated share of the directions
reach the limit. -/
theorem eisSphericalMet_iff (pc : PowerClass) (supported : List Band) (b : Band)
    (bw : Bandwidth) (grid : List GridSample) (p : Nat)
    (hp : sphericalPercentile pc = some p) :
    eisSphericalMet pc supported b bw grid = true ↔
      ∃ l, requiredEisSpherical pc supported b bw = some l ∧ grid ≠ [] ∧
        (100 - p) * grid.length ≤ 100 * countAtMost l (grid.map (·.eirp)) := by
  unfold eisSphericalMet eisCdfPercentile
  cases hr : requiredEisSpherical pc supported b bw with
  | none => simp
  | some l => simp [hp, percentileAtMost, decide_eq_true_eq]

/-- For power class 6: every sample of the evaluation areas reaches the limit. -/
theorem eisSphericalMet_pc6 (supported : List Band) (b : Band) (bw : Bandwidth)
    (grid : List GridSample) :
    eisSphericalMet .pc6 supported b bw grid = true ↔
      ∃ l, requiredEisSpherical .pc6 supported b bw = some l ∧
        grid.filter inEvalArea ≠ [] ∧ ∀ g ∈ grid.filter inEvalArea, g.eirp ≤ l := by
  unfold eisSphericalMet eisCdfPercentile
  cases hr : requiredEisSpherical .pc6 supported b bw with
  | none => simp
  | some l =>
    simp only [sphericalPercentile, Option.map_none, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff, List.all_eq_true,
      decide_eq_true_eq, Option.some.injEq, exists_eq_left']

/-- The samples of a spherical coverage test: in each grid direction, the EIS
found with the reference measurement channels and the throughput criterion of
the peak test of clause 7.3.2. Angles are in tenths of a degree. -/
@[req "REQ-38101-2-7.3.4.1-001" "REQ-38101-2-7.3.4.2-001" "REQ-38101-2-7.3.4.3-001"
  "REQ-38101-2-7.3.4.4-001"]
def eisGrid (throughput : Int → Int → Db → Nat) (max : Nat) (levels : List Db)
    (directions : List (Int × Int)) : List GridSample :=
  directions.filterMap fun d =>
    (eis (throughput d.1 d.2) max levels).map fun l => ⟨d.1, d.2, l⟩

/-- Every sample is a level at which the throughput criterion holds in its
direction, for every power class. -/
@[req "REQ-38101-2-7.3.4.5-001" "REQ-38101-2-7.3.4.6-001" "REQ-38101-2-7.3.4.7-001"]
theorem eisGrid_throughput (throughput : Int → Int → Int → Nat) (max : Nat)
    (levels : List Int) (directions : List (Int × Int)) (g : GridSample)
    (h : g ∈ eisGrid throughput max levels directions) :
    throughputOk (throughput g.theta g.phi g.eirp) max = true := by
  unfold eisGrid at h
  obtain ⟨d, _, hd⟩ := List.mem_filterMap.1 h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hd
  unfold eis at hl
  exact (List.mem_filter.1 (List.min?_mem hl)).2

/-- The uplink conditions of the spherical coverage tests are those of the peak
tests. -/
@[req "REQ-38101-2-7.3.4.1-002" "REQ-38101-2-7.3.4.2-002" "REQ-38101-2-7.3.4.3-003"
  "REQ-38101-2-7.3.4.4-002"]
def eisUplinkOk (b : Band) (bw : Bandwidth) (u : RefSensUplink) : Bool :=
  refSensUplinkOk b bw u

/-- The spherical coverage uplink of power classes 5 to 7 is QPSK DFT-s-OFDM
within the resource blocks of Table 7.3.2.1-2. -/
@[req "REQ-38101-2-7.3.4.5-002" "REQ-38101-2-7.3.4.6-002" "REQ-38101-2-7.3.4.7-002"]
theorem eisUplinkOk_bounds (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : eisUplinkOk b bw u = true) :
    u.waveform = .dftS ∧ u.modulation = .qpsk ∧
      ∃ m, ulRbs b u.scs bw = some m ∧ u.rbs ≤ m := by
  have := (refSensUplinkOk_iff b bw u).1 h
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- `NS_200` in the spherical coverage tests. -/
@[req "REQ-38101-2-7.3.4.1-003" "REQ-38101-2-7.3.4.2-003" "REQ-38101-2-7.3.4.3-004"
  "REQ-38101-2-7.3.4.4-003"]
theorem eisUplinkOk_ns (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : eisUplinkOk b bw u = true) : u.ns = 200 := refSensUplinkOk_ns b bw u h

/-- The same for power classes 5 to 7. -/
@[req "REQ-38101-2-7.3.4.5-003" "REQ-38101-2-7.3.4.6-003" "REQ-38101-2-7.3.4.7-003"]
theorem eisUplinkOk_not_other_ns (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : u.ns ≠ 200) : eisUplinkOk b bw u = false :=
  refSensUplinkOk_not_other_ns b bw u h

/-- Antenna reciprocity: if each direction receives as much better than the peak
as it transmits, meeting transmit spherical coverage with a UE whose peak EIS is
the required REFSENS also meets receive spherical coverage. -/
theorem eisSpherical_of_reciprocal (p : Nat) (hp : p ≤ 100) (c limit : Int)
    (eirps : List Int) (h : percentileAtLeast p limit eirps = true) :
    percentileAtMost (100 - p) (c - limit) (eirps.map fun x => c - x) = true := by
  unfold percentileAtLeast at h
  unfold percentileAtMost
  rw [decide_eq_true_eq] at h ⊢
  have hcount : countAtMost (c - limit) (eirps.map fun x => c - x) =
      eirps.length - countBelow limit eirps := by
    unfold countAtMost countBelow
    rw [List.countP_map]
    have : (fun x => decide (x ≤ c - limit)) ∘ (fun x => c - x) =
        fun x => !decide (x < limit) := by
      funext x
      simp only [Function.comp, ← decide_not, decide_eq_decide]
      omega
    rw [this]
    have split := List.length_eq_countP_add_countP (fun x => decide (x < limit))
      (l := eirps)
    have hnot : eirps.countP (fun x => !decide (x < limit)) =
        eirps.countP (fun x => decide ¬decide (x < limit) = true) := by
      apply List.countP_congr
      intro x _
      simp
    omega
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · rw [hcount, List.length_map]
    have hb : countBelow limit eirps ≤ eirps.length := List.countP_le_length
    have : (100 - p) * eirps.length + p * eirps.length = 100 * eirps.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega

end FiveGLean.TS38101FR2
