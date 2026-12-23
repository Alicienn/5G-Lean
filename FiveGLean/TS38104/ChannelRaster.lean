/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38104.Data.Bands
import FiveGLean.TS38104.Data.Raster

/-!
# TS 38.104 clauses 5.1 to 5.4.2: frequency ranges, NR-ARFCN and channel raster

`freqOfArfcn` and `arfcnOfFreq` are the two directions of table 5.4.2.1-1 (frequencies in kHz).
The theorems check the tabulated data: the two directions are inverse, the applicable
NR-ARFCN of every band lie inside the band, and the step of each entry is `ΔF_Raster`.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## Frequency ranges (clause 5.1) -/

/-- The frequency ranges of table 5.1-1. -/
inductive FreqRange where
  | fr1 | fr21 | fr22
  deriving DecidableEq, Repr

/-- The bounds of a frequency range in kHz (table 5.1-1). -/
def FreqRange.bounds : FreqRange → Nat × Nat
  | .fr1 => (410000, 7125000)
  | .fr21 => (24250000, 52600000)
  | .fr22 => (52600000, 71000000)

/-- A frequency (kHz) lies in a frequency range. -/
def FreqRange.Contains (r : FreqRange) (f : Nat) : Prop := r.bounds.1 ≤ f ∧ f ≤ r.bounds.2

/-- A requirement that refers to FR2 applies in both FR2-1 and FR2-2. -/
@[req "REQ-38104-5.1-001"]
def InFR2 (f : Nat) : Prop := FreqRange.fr21.Contains f ∨ FreqRange.fr22.Contains f

/-- FR2 is exactly the interval from 24250 MHz to 71000 MHz. -/
theorem inFR2_iff (f : Nat) : InFR2 f ↔ 24250000 ≤ f ∧ f ≤ 71000000 := by
  simp only [InFR2, FreqRange.Contains, FreqRange.bounds]
  omega

/-! ## Global frequency raster (clause 5.4.2.1) -/

/-- The largest NR-ARFCN. -/
def maxArfcn : Nat := 3279165

/-- `ΔF_Global` in kHz at NR-ARFCN `n` (table 5.4.2.1-1). -/
def deltaGlobalKHz (n : Nat) : Nat :=
  if n ≤ 599999 then 5 else if n ≤ 2016666 then 15 else 60

/-- `F_REF` in kHz of NR-ARFCN `n`: `F_REF-Offs + ΔF_Global (n - N_REF-Offs)`. -/
def freqKHz (n : Nat) : Nat :=
  if n ≤ 599999 then 5 * n
  else if n ≤ 2016666 then 3000000 + 15 * (n - 600000)
  else 24250080 + 60 * (n - 2016667)

/-- `F_REF` of an NR-ARFCN; `none` above the largest NR-ARFCN. -/
def freqOfArfcn (n : Nat) : Option Nat :=
  if n ≤ maxArfcn then some (freqKHz n) else none

/-- The NR-ARFCN of a frequency on the global raster; `none` off the raster. -/
def arfcnOfFreq (f : Nat) : Option Nat :=
  if f < 3000000 then
    if f % 5 = 0 then some (f / 5) else none
  else if f < 24250080 then
    if (f - 3000000) % 15 = 0 ∧ (f - 3000000) / 15 ≤ 1416666 then
      some (600000 + (f - 3000000) / 15) else none
  else
    if (f - 24250080) % 60 = 0 ∧ (f - 24250080) / 60 ≤ maxArfcn - 2016667 then
      some (2016667 + (f - 24250080) / 60) else none

/-- Every NR-ARFCN is found again from its frequency. -/
theorem arfcnOfFreq_freqKHz (n : Nat) (h : n ≤ maxArfcn) :
    arfcnOfFreq (freqKHz n) = some n := by
  simp only [maxArfcn] at h
  unfold arfcnOfFreq freqKHz maxArfcn
  split
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
  · split
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega

/-- The NR-ARFCN returned for a frequency designates that frequency. -/
theorem freqKHz_arfcnOfFreq (f n : Nat) (h : arfcnOfFreq f = some n) : freqKHz n = f := by
  unfold arfcnOfFreq maxArfcn at h
  unfold freqKHz
  repeat' split at h
  all_goals first | contradiction | (injection h with h; subst h)
  · rw [ite_eq_left (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- The global raster is strictly increasing, so an NR-ARFCN identifies one frequency. -/
theorem freqKHz_lt {m n : Nat} (h : m < n) : freqKHz m < freqKHz n := by
  unfold freqKHz
  repeat' split
  all_goals omega

/-- The shift `Δ_shift` in Hz of the SUL and FDD uplink channel raster, signalled by
`frequencyShift7p5khz`. -/
def shiftedFreqHz (n : Nat) (shift : Bool) : Nat :=
  1000 * freqKHz n + if shift then 7500 else 0

/-- The bands whose channel raster can be shifted by 7.5 kHz: SUL bands other than n95, n97 and
n98, the uplink of FDD bands, and the TDD bands n34, n38, n39, n40, n48 and n90. -/
def shiftApplicable (b : OpBand) : Bool :=
  (b.duplex == .sul && !([95, 97, 98].contains b.num)) || b.duplex == .fdd ||
    [34, 38, 39, 40, 48, 90].contains b.num

/-! ## Channel raster of the operating bands (clauses 5.4.2.1 and 5.4.2.3) -/

/-- Every applicable NR-ARFCN table entry. -/
def rasterAll : List RasterEntry := rasterFr1 ++ rasterFr2 ++ rasterEnhanced

/-- The ranges of one entry that are defined. -/
def RasterEntry.ranges (e : RasterEntry) : List NRange := e.ul.toList ++ e.dl.toList

/-- The channel raster of a band is a subset of the global raster whose granularity
`ΔF_Raster` is the step of the table times `ΔF_Global`, hence at least `ΔF_Global`. -/
@[req "REQ-38104-5.4.2.1-001"]
def RasterEntry.Consistent (e : RasterEntry) : Prop :=
  ∀ r ∈ e.ranges, r.step * deltaGlobalKHz r.first = e.deltaKHz ∧
    deltaGlobalKHz r.first = deltaGlobalKHz r.last ∧ deltaGlobalKHz r.first ≤ e.deltaKHz

instance (e : RasterEntry) : Decidable e.Consistent := by
  unfold RasterEntry.Consistent; infer_instance

/-- Every tabulated entry is a sub-raster of the global raster. -/
theorem rasterAll_consistent : ∀ e ∈ rasterAll, e.Consistent := by decide +kernel

/-- A range of NR-ARFCN designates only frequencies inside the given band edges. -/
def NRange.Within (r : NRange) (edges : Option (Nat × Nat)) : Prop :=
  ∃ lo hi, edges = some (lo, hi) ∧ lo ≤ freqKHz r.first ∧ freqKHz r.last ≤ hi

instance (r : NRange) (edges : Option (Nat × Nat)) : Decidable (r.Within edges) :=
  match edges with
  | none => isFalse fun ⟨_, _, h, _⟩ => by cases h
  | some (lo, hi) =>
    decidable_of_iff (lo ≤ freqKHz r.first ∧ freqKHz r.last ≤ hi)
      ⟨fun h => ⟨lo, hi, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩

/-- All operating bands. -/
def allBands : List OpBand := fr1Bands ++ fr2Bands

/-- The operating band with number `n`. -/
def band? (n : Nat) : Option OpBand := allBands.find? (·.num = n)

/-- The uplink and downlink channel numbers of an entry lie in the uplink and downlink operating
band. -/
def RasterEntry.InBand (e : RasterEntry) : Prop :=
  ∃ b, band? e.band = some b ∧ (∀ r ∈ e.ul.toList, r.Within b.ul) ∧ ∀ r ∈ e.dl.toList, r.Within b.dl

instance (e : RasterEntry) : Decidable e.InBand :=
  match h : band? e.band with
  | none => isFalse fun ⟨_, hb, _⟩ => by rw [h] at hb; cases hb
  | some b =>
    decidable_of_iff ((∀ r ∈ e.ul.toList, r.Within b.ul) ∧ ∀ r ∈ e.dl.toList, r.Within b.dl)
      ⟨fun x => ⟨b, h, x⟩, fun ⟨_, hb, x⟩ => by rw [h] at hb; cases hb; exact x⟩

/-- Every applicable NR-ARFCN of every band designates a frequency of that band. -/
theorem rasterAll_inBand : ∀ e ∈ rasterAll, e.InBand := by decide +kernel

/-- A band number identifies one operating band. -/
theorem band_numbers_nodup : (allBands.map (·.num)).Nodup := by decide +kernel

/-- A TDD band has the same uplink and downlink frequencies, and an FDD band has both, disjoint. -/
def OpBand.DuplexConsistent (b : OpBand) : Prop :=
  match b.duplex, b.ul, b.dl with
  | .tdd, some u, some d => u = d ∧ u.1 < u.2
  | .fdd, some u, some d => u.1 < u.2 ∧ d.1 < d.2 ∧ (u.2 ≤ d.1 ∨ d.2 ≤ u.1)
  | .sdl, none, some d => d.1 < d.2
  | .sul, some u, none => u.1 < u.2
  | _, _, _ => False

instance (b : OpBand) : Decidable b.DuplexConsistent := by
  unfold OpBand.DuplexConsistent; split <;> infer_instance

/-- The duplex mode of every band of tables 5.2-1 and 5.2-2 agrees with its frequencies. -/
theorem allBands_duplexConsistent : ∀ b ∈ allBands, b.DuplexConsistent := by decide +kernel

/-- Every band of the FR2 table lies in FR2, and every band of the FR1 table in FR1. -/
theorem band_frequency_ranges :
    (∀ b ∈ fr1Bands, ∀ e ∈ b.ul.toList ++ b.dl.toList,
      410000 ≤ e.1 ∧ e.2 ≤ 7125000) ∧
    ∀ b ∈ fr2Bands, ∀ e ∈ b.ul.toList ++ b.dl.toList, 24250000 ≤ e.1 ∧ e.2 ≤ 71000000 := by decide +kernel

/-- The enhanced 10 kHz channel raster contains every channel of the 100 kHz raster of the same
band. -/
theorem enhanced_contains_100kHz :
    ∀ e ∈ rasterFr1, e.deltaKHz = 100 → ∀ x ∈ rasterEnhanced, x.band = e.band →
      (∀ r ∈ e.ul.toList, ∃ s ∈ x.ul.toList, s.first ≤ r.first ∧ r.last ≤ s.last ∧
        (r.first - s.first) % s.step = 0 ∧ r.step % s.step = 0) ∧
      ∀ r ∈ e.dl.toList, ∃ s ∈ x.dl.toList, s.first ≤ r.first ∧ r.last ≤ s.last ∧
        (r.first - s.first) % s.step = 0 ∧ r.step % s.step = 0 := by decide +kernel

/-! ## Channel raster of band n263 (table 5.4.2.3-3) -/

/-- The applicable NR-ARFCN of band n263 for a channel bandwidth in MHz (table 5.4.2.3-3). -/
def n263Arfcns (bwMHz : Nat) : List Nat :=
  let seq (base step count : Nat) := (List.range count).map (fun i => base + step * i)
  match bwMHz with
  | 100 => seq 2564083 1680 138
  | 400 => seq 2566603 6720 34
  | 800 => seq 2569963 6720 33
  | 1600 => seq 2576683 6720 31
  | 2000 => seq 2580043 6720 30 ++ [2585083, 2655643, 2692603, 2764843]
  | _ => []

/-- Every carrier of band n263 is inside the band, including its half bandwidth. -/
theorem n263_carriers_in_band :
    ∀ bw ∈ [100, 400, 800, 1600, 2000], ∀ n ∈ n263Arfcns bw,
      57000000 + bw * 500 ≤ freqKHz n ∧ freqKHz n + bw * 500 ≤ 71000000 := by decide +kernel

/-! ## Mapping to resource elements (clause 5.4.2.2) -/

/-- Table 5.4.2.2-1: the resource block and resource element of the channel raster, for a carrier of
`nRB` resource blocks. -/
def rasterResourceElement (nRB : Nat) : Nat × Nat :=
  (nRB / 2, if nRB % 2 = 0 then 0 else 6)

/-- The raster frequency is always the middle subcarrier of the carrier. -/
theorem rasterResourceElement_middle (nRB : Nat) :
    12 * (rasterResourceElement nRB).1 + (rasterResourceElement nRB).2 = 6 * nRB := by
  unfold rasterResourceElement
  dsimp only
  split <;> omega

end FiveGLean.TS38104
