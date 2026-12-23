/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.ChannelRaster
import FiveGLean.TS38104.Data.Sync

/-!
# TS 38.104 clause 5.4.3: synchronization raster

`ssRefKHz` is the position `SS_REF` (kHz) of a GSCN (tables 5.4.3.1-1 to 5.4.3.1-3). The theorems
check that the GSCN identifies the position and that the tabulated SS blocks of every band lie
inside the downlink operating band.
-/

namespace FiveGLean.TS38104

/-- `SS_REF` in kHz of a GSCN on the raster for channel bandwidths above 3 MHz
(table 5.4.3.1-1). Below 3 GHz, `GSCN = 3N + (M - 3)/2` with `M ∈ {1, 3, 5}`. -/
def ssRefKHz (g : Nat) : Option Nat :=
  if g < 2 then none
  else if g ≤ 7498 then
    let n := (g + 1) / 3
    some (1200 * n + 50 * (3 + 2 * g - 6 * n))
  else if g ≤ 22255 then some (3000000 + 1440 * (g - 7499))
  else if g ≤ 26639 then some (24250080 + 17280 * (g - 22256))
  else none

/-- The GSCN of `N` and `M` below 3 GHz. -/
def gscnOfNM (n m : Nat) : Nat := 3 * n + (m - 3) / 2 - (3 - m) / 2

/-- The GSCN formula below 3 GHz designates the position `N * 1200 kHz + M * 50 kHz`. -/
theorem ssRefKHz_gscnOfNM (n m : Nat) (hn : 1 ≤ n) (hn' : n ≤ 2499) (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    ssRefKHz (gscnOfNM n m) = some (n * 1200 + m * 50) := by
  rcases hm with rfl | rfl | rfl
  · have h : gscnOfNM n 1 = 3 * n - 1 := by simp [gscnOfNM]
    rw [h]; unfold ssRefKHz
    have h1 : ¬ (3 * n - 1 < 2) := by omega
    have h2 : 3 * n - 1 ≤ 7498 := by omega
    simp only [h1, h2, ite_true, ite_false, Option.some.injEq]
    omega
  · have h : gscnOfNM n 3 = 3 * n := by simp [gscnOfNM]
    rw [h]; unfold ssRefKHz
    have h1 : ¬ (3 * n < 2) := by omega
    have h2 : 3 * n ≤ 7498 := by omega
    simp only [h1, h2, ite_true, ite_false, Option.some.injEq]
    omega
  · have h : gscnOfNM n 5 = 3 * n + 1 := by simp [gscnOfNM]
    rw [h]; unfold ssRefKHz
    have h1 : ¬ (3 * n + 1 < 2) := by omega
    have h2 : 3 * n + 1 ≤ 7498 := by omega
    simp only [h1, h2, ite_true, ite_false, Option.some.injEq]
    omega

/-- The GSCN raster is strictly increasing. -/
theorem ssRefKHz_lt {g h a b : Nat} (hgh : g < h) (ha : ssRefKHz g = some a)
    (hb : ssRefKHz h = some b) : a < b := by
  unfold ssRefKHz at ha hb
  dsimp only at ha hb
  repeat' split at ha
  all_goals repeat' split at hb
  all_goals first | contradiction | (injection ha with ha; injection hb with hb; omega)

/-- `SS_REF` in kHz of a GSCN of the raster for 3 MHz channel bandwidth (table 5.4.3.1-2):
`GSCN = 26638 + 3N + (M - 3)/2`. -/
def ssRefNarrowKHz (g : Nat) : Option Nat :=
  if 26640 ≤ g ∧ g ≤ 31634 ∨ 33802 ≤ g ∧ g ≤ 33804 then
    let x := g - 26638
    let n := (x + 1) / 3
    some (600 * n + 50 * (3 + 2 * x - 6 * n) + 300)
  else none

/-- `SS_REF` in kHz of the two additional GSCN of band n100 (table 5.4.3.1-3). -/
def ssRefN100KHz (g : Nat) : Option Nat :=
  if g = 41637 then some 920730 else if g = 41638 then some 921450 else none

/-- Any GSCN of the three tables. -/
def ssRefAnyKHz (g : Nat) : Option Nat :=
  (ssRefKHz g).orElse fun _ => (ssRefNarrowKHz g).orElse fun _ => ssRefN100KHz g

/-- GSCN 2 is the position of NR-ARFCN 250, reserved for band n200. -/
theorem gscn2_is_arfcn250 : ssRefKHz 2 = some (freqKHz 250) := by decide

/-- A sample of numbers of a range: its first and last. -/
def NRange.ends (r : NRange) : List Nat := [r.first, r.last]

/-- The SS block of `scsKHz` centred on `ref` (its subcarrier 120 is at `SS_REF`, table
5.4.3.2-1) lies between `lo` and `hi`: all 240 subcarriers. -/
def SsBlockWithin (ref scsKHz lo hi : Nat) : Prop :=
  lo + 120 * scsKHz ≤ ref ∧ ref + 120 * scsKHz ≤ hi

instance (ref scsKHz lo hi : Nat) : Decidable (SsBlockWithin ref scsKHz lo hi) := by
  unfold SsBlockWithin; infer_instance

/-- The SS blocks at both ends of an entry lie inside the downlink band. -/
def SyncEntry.InBand (e : SyncEntry) : Prop :=
  ∀ b ∈ (band? e.band).toList, ∀ edges ∈ b.dl.toList, ∀ g ∈ e.gscn.ends,
    ∀ ref ∈ (ssRefAnyKHz g).toList, SsBlockWithin ref e.scsKHz edges.1 edges.2

instance (e : SyncEntry) : Decidable e.InBand := by unfold SyncEntry.InBand; infer_instance

/-- Every SS raster entry names a band with a downlink, and its ends are GSCN of the tables. -/
theorem sync_entries_defined :
    ∀ e ∈ syncFr1 ++ syncFr2 ++ syncFr1Narrow,
      (band? e.band).isSome ∧ ∀ g ∈ e.gscn.ends, (ssRefAnyKHz g).isSome := by decide +kernel

/-- In FR1 bands other than n46, n96 and n102, and in FR2, the first and last SS blocks of every
entry lie inside the downlink operating band. -/
theorem sync_inBand :
    ∀ e ∈ syncFr1 ++ syncFr2, e.band ∉ [46, 96, 102] → e.InBand := by decide +kernel

/-- In bands n46, n96 and n102 the applicable GSCN are the ones listed in the notes of table
5.4.3.3-1: each lies in the tabulated range and its SS block lies inside the band. The range of
the table itself extends beyond the band edge. -/
theorem sync_listed_inBand :
    ∀ x ∈ syncListed, ∀ b ∈ (band? x.1).toList, ∀ edges ∈ b.dl.toList, ∀ g ∈ x.2,
      (∃ e ∈ syncFr1, e.band = x.1 ∧ e.gscn.first ≤ g ∧ g ≤ e.gscn.last) ∧
      ∀ ref ∈ (ssRefAnyKHz g).toList, SsBlockWithin ref 30 edges.1 edges.2 := by decide +kernel

/-- In the 3 MHz raster, the 127 subcarriers of the primary synchronization signal (subcarriers 56
to 182 of the SS block, TS 38.211 clause 7.4.3.1) lie inside the downlink band. -/
theorem sync_narrow_pss_inBand :
    ∀ e ∈ syncFr1Narrow, ∀ b ∈ (band? e.band).toList, ∀ edges ∈ b.dl.toList, ∀ g ∈ e.gscn.ends,
      ∀ ref ∈ (ssRefAnyKHz g).toList,
        edges.1 + 64 * e.scsKHz ≤ ref ∧ ref + 63 * e.scsKHz ≤ edges.2 := by decide +kernel

/-- The GSCN of band n263 for an SS block subcarrier spacing of 120 or 480 kHz (table
5.4.3.3-3). -/
def n263Gscns (scsKHz : Nat) : List Nat :=
  match scsKHz with
  | 120 => (List.range 138).map fun n => 24156 + 6 * n - 3 * ((n + 5) / 18)
  | 480 => (List.range 34).map fun n => 24162 + 24 * n - 12 * ((n + 4) / 18)
  | _ => []

/-- Every SS block of band n263 given by the formulas lies inside the band. -/
theorem n263_sync_in_band :
    ∀ scs ∈ [120, 480], ∀ g ∈ n263Gscns scs, ∀ ref ∈ (ssRefKHz g).toList,
      SsBlockWithin ref scs 57000000 71000000 := by decide +kernel

end FiveGLean.TS38104
