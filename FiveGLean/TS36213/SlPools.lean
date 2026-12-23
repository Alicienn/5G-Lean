/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common
import Mathlib.Data.List.Nodup

/-!
# TS 36.213: sidelink resource pools

The PSCCH periods and pools of transmission modes 1 and 2 (clause 14.2.3), the PSSCH subframe
pools of modes 1 and 2 (clauses 14.1.3 and 14.1.4), the subframe and sub-channel pools of modes
3 and 4 (clauses 14.1.5 and 14.2.4).

For modes 3 and 4 the reserved subframes are spread over the cycle of 10240 subframes so that
the number of subframes left is a multiple of the bitmap length: the bitmap repeats a whole
number of times and stays aligned across the wrap of the system frame number.
-/

namespace FiveGLean.TS36213.Sl

/-! ### Transmission modes 1 and 2 -/

/-- The first and last subframe of PSCCH period `i`, from `offsetIndicator` `o` and
`sc-Period` `p` (clause 14.2.3). -/
def psccPeriod (o p i : Nat) : Nat × Nat := (o + i * p, o + (i + 1) * p - 1)

/-- Consecutive periods follow each other without gap or overlap. -/
theorem psccPeriod_adjacent (o p i : Nat) (hp : 0 < p) :
    (psccPeriod o p i).2 + 1 = (psccPeriod o p (i + 1)).1 := by
  simp only [psccPeriod, Nat.add_mul, Nat.one_mul]
  omega

/-- The entries of `subframes` whose position has a 1 in the bitmap, the bitmap repeated. -/
def byBitmap (bitmap : List Bool) (subframes : List Nat) : List Nat :=
  (subframes.zipIdx.filter fun x => bitmap.getD (x.2 % bitmap.length) false).map Prod.fst

/-- The pool subframes are among the given ones, in order. -/
theorem byBitmap_sublist (bitmap : List Bool) (s : List Nat) :
    (byBitmap bitmap s).Sublist s := by
  have h : (s.zipIdx.map Prod.fst) = s := List.zipIdx_map_fst 0 s
  unfold byBitmap
  conv_rhs => rw [← h]
  exact List.filter_sublist.map _

/-- The PSCCH subframe pool: among the first `N'` uplink subframes of the period, those of the
bitmap. -/
def psccSubframes (bitmap : List Bool) (uplink : List Nat) : List Nat :=
  byBitmap bitmap (uplink.take bitmap.length)

/-- The PSSCH pool of mode 2: the uplink subframes from `j_begin + O₂`, by the repeated
bitmap (clause 14.1.3). -/
def psschMode2 (bitmap : List Bool) (jBegin o2 : Nat) (uplink : List Nat) : List Nat :=
  byBitmap bitmap (uplink.filter fun x => decide (jBegin + o2 ≤ x))

/-- The PSSCH pool of mode 1: every uplink subframe after the last PSCCH subframe (clause
14.1.4). -/
def psschMode1 (lastPscc : Nat) (uplink : List Nat) : List Nat :=
  uplink.filter fun x => decide (lastPscc + 1 ≤ x)

/-- The PRB pool: `S1 ≤ q < S1 + M` or `S2 - M < q ≤ S2`. -/
def inPrbPool (s1 s2 m q : Nat) : Bool := decide (s1 ≤ q ∧ q < s1 + m ∨ s2 < q + m ∧ q ≤ s2)

/-! ### Transmission modes 3 and 4 -/

/-- The positions of the reserved subframes among the `count` candidates, for `res` reserved
subframes: `⌊m · count / res⌋`. -/
def reservedPositions (count res : Nat) : List Nat := (List.range res).map fun m => m * count / res

/-- The number of reserved subframes: what does not fit a whole number of bitmaps. -/
def reservedCount (count lBitmap : Nat) : Nat := count % lBitmap

private theorem reserved_strict (count res a b : Nat) (h : res ≤ count) (hab : a < b)
    (hb : b < res) : a * count / res < b * count / res := by
  have hres : 0 < res := by omega
  have h1 : (a + 1) * count ≤ b * count := Nat.mul_le_mul_right _ hab
  have h2 : a * count / res + 1 ≤ b * count / res := by
    rw [← Nat.add_div_right _ hres]
    apply Nat.div_le_div_right
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  omega

/-- The reserved positions are distinct candidates: exactly `res` subframes are reserved. -/
theorem reservedPositions_spec (count res : Nat) (h : res ≤ count) :
    (reservedPositions count res).Nodup ∧ ∀ r ∈ reservedPositions count res, r < count := by
  constructor
  · unfold reservedPositions
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (Nat.ne_of_lt (reserved_strict count res a b h hlt hb))
    · exact heq
    · exact absurd hab.symm (Nat.ne_of_lt (reserved_strict count res b a h hgt ha))
  · intro r hr
    simp only [reservedPositions, List.mem_map, List.mem_range] at hr
    obtain ⟨m, hm, rfl⟩ := hr
    have hres : 0 < res := by omega
    rw [Nat.div_lt_iff_lt_mul hres, Nat.mul_comm count]
    exact Nat.mul_lt_mul_of_pos_right hm (by omega)

/-- The candidate positions left for the pools. -/
def keptPositions (count lBitmap : Nat) : List Nat :=
  (List.range count).filter fun i =>
    !(reservedPositions count (reservedCount count lBitmap)).contains i

/-- The set `t^SL`: the candidates (all subframes of the cycle but the SLSS subframes and, with
TDD, the downlink and special subframes) without the reserved ones. -/
@[req "REQ-36213-14.1.5-001"]
def slSubframes (lBitmap : Nat) (candidates : List Nat) : List Nat :=
  (keptPositions candidates.length lBitmap).map (candidates.getD · 0)

/-- The set has `count - (count mod L)` subframes, a whole number of bitmap lengths. -/
theorem slSubframes_length (lBitmap : Nat) (candidates : List Nat) :
    (slSubframes lBitmap candidates).length = lBitmap * (candidates.length / lBitmap) := by
  have hres : reservedCount candidates.length lBitmap ≤ candidates.length :=
    Nat.mod_le _ _
  obtain ⟨hnd, hlt⟩ := reservedPositions_spec _ _ hres
  have hperm : ((List.range candidates.length).filter fun i =>
      (reservedPositions candidates.length
        (reservedCount candidates.length lBitmap)).contains i).Perm
      (reservedPositions candidates.length (reservedCount candidates.length lBitmap)) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd]
    intro a
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hlt a h, h⟩⟩
  have hsplit := (List.filter_append_perm (fun i =>
    (reservedPositions candidates.length
      (reservedCount candidates.length lBitmap)).contains i)
    (List.range candidates.length)).length_eq
  rw [List.length_append, hperm.length_eq, List.length_range] at hsplit
  have hlen : (reservedPositions candidates.length
      (reservedCount candidates.length lBitmap)).length = candidates.length % lBitmap := by
    simp [reservedPositions, reservedCount]
  have hdm := Nat.div_add_mod candidates.length lBitmap
  unfold slSubframes keptPositions
  rw [List.length_map]
  omega

/-- The PSSCH subframe pool of modes 3 and 4: `t_k` belongs when bit `k mod L` is 1. -/
def psschPool (bitmap : List Bool) (candidates : List Nat) : List Nat :=
  byBitmap bitmap (slSubframes bitmap.length candidates)

/-- The `j`-th PRB of sub-channel `m` (clause 14.1.5). -/
def subChannelPrb (start size m j : Nat) : Nat := start + m * size + j

/-- Sub-channels do not share a PRB. -/
theorem subChannelPrb_injective (start size m m' j j' : Nat) (hj : j < size) (hj' : j' < size)
    (h : subChannelPrb start size m j = subChannelPrb start size m' j') : m = m' ∧ j = j' := by
  unfold subChannelPrb at h
  have h' : j + size * m = j' + size * m' := by
    rw [Nat.mul_comm size, Nat.mul_comm size]
    omega
  have hs : 0 < size := by omega
  have hmod := congrArg (· % size) h'
  have hdiv := congrArg (· / size) h'
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at hmod
  simp only [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
    Nat.zero_add] at hdiv
  exact ⟨hdiv, hmod⟩

/-- The PRB `j` (0 or 1) of PSCCH resource `m` of modes 3 and 4: in the sub-channel when PSCCH
and PSSCH are adjacent, else in the PSCCH pool from `startRBPSCCHPool`. -/
@[req "REQ-36213-14.2.4-001"]
def psccPrb (adjacent : Bool) (subStart size psccStart m j : Nat) : Nat :=
  if adjacent then subChannelPrb subStart size m j else psccStart + 2 * m + j

/-- PSCCH resources do not overlap, in either arrangement (sub-channels hold at least 2
PRB). -/
theorem psccPrb_injective (adj : Bool) (s n p m m' j j' : Nat) (hn : 2 ≤ n) (hj : j < 2)
    (hj' : j' < 2) (h : psccPrb adj s n p m j = psccPrb adj s n p m' j') : m = m' ∧ j = j' := by
  cases adj
  · simp only [psccPrb, Bool.false_eq_true, ite_false] at h
    omega
  · simp only [psccPrb, ite_true] at h
    exact subChannelPrb_injective s n m m' j j' (by omega) (by omega) h

end FiveGLean.TS36213.Sl
