/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36211.Mapper
import FiveGLean.TS36211.Ofdm
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Sqrt

/-!
# TS 36.211: the physical multicast channel (clause 6.5)

The resource elements of the PMCH, the cyclic shift of its bits over the code blocks
(clause 6.5.1) and the frequency-domain block interleaver (clause 6.5.2).
-/

namespace FiveGLean.TS36211.Pmch

open FiveGLean.Spec
open FiveGLean.TS36211.Mapper (Status)

/-! ## Resource elements -/

/-- A resource element of a PMCH subframe or slot. -/
structure ReInfo where
  /-- The subframe is in the MBSFN region of the carrier. -/
  mbsfnRegion : Bool := true
  /-- Symbol index in its slot, and the slot in the subframe. -/
  l : Nat := 0
  firstSlot : Bool := true
  /-- Carries an MBSFN reference signal. -/
  mbsfnRs : Bool := false
  deriving Repr, Inhabited

/-- PMCH only on the MBSFN region, after the non-MBSFN region with 15 kHz spacing, and not on the
MBSFN reference signals. -/
@[req "REQ-36211-6.5-004" "REQ-36211-6.5-006"]
def pmchStatus (khz15 : Bool) (startSymbol : Nat) (e : ReInfo) : Status :=
  if !e.mbsfnRegion || e.mbsfnRs || (khz15 && e.firstSlot && decide (e.l < startSymbol)) then
    .skipped
  else .sent

theorem pmchStatus_sent (khz15 : Bool) (startSymbol : Nat) (e : ReInfo)
    (h : pmchStatus khz15 startSymbol e = .sent) :
    e.mbsfnRegion = true ∧ e.mbsfnRs = false := by
  unfold pmchStatus at h
  split at h
  · cases h
  · rename_i hn
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hn
    exact hn.1

/-- The cyclic prefix of the PMCH. -/
@[req "REQ-36211-6.5-005"]
def cyclicPrefix : Ofdm.Cp := .extended

/-- The number of downlink resource blocks used for the PMCH symbols: the configured PMCH
bandwidth replaces the cell bandwidth. -/
@[req "REQ-36211-6.5-010"]
def resourceBlocks (nRbDl : Nat) (nRbPmch : Option Nat) : Nat := nRbPmch.getD nRbDl

/-- The unit of the mapping criteria: the subframe, but the slot for 0.37 kHz spacing (a slot of
3 ms). -/
inductive Window
  | subframe
  | slot
  deriving DecidableEq, Repr

@[req "REQ-36211-6.5-008" "REQ-36211-6.5-009"]
def mappingWindow : Ofdm.Numerology → Window
  | .khz0p37 => .slot
  | _ => .subframe

/-- Resource elements of a mapping window in the order of the mapping: increasing subcarrier, then
symbol. -/
def order (ks ls : List Nat) : List (Nat × Nat) := Mapper.kThenL ks ls

/-! ## Cyclic shift of the bits (clause 6.5.1) -/

/-- Cyclic shift by `x` bits: `b'(n) = b((n - x) mod M_bit)`. -/
@[req "REQ-36211-6.5.1-001" "REQ-36211-6.5-011" "REQ-36211-6.5-012"]
def cyclicShift {α : Type} (x : Nat) (b : List α) : List α :=
  b.rotate (b.length - x % b.length)

theorem cyclicShift_perm {α : Type} (x : Nat) (b : List α) : (cyclicShift x b).Perm b :=
  List.rotate_perm _ _

/-- The offset for `alpha1` and `alpha2`: `S_i = i alpha mod C`. -/
def blockOffset (i alpha c : Nat) : Nat := i * alpha % c

/-- `alpha` for `alpha1` is 1, for `alpha2` it is `ceil(C / (N L))`. -/
def alpha (useAlpha2 : Bool) (c n l : Nat) : Nat :=
  if useAlpha2 then (c + n * l - 1) / (n * l) else 1

/-- `X_i` for `alpha1` and `alpha2`: the number of bits of the last `S_i` code blocks. -/
def shiftOfBlocks (sizes : List Nat) (s : Nat) : Nat := (sizes.drop (sizes.length - s)).sum

/-- With `alpha1` and `alpha2` the shift moves whole code blocks: the last `S_i` code blocks come
first. -/
theorem cyclicShift_blocks {α : Type} (blocks : List (List α)) (s : Nat)
    (h : blocks.flatten.length ≠ 0) :
    cyclicShift (shiftOfBlocks (blocks.map List.length) s) blocks.flatten =
      (blocks.drop (blocks.length - s)).flatten ++ (blocks.take (blocks.length - s)).flatten := by
  have hsum : shiftOfBlocks (blocks.map List.length) s =
      (blocks.drop (blocks.length - s)).flatten.length := by
    simp [shiftOfBlocks, List.map_drop, List.length_flatten]
  have split : blocks.flatten =
      (blocks.take (blocks.length - s)).flatten ++ (blocks.drop (blocks.length - s)).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [hsum]
  unfold cyclicShift
  generalize (blocks.drop (blocks.length - s)).flatten = back at *
  generalize (blocks.take (blocks.length - s)).flatten = front at *
  rw [split] at h ⊢
  simp only [List.length_append] at h ⊢
  by_cases hf : front.length = 0
  · have : front = [] := List.length_eq_zero_iff.mp hf
    subst this
    simp
  · have e : front.length + back.length - back.length % (front.length + back.length) =
        front.length := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e, List.rotate_append_length_eq]

/-- `A_i` for `alpha3`: eight bits of the pseudo-random sequence, `c(8 (10 (n_f mod 128) + n_sf) +
m)`, weighted by `2^m`, modulo the number `N` of subframes. -/
def alpha3Index (c : Nat → Nat) (nf nsf n : Nat) : Nat :=
  ((List.range 8).map fun m => c (8 * (10 * (nf % 128) + nsf) + m) * 2 ^ m).sum % n

/-- `X_i = A_i floor(N_sc Q_m / N)` for `alpha3`. -/
def shiftAlpha3 (a nSc qm n : Nat) : Nat := a * (nSc * qm / n)

/-- The sequence of `alpha3` is initialised with the MBSFN identity at the start of each radio
frame with `n_f mod 128 = 0`. -/
@[req "REQ-36211-6.5.1-002"]
def alpha3Cinit (nf mbsfnId : Nat) : Option Nat :=
  if nf % 128 = 0 then some mbsfnId else none

/-! ## Frequency-domain interleaving (clause 6.5.2) -/

/-- Number of columns: `K = C / gcd(L, C)`. -/
def columns (l c : Nat) : Nat := c / Nat.gcd l c

/-- Number of rows: the smallest `R` with `M_l ≤ R K`. -/
def rows (m k : Nat) : Nat := (m + k - 1) / k

theorem rows_minimal (m k : Nat) (hk : 0 < k) :
    m ≤ rows m k * k ∧ ∀ r, m ≤ r * k → rows m k ≤ r := by
  unfold rows
  refine ⟨?_, fun r hr => ?_⟩
  · have h1 := Nat.div_add_mod (m + k - 1) k
    have h2 := Nat.mod_lt (m + k - 1) hk
    rw [Nat.mul_comm] at h1
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hk, Nat.mul_comm]
    omega

/-- The row order: `r_i = r_{i-1} + d` while that stays below `R`, and `floor(i d / R)`
otherwise. -/
def rowOrder (bigR d : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if rowOrder bigR d i + d + 1 ≤ bigR then rowOrder bigR d i + d else (i + 1) * d / bigR

private theorem start_div (a b d j : Nat) (hbd : b < d) (hba : b ≤ a) (hj : j < d)
    (ha : 0 < a) : (j * a + min j b) * d / (a * d + b) = j := by
  have hd : 0 < d := by omega
  have hR : 0 < a * d + b := by
    have := Nat.mul_pos ha hd
    omega
  have key : (j * a + min j b) * d + j * b = j * (a * d + b) + min j b * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  have low : j * b ≤ min j b * d := by
    rcases Nat.le_total j b with h | h
    · rw [Nat.min_eq_left h]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [Nat.min_eq_right h, Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (by omega)
  have high : min j b * d < j * b + (a * d + b) := by
    rcases Nat.le_total j b with h | h
    · rw [Nat.min_eq_left h]
      have h1 : j * d ≤ j * b + a * d := by
        have : j * d = j * b + j * (d - b) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        have h2 : j * (d - b) ≤ a * d := Nat.mul_le_mul (by omega) (by omega)
        omega
      rcases Nat.eq_zero_or_pos b with hb | hb
      · have : j = 0 := by omega
        subst this
        simpa using hR
      · omega
    · rw [Nat.min_eq_right h]
      have h1 : b * d ≤ a * d := Nat.mul_le_mul_right _ hba
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        simpa using hR
      · omega
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul j 1, Nat.one_mul]
    omega

private theorem rowOrder_decomposed (a b d : Nat) (hbd : b < d) (hba : b ≤ a) (ha : 0 < a) :
    ∀ i < a * d + b, ∃ j t, j < d ∧ t < a + (if j < b then 1 else 0) ∧
      i = j * a + min j b + t ∧ rowOrder (a * d + b) d i = j + t * d := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨0, 0, by omega, by omega, by simp, by simp [rowOrder]⟩
  | succ i ih =>
    intro hi
    obtain ⟨j, t, hj, ht, he, hr⟩ := ih (by omega)
    by_cases hnext : t + 1 < a + (if j < b then 1 else 0)
    · refine ⟨j, t + 1, hj, hnext, by omega, ?_⟩
      have hlt : rowOrder (a * d + b) d i + d + 1 ≤ a * d + b := by
        rw [hr]
        have h1 : (t + 1) * d ≤ a * d :=
          Nat.mul_le_mul_right _ (by split at hnext <;> omega)
        rcases Nat.lt_or_ge (t + 1) a with h | h
        · have h2 : (t + 2) * d ≤ a * d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul] at h2
          omega
        · have hjb : j < b := by
            split at hnext
            · assumption
            · omega
          rw [Nat.add_mul] at h1
          omega
      simp only [rowOrder]
      rw [ite_eq_left hlt, hr, Nat.add_mul]
      omega
    · have hsize : t + 1 = a + (if j < b then 1 else 0) := by omega
      have hstart : i + 1 = (j + 1) * a + min (j + 1) b := by
        rw [Nat.add_mul, Nat.one_mul]
        split at hsize <;> omega
      have hge : ¬rowOrder (a * d + b) d i + d + 1 ≤ a * d + b := by
        rw [hr]
        intro hc
        have h1 : (t + 1) * d = a * d + (if j < b then d else 0) := by
          rw [hsize, Nat.add_mul]
          split <;> simp
        rw [Nat.add_mul, Nat.one_mul] at h1
        split at h1 <;> omega
      have hj1 : j + 1 < d := by
        rcases Nat.lt_or_ge (j + 1) d with h | h
        · exact h
        · have hjd : j + 1 = d := by omega
          have hm : min (j + 1) b = b := by omega
          rw [hm, hjd, Nat.mul_comm] at hstart
          omega
      refine ⟨j + 1, 0, hj1, by split <;> omega, by omega, ?_⟩
      simp only [rowOrder]
      rw [ite_eq_right hge, hstart, Nat.zero_mul, Nat.add_zero]
      exact start_div a b d (j + 1) hbd hba hj1 ha

/-- With `d = floor(R / q)` for a `q` between 1 and `R`, as in the specification, the row order
is a permutation of the rows: every row is used exactly once. -/
theorem rowOrder_perm (bigR q : Nat) (hq : 0 < q) (hqR : q ≤ bigR) :
    ((List.range bigR).map (rowOrder bigR (bigR / q))).Perm (List.range bigR) := by
  have hd : 0 < bigR / q := Nat.div_pos hqR hq
  obtain ⟨d, hd_def⟩ : ∃ d, d = bigR / q := ⟨_, rfl⟩
  rw [← hd_def] at hd ⊢
  have hR : bigR = bigR / d * d + bigR % d := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have ha : 0 < bigR / d := by
    refine Nat.div_pos ?_ hd
    rw [hd_def]
    exact Nat.div_le_self _ _
  have hbd : bigR % d < d := Nat.mod_lt _ hd
  have hba : bigR % d ≤ bigR / d := by
    have hqd : d * q ≤ bigR := by
      rw [hd_def]
      exact Nat.div_mul_le_self _ _
    have haq : q ≤ bigR / d := by
      rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
      exact hqd
    have h1 : bigR < q * d + q := by
      have := Nat.lt_mul_div_succ bigR hq
      rwa [← hd_def, Nat.mul_add, Nat.mul_one] at this
    rcases Nat.lt_or_ge q (bigR / d) with h | h
    · have h2 : (q + 1) * d ≤ bigR / d * d := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at h2
      have : d < q := by omega
      omega
    · have he : bigR / d = q := by omega
      rw [he] at hR ⊢
      omega
  have rep := rowOrder_decomposed (bigR / d) (bigR % d) d hbd hba ha
  rw [← hR] at rep
  have nodup : ((List.range bigR).map (rowOrder bigR d)).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    obtain ⟨j, t, hj, _, hxe, hxr⟩ := rep x hx
    obtain ⟨j', t', hj', _, hye, hyr⟩ := rep y hy
    rw [hxr, hyr] at hxy
    have h1 := congrArg (· % d) hxy
    have h2 := congrArg (· / d) hxy
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h1
    simp only [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
      Nat.zero_add] at h2
    subst h1 h2
    omega
  refine (List.subperm_of_subset nodup ?_).perm_of_length_le (by simp)
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at hx ⊢
  obtain ⟨j, t, hj, ht, _, hxr⟩ := rep x hx
  rw [hxr, hR]
  have h1 : t * d ≤ bigR / d * d := Nat.mul_le_mul_right _ (by split at ht <;> omega)
  rcases Nat.lt_or_ge t (bigR / d) with h | h
  · have h2 : (t + 1) * d ≤ bigR / d * d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  · have hjb : j < bigR % d := by
      split at ht
      · assumption
      · omega
    omega

/-- The smallest natural number whose square is at least `n`. -/
def ceilSqrt (n : Nat) : Nat :=
  if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1

/-- The order of the rows of the interleaver: permuted when `sqrt(R K) - K + 1 > 0`, with
`d = floor(R / floor(R / ceil(sqrt(R K) - K + 1)))`. -/
def rowSource (bigR k i : Nat) : Nat :=
  if k ≤ ceilSqrt (bigR * k) then
    rowOrder bigR (bigR / (bigR / (ceilSqrt (bigR * k) + 1 - k))) i
  else i

/-- Offset of row `r`: `s_r = (-1)^r floor((r + 1) / 2) mod K`. -/
def columnOffset (r k : Nat) : Nat :=
  if r % 2 = 0 then (r + 1) / 2 % k else (k - (r + 1) / 2 % k) % k

/-- Element `n` of the block in the matrix of `R` rows written column by column, `NULL` after the
block. -/
def cell (m n : Nat) : Option Nat := if n < m then some n else none

/-- Row `r` of the matrix. -/
def matrixRow (m bigR k r : Nat) : List (Option Nat) :=
  (List.range k).map fun c => cell m (c * bigR + r)

/-- The interleaved positions of the symbols of one OFDM symbol: rows permuted, each row shifted
cyclically by its offset, read row by row and `NULL` removed. The direction of the shift is a choice
(AMB-3621103). -/
@[req "REQ-36211-6.5.2-001" "REQ-36211-6.5.2-002" "REQ-36211-6.5.2-003" "REQ-36211-6.5-013"]
def interleave (m k : Nat) : List Nat :=
  ((List.range (rows m k)).flatMap fun i =>
    (matrixRow m (rows m k) k (rowSource (rows m k) k i)).rotate
      (k - columnOffset i k)).filterMap id

private theorem grid_perm (bigR k : Nat) (f : Nat → Option Nat) :
    ((List.range bigR).flatMap fun r => (List.range k).map fun c => f (c * bigR + r)).Perm
      ((List.range (k * bigR)).map f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : ∀ r, (List.range (k + 1)).map (fun c => f (c * bigR + r)) =
        (List.range k).map (fun c => f (c * bigR + r)) ++ [f (k * bigR + r)] := by
      intro r
      rw [List.range_succ, List.map_append]
      rfl
    have hr : (List.range ((k + 1) * bigR)).map f =
        (List.range (k * bigR)).map f ++ (List.range bigR).map (fun r => f (k * bigR + r)) := by
      rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.map_map]
      rfl
    simp only [split]
    rw [hr]
    refine (List.flatMap_append_perm (List.range bigR)
      (fun r => (List.range k).map fun c => f (c * bigR + r))
      (fun r => [f (k * bigR + r)])).symm.trans ?_
    refine List.Perm.append ih ?_
    rw [List.map_eq_flatMap]

private theorem rowSource_perm (m k : Nat) (hk : 0 < k) :
    ((List.range (rows m k)).map (rowSource (rows m k) k)).Perm (List.range (rows m k)) := by
  unfold rowSource
  split
  · rename_i h
    rcases Nat.eq_zero_or_pos (rows m k) with h0 | hpos
    · simp [h0]
    · refine rowOrder_perm _ _ (Nat.div_pos ?_ (by omega)) (Nat.div_le_self _ _)
      have hs : ceilSqrt (rows m k * k) + 1 - k ≤ rows m k := by
        have hx : ceilSqrt (rows m k * k) + 1 ≤ rows m k + k := by
          have hle : rows m k * k < (rows m k + k - 1) * (rows m k + k - 1) + 1 := by
            have h1 : rows m k ≤ rows m k + k - 1 := by omega
            have h2 : k ≤ rows m k + k - 1 := by omega
            have := Nat.mul_le_mul h1 h2
            omega
          have : ceilSqrt (rows m k * k) ≤ rows m k + k - 1 := by
            unfold ceilSqrt
            have hsq : Nat.sqrt (rows m k * k) ≤ rows m k + k - 1 := by
              have := Nat.sqrt_le_sqrt (Nat.lt_succ_iff.mp hle)
              rwa [Nat.sqrt_eq] at this
            split
            · exact hsq
            · rename_i hne
              refine Nat.lt_of_le_of_ne hsq fun e => hne ?_
              have h3 := Nat.sqrt_le (rows m k * k)
              rw [e] at h3 ⊢
              omega
          omega
        omega
      exact hs
  · simp

/-- The interleaver is a permutation of the symbols of the OFDM symbol: none is lost or
duplicated. -/
theorem interleave_perm (m k : Nat) (hk : 0 < k) : (interleave m k).Perm (List.range m) := by
  unfold interleave
  have h1 : ((List.range (rows m k)).flatMap fun i =>
      (matrixRow m (rows m k) k (rowSource (rows m k) k i)).rotate (k - columnOffset i k)).Perm
        ((List.range (rows m k)).flatMap fun i =>
          matrixRow m (rows m k) k (rowSource (rows m k) k i)) :=
    List.Perm.flatMap_left _ fun i _ => List.rotate_perm _ _
  have h2 : ((List.range (rows m k)).flatMap fun i =>
      matrixRow m (rows m k) k (rowSource (rows m k) k i)).Perm
        ((List.range (rows m k)).flatMap fun r => matrixRow m (rows m k) k r) := by
    have := List.Perm.flatMap_right (matrixRow m (rows m k) k) (rowSource_perm m k hk)
    rwa [List.flatMap_map] at this
  have h3 := (h1.trans (h2.trans (grid_perm (rows m k) k (cell m)))).filterMap id
  refine h3.trans (List.Perm.of_eq ?_)
  have hn : k * rows m k = m + (k * rows m k - m) := by
    have := (rows_minimal m k hk).1
    rw [Nat.mul_comm] at this
    omega
  rw [List.filterMap_map, Function.id_comp]
  conv => lhs; rw [hn, List.range_add, List.filterMap_append, List.filterMap_map]
  have first : (List.range m).filterMap (cell m) = List.range m := by
    have h : (List.range m).map (cell m) = (List.range m).map some :=
      List.map_congr_left fun x hx => by
        rw [List.mem_range] at hx
        simp [cell, hx]
    rw [← Function.id_comp (cell m), ← List.filterMap_map, h, List.filterMap_map,
      Function.id_comp, List.filterMap_some]
  have second : (List.range (k * rows m k - m)).filterMap (cell m ∘ fun x => m + x) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x _
    simp [cell]
  rw [first, second, List.append_nil]

/-- The symbols given to the resource element mapping when interleaving is configured. -/
@[req "REQ-36211-6.5-001" "REQ-36211-6.5-014"]
def mappedSymbols {α : Type} (interleaving : Bool) (k : Nat) (y : List α) : List α :=
  if interleaving then (interleave y.length k).filterMap (y[·]?) else y

end FiveGLean.TS36211.Pmch
