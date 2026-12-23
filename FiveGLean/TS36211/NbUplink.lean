/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Scrambling
import FiveGLean.TS36211.Mapper
import Mathlib.Data.Nat.ModEq

/-!
# TS 36.211: narrowband uplink shared channel mapping and random access (clause 10.1)

Times are in milliseconds where a clause gives them as multiples of `30720 T_s`.
-/

namespace FiveGLean.TS36211.NbUplink

open FiveGLean.Spec

/-! ## NPUSCH scrambling and code (clauses 10.1.3.1 and 10.1.3.2) -/

/-- NPUSCH bits, placeholders included, are scrambled as PUSCH bits. -/
@[req "REQ-36211-10.1.3.1-001"]
def scramble (c : List Nat) (b : List Scrambling.PuschBit) : List Nat :=
  Scrambling.scramblePusch c b

/-- The symbols are multiplied by `c_SR(i)`: `(-1)^i` when format 2 also carries a positive
scheduling request, else 1. -/
@[req "REQ-36211-10.1.3.2-002"]
def schedulingRequestCode (positiveSr : Bool) (i : Nat) : Int :=
  if positiveSr && i % 2 == 1 then -1 else 1

/-- Over the 16 symbols of format 2, the two codes are orthogonal. -/
theorem schedulingRequestCode_orthogonal :
    ((List.range 16).map fun i =>
      schedulingRequestCode true i * schedulingRequestCode false i).sum = 0 := by
  decide

/-! ## NPUSCH mapping (clause 10.1.3.6) -/

/-- Slots mapped together before repetition: 1 with 3.75 kHz spacing, 2 with 15 kHz. -/
def nSlots (spacing375 : Bool) : Nat := if spacing375 then 1 else 2

/-- `M_identical`: `min(ceil(M_rep / 2), 4)` for several subcarriers, 1 for one. -/
def mIdentical (mRep nSc : Nat) : Nat := if 1 < nSc then min ((mRep + 1) / 2) 4 else 1

/-- The order of the slot groups: in each of the `cycles` passes over the codeword, every group of
`nSlots` slots is sent `mId` times before the next one. -/
@[req "REQ-36211-10.1.3.6-004"]
def groupOrder (groups mId cycles : Nat) : List Nat :=
  (List.range cycles).flatMap fun _ => (List.range groups).flatMap fun g => List.replicate mId g

/-- One codeword of `nRu` resource units of `slots` slots each is sent `mRep` times: with `mRep`
a multiple of `M_identical`, the groups take `mRep · nRu · slots` slots in all. -/
@[req "REQ-36211-10.1.3.6-001"]
def totalSlots (mRep nRu slots : Nat) : Nat := mRep * nRu * slots

theorem groupOrder_length (groups mId cycles : Nat) :
    (groupOrder groups mId cycles).length = cycles * (groups * mId) := by
  unfold groupOrder
  induction cycles with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [List.length_flatMap, List.map_const', Nat.succ_mul]

/-- The repetitions fill exactly the slots of the transmission. -/
theorem groupOrder_slots (mRep nRu slots s mId : Nat) (hm : mId ∣ mRep) (hs : s ∣ nRu * slots) :
    (groupOrder (nRu * slots / s) mId (mRep / mId)).length * s = totalSlots mRep nRu slots := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hs
  rw [groupOrder_length, totalSlots, Nat.mul_assoc mRep, hb, ha]
  rcases Nat.eq_zero_or_pos mId with h | h
  · simp [h]
  rcases Nat.eq_zero_or_pos s with h' | h'
  · simp [h']
  rw [Nat.mul_div_cancel_left _ h, Nat.mul_div_cancel_left _ h']
  ac_rfl

/-- The scaled symbols go to the assigned subcarriers, in increasing order of `k`, then `l` from
the first slot, skipping the reference signals. -/
@[req "REQ-36211-10.1.3.6-002" "REQ-36211-10.1.3.6-003"]
def mapping {α : Type} (subcarriers : List Nat) (nSymbols : Nat) (rs : Nat × Nat → Bool)
    (z : List α) : List ((Nat × Nat) × α) :=
  ((Mapper.kThenL subcarriers (List.range nSymbols)).filter fun e => !rs e).zip z

theorem mapping_no_rs {α : Type} (ks : List Nat) (n : Nat) (rs : Nat × Nat → Bool)
    (z : List α) : ∀ p ∈ mapping ks n rs z, rs p.1 = false := by
  intro p hp
  have h := (List.of_mem_zip hp).1
  simpa using (List.mem_filter.mp h).2

/-- The two orthogonal cover codes of NTN uplink OCC. -/
def occCode (second : Bool) : List Int := if second then [1, -1] else [1, 1]

theorem occCode_orthogonal :
    (List.zipWith (· * ·) (occCode false) (occCode true)).sum = 0 := by decide

/-- With 15 kHz spacing, each slot is sent `M_OCC = 2` times, the pair multiplied by `q(m)`,
before the next slot. -/
@[req "REQ-36211-10.1.3.6-005"]
def occSlots (second : Bool) (slots : List (List Int)) : List (List Int) :=
  slots.flatMap fun s => (occCode second).map fun q => s.map (q * ·)

/-- With 3.75 kHz spacing the same is done per data symbol, the reference symbol and the guard
period of the slot being skipped. -/
@[req "REQ-36211-10.1.3.6-006"]
def occSymbols (second : Bool) (dataSymbols : List Int) : List Int :=
  dataSymbols.flatMap fun s => (occCode second).map fun q => q * s

/-- Two users with different codes that send the same data cancel over each pair of symbols. -/
theorem occSymbols_separable (d : List Int) :
    (List.zipWith (· * ·) (occSymbols false d) (occSymbols true d)).sum = 0 := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    simp only [occSymbols, occCode, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zipWith_cons_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    have e : 1 * a * (-1 * a) = -(1 * a * (1 * a)) := by
      rw [Int.neg_mul, Int.mul_neg]
    omega

/-- Time of the `t`-th millisecond of transmission when a gap of `gap` ms follows every `period` ms
transmitted. -/
def withGaps (period gap t : Nat) : Nat := t + t / period * gap

/-- Frame structure type 1: a 40 ms gap after every 256 ms of transmissions and postponements. -/
@[req "REQ-36211-10.1.3.6-007"]
def npuschTime (t : Nat) : Nat := withGaps 256 40 t

theorem withGaps_strictMono (period gap a b : Nat) (h : a < b) :
    withGaps period gap a < withGaps period gap b := by
  unfold withGaps
  have := Nat.mul_le_mul_right gap (Nat.div_le_div_right (c := period) (Nat.le_of_lt h))
  omega

/-- NTN: a transmission gap after each precompensation segment of transmissions. -/
@[req "REQ-36211-10.1.3.6-010"]
def ntnTime (segment gap t : Nat) : Nat := withGaps segment gap t

/-- Status of an element: with `npusch-AllSymbols` false the symbols of the SRS configuration, and
reserved symbols of a partially reserved subframe, are counted but not transmitted. -/
@[req "REQ-36211-10.1.3.6-008" "REQ-36211-10.1.3.6-009"]
def status (allSymbols : Bool) (srs reserved : Nat × Nat → Bool) (e : Nat × Nat) :
    Mapper.Status :=
  if (!allSymbols && srs e) || reserved e then .counted else .sent

/-! ## NPUSCH reference signal mapping (clause 10.1.4.2) -/

/-- Table 10.1.4.2-1: symbols of the reference signal in a slot, by format. -/
def dmrsSymbols (format2 spacing375 : Bool) : List Nat :=
  match format2, spacing375 with
  | false, true => [4]
  | false, false => [3]
  | true, true => [0, 1, 2]
  | true, false => [2, 3, 4]

/-- The scaled sequence on the subcarriers of the NPUSCH, in increasing order of `k`, then `l`,
then the slot. -/
@[req "REQ-36211-10.1.4.2-001" "REQ-36211-10.1.4.2-002" "REQ-36211-10.1.4.2-003"]
def dmrsMapping {α : Type} (subcarriers : List Nat) (format2 spacing375 : Bool)
    (slots : List Nat) (r : List α) : List ((Nat × Nat × Nat) × α) :=
  (slots.flatMap fun s => (dmrsSymbols format2 spacing375).flatMap fun l =>
    subcarriers.map fun k => (k, l, s)).zip r

/-! ## NPRACH (clause 10.1.6.1) -/

/-- The preamble of `P` symbol groups is sent `nRep` times; the group index in the transmission
and its index in the repetition unit. -/
@[req "REQ-36211-10.1.6.1-001"]
def preambleGroups (p nRep : Nat) : List Nat :=
  (List.range nRep).flatMap fun _ => List.range p

theorem preambleGroups_length (p n : Nat) : (preambleGroups p n).length = n * p := by
  unfold preambleGroups
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

/-- IoT NTN TDD: a repetition unit of `len` ms starting at `start` is sent only if it lies within
the 8 uplink subframes (from `first`) of one 90 ms interval. -/
@[req "REQ-36211-10.1.6.1-002"]
def fitsUplinkWindow (first start len : Nat) : Bool :=
  decide (first ≤ start % 90 ∧ start % 90 + len ≤ first + 8)

/-- A unit longer than 8 subframes is never sent. -/
theorem fitsUplinkWindow_long (first start len : Nat) (h : 8 < len) :
    fitsUplinkWindow first start len = false := by
  unfold fitsUplinkWindow
  rw [decide_eq_false_iff_not]
  omega

/-- Lengths of the 40 ms gap periods of frame structure type 1, in `T_s`: after `4 · 64` preambles
of formats 0 and 1 (`T_CP + T_SEQ` each), after `16 · 6` for format 2. -/
@[req "REQ-36211-10.1.6.1-003"]
def gapPeriod (format2 : Bool) (tCp tSeq : Nat) : Nat :=
  (if format2 then 16 * 6 else 4 * 64) * (tCp + tSeq)

/-- The gap is 40 ms. -/
def gapLength : Nat := 40 * 30720

/-! ### Frequency hopping -/

/-- `f(t) = (f(t-1) + (sum_{n=10t+1}^{10t+9} c(n) 2^(n-(10t+1))) mod (N - 1) + 1) mod N`, with
`f(-1) = 0`. -/
def hopIncrement (c : Nat → Nat) (n t : Nat) : Nat :=
  ((List.range 9).map fun j => c (10 * t + 1 + j) * 2 ^ j).sum % (n - 1) + 1

def f (c : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => hopIncrement c n 0 % n
  | t + 1 => (f c n t + hopIncrement c n (t + 1)) % n

theorem f_lt (c : Nat → Nat) (n t : Nat) (h : 0 < n) : f c n t < n := by
  cases t <;> exact Nat.mod_lt _ h

/-- The offset always changes from one `t` to the next. -/
theorem f_changes (c : Nat → Nat) (n t : Nat) (h : 1 < n) : f c n (t + 1) ≠ f c n t := by
  have h1 := f_lt c n t (by omega)
  have hi : hopIncrement c n (t + 1) < n := by
    unfold hopIncrement
    have := Nat.mod_lt (((List.range 9).map fun j => c (10 * (t + 1) + 1 + j) * 2 ^ j).sum)
      (show 0 < n - 1 by omega)
    omega
  have hp : 0 < hopIncrement c n (t + 1) := Nat.succ_pos _
  intro e
  simp only [f] at e
  by_cases hw : f c n t + hopIncrement c n (t + 1) < n
  · rw [Nat.mod_eq_of_lt hw] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- Frame structure type 1, formats 0 and 1 (`G = P = 4`, 12 subcarriers): the subcarrier of
symbol group `i > 0` from the previous one `prev`. -/
@[req "REQ-36211-10.1.6.1-004"]
def step4 (first offset i prev : Nat) : Nat :=
  if i % 4 = 0 then (first + offset) % 12
  else if i % 4 = 2 then (if prev < 6 then prev + 6 else prev - 6)
  else (if prev % 2 = 0 then prev + 1 else prev - 1)

/-- Format 2 (`G = P = 6`, 36 subcarriers). -/
def step6 (first offset i prev : Nat) : Nat :=
  if i % 6 = 0 then (first + offset) % 36
  else if i % 6 = 3 then (if prev < 18 then prev + 18 else prev - 18)
  else if i % 6 = 2 ∨ i % 6 = 4 then (if prev / 3 % 2 = 0 then prev + 3 else prev - 3)
  else (if prev % 2 = 0 then prev + 1 else prev - 1)

/-- Subcarrier `n_sc^RA(i) - n_start` of symbol group `i` of formats 0 and 1, from the one the MAC
layer selected. -/
def hop4 (c : Nat → Nat) (first : Nat) : Nat → Nat
  | 0 => first
  | i + 1 => step4 first (f c 12 ((i + 1) / 4)) (i + 1) (hop4 c first i)

/-- The same for format 2. -/
def hop6 (c : Nat → Nat) (first : Nat) : Nat → Nat
  | 0 => first
  | i + 1 => step6 first (f c 36 ((i + 1) / 6)) (i + 1) (hop6 c first i)

private theorem step4_lt (a o i p : Nat) (hp : p < 12) : step4 a o i p < 12 := by
  unfold step4
  split
  · exact Nat.mod_lt _ (by decide)
  split
  · split <;> omega
  · split <;> omega

private theorem step6_lt (a o i p : Nat) (hp : p < 36) : step6 a o i p < 36 := by
  unfold step6
  split
  · exact Nat.mod_lt _ (by decide)
  split
  · split <;> omega
  split
  · split <;> omega
  · split <;> omega

theorem hop4_lt (c : Nat → Nat) (a i : Nat) (h : a < 12) : hop4 c a i < 12 := by
  induction i with
  | zero => exact h
  | succ i ih => exact step4_lt _ _ _ _ ih

theorem hop6_lt (c : Nat → Nat) (a i : Nat) (h : a < 36) : hop6 c a i < 36 := by
  induction i with
  | zero => exact h
  | succ i ih => exact step6_lt _ _ _ _ ih

/-- Preambles that start on different subcarriers never meet in any symbol group (formats 0 and
1). -/
theorem hop4_injective (c : Nat → Nat) (a b i : Nat) (ha : a < 12) (hb : b < 12)
    (h : hop4 c a i = hop4 c b i) : a = b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have la := hop4_lt c a i ha
    have lb := hop4_lt c b i hb
    refine ih ?_
    simp only [hop4, step4] at h
    by_cases h0 : (i + 1) % 4 = 0
    · simp only [h0, ite_true] at h
      have : a = b := by
        have e := Nat.ModEq.add_right_cancel' _ h
        rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
      subst this
      rfl
    by_cases h2 : (i + 1) % 4 = 2
    · simp only [h2, ite_false, ite_true, OfNat.ofNat_ne_zero] at h
      split at h <;> split at h <;> omega
    · simp only [h0, h2, ite_false] at h
      split at h <;> split at h <;> omega

/-- The same for format 2. -/
theorem hop6_injective (c : Nat → Nat) (a b i : Nat) (ha : a < 36) (hb : b < 36)
    (h : hop6 c a i = hop6 c b i) : a = b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have la := hop6_lt c a i ha
    have lb := hop6_lt c b i hb
    refine ih ?_
    simp only [hop6, step6] at h
    by_cases h0 : (i + 1) % 6 = 0
    · simp only [h0, ite_true] at h
      have : a = b := by
        have e := Nat.ModEq.add_right_cancel' _ h
        rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
      subst this
      rfl
    by_cases h3 : (i + 1) % 6 = 3
    · simp only [h3, ite_false, ite_true, OfNat.ofNat_ne_zero] at h
      split at h <;> split at h <;> omega
    by_cases h24 : (i + 1) % 6 = 2 ∨ (i + 1) % 6 = 4
    · simp only [h0, h3, h24, ite_false, ite_true] at h
      split at h <;> split at h <;> omega
    · simp only [h0, h3, h24, ite_false] at h
      split at h <;> split at h <;> omega

end FiveGLean.TS36211.NbUplink
