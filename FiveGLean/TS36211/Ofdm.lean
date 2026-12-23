/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Tactic.IntervalCases

/-!
# TS 36.211: symbol timing of SC-FDMA and OFDM

The start time of a symbol within its slot, in units of `Ts`, is the sum of the cyclic prefix and
useful lengths of the previous symbols (Tables 5.6-1, 6.12-1 and 10.1.5-1). The exponential sums
of clauses 5.6, 6.12 and 10.1.5 are not modelled: only the time structure and the assignment of
resource elements to frequency indices are.
-/

namespace FiveGLean.TS36211.Ofdm

open FiveGLean.Spec

/-- Cyclic prefix type of a slot. -/
inductive Cp
  | normal
  | extended
  deriving DecidableEq, Repr

/-- The numerologies of the LTE downlink (clause 6.12) and uplink (clause 5.6). -/
inductive Numerology
  | khz15 (cp : Cp)
  | khz7p5
  | khz2p5
  | khz1p25
  | khz0p37
  | nbUl3p75
  | nbUl15
  deriving DecidableEq, Repr

/-- The useful symbol length `N` in `Ts`. -/
def usefulLength : Numerology → Nat
  | .khz15 _ => 2048
  | .khz7p5 => 4096
  | .khz2p5 => 12288
  | .khz1p25 => 24576
  | .khz0p37 => 82944
  | .nbUl3p75 => 8192
  | .nbUl15 => 2048

/-- The number of symbols in a slot. -/
def symbolsPerSlot : Numerology → Nat
  | .khz15 .normal => 7
  | .khz15 .extended => 6
  | .khz7p5 => 3
  | .khz2p5 | .khz1p25 | .khz0p37 => 1
  | .nbUl3p75 | .nbUl15 => 7

/-- The cyclic prefix length of symbol `l` of a slot (Tables 5.6-1, 6.12-1 and 10.1.5-1). -/
@[req "REQ-36211-5.6-002" "REQ-36211-6.12-004"]
def cpLength : Numerology → Nat → Nat
  | .khz15 .normal, l => if l = 0 then 160 else 144
  | .khz15 .extended, _ => 512
  | .khz7p5, _ => 1024
  | .khz2p5, _ => 3072
  | .khz1p25, _ => 6144
  | .khz0p37, _ => 9216
  | .nbUl3p75, _ => 256
  | .nbUl15, l => if l = 0 then 160 else 144

/-- Duration of symbol `l` with its cyclic prefix. -/
def symbolLength (n : Numerology) (l : Nat) : Nat :=
  cpLength n l + usefulLength n

/-- Start of symbol `l` within its slot: symbol 0 starts at 0 and symbol `l` follows the previous
symbols. -/
@[req "REQ-36211-5.6-001" "REQ-36211-6.12-002" "REQ-36211-10.1.5-001" "REQ-36211-5.6A.2-001"]
def symbolStart (n : Numerology) (l : Nat) : Nat :=
  ((List.range l).map (symbolLength n)).sum

@[simp]
theorem symbolStart_zero (n : Numerology) : symbolStart n 0 = 0 := rfl

/-- Consecutive symbols are contiguous. -/
theorem symbolStart_succ (n : Numerology) (l : Nat) :
    symbolStart n (l + 1) = symbolStart n l + symbolLength n l := by
  simp [symbolStart, List.range_succ, List.sum_append]

/-- Symbols are transmitted in increasing order of `l`: a later symbol starts after the end of an
earlier one. -/
theorem symbols_ordered (n : Numerology) {l m : Nat} (h : l < m) :
    symbolStart n l + symbolLength n l ≤ symbolStart n m := by
  rw [← symbolStart_succ]
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [symbolStart_succ n m]
      exact Nat.le_trans (ih h') (Nat.le_add_right _ _)
    · subst h'
      exact Nat.le_refl _

/-- Length of one slot in `Ts`: 0.5 ms for 15 kHz, 7.5 kHz and 2.5 kHz, a whole subframe for
1.25 kHz, 3 ms for 0.37 kHz and 2 ms for the NB-IoT 3.75 kHz uplink. -/
def slotLength : Numerology → Nat
  | .khz15 _ | .khz7p5 | .khz2p5 | .nbUl15 => 15360
  | .khz1p25 => 30720
  | .khz0p37 => 92160
  | .nbUl3p75 => 61440

/-- Time left unused at the end of a slot: only the NB-IoT 3.75 kHz uplink has a guard period, of
2304 `Ts`. -/
def guard : Numerology → Nat
  | .nbUl3p75 => 2304
  | _ => 0

/-- The symbols of a slot fill it exactly, up to the guard period. -/
theorem slot_filled (n : Numerology) :
    symbolStart n (symbolsPerSlot n) + guard n = slotLength n := by
  cases n with
  | khz15 cp => cases cp <;> decide
  | _ => decide

/-- Start of symbol `l` in a slot whose first `k` symbols use the normal cyclic prefix and whose
remaining symbols use the extended one, for 15 kHz: the symbols with extended cyclic prefix start
where they would start in a slot that uses the extended cyclic prefix only. -/
@[req "REQ-36211-6.12-003"]
def mixedStart (k l : Nat) : Nat :=
  if l < k then symbolStart (.khz15 .normal) l else symbolStart (.khz15 .extended) l

/-- In a mixed slot the normal cyclic prefix region ends before the extended one begins: there is
a gap, in which the signal is not specified, and no overlap. -/
theorem mixed_gap {k : Nat} (hk : 0 < k) (hk' : k < 6) :
    symbolStart (.khz15 .normal) (k - 1) + symbolLength (.khz15 .normal) (k - 1) <
      mixedStart k k := by
  have h : mixedStart k k = symbolStart (.khz15 .extended) k := by
    simp [mixedStart]
  rw [h]
  interval_cases k <;> decide

/-- Frequency index of downlink subcarrier `j` (from the lowest), out of `n`: the index 0 (the
DC subcarrier) is never used. -/
def downlinkIndex (n j : Nat) : Int :=
  if j < n / 2 then (j : Int) - (n / 2 : Nat) else (j : Int) - (n / 2 : Nat) + 1

/-- No downlink resource element is mapped to the DC frequency, and no two resource elements share
a frequency index. -/
theorem downlinkIndex_ne_zero (n j : Nat) : downlinkIndex n j ≠ 0 := by
  unfold downlinkIndex
  split <;> omega

theorem downlinkIndex_injective (n : Nat) : Function.Injective (downlinkIndex n) := by
  intro a b h
  unfold downlinkIndex at h
  split at h <;> split at h <;> omega

/-! ## Downlink bandwidth and MBSFN -/

/-- The downlink bandwidth of a cell is between 6 and 110 resource blocks. -/
@[req "REQ-36211-6.2.1-001"]
def validNrbDl (n : Nat) : Bool := decide (6 ≤ n ∧ n ≤ 110)

/-- With frame structure type 3, an MBSFN configuration is not applied to a subframe with an
unoccupied symbol or with a discovery signal. -/
@[req "REQ-36211-6.1-001"]
def mbsfnApplied (configured unoccupiedSymbol discovery : Bool) : Bool :=
  configured && !unoccupiedSymbol && !discovery

/-- Unless otherwise specified, a downlink subframe uses the cyclic prefix of subframe 0. -/
@[req "REQ-36211-6.1-002"]
def downlinkCp (subframeZero : Cp) (specified : Option Cp) : Cp := specified.getD subframeZero

/-! ## Extension into the previous subframe (frame structure type 3) -/

/-- Symbol 13 of the previous subframe when a PDCCH in shared channel occupancy starts in symbol
0: nothing for `768 T_s`, then the start of symbol 0 ahead of its own time, `s_0(t - N_CP T_s)`.
Times are in units of `T_s`. -/
@[req "REQ-36211-6.12-001"]
def previousExtension {α : Type} [Zero α] (s0 : Int → α) (nCp t : Int) : α :=
  if t < 768 then 0 else s0 (t - nCp)

/-- From `768 T_s` on, the extension is the symbol 0 itself, shifted by the cyclic prefix. -/
theorem previousExtension_after {α : Type} [Zero α] (s0 : Int → α) (nCp t : Int) (h : 768 ≤ t) :
    previousExtension s0 nCp t = s0 (t - nCp) := by
  unfold previousExtension
  rw [ite_eq_right_iff.mpr]
  omega

end FiveGLean.TS36211.Ofdm
