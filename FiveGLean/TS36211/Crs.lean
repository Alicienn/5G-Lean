/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Regs

/-!
# TS 36.211: cell-specific and MBSFN reference signals (clauses 6.10.1 and 6.10.2)

Positions of the reference symbols and index of the sequence element each of them carries. The
sequences are Gold sequences with the initial values of `TS36211.Scrambling`.
-/

namespace FiveGLean.TS36211.Crs

open FiveGLean.Spec

/-! ## Cell-specific reference signals -/

/-- Symbols of a slot: 7 with the normal cyclic prefix, 6 with the extended one. -/
def nSymb : Ofdm.Cp → Nat
  | .normal => 7
  | .extended => 6

/-- The symbols of a slot that carry the reference signal of port `p < 4`. -/
def symbols (cp : Ofdm.Cp) (p : Nat) : List Nat :=
  if p ≤ 1 then [0, nSymb cp - 3] else [1]

/-- The variable `v`, per port, symbol and slot. -/
def vShiftPort (p l ns : Nat) : Nat :=
  match p with
  | 0 => if l = 0 then 0 else 3
  | 1 => if l = 0 then 3 else 0
  | 2 => 3 * (ns % 2)
  | _ => 3 + 3 * (ns % 2)

/-- Subcarrier of the `m`-th reference symbol: `k = 6m + (v + v_shift) mod 6`, where
`v_shift = N_ID^cell mod 6`. -/
@[req "REQ-36211-6.10.1.2-001"]
def subcarrier (p l ns cell m : Nat) : Nat := 6 * m + (vShiftPort p l ns + cell % 6) % 6

/-- Index of the sequence element `r_{l,n_s}(m')` for `m = 0 .. 2 N_RB - 1`. -/
def sequenceIndex (nRbMax nRb m : Nat) : Nat := m + nRbMax - nRb

theorem sequenceIndex_lt {nRbMax nRb m : Nat} (hn : nRb ≤ nRbMax) (hm : m < 2 * nRb) :
    sequenceIndex nRbMax nRb m < 2 * nRbMax := by
  unfold sequenceIndex
  omega

/-- Whether element `(k, l)` of slot `ns` carries the reference signal of port `p`. -/
def occupies (cp : Ofdm.Cp) (nRb p ns cell k l : Nat) : Prop :=
  l ∈ symbols cp p ∧ ∃ m < 2 * nRb, k = subcarrier p l ns cell m

/-- No element carries the reference signals of two ports, so that an element used by a port is
left empty on the other ones. -/
@[req "REQ-36211-6.10.1.2-002"]
theorem ports_disjoint (cp : Ofdm.Cp) (nRb p q ns cell k l : Nat) (hp : p < 4) (hq : q < 4)
    (h : occupies cp nRb p ns cell k l) (h' : occupies cp nRb q ns cell k l) : p = q := by
  obtain ⟨hl, m, _, hk⟩ := h
  obtain ⟨hl', m', _, hk'⟩ := h'
  have hn : nSymb cp - 3 = 4 ∨ nSymb cp - 3 = 3 := by cases cp <;> simp [nSymb]
  have key : (vShiftPort p l ns + cell % 6) % 6 = (vShiftPort q l ns + cell % 6) % 6 := by
    unfold subcarrier at hk hk'
    omega
  have hgroup : (p ≤ 1 ↔ q ≤ 1) := by
    unfold symbols at hl hl'
    split at hl <;> split at hl' <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
      at hl hl' <;> omega
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases ‹p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3› with rfl | rfl | rfl | rfl <;>
    rcases ‹q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3› with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; omega)
      | (exfalso; simp only [vShiftPort] at key; split at key <;> omega)
      | (exfalso; simp only [vShiftPort] at key; omega)

/-- In the first four symbols of a slot, those a control region can use, the reference signals of
the four ports fill exactly the subcarriers congruent to the cell identity modulo 3 of the symbols
for which the resource-element groups of clause 6.2.4 leave these subcarriers out. -/
theorem crs_positions_eq_reg_reserved (cp : Ofdm.Cp) (nRb ns cell k l : Nat) (hk : k < 12 * nRb)
    (hl : l < 4) :
    (∃ p < 4, occupies cp nRb p ns cell k l) ↔
      Regs.symbolHasCrs cp 4 l = true ∧ k % 3 = cell % 3 := by
  have hsym : ∀ l < 4,
      (Regs.symbolHasCrs cp 4 l = true ↔ l = 0 ∨ l = 1 ∨ l = nSymb cp - 3) := by
    cases cp <;> decide
  rw [hsym l hl]
  have hn : nSymb cp - 3 = 4 ∨ nSymb cp - 3 = 3 := by cases cp <;> simp [nSymb]
  constructor
  · rintro ⟨p, _, hs, m, _, hkm⟩
    have hv : vShiftPort p l ns % 3 = 0 := by
      unfold vShiftPort
      split
      · split <;> rfl
      · split <;> rfl
      · omega
      · omega
    unfold symbols at hs
    split at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
      refine ⟨by omega, ?_⟩ <;> unfold subcarrier at hkm <;> omega
  · rintro ⟨hs, hmod⟩
    have hm : k / 6 < 2 * nRb := by omega
    have pick : ∀ p, p < 4 → l ∈ symbols cp p →
        (vShiftPort p l ns + cell % 6) % 6 = k % 6 → ∃ p < 4, occupies cp nRb p ns cell k l := by
      intro p hp hmem hv
      refine ⟨p, hp, hmem, k / 6, hm, ?_⟩
      unfold subcarrier
      omega
    by_cases h1 : l = 1
    · by_cases h2 : (vShiftPort 2 l ns + cell % 6) % 6 = k % 6
      · exact pick 2 (by decide) (by simp [symbols, h1]) h2
      · refine pick 3 (by decide) (by simp [symbols, h1]) ?_
        simp only [vShiftPort] at h2 ⊢
        omega
    · have hmem : ∀ p, p ≤ 1 → l ∈ symbols cp p := by
        intro p hp
        simp only [symbols, hp, ite_true, List.mem_cons, List.not_mem_nil, or_false]
        omega
      by_cases h2 : (vShiftPort 0 l ns + cell % 6) % 6 = k % 6
      · exact pick 0 (by decide) (hmem 0 (by decide)) h2
      · refine pick 1 (by decide) (hmem 1 (by decide)) ?_
        simp only [vShiftPort] at h2 ⊢
        split at h2 <;> split <;> omega

/-- In an MBSFN subframe the cell-specific reference signals are only sent in the non-MBSFN
region, the first `nonMbsfn` symbols of the first slot. -/
@[req "REQ-36211-6.10.1.2-003"]
def allowedInSubframe (mbsfn : Bool) (nonMbsfn slot l : Nat) : Bool :=
  !mbsfn || (slot == 0 && decide (l < nonMbsfn))

/-- Subframes in which a UE may assume cell-specific reference signals: all downlink subframes of
type 1, downlink subframes and DwPTS of type 2, non-empty subframes of type 3. -/
@[req "REQ-36211-6.10.1-001"]
def assumedPresent (frameType : Nat) (downlink dwPts nonEmpty : Bool) : Bool :=
  match frameType with
  | 1 => downlink
  | 2 => downlink || dwPts
  | _ => nonEmpty

/-! ## MBSFN reference signals -/

/-- MBSFN reference signals go with the PMCH: only in the MBSFN region and only when the PMCH is
transmitted. -/
@[req "REQ-36211-6.10.2-001"]
def mbsfnTransmitted (mbsfnRegion pmch : Bool) : Bool := mbsfnRegion && pmch

/-- Slots before slot `n` in which a UE may also assume the MBSFN reference signals of the same
area: three with pattern type 1, one with pattern type 2. -/
@[req "REQ-36211-6.10.2-002" "REQ-36211-6.10.2-003"]
def precedingSlots (patternType2 : Bool) (n : Nat) : List Nat :=
  if patternType2 then [n - 1] else [n - 3, n - 2, n - 1]

/-- The spacings with a pattern given in symbols of a slot: 15 kHz and 7.5 kHz. -/
inductive Narrow
  | khz15
  | khz7p5
  deriving DecidableEq, Repr

/-- Symbols with reference signals in a slot of the given parity. -/
def mbsfnSymbols : Narrow → Nat → List Nat
  | .khz15, ns => if ns % 2 = 0 then [2] else [0, 4]
  | .khz7p5, ns => if ns % 2 = 0 then [1] else [0, 2]

/-- Subcarrier of the `m`-th MBSFN reference symbol of symbol `l`, for `m = 0 .. 6 N_RB - 1`. -/
@[req "REQ-36211-6.10.2.2.1-001" "REQ-36211-6.10.2.2.1-002"]
def mbsfnSubcarrier : Narrow → Nat → Nat → Nat
  | .khz15, l, m => if l = 0 then 2 * m + 1 else 2 * m
  | .khz7p5, l, m => if l = 0 then 4 * m + 2 else 4 * m

/-- Sequence index `m' = m + 3 (N_max - N_RB)`. -/
def mbsfnIndex (nRbMax nRb m : Nat) : Nat := m + 3 * (nRbMax - nRb)

/-- The reference symbols of a narrow spacing lie in the allocated band. -/
theorem mbsfnSubcarrier_lt (s : Narrow) (nRb l m : Nat) (hm : m < 6 * nRb) :
    mbsfnSubcarrier s l m < (match s with | .khz15 => 12 | .khz7p5 => 24) * nRb := by
  cases s <;> simp only [mbsfnSubcarrier] <;> split <;> omega

/-- 1.25 kHz: symbol 0 of each subframe, `m = 0 .. 24 N_RB - 1`, shifted by 3 subcarriers in odd
subframes. The sequence index is `m + 3 (N_max - N_RB)`, see AMB-3621101 and finding
F36211-1. -/
@[req "REQ-36211-6.10.2.2.2-001"]
def subcarrier1p25 (nsf m : Nat) : Nat := if nsf % 2 = 0 then 6 * m else 6 * m + 3

/-- 2.5 kHz: symbols 0 and 1, `m = 0 .. 18 N_RB - 1`, with sequence index
`m + 9 (N_max - N_RB)`. -/
@[req "REQ-36211-6.10.2.2.3-001"]
def subcarrier2p5 (l m : Nat) : Nat := if l = 0 then 4 * m else 4 * m + 2

def index2p5 (nRbMax nRb m : Nat) : Nat := m + 9 * (nRbMax - nRb)

theorem subcarrier2p5_lt (nRb l m : Nat) (hm : m < 18 * nRb) : subcarrier2p5 l m < 72 * nRb := by
  unfold subcarrier2p5
  split <;> omega

theorem subcarrier1p25_lt (nRb nsf m : Nat) (hm : m < 24 * nRb) :
    subcarrier1p25 nsf m < 144 * nRb := by
  unfold subcarrier1p25
  split <;> omega

/-- 0.37 kHz: subcarrier of sequence element `m'` in the 3 ms slot `ns` of frame `nf`, for pattern
type 1 (`spacing = 12`, 4 shifts) or type 2 (`spacing = 6`, 2 shifts); only values in the band are
used. `Delta = (N_max - N_RB) / 2` and 486 is the number of subcarriers per resource block. -/
@[req "REQ-36211-6.10.2.2.4-001"]
def subcarrier0p37 (type2 : Bool) (nRbMax nRb ns nf m' : Nat) : Option Nat :=
  let spacing := if type2 then 6 else 12
  let start := 486 * (nRbMax - nRb) / (2 * spacing)
  let abs := ns + 13 * (nf / 4)
  let shift := 3 * (abs % (if type2 then 2 else 4))
  if start ≤ m' ∧ spacing * (m' - start) + shift < 486 * nRb then
    some (spacing * (m' - start) + shift)
  else none

theorem subcarrier0p37_lt (type2 : Bool) (nRbMax nRb ns nf m' k : Nat)
    (h : subcarrier0p37 type2 nRbMax nRb ns nf m' = some k) : k < 486 * nRb := by
  simp only [subcarrier0p37] at h
  split at h <;> split at h <;> first
    | (rename_i hc; cases h; exact hc.2)
    | cases h

/-! ### Anchoring of the sequence to the carrier centre -/

/-- With 15 kHz, two bandwidths give the same sequence element to the same frequency: the element
`m` of bandwidth `n` and the element `m + 3 d` of the bandwidth with `d` more resource blocks in
total (half on each side of the centre) have the same index. -/
theorem index_anchored_15 (nRbMax n d m : Nat) (h : n + d ≤ nRbMax) :
    mbsfnIndex nRbMax n m = mbsfnIndex nRbMax (n + d) (m + 3 * d) := by
  unfold mbsfnIndex
  omega

/-- With 2.5 kHz as well: `d` more resource blocks are `9 d` more reference symbols below a given
frequency. -/
theorem index_anchored_2p5 (nRbMax n d m : Nat) (h : n + d ≤ nRbMax) :
    index2p5 nRbMax n m = index2p5 nRbMax (n + d) (m + 9 * d) := by
  unfold index2p5
  omega

/-- With 1.25 kHz the specified index does not have this property: `d` more resource blocks are
`12 d` more reference symbols below a given frequency, but the index moves by `3 d` only (finding
F36211-1). -/
theorem index_not_anchored_1p25 (nRbMax n d m : Nat) (hd : 0 < d) (h : n + d ≤ nRbMax) :
    mbsfnIndex nRbMax n m ≠ mbsfnIndex nRbMax (n + d) (m + 12 * d) := by
  unfold mbsfnIndex
  omega

end FiveGLean.TS36211.Crs
