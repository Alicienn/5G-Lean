/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Regs
import FiveGLean.TS36211.Scrambling

/-!
# TS 36.211: the physical broadcast channel (clause 6.6)

Core resource elements of the PBCH, its transmission periods and its repetitions, together with
Table 6.7-1 (number of OFDM symbols of the control region).
-/

namespace FiveGLean.TS36211.Pbch

open FiveGLean.Spec

/-! ## Bits and core resource elements -/

/-- Number of bits of the PBCH over four radio frames. -/
@[req "REQ-36211-6.6.1-001"]
def bitCount : Ofdm.Cp → Nat
  | .normal => 1920
  | .extended => 1728

/-- The scrambled PBCH bits of a period that starts in frame `nf`. -/
def scrambled (cp : Ofdm.Cp) (nf cell : Nat) (b : List Nat) : Option (List Nat) :=
  (Scrambling.pbchCinit nf cell).map fun c =>
    Scrambling.scramble (Scrambling.gold c (bitCount cp)) b

theorem scrambled_length (cp : Ofdm.Cp) (nf cell : Nat) (b r : List Nat)
    (hb : b.length = bitCount cp) (h : scrambled cp nf cell b = some r) : r.length = bitCount cp := by
  simp only [scrambled, Option.map_eq_some_iff] at h
  obtain ⟨c, _, rfl⟩ := h
  rw [Scrambling.scramble_length _ _ (by rw [Scrambling.gold_length, hb]), hb]

/-- A core resource element of the PBCH: radio frame of the period `0..3`, symbol `0..3` of slot 1
of subframe 0, and subcarrier `k'` of the 72 central ones. -/
structure CoreRe where
  frame : Nat
  l : Nat
  k : Nat
  deriving DecidableEq, Repr

/-- Reference signal positions that the mapping excludes: those of ports 0 to 3, whatever the
actual number of ports. The subcarrier of `k'` in the carrier is `6 N_RB - 36 + k'`, which is
`k'` modulo 3. -/
@[req "REQ-36211-6.6.4-004" "REQ-36211-6.6.4-005"]
def reserved (cp : Ofdm.Cp) (vShift l k : Nat) : Bool :=
  Regs.symbolHasCrs cp 4 l && k % 3 == vShift % 3

/-- The subcarrier in the carrier: `k = 6 N_RB - 36 + k'`. -/
def carrierIndex (nRb k : Nat) : Nat := 6 * nRb - 36 + k

theorem carrierIndex_mod3 (nRb k : Nat) (h : 6 ≤ nRb) : carrierIndex nRb k % 3 = k % 3 := by
  unfold carrierIndex
  omega

/-- The core set in the order of the mapping: increasing `k`, then symbol, then radio frame. -/
@[req "REQ-36211-6.6.4-002" "REQ-36211-6.6.4-003"]
def coreSet (cp : Ofdm.Cp) (vShift : Nat) : List CoreRe :=
  (List.range 4).flatMap fun frame =>
    (List.range 4).flatMap fun l =>
      ((List.range 72).filter fun k => !reserved cp vShift l k).map fun k => ⟨frame, l, k⟩

/-- The core set holds exactly the QPSK symbols of the PBCH: 960 elements with the normal cyclic
prefix and 864 with the extended one, for any frequency shift of the reference signals. -/
theorem coreSet_length (cp : Ofdm.Cp) (vShift : Nat) :
    2 * (coreSet cp vShift).length = bitCount cp := by
  have h : ∀ v < 3, 2 * (coreSet cp v).length = bitCount cp := by
    cases cp <;> decide +kernel
  have e : coreSet cp vShift = coreSet cp (vShift % 3) := by
    simp only [coreSet, reserved, Nat.mod_mod]
  rw [e]
  exact h _ (Nat.mod_lt _ (by decide))

/-- The elements excluded as reference signals are not part of the core set, so the UE takes them
as unavailable for PDSCH and MPDCCH. -/
@[req "REQ-36211-6.6.4-006"]
theorem reserved_not_core (cp : Ofdm.Cp) (vShift : Nat) (e : CoreRe) (h : e ∈ coreSet cp vShift) :
    reserved cp vShift e.l e.k = false := by
  simp only [coreSet, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true'] at h
  obtain ⟨_, _, _, _, _, ⟨_, hr⟩, rfl⟩ := h
  exact hr

/-! ## Periods -/

/-- Whether a PBCH period starts in radio frame `nf`: every 4 frames, and every 16 frames for an
MBMS-dedicated cell; in both cases the period lasts 4 frames. -/
@[req "REQ-36211-6.6.4-001"]
def periodStart (mbmsDedicated : Bool) (nf : Nat) : Bool :=
  nf % (if mbmsDedicated then 16 else 4) == 0

/-- With CAS muting, the PBCH is only transmitted in the first `4 K_CAS` frames of each period of
`16 N_CAS` frames. -/
@[req "REQ-36211-6.6.4-009"]
def casTransmits (nCas kCas nf : Nat) : Bool := decide (nf % (16 * nCas) < 4 * kCas)

/-! ## Repetition -/

/-- Table 6.6.4-1: repetitions for frame structure type 1 of the core symbol `l`, as
`(frame offset i, slot n_s', symbol l')`: symbol `l'` of slot `n_s'` of frame `n_f - i`. -/
def repetitionFdd : Ofdm.Cp → Nat → List (Nat × Nat × Nat)
  | .normal, 0 => [(1, 18, 3), (1, 19, 0), (1, 19, 4), (0, 0, 4)]
  | .normal, 1 => [(1, 18, 4), (1, 19, 1), (1, 19, 5), (0, 1, 4)]
  | .normal, 2 => [(1, 18, 5), (1, 19, 2), (1, 19, 6), (0, 1, 5)]
  | .normal, 3 => [(1, 18, 6), (1, 19, 3), (0, 0, 3), (0, 1, 6)]
  | .extended, 0 => [(1, 18, 3), (1, 19, 0), (1, 19, 5)]
  | .extended, 1 => [(1, 18, 4), (1, 19, 1), (0, 0, 3)]
  | .extended, 2 => [(1, 18, 5), (1, 19, 2), (0, 1, 4)]
  | .extended, 3 => [(1, 19, 3), (1, 19, 4), (0, 1, 5)]
  | _, _ => []

/-- Table 6.6.4-2: repetitions for frame structure type 2, as `(slot n_s', symbol l')` of the same
frame. -/
def repetitionTdd : Ofdm.Cp → Nat → List (Nat × Nat)
  | .normal, 0 => [(0, 3), (1, 4), (10, 3), (11, 0), (11, 4)]
  | .normal, 1 => [(0, 4), (1, 5), (10, 4), (11, 1), (11, 5)]
  | .normal, 2 => [(0, 5), (10, 5), (11, 2)]
  | .normal, 3 => [(0, 6), (10, 6), (11, 3)]
  | .extended, 0 => [(0, 3), (10, 3), (11, 0)]
  | .extended, 1 => [(0, 4), (10, 4), (11, 1)]
  | .extended, 2 => [(0, 5), (10, 5), (11, 2)]
  | .extended, 3 => [(1, 4), (11, 3), (11, 4)]
  | _, _ => []

/-- No element of the FDD table is the destination of two core symbols, and none is a core symbol
itself (slot 1 of subframe 0 of the same frame, symbols 0 to 3). -/
theorem repetitionFdd_distinct (cp : Ofdm.Cp) :
    ((List.range 4).flatMap (repetitionFdd cp)).Nodup ∧
      ∀ t ∈ (List.range 4).flatMap (repetitionFdd cp), ¬(t.1 = 0 ∧ t.2.1 = 1 ∧ t.2.2 < 4) := by
  cases cp <;> decide

theorem repetitionTdd_distinct (cp : Ofdm.Cp) :
    ((List.range 4).flatMap (repetitionTdd cp)).Nodup ∧
      ∀ t ∈ (List.range 4).flatMap (repetitionTdd cp), ¬(t.1 = 1 ∧ t.2 < 4) := by
  cases cp <;> decide

/-- Repetitions for frame structure type 2 that apply for a bandwidth: none for 6 resource blocks,
and without slots 10 and 11 up to 15 resource blocks. -/
@[req "REQ-36211-6.6.4-008"]
def tddRepetitions (nRb : Nat) (cp : Ofdm.Cp) (l : Nat) : List (Nat × Nat) :=
  if nRb = 6 then []
  else if nRb ≤ 15 then (repetitionTdd cp l).filter fun t => t.1 != 10 && t.1 != 11
  else repetitionTdd cp l

/-- A repeated element is not used when CSI reference signals occupy it, and repeated reference
signals do not use elements already reserved for cell-specific reference signals. -/
@[req "REQ-36211-6.6.4-010" "REQ-36211-6.6.4-011"]
def repeatable (isReferenceSignal csiUsed crsReserved : Bool) : Bool :=
  if isReferenceSignal then !crsReserved else !csiUsed

/-! ## Repetition in the cell acquisition subframe -/

/-- Table 6.6.4.1-1: `(n_s', l')` pairs for the core symbol `l`. -/
def casRepetition : Ofdm.Cp → Nat → List (Nat × Nat)
  | .normal, 0 => [(0, 4)]
  | .normal, 1 => [(1, 4)]
  | .normal, 2 => [(1, 5)]
  | .normal, 3 => [(0, 3), (1, 6)]
  | .extended, 1 => [(0, 3)]
  | .extended, 2 => [(1, 4)]
  | .extended, 3 => [(1, 5)]
  | _, _ => []

/-- The frames of the repetition in the cell acquisition subframe: none up to 6 resource blocks,
`n_f mod 4 = 0` from 25 resource blocks and `n_f mod 8 = 4` in between. -/
@[req "REQ-36211-6.6.4.1-001"]
def casRepetitionFrame (nRb nf : Nat) : Bool :=
  if nRb ≤ 6 then false else if 25 ≤ nRb then nf % 4 == 0 else nf % 8 == 4

/-- The phase `theta` of a repeated element, as a power of `j`:
`e^{j pi c(2k')/2} e^{j pi c(2k'+1)}`. -/
def theta (c : Nat → Nat) (k : Nat) : Nat := (c (2 * k) + 2 * c (2 * k + 1)) % 4

/-- `c_init` of the sequence of the phase, for symbol `l'` of slot `n_s'`. -/
def thetaCinit (nSymb cell ns l : Nat) : Nat :=
  2 ^ 13 * ((cell + 1) * (nSymb * ns + l + 1)) + 2 ^ 4 * cell + (nSymb * ns + l)

/-- The cell acquisition repetitions use neither a core symbol of the same subframe nor one element
twice. -/
@[req "REQ-36211-6.6.4.1-002"]
theorem casRepetition_distinct (cp : Ofdm.Cp) :
    ((List.range 4).flatMap (casRepetition cp)).Nodup ∧
      ∀ t ∈ (List.range 4).flatMap (casRepetition cp), ¬(t.1 = 1 ∧ t.2 < 4) := by
  cases cp <;> decide

/-! ## Number of symbols of the control region -/

/-- The kinds of subframe of Table 6.7-1. -/
inductive SubframeKind
  /-- Subframe 1 or 6 of frame structure type 2, or a type 3 subframe as long as a DwPTS. -/
  | specialOrDwPts
  /-- MBSFN subframe, 15 kHz, one or two cell-specific antenna ports. -/
  | mbsfn2
  /-- MBSFN subframe, 15 kHz, four cell-specific antenna ports. -/
  | mbsfn4
  /-- MBSFN subframe or slot with a narrower spacing. -/
  | mbsfnNarrow
  /-- Non-MBSFN subframe with positioning reference signals (not subframe 6 of type 2). -/
  | prs
  | other
  deriving DecidableEq, Repr

/-- Table 6.7-1: numbers of OFDM symbols the PDCCH may use. -/
def controlSymbols (kind : SubframeKind) (nRb : Nat) : List Nat :=
  match kind with
  | .specialOrDwPts | .mbsfn2 => if 10 < nRb then [1, 2] else [2]
  | .mbsfn4 => [2]
  | .mbsfnNarrow => [0]
  | .prs => if 10 < nRb then [1, 2, 3] else [2, 3]
  | .other => if 10 < nRb then [1, 2, 3] else [2, 3, 4]

/-- Whether the UE may assume a PCFICH: the control region has at least one symbol. -/
@[req "REQ-36211-6.7-001"]
def pcfichAssumed (symbols : Nat) : Bool := decide (0 < symbols)

theorem pcfichAssumed_table (kind : SubframeKind) (nRb : Nat) (h : kind ≠ .mbsfnNarrow) :
    ∀ n ∈ controlSymbols kind nRb, pcfichAssumed n = true := by
  intro n hn
  cases kind <;> simp only [controlSymbols] at hn <;> try exact absurd rfl h
  all_goals
    try split at hn
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> rfl

/-- The 32 bits of the PCFICH scrambled with the sequence of the subframe. -/
@[req "REQ-36211-6.7.1-001"]
def scrambledPcfich (cInit : Nat) (b : List Nat) : List Nat :=
  Scrambling.scramble (Scrambling.gold cInit 32) b

end FiveGLean.TS36211.Pbch
