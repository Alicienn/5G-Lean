/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Ofdm
import FiveGLean.TS36211.Pbch

/-!
# TS 36.211: primary and secondary synchronization signals (clauses 6.11.1 and 6.11.2)

Sequences as phases or signs, and their position in the frame.
-/

namespace FiveGLean.TS36211.Sync

open FiveGLean.Spec

/-! ## Cell identity -/

/-- The physical-layer cell identity from the group `N1 < 168` and the identity in the group
`N2 < 3`. -/
def cellId (n1 n2 : Nat) : Nat := 3 * n1 + n2

/-- The 504 cell identities are each given by exactly one pair. -/
theorem cellId_unique {a b c d : Nat} (hb : b < 3) (hd : d < 3) (h : cellId a b = cellId c d) :
    a = c ∧ b = d := by
  unfold cellId at h
  omega

theorem cellId_surjective (n : Nat) (h : n < 504) :
    ∃ n1 < 168, ∃ n2 < 3, cellId n1 n2 = n :=
  ⟨n / 3, by omega, n % 3, Nat.mod_lt _ (by decide), by unfold cellId; omega⟩

/-! ## Primary synchronization signal -/

/-- Table 6.11.1.1-1: root index per identity in the group. -/
def pssRoot : Nat → Option Nat
  | 0 => some 25
  | 1 => some 29
  | 2 => some 34
  | _ => none

/-- Phase of element `n < 62` of the primary synchronization signal, in units of `pi / 63`:
`d_u(n) = exp(-j pi u n (n+1) / 63)` for `n < 31` and `exp(-j pi u (n+1) (n+2) / 63)` after. -/
def pssPhase (u n : Nat) : Nat :=
  let m := if n < 31 then n else n + 1
  (126 - u * (m * (m + 1)) % 126) % 126

/-- The sequence is symmetric: elements `n` and `61 - n` are equal. -/
theorem pss_symmetric : ∀ u ∈ [25, 29, 34], ∀ n < 62, pssPhase u n = pssPhase u (61 - n) := by
  decide

/-- The sequences of roots 29 and 34 are complex conjugates of each other. -/
theorem pss_conjugate : ∀ n < 62, (pssPhase 29 n + pssPhase 34 n) % 126 = 0 := by
  decide

/-! ## Secondary synchronization signal -/

/-- A binary m-sequence of length 31: `x(i+5) = sum of x(i+t), t in taps, mod 2`, from
`x = 0, 0, 0, 0, 1`. -/
def mSequence (taps : List Nat) : List Nat :=
  (List.range 26).foldl (fun x i => x ++ [(taps.map fun t => x.getD (i + t) 0).sum % 2])
    [0, 0, 0, 0, 1]

/-- `1 - 2 x(i)`. -/
def signs (x : List Nat) : List Int := x.map fun b => 1 - 2 * Int.ofNat b

def sTilde : List Int := signs (mSequence [2, 0])
def cTilde : List Int := signs (mSequence [3, 0])
def zTilde : List Int := signs (mSequence [4, 2, 1, 0])

/-- Cyclic shift of a sequence of 31 signs. -/
def shift (s : List Int) (m n : Nat) : Int := s.getD ((n + m) % 31) 0

/-- The indices `(m0, m1)` of a cell identity group. -/
def indices (n1 : Nat) : Nat × Nat :=
  let q' := n1 / 30
  let q := (n1 + q' * (q' + 1) / 2) / 30
  let m' := n1 + q * (q + 1) / 2
  (m' % 31, (m' % 31 + m' / 31 + 1) % 31)

/-- Some rows of Table 6.11.2.1-1. -/
theorem indices_table :
    [0, 29, 30, 87, 114, 140, 165, 167].map indices =
      [(0, 1), (29, 30), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (2, 9)] := by
  decide

/-- The 168 groups have different index pairs, with `m0 < m1 <= m0 + 7`: the pair and its swap
never coincide. -/
theorem indices_distinct :
    ((List.range 168).map indices).Nodup ∧
      ∀ n1 < 168, (indices n1).1 < (indices n1).2 ∧ (indices n1).2 ≤ (indices n1).1 + 7 := by
  decide +kernel

/-- Element `2n` or `2n+1` of the secondary signal, `secondHalf` for subframes 5 to 9. -/
def sss (n1 n2 : Nat) (secondHalf : Bool) (i : Nat) : Int :=
  let (m0, m1) := indices n1
  let (a, b) := if secondHalf then (m1, m0) else (m0, m1)
  let n := i / 2
  if i % 2 = 0 then shift sTilde a n * shift cTilde n2 n
  else shift sTilde b n * shift cTilde (n2 + 3) n * shift zTilde (a % 8) n

/-- Different shifts of the m-sequence are different sequences, so the two halves of a frame are
told apart. -/
theorem shifts_distinct : ∀ a < 31, ∀ b < 31,
    (∀ n < 31, shift sTilde a n = shift sTilde b n) → a = b := by
  decide +kernel

/-! ## Position in the frame -/

/-- Frame structure types, with the MBMS-dedicated cell treated apart. -/
inductive Frame
  | fdd
  | tdd
  | laa
  | mbms
  deriving DecidableEq, Repr

/-- Subcarrier of element `n` of a synchronization signal, `n = 0 .. 61`; `n = -5 .. -1` and
`62 .. 66` are reserved. -/
@[req "REQ-36211-6.11.1.2-003" "REQ-36211-6.11.2.2-003"]
def subcarrier (nRb : Nat) (n : Int) : Int := n - 31 + 6 * (nRb : Int)

/-- The signal and its reserved elements fill the six central resource blocks, those of the
PBCH. -/
theorem sync_band (nRb k : Nat) (h : k < 72) (hn : 6 ≤ nRb) :
    ∃ n : Int, -5 ≤ n ∧ n ≤ 66 ∧ subcarrier nRb n = (Pbch.carrierIndex nRb k : Int) := by
  refine ⟨(k : Int) - 5, by omega, by omega, ?_⟩
  unfold subcarrier Pbch.carrierIndex
  omega

/-- Slot and symbol positions of the primary synchronization signal in a frame, with `nSymb`
symbols per slot. -/
@[req "REQ-36211-6.11.1.2-004" "REQ-36211-6.11.1.2-005" "REQ-36211-6.11.1.2-006"
  "REQ-36211-6.11.1.2-009"]
def pssPositions (f : Frame) (nSymb nf : Nat) : List (Nat × Nat) :=
  match f with
  | .fdd | .laa => [(0, nSymb - 1), (10, nSymb - 1)]
  | .tdd => [(2, 2), (12, 2)]
  | .mbms => if nf % 4 = 0 then [(0, nSymb - 1)] else []

/-- Slot and symbol positions of the secondary synchronization signal. -/
def sssPositions (f : Frame) (nSymb nf : Nat) : List (Nat × Nat) :=
  match f with
  | .fdd | .laa => [(0, nSymb - 2), (10, nSymb - 2)]
  | .tdd => [(1, nSymb - 1), (11, nSymb - 1)]
  | .mbms => if nf % 4 = 0 then [(0, nSymb - 2)] else []

/-- With frame structure type 3 the signal is sent only in a non-empty subframe with at least 12
transmitted symbols; as part of a discovery signal, in the last symbol of the first slot of the
occasion. -/
@[req "REQ-36211-6.11.1.2-007" "REQ-36211-6.11.1.2-008"]
def laaTransmit (nonEmpty : Bool) (symbolsSent : Nat) : Bool :=
  nonEmpty && decide (12 ≤ symbolsSent)

/-- The MBMS-dedicated cell transmits in slot 0 of frames with `n_f mod 4 = 0` only, and with CAS
muting only in the first `4 K_CAS` frames of each period of `16 N_CAS` frames. -/
@[req "REQ-36211-6.11.1.2-010" "REQ-36211-6.11.1.2-011" "REQ-36211-6.11.2.2-002"]
def mbmsTransmit (muting : Option (Nat × Nat)) (nf : Nat) : Bool :=
  nf % 4 == 0 && (match muting with | none => true | some (n, k) => Pbch.casTransmits n k nf)

/-- The secondary signal uses the antenna port of the primary one. -/
@[req "REQ-36211-6.11.2.2-001"]
def sssPort (pssPort : Nat) : Nat := pssPort

/-- Symbol number in the frame of a `(slot, symbol)` position. -/
def symbolIndex (nSymb : Nat) (p : Nat × Nat) : Nat := p.1 * nSymb + p.2

/-- The distance between the two signals tells the frame structure: the secondary signal is one
symbol before the primary one with type 1, three symbols before with type 2. -/
theorem sss_pss_distance (nSymb nf : Nat) (h : nSymb = 7 ∨ nSymb = 6) :
    (sssPositions .fdd nSymb nf).map (fun p => symbolIndex nSymb p + 1) =
        (pssPositions .fdd nSymb nf).map (symbolIndex nSymb) ∧
      (sssPositions .tdd nSymb nf).map (fun p => symbolIndex nSymb p + 3) =
        (pssPositions .tdd nSymb nf).map (symbolIndex nSymb) := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

end FiveGLean.TS36211.Sync
