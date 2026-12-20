/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 Tables 7.4.5.1.1-1 to 7.4.5.1.1-3: LP-WUS/LPSS OOK binary sequences

On-off keying sequences `r_OOK(0), ..., r_OOK(N_OOK - 1)` indexed by `M_LPSS`, the sequence
length (`lpss-BinarySeqLen`) and the configuration index (`lpss-BinarySeqIndex`).
Transcribed from the converted specification text.
-/

namespace FiveGLean.TS38211.LpssOok

/-- A table row: the two sequences of the two lengths of one configuration. -/
structure Row where
  short : List Nat
  long : List Nat
  deriving DecidableEq, Repr

/-- Table 7.4.5.1.1-1 (`M_LPSS = 1`): lengths 6 and 8. -/
@[req "REQ-38211-7.4.5.1.1-006" "REQ-38211-7.4.5.1.1-007" "REQ-38211-7.4.5.1.1-008" "REQ-38211-7.4.5.1.1-009"]
def t1 : List Row := [
  ⟨[1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 0, 1, 0, 1]⟩,
  ⟨[0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1]⟩,
  ⟨[1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1]⟩,
  ⟨[1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1]⟩]

/-- Table 7.4.5.1.1-2 (`M_LPSS = 2`): lengths 12 and 16. -/
@[req "REQ-38211-7.4.5.1.1-014" "REQ-38211-7.4.5.1.1-015" "REQ-38211-7.4.5.1.1-016" "REQ-38211-7.4.5.1.1-017"]
def t2 : List Row := [
  ⟨[1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1]⟩,
  ⟨[0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1]⟩,
  ⟨[0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1]⟩,
  ⟨[0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1]⟩]

/-- Table 7.4.5.1.1-3 (`M_LPSS = 4`): lengths 16 and 32. -/
@[req "REQ-38211-7.4.5.1.1-022" "REQ-38211-7.4.5.1.1-023" "REQ-38211-7.4.5.1.1-024" "REQ-38211-7.4.5.1.1-025"]
def t3 : List Row := [
  ⟨[0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1]⟩,
  ⟨[0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1]⟩,
  ⟨[1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0]⟩,
  ⟨[1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1]⟩]

/-- Sequence for `M_LPSS`, the length and the configuration index. -/
def seq (mLpss len cfg : Nat) : Option (List Nat) :=
  let t : List Row := if mLpss = 1 then t1 else if mLpss = 2 then t2 else if mLpss = 4 then t3 else []
  (t[cfg]?).bind fun r =>
    if len = r.short.length then some r.short
    else if len = r.long.length then some r.long else none

/-- Every aligned pair of symbols holds exactly one ON symbol. -/
def pairsBalanced : List Nat → Bool
  | a :: b :: rest => (a + b == 1) && pairsBalanced rest
  | [] => true
  | _ => false

theorem all_balanced :
    (t1 ++ t2 ++ t3).all (fun r => pairsBalanced r.short && pairsBalanced r.long) = true := by
  decide

theorem lengths_t1 : t1.all (fun r => r.short.length == 6 && r.long.length == 8) = true := by decide
theorem lengths_t2 : t2.all (fun r => r.short.length == 12 && r.long.length == 16) = true := by decide
theorem lengths_t3 : t3.all (fun r => r.short.length == 16 && r.long.length == 32) = true := by decide

theorem seq_example : seq 1 6 0 = some [1, 0, 1, 0, 1, 0] := by decide
theorem seq_bad_length : seq 1 7 0 = none := by decide

end FiveGLean.TS38211.LpssOok
