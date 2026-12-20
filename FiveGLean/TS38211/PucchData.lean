/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 PUCCH formats 2 to 4: scrambling and block-wise spreading (clauses 6.3.2.5, 6.3.2.6)

Transcribed from the converted text: the scrambling pseudo-code with UCI placeholder bits
(`y`), the modulation symbol count, the `M_RB` constraint and the block-wise spreading index
`⌊k N_SF / M_sc⌋` with the data index `l M_sc / N_SF + k mod (M_sc / N_SF)`.
-/

namespace FiveGLean.TS38211.PucchData

/-- Tag value of a UCI placeholder bit; any value outside `{0, 1}` works for the model. -/
def placeholder : Nat := 2

/-- Scrambling with placeholders: a placeholder repeats the previous scrambled bit, other
bits are XORed with `c(i)`. `c` is the scrambling sequence. -/
def scramble (c : List Nat) (b : List Nat) : List Nat :=
  let step (st : List Nat × Nat) (ic : Nat × Nat) : List Nat × Nat :=
    let v := if ic.1 = placeholder then st.2 else (ic.1 + ic.2) % 2
    (st.1 ++ [v], v)
  (((b.zip c).foldl step ([], 0))).1

theorem scramble_nil (c : List Nat) : scramble c [] = [] := by simp [scramble]

example : scramble [1, 0, 1, 0] [0, 2, 1, 2] = [1, 1, 0, 0] := by decide

/-- A placeholder takes the scrambled bit before it. -/
example : scramble [1, 1, 1] [1, 2, 2] = [0, 0, 0] := by decide

/-- Number of QPSK symbols (pi/2-BPSK: one symbol per bit). -/
def msymb (mbit : Nat) (bpsk : Bool) : Nat := if bpsk then mbit else mbit / 2

/-- `M_RB = 2^a 3^b 5^c` (non-interlaced formats 3 and 4). -/
def mrbValid (m : Nat) : Bool :=
  let rec strip (n p fuel : Nat) : Nat :=
    match fuel with
    | 0 => n
    | f + 1 => if p > 1 ∧ n % p = 0 then strip (n / p) p f else n
  0 < m && strip (strip (strip m 2 64) 3 64) 5 64 == 1

example : (List.range 17).filter (fun m => mrbValid m) =
    [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16] := by decide

/-- Interlaced PUCCH format 3: `M_RB = 10` with one interlace, `20` with two. -/
def mrbInterlaced (n : Nat) : Nat := if n = 1 then 10 else 20

/-- Index of the spreading weight `w_n(⌊k N_SF / M_sc⌋)` used for subcarrier `k`. -/
def spreadIndex (k nsf msc : Nat) : Nat := k * nsf / msc

/-- Index of the data symbol `d(l M_sc / N_SF + k mod (M_sc / N_SF))` placed on `k` in
block `l`. -/
def dataIndex (l k nsf msc : Nat) : Nat := l * (msc / nsf) + k % (msc / nsf)

theorem spreadIndex_lt (k nsf msc : Nat) (h : k < msc) (hm : 0 < msc) :
    spreadIndex k nsf msc < nsf ∨ nsf = 0 := by
  by_cases hn : nsf = 0
  · exact Or.inr hn
  · left
    unfold spreadIndex
    exact (Nat.div_lt_iff_lt_mul hm).2 (by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hn))

/-- For `M_sc = 24`, `N_SF = 2` the first half uses weight 0 and the second half weight 1. -/
example : (List.range 24).map (fun k => spreadIndex k 2 24) =
    List.replicate 12 0 ++ List.replicate 12 1 := by decide

end FiveGLean.TS38211.PucchData
