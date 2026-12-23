/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.2.2.5: the precoding matrices of each subband

With `R = 1` the PMI has one precoding matrix per subband. With `R = 2` a subband has two, one
per half; the first and the last subband of a BWP may be shortened by the BWP edges, and then
have one matrix when at most half a subband is left.

A subband is described by the list of the numbers of PRBs that each of its matrices covers.
-/

namespace FiveGLean.TS38214.PmiSubbands

/-- A BWP with its subband size `N_PRB^SB`, which is even. -/
structure Bwp where
  start : Nat
  size : Nat
  subbandSize : Nat
  deriving DecidableEq, Repr

/-- PRBs of the BWP in its first subband. -/
def firstPrbs (b : Bwp) : Nat := b.subbandSize - b.start % b.subbandSize

/-- PRBs of the BWP in its last subband, `1 + (start + size - 1) mod N_PRB^SB`. -/
def lastPrbs (b : Bwp) : Nat := 1 + (b.start + b.size - 1) % b.subbandSize

/-- A subband that is neither first nor last: two halves. -/
@[req "REQ-38214-5.2.2.2.5-016"]
def middle (b : Bwp) : List Nat := [b.subbandSize / 2, b.subbandSize / 2]

/-- The first subband: one matrix if the BWP starts in its second half, else one for the rest of
the first half and one for the second half. -/
@[req "REQ-38214-5.2.2.2.5-018" "REQ-38214-5.2.2.2.5-019"]
def first (b : Bwp) : List Nat :=
  if b.subbandSize / 2 ≤ b.start % b.subbandSize then [firstPrbs b]
  else [b.subbandSize / 2 - b.start % b.subbandSize, b.subbandSize / 2]

/-- The last subband: one matrix if the BWP ends in its first half, else one for the first half
and one for the rest. -/
@[req "REQ-38214-5.2.2.2.5-020" "REQ-38214-5.2.2.2.5-021"]
def last (b : Bwp) : List Nat :=
  if lastPrbs b ≤ b.subbandSize / 2 then [lastPrbs b]
  else [b.subbandSize / 2, lastPrbs b - b.subbandSize / 2]

/-- The matrices of a subband, `twoPerSubband` being `R = 2`. -/
@[req "REQ-38214-5.2.2.2.5-014"]
def matrices (b : Bwp) (twoPerSubband isFirst isLast : Bool) (prbs : Nat) : List Nat :=
  if !twoPerSubband then [prbs]
  else if isFirst then first b
  else if isLast then last b
  else middle b

theorem matrices_one (b : Bwp) (f l : Bool) (prbs : Nat) :
    (matrices b false f l prbs).length = 1 := rfl

/-- The matrices of the first subband cover exactly its PRBs. -/
theorem first_sum (b : Bwp) (hn : 0 < b.subbandSize) (he : b.subbandSize % 2 = 0) :
    (first b).sum = firstPrbs b := by
  have := Nat.mod_lt b.start hn
  simp only [first, firstPrbs]
  split
  · simp
  · simp only [List.sum_cons, List.sum_nil]
    omega

/-- The matrices of the last subband cover exactly its PRBs. -/
theorem last_sum (b : Bwp) : (last b).sum = lastPrbs b := by
  simp only [last]
  split
  · simp
  · simp only [List.sum_cons, List.sum_nil]
    omega

theorem middle_sum (b : Bwp) (he : b.subbandSize % 2 = 0) : (middle b).sum = b.subbandSize := by
  simp only [middle, List.sum_cons, List.sum_nil]
  omega

/-- No matrix of the first subband is empty. -/
theorem first_pos (b : Bwp) (hn : 0 < b.subbandSize) (he : b.subbandSize % 2 = 0) :
    ∀ p ∈ first b, 0 < p := by
  have := Nat.mod_lt b.start hn
  intro p hp
  simp only [first, firstPrbs] at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega

/-! ### Tests -/

example : first ⟨3, 100, 8⟩ = [1, 4] := by decide
example : first ⟨4, 100, 8⟩ = [4] := by decide
example : last ⟨0, 13, 8⟩ = [4, 1] := by decide
example : last ⟨0, 12, 8⟩ = [4] := by decide

end FiveGLean.TS38214.PmiSubbands
