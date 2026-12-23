/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 16.3: PSFCH resources, cyclic shifts and resource conflicts
-/

namespace FiveGLean.TS38213.Sidelink

/-! ### PSFCH occasions and resources -/

/-- A period of zero disables PSFCH; else slot `k` of the pool has a PSFCH occasion when
`k mod N = 0`. -/
@[req "REQ-38213-16.3.0-003" "REQ-38213-16.3.0-004" "REQ-38213-16.3.0-008"]
def hasPsfchOccasion (period k : Nat) : Bool := period != 0 && k % period == 0

/-- PSFCH goes in the first slot with an occasion at least `gap` slots after the PSSCH slot
`n` of the pool. -/
@[req "REQ-38213-16.3.0-011" "REQ-38213-16.3.0-106"]
def psfchSlot (period gap n : Nat) : Option Nat :=
  if period = 0 then none else some ((n + gap + period - 1) / period * period)

theorem psfchSlot_occasion (period gap n s : Nat) (h : psfchSlot period gap n = some s) :
    hasPsfchOccasion period s = true ∧ n + gap ≤ s := by
  unfold psfchSlot at h
  by_cases hp : period = 0
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h
    injection h with h
    subst h
    have hm := Nat.div_add_mod (n + gap + period - 1) period
    have hlt := Nat.mod_lt (n + gap + period - 1) (Nat.pos_of_ne_zero hp)
    rw [Nat.mul_comm] at hm
    refine ⟨?_, by omega⟩
    simp [hasPsfchOccasion, hp, Nat.mul_mod_left]

/-- `M_subch,slot`: the PRBs of the set split over sub-channels and PSSCH slots. -/
@[req "REQ-38213-16.3.0-017" "REQ-38213-16.3.0-018"]
def mSubchSlot (mSet nSubch nPssch : Nat) : Nat := mSet / (nSubch * nPssch)

/-- The first PRB of PSSCH slot `i` and sub-channel `j`: `(i + j N) M_subch,slot`. -/
@[req "REQ-38213-16.3.0-021" "REQ-38213-16.3.0-029" "REQ-38213-16.3.0-030" "REQ-38213-16.3.0-040"]
def firstPrb (i j nPssch m : Nat) : Nat := (i + j * nPssch) * m

/-- Different `(i, j)` pairs get disjoint PRB ranges. -/
theorem prbRange_disjoint (i j i' j' n m : Nat) (h : i + j * n ≠ i' + j' * n) :
    ¬∃ p, firstPrb i j n m ≤ p ∧ p < firstPrb i j n m + m ∧
      firstPrb i' j' n m ≤ p ∧ p < firstPrb i' j' n m + m := by
  rintro ⟨p, h1, h2, h3, h4⟩
  unfold firstPrb at h1 h2 h3 h4
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (i + j * n + 1) * m ≤ (i' + j' * n) * m := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · have : (i' + j' * n + 1) * m ≤ (i + j * n) * m := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- `N_type` is 1 for `startSubCH` and the number of sub-channels for `allocSubCH`. -/
@[req "REQ-38213-16.3.0-044" "REQ-38213-16.3.0-045" "REQ-38213-16.3.0-049" "REQ-38213-16.3.0-050"]
def nType (allocSubCh : Bool) (nSubchPssch : Nat) : Nat := if allocSubCh then nSubchPssch else 1

/-- `R = N_type · M · N_CS` PSFCH resources, indexed PRB first and then cyclic shift pair. -/
@[req "REQ-38213-16.3.0-043" "REQ-38213-16.3.0-047" "REQ-38213-16.3.0-048" "REQ-38213-16.3.0-053"]
def nResources (nType m nCs : Nat) : Nat := nType * m * nCs

/-- Index of a resource: `(P_ID + M_ID) mod R`. `M_ID` is the receiver identity for cast type
`01`, else 0, and 0 for conflict information. -/
@[req "REQ-38213-16.3.0-055" "REQ-38213-16.3.0-056" "REQ-38213-16.3.0-057"]
def resourceIndex (pId mId r : Nat) : Nat := (pId + mId) % r

theorem resourceIndex_lt (p m r : Nat) (h : 0 < r) : resourceIndex p m r < r := Nat.mod_lt _ h

/-- The PRB and cyclic shift pair of a resource index, PRBs first. -/
def prbAndPair (index prbs : Nat) : Nat × Nat := (index % prbs, index / prbs)

theorem prbAndPair_lt (idx prbs nCs : Nat) (h : idx < prbs * nCs) :
    (prbAndPair idx prbs).1 < prbs ∧ (prbAndPair idx prbs).2 < nCs := by
  have hp : 0 < prbs := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  refine ⟨Nat.mod_lt _ hp, ?_⟩
  exact Nat.div_lt_of_lt_mul h

/-- The second PSFCH symbol: `start + length − 2`, with `start` chosen as `sl-StartingSymbolFirst`
when configured with the second one. -/
@[req "REQ-38213-16.3.0-042"]
def psfchSymbol (start length : Nat) : Nat := start + length - 2

/-! ### Cyclic shifts (Tables 16.3-1 to 16.3-4) -/

/-- Table 16.3-1: `m_0` of cyclic shift pair `index` for `N_CS^PSFCH` pairs. -/
@[req "REQ-38213-16.3.0-059" "REQ-38213-16.3.0-060"]
def m0 (nCs index : Nat) : Option Nat :=
  let l := match nCs with
    | 1 => [0]
    | 2 => [0, 3]
    | 3 => [0, 2, 4]
    | 6 => [0, 1, 2, 3, 4, 5]
    | _ => []
  l[index]?

theorem m0_lt_six (n i v : Nat) (h : m0 n i = some v) : v < 6 := by
  unfold m0 at h
  have hmem := List.mem_of_getElem? h
  split at hmem <;> simp at hmem <;> omega

/-- Table 16.3-2: ACK or NACK reporting; `m_cs` is 0 for NACK and 6 for ACK. -/
@[req "REQ-38213-16.3.0-073" "REQ-38213-16.3.0-074"]
def mCsAckNack (ack : Bool) : Nat := if ack then 6 else 0

/-- Table 16.3-3: NACK only reporting; an ACK sends nothing. -/
@[req "REQ-38213-16.3.0-076" "REQ-38213-16.3.0-077"]
def mCsNackOnly (ack : Bool) : Option Nat := if ack then none else some 0

/-- Table 16.3-4: conflict information uses shift 0. -/
@[req "REQ-38213-16.3.0-078" "REQ-38213-16.3.0-079" "REQ-38213-16.3.0-080"]
def mCsConflict : Nat := 0

/-! ### Resource conflict (inter-UE coordination) -/

/-- RSRP threshold condition: a conflict when the RSRP of the other UE is above the threshold
of the priority pair. -/
@[req "REQ-38213-16.3.0-098" "REQ-38213-16.3.0-099" "REQ-38213-16.3.0-100"]
def conflictByThreshold (otherRsrp threshold : Int) : Bool := decide (threshold < otherRsrp)

/-- Difference condition: the other RSRP exceeds the intended one by more than the delta. -/
@[req "REQ-38213-16.3.0-101" "REQ-38213-16.3.0-102" "REQ-38213-16.3.0-103"]
def conflictByDelta (other intended delta : Int) : Bool := decide (intended + delta < other)

/-- With a non negative delta at most one of the two UEs is in conflict with the other. -/
theorem conflictByDelta_asymm (a b d : Int) (hd : 0 ≤ d) (h : conflictByDelta a b d = true) :
    conflictByDelta b a d = false := by
  unfold conflictByDelta at h ⊢
  rw [decide_eq_true_eq] at h
  exact decide_eq_false (by omega)

/-- The UE that gets the conflict information: the second one when its priority value is
larger, either when equal. -/
@[req "REQ-38213-16.3.0-095" "REQ-38213-16.3.0-096"]
def conflictTargets (p1 p2 : Nat) : List Nat :=
  if p2 < p1 then [2] else if p2 = p1 then [2, 3] else []

/-- A conflict PSFCH is sent only when the slot is at least `T3` slots before the conflicting
resource. -/
@[req "REQ-38213-16.3.0-107" "REQ-38213-16.3.0-112"]
def conflictTimely (psfch resource t3 : Nat) : Bool := decide (psfch + t3 ≤ resource)

end FiveGLean.TS38213.Sidelink
