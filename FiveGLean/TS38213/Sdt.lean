/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 19: small data transmission in inactive state

Configured grant Type 1 PUSCH without a dedicated RRC connection: the association period of
SS/PBCH block indexes to PUSCH occasions (Table 19.1-1), the mapping and the validity of the
occasions.
-/

namespace FiveGLean.TS38213.Sdt

/-! ### Table 19.1-1 -/

/-- Association periods for short configured grant periods (ms). -/
@[req "REQ-38213-19.1-016" "REQ-38213-19.1-017" "REQ-38213-19.1-018" "REQ-38213-19.1-019"]
def assocShort : Nat → Option (List Nat)
  | 5 => some [1, 2, 4, 8, 16, 32, 64, 128]
  | 8 => some [1, 2, 4, 5, 8, 10, 16, 20, 40, 80]
  | 10 => some [1, 2, 4, 8, 16, 32, 64]
  | 16 => some [1, 2, 4, 5, 8, 10, 20, 40]
  | _ => none

/-- Association periods for 20 to 64 ms. -/
@[req "REQ-38213-19.1-020" "REQ-38213-19.1-021" "REQ-38213-19.1-022" "REQ-38213-19.1-023"]
def assocMid : Nat → Option (List Nat)
  | 20 => some [1, 2, 4, 8, 16, 32]
  | 32 => some [1, 2, 4, 5, 10, 20]
  | 40 => some [1, 2, 4, 8, 16]
  | 64 => some [1, 2, 5, 10]
  | _ => none

/-- Association periods for 80 to 640 ms. -/
@[req "REQ-38213-19.1-024" "REQ-38213-19.1-025" "REQ-38213-19.1-026" "REQ-38213-19.1-027"]
def assocLong : Nat → Option (List Nat)
  | 80 => some [1, 2, 4, 8]
  | 128 => some [1, 5]
  | 160 => some [1, 2, 4]
  | 320 => some [1, 2]
  | 640 => some [1]
  | _ => none

/-- Periods longer than 640 ms take an association period of one configured grant period. -/
def longPeriods : List Nat :=
  [1280, 2560, 5120, 10240, 61440, 122880, 307200, 604160, 1208320, 1802240, 3604480]

/-- Table 19.1-1: the association periods of a configured grant period in ms. -/
@[req "REQ-38213-19.1-028" "REQ-38213-19.1-033" "REQ-38213-19.1-034" "REQ-38213-19.1-035"]
def assocPeriods (tCg : Nat) : Option (List Nat) :=
  match assocShort tCg, assocMid tCg, assocLong tCg with
  | some l, _, _ => some l
  | _, some l, _ => some l
  | _, _, some l => some l
  | _, _, _ => if longPeriods.contains tCg then some [1] else none

/-- The rows of Table 19.1-1 for 1280 to 10240 ms. -/
@[req "REQ-38213-19.1-029" "REQ-38213-19.1-030" "REQ-38213-19.1-031" "REQ-38213-19.1-032"]
theorem assocPeriods_1280_to_10240 :
    assocPeriods 1280 = some [1] ∧ assocPeriods 2560 = some [1] ∧
      assocPeriods 5120 = some [1] ∧ assocPeriods 10240 = some [1] := by
  decide

/-- Every period of more than 640 ms has the single association period of one. -/
@[req "REQ-38213-19.1-036" "REQ-38213-19.1-037" "REQ-38213-19.1-038" "REQ-38213-19.1-039"]
theorem assocPeriods_long : ∀ t ∈ longPeriods, assocPeriods t = some [1] := by decide

#guard [5, 8, 10, 16, 20, 32, 40, 64, 80, 128, 160, 320, 640].all fun t =>
  ((assocPeriods t).getD []).all fun k => t * k ≤ 640

/-- The smallest association period, in configured grant periods, that maps every SS/PBCH
block index at least once: `ssbPerOccasion` indexes per valid occasion and DM-RS resource,
`resources` of them in each period. -/
@[req "REQ-38213-19.1-009"]
def assocPeriod (allowed : List Nat) (resources ssbPerOccasion nSsb : Nat) : Option Nat :=
  allowed.find? fun k => decide (nSsb ≤ k * resources * ssbPerOccasion)

theorem assocPeriod_enough (a : List Nat) (r n s k : Nat) (h : assocPeriod a r n s = some k) :
    s ≤ k * r * n := by
  have := List.find?_some h
  simpa using this

/-! ### Mapping and validity -/

/-- Only full mapping cycles are used: the leftover resources are not mapped. -/
@[req "REQ-38213-19.1-011"]
def mappedResources (available nSsbIndexes : Nat) (ssbPerResource : Nat) : Nat :=
  (available * ssbPerResource / nSsbIndexes * nSsbIndexes + ssbPerResource - 1) / ssbPerResource

theorem mappedResources_le (a n p : Nat) (hp : 0 < p) : mappedResources a n p ≤ a := by
  unfold mappedResources
  have h : a * p / n * n ≤ a * p := Nat.div_mul_le_self _ _
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_eq_add_one]
  have : (a + 1) * p = a * p + p := Nat.succ_mul a p
  omega

/-- DM-RS resources of an occasion come first, then the periods: resource `d` of period `p`
with `R` resources per occasion is number `p R + d`. -/
@[req "REQ-38213-19.1-042"]
def resourceNumber (period dmrs perOccasion : Nat) : Nat := period * perOccasion + dmrs

theorem resourceNumber_inj (p d p' d' r : Nat) (hd : d < r) (hd' : d' < r)
    (h : resourceNumber p d r = resourceNumber p' d' r) : p = p' ∧ d = d' := by
  unfold resourceNumber at h
  have hr : 0 < r := by omega
  have h1 := congrArg (· / r) h
  have h2 := congrArg (· % r) h
  simp only [Nat.mul_comm _ r, Nat.mul_add_div hr, Nat.mul_add_mod, Nat.div_eq_of_lt hd,
    Nat.div_eq_of_lt hd', Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd', Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- All repetitions map to the same SS/PBCH block, and are valid only all together. -/
@[req "REQ-38213-19.1-008"]
def repetitionsValid (valid : List Bool) : Bool := valid.all id

/-- Validity in unpaired spectrum: without TDD configuration the occasion does not precede an
SS/PBCH block of the slot and starts at least `N_gap` symbols after its last symbol; with it the
occasion is in UL symbols, or starts at least `N_gap` symbols after the last DL and SS/PBCH
symbols. Symbol indices `lastDl` and `s.2` are of the last symbol. -/
@[req "REQ-38213-19.1-047" "REQ-38213-19.1-048" "REQ-38213-19.1-051" "REQ-38213-21.1-022"]
def validNoTddOrTdd (tddConfigured withinUl : Bool) (start nGap : Nat)
    (ssbInSlot : List (Nat × Nat)) (lastDl : Option Nat) : Bool :=
  if tddConfigured then
    withinUl || ((lastDl.map fun d => decide (d + nGap < start)).getD true &&
      ssbInSlot.all fun s => decide (s.2 + nGap < start))
  else
    ssbInSlot.all fun s => decide (s.2 + nGap < start)

/-- A PUSCH occasion also may not overlap a valid PRACH occasion. -/
@[req "REQ-38213-19.1-044" "REQ-38213-19.1-050"]
def occasionValid (overlapsPrach tddValid : Bool) : Bool := !overlapsPrach && tddValid

/-- The initial transmission of the transport block uses redundancy version 0 without
`repK-RV`. -/
@[req "REQ-38213-19.1-056"]
def redundancyVersion (configured : Option Nat) : Nat := configured.getD 0

end FiveGLean.TS38213.Sdt
