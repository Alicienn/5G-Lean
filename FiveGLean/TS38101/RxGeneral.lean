/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# TS 38.101-1 clauses 7.1 to 7.3.3: receiver general rules and antenna ports

Which receive antenna ports are verified, how the reference sensitivity changes
with the number of ports, and how it is relaxed for band combinations. Levels and
relaxations are in tenths of dB or dBm.
-/

namespace FiveGLean.TS38101

/-! ## General rules (clause 7.1) -/

/-- A UE with an integral antenna: conducted levels correspond to radiated ones
with an antenna gain of 0 dBi. -/
@[req "REQ-38101-1-7.1-001"]
def integralAntennaLevel (incident : Db) : Db := incident + 0

/-- With several receive antenna ports the same interfering signal is applied to
each of them. -/
@[req "REQ-38101-1-7.1-002"]
def interfererPerPort {α : Type} (interferer : α) (ports : Nat) : List α :=
  List.replicate ports interferer

/-- The test signal of each antenna connector is at the level its clause
defines, the same on every port. -/
@[req "REQ-38101-1-7.1-003"]
def portSignalLevel (clauseLevel : Db) (ports : Nat) : List Db :=
  interfererPerPort clauseLevel ports

theorem interfererPerPort_identical {α : Type} (x y : α) (n : Nat)
    (h : y ∈ interfererPerPort x n) : y = x := List.eq_of_mem_replicate h

/-- The receiver requirements that apply to a band: those of band n41 for band
n90. -/
@[req "REQ-38101-1-7.1-004"]
def rxRequirementBand (band : Nat) : Nat := if band = 90 then 41 else band

theorem rxRequirementBand_idem (b : Nat) :
    rxRequirementBand (rxRequirementBand b) = rxRequirementBand b := by
  unfold rxRequirementBand
  split <;> simp_all

/-- Receiver requirements other than reference sensitivity are verified with the
signalling value `NS_01`. -/
@[req "REQ-38101-1-7.1-005"]
def rxSignallingValue (isReferenceSensitivity : Bool) (tabulated : Option String) : String :=
  if isReferenceSensitivity then tabulated.getD "NS_01" else "NS_01"

/-- The interferer offsets of adjacent channel selectivity, in-band blocking and
narrow band blocking are tested one in-gap interferer at a time. -/
@[req "REQ-38101-1-7.1-006"]
def inGapInterfererTests {α : Type} (interferers : List α) : List (List α) :=
  interferers.map fun i => [i]

theorem inGapInterfererTests_single {α : Type} (l : List α) :
    ∀ t ∈ inGapInterfererTests l, t.length = 1 := by
  intro t ht
  simp only [inGapInterfererTests, List.mem_map] at ht
  obtain ⟨_, _, rfl⟩ := ht
  rfl

/-- A RedCap or eRedCap UE is verified with channel bandwidths up to 20 MHz and
the reference sensitivity of clause 7.3I. -/
@[req "REQ-38101-1-7.1I-001"]
def redCapVerification (bwMHz : Nat) : Bool × String := (decide (bwMHz ≤ 20), "7.3I")

/-- The receiver criterion of LP-WUS: the missed detection ratio is at most 1 %
(in units of 0.01 %). -/
@[req "REQ-38101-1-7.1M-001"]
def lpWusMdrMet (mdrHundredthsOfPercent : Nat) : Bool := decide (mdrHundredthsOfPercent ≤ 100)

/-! ## Antenna ports (clause 7.2) -/

/-- The port counts whose reference sensitivity requirements are verified in a
band where the UE has `equipped` receive ports: two ports always, and the
additional requirements of four, six and eight ports up to the equipped number. -/
@[req "REQ-38101-1-7.2-001" "REQ-38101-1-7.2-002" "REQ-38101-1-7.2-003"
  "REQ-38101-1-7.2-004"]
def refsensPorts (equipped : Nat) : List Nat :=
  [2, 4, 6, 8].filter fun n => decide (n = 2 ∨ n ≤ equipped)

/-- The port count with which the other receiver requirements are verified: the
equipped four, six or eight ports, the smaller counts being skipped. A band of a
combination in which the UE does not support eight ports is verified with four.
Otherwise two ports are used. -/
@[req "REQ-38101-1-7.2-005" "REQ-38101-1-7.2-006" "REQ-38101-1-7.2-007"
  "REQ-38101-1-7.2-008"]
def otherRequirementPorts (equipped : Nat) (noEightPortsInCombination : Bool) : Nat :=
  if equipped = 4 then 4
  else if equipped = 6 then 6
  else if equipped = 8 then (if noEightPortsInCombination then 4 else 8)
  else 2

/-- The port count of the other requirements is one of the verified reference
sensitivity counts. -/
theorem otherRequirementPorts_verified (e : Nat) (b : Bool) :
    otherRequirementPorts e b ∈ refsensPorts e := by
  unfold otherRequirementPorts refsensPorts
  split
  · subst e; decide
  · split
    · subst e; decide
    · split
      · subst e; cases b <;> decide
      · simp

/-- Non-collocated intra-band CA: both the power imbalance requirements of clause
7.10A and the requirements of clauses 7.3 to 7.9 are verified. -/
@[req "REQ-38101-1-7.2-009"]
def nonCollocatedClauses : List String :=
  ["7.10A", "7.3", "7.4", "7.5", "7.6", "7.7", "7.8", "7.9"]

/-! ## Allowances for more antenna ports (clause 7.3.2) -/

/-- Table 7.3.2-2: `ΔR_IB,4R` of a band, for the form factor (`fwa`). Below
1 GHz the value depends on it. -/
def delta4R (fwa : Bool) (band : Nat) : Option Int :=
  if fwa && band ∈ [5, 8, 13, 26, 28, 71, 85, 105] then some (-27)
  else if !fwa && band ∈ [5, 8, 13, 20, 26, 28, 71, 85] then some (-24)
  else if band ∈ [1, 2, 3, 7, 25, 30, 34, 38, 39, 40, 41, 66, 70] then some (-27)
  else if band ∈ [48, 77, 78, 79, 104] then some (-22)
  else none

/-- Table 7.3.2-2a: `ΔR_IB,8R`. -/
def delta8R (band : Nat) : Option Int :=
  if band ∈ [1, 3, 7, 25, 66] then some (-45)
  else if band ∈ [34, 39, 41] then some (-43)
  else if band ∈ [77, 78, 79] then some (-40)
  else none

/-- Table 7.3.2-2aa: `ΔR_IB,6R`, handheld or fixed wireless access. -/
def delta6R (fwa : Bool) (band : Nat) : Option Int :=
  if band = 41 then some (if fwa then -37 else -34)
  else if band ∈ [77, 78, 79, 104] then some (if fwa then -33 else -30)
  else none

/-- Table 7.3.2-2b: `ΔR_XR,2R` of two port XR UEs. -/
def deltaXr2R (band : Nat) : Option Int :=
  if band ∈ [7, 38, 41, 48, 77, 78, 79] then some (-10) else none

/-- A UE with four ports meets the two port reference sensitivity modified by
`ΔR_IB,4R`. -/
@[req "REQ-38101-1-7.3.2-002" "REQ-38101-1-7.3.1-003"]
def refsens4R (fwa : Bool) (band : Nat) (twoPort : Db) : Option Db :=
  (delta4R fwa band).map (twoPort + ·)

/-- The same with eight ports. -/
@[req "REQ-38101-1-7.3.2-003" "REQ-38101-1-7.3.1-005"]
def refsens8R (band : Nat) (twoPort : Db) : Option Db := (delta8R band).map (twoPort + ·)

/-- The same with six ports. -/
@[req "REQ-38101-1-7.3.2-004" "REQ-38101-1-7.3.1-004"]
def refsens6R (fwa : Bool) (band : Nat) (twoPort : Db) : Option Db :=
  (delta6R fwa band).map (twoPort + ·)

/-- Two port XR UEs. -/
@[req "REQ-38101-1-7.3.2-005"]
def refsensXr2R (band : Nat) (twoPort : Db) : Option Db := (deltaXr2R band).map (twoPort + ·)

/-- Every allowance lowers the reference sensitivity level: more ports, or the XR
capability, mean a stricter requirement. -/
theorem port_allowances_negative (band : Nat) (fwa : Bool) (d : Int) :
    (delta4R fwa band = some d ∨ delta8R band = some d ∨ delta6R fwa band = some d ∨
      deltaXr2R band = some d) → d < 0 := by
  rintro (h | h | h | h)
  · unfold delta4R at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      simp_all <;> omega
  · unfold delta8R at h
    split at h <;> (try split at h) <;> (try split at h) <;> simp_all <;> omega
  · unfold delta6R at h
    split at h <;> (try split at h) <;> cases fwa <;> simp_all <;> omega
  · unfold deltaXr2R at h
    split at h <;> simp_all
    omega

/-- Where both exist, eight ports give at least as much gain as four, and six
ports are in between. -/
theorem more_ports_stricter :
    [1, 3, 7, 25, 34, 39, 41, 66, 77, 78, 79].all (fun b =>
      match delta4R true b, delta8R b with
      | some a, some c => decide (c < a)
      | _, _ => false) = true ∧
    [41, 77, 78, 79].all (fun b =>
      match delta4R true b, delta6R true b, delta8R b with
      | some a, some m, some c => decide (c < m ∧ m < a)
      | _, _, _ => false) = true := by
  decide

/-! ## Band combinations (clause 7.3.3) -/

/-- `ΔR_IB,c` of a band that belongs to several supported combinations
(tenths of dB, list of the values of the combinations): below 1 GHz the average
truncated to one decimal, unless a low band uplink has a harmonic relation with a
high band downlink, where the maximum applies; above 1 GHz the maximum. -/
@[req "REQ-38101-1-7.3.3-002" "REQ-38101-1-7.3.3-003" "REQ-38101-1-7.3.3-004"]
def deltaRibBand (atMost1GHz harmonic : Bool) (values : List Nat) : Nat :=
  if atMost1GHz && !harmonic then values.sum / values.length
  else values.max?.getD 0

/-- The reference sensitivity of a band in a combination is raised by
`ΔR_IB,c`. -/
@[req "REQ-38101-1-7.3.3-001"]
def refsensInCombination (refsens : Db) (deltaRib : Nat) : Db := refsens + deltaRib

theorem sum_le_length_mul_max (l : List Nat) (m : Nat) (h : ∀ x ∈ l, x ≤ m) :
    l.sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The average never exceeds the maximum, so the low band rule without a
harmonic relation is never stricter on the UE than the maximum. -/
theorem deltaRibBand_average_le_max (l : List Nat) :
    deltaRibBand true false l ≤ deltaRibBand false false l := by
  simp only [deltaRibBand, Bool.not_false, Bool.and_true, ↓reduceIte,
    Bool.false_eq_true]
  cases hm : l.max? with
  | none =>
    simp [List.max?_eq_none_iff.mp hm]
  | some m =>
    have hs := sum_le_length_mul_max l m fun x hx => (List.max?_eq_some_iff.mp hm).2 x hx
    simp only [Option.getD_some]
    exact Nat.div_le_of_le_mul hs

end FiveGLean.TS38101
