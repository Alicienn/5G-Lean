/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.FallbackDci

/-!
# TS 38.212 clause 7.3.1.5: the multicast and broadcast DCI formats 4_0, 4_1 and 4_2

Field widths of the three formats. Theorems: formats 4_0 and 4_1 have the same size, the one of
format 1_0 in a common search space of a cell without the extra FR2 and shared spectrum fields;
every configuration of format 4_2 within the stated ranges fits the largest `sizeDCI-4-2`.
-/

namespace FiveGLean.TS38212.Multicast

open FiveGLean.TS38212.Fallback (clog fdraBits Cell commonSize10)

/-- The fields of DCI format 4_0 over a common frequency resource of `nRB` resource blocks. -/
@[req "REQ-38212-7.3.1.5.1-006" "REQ-38212-7.3.1.5.1-007" "REQ-38212-7.3.1.5.1-008"
  "REQ-38212-7.3.1.5.1-012"]
def widths40 (nRB : Nat) : List Nat := [fdraBits nRB, 4, 1, 5, 2, 2, 14]

/-- The fields of DCI format 4_1. -/
@[req "REQ-38212-7.3.1.5.2-006" "REQ-38212-7.3.1.5.2-011" "REQ-38212-7.3.1.5.2-014"
  "REQ-38212-7.3.1.5.2-015"]
def widths41 (nRB : Nat) : List Nat := [fdraBits nRB, 4, 1, 5, 1, 2, 4, 2, 3, 3, 3]

theorem size40 (nRB : Nat) : (widths40 nRB).sum = fdraBits nRB + 28 := by
  simp only [widths40, List.sum_cons, List.sum_nil]
  omega

theorem size41 (nRB : Nat) : (widths41 nRB).sum = fdraBits nRB + 28 := by
  simp only [widths41, List.sum_cons, List.sum_nil]
  omega

/-- Both have the size of format 1_0 in a common search space without the extra fields. -/
theorem size4x_eq_common10 (c : Cell) (nRB : Nat) (h : c.wide = false) :
    (widths40 nRB).sum = commonSize10 c nRB ∧ (widths41 nRB).sum = commonSize10 c nRB := by
  rw [size40, size41]
  simp [commonSize10, h]

/-- `resourceAllocation` of `pdsch-ConfigMulticast`. -/
inductive Allocation
  | type0 | type1 | dynamicSwitch
  deriving Repr, DecidableEq

/-- Width of the frequency domain resource assignment of format 4_2. -/
@[req "REQ-38212-7.3.1.5.3-003" "REQ-38212-7.3.1.5.3-004" "REQ-38212-7.3.1.5.3-007"
  "REQ-38212-7.3.1.5.3-008"]
def fdra42 (a : Allocation) (nRB nRBG : Nat) : Nat :=
  match a with
  | .type0 => nRBG
  | .type1 => fdraBits nRB
  | .dynamicSwitch => max (fdraBits nRB) nRBG + 1

/-- With dynamic switching the bits below the MSB hold an allocation of either type. -/
theorem fdra42_dynamic_holds (nRB nRBG : Nat) :
    fdra42 .type0 nRB nRBG < fdra42 .dynamicSwitch nRB nRBG ∧
      fdra42 .type1 nRB nRBG < fdra42 .dynamicSwitch nRB nRBG := by
  simp only [fdra42]
  omega

/-- The configuration that the size of format 4_2 depends on; the counts are entries of the
configured lists. -/
structure Cfg42 where
  alloc : Allocation
  nRB : Nat
  nRBG : Nat
  nTimeDomain : Nat
  vrbInterleaver : Bool
  dynamicBundling : Bool
  rateMatchGroups : Nat
  nZpSets : Nat
  twoCodewords : Bool
  dynamicCodebook : Bool
  nHarqTimings : Nat
  antennaPortBits : Nat
  tciPresent : Bool
  priorityConfigured : Bool
  dciEnabler : Bool

/-- Width of the VRB-to-PRB mapping field. -/
@[req "REQ-38212-7.3.1.5.3-013" "REQ-38212-7.3.1.5.3-014"]
def Cfg42.vrbBits (c : Cfg42) : Nat :=
  if c.alloc ≠ .type0 ∧ c.vrbInterleaver = true then 1 else 0

/-- The fields of format 4_2 in order, before the reserved bits. -/
@[req "REQ-38212-7.3.1.5.3-011" "REQ-38212-7.3.1.5.3-017" "REQ-38212-7.3.1.5.3-029"
  "REQ-38212-7.3.1.5.3-034"]
def Cfg42.widths (c : Cfg42) : List Nat :=
  [fdra42 c.alloc c.nRB c.nRBG, clog c.nTimeDomain, c.vrbBits,
   if c.dynamicBundling then 1 else 0, c.rateMatchGroups, clog (c.nZpSets + 1),
   5, 1, 2] ++ (if c.twoCodewords then [5, 1, 2] else []) ++
  [4, if c.dynamicCodebook then 2 else 0, 3, clog c.nHarqTimings, c.antennaPortBits,
   if c.tciPresent then 3 else 0, 1, if c.priorityConfigured then 1 else 0,
   if c.dciEnabler then 1 else 0]

/-- The ranges stated in the field descriptions: at most 4 bits of time domain assignment, two
rate match groups, two ZP trigger bits, three timing bits and eight antenna port bits, over a
frequency resource of at most 275 resource blocks and 18 resource block groups. -/
def Cfg42.InRange (c : Cfg42) : Prop :=
  c.nRB ≤ 275 ∧ c.nRBG ≤ 18 ∧ clog c.nTimeDomain ≤ 4 ∧ c.rateMatchGroups ≤ 2 ∧
    clog (c.nZpSets + 1) ≤ 2 ∧ clog c.nHarqTimings ≤ 3 ∧ c.antennaPortBits ≤ 8

theorem fdraBits_le_16 (nRB : Nat) (h : nRB ≤ 275) : fdraBits nRB ≤ 16 := by
  have hm : nRB * (nRB + 1) ≤ 275 * 276 := Nat.mul_le_mul h (by omega)
  have : nRB * (nRB + 1) / 2 ≤ 2 ^ 16 := by omega
  unfold fdraBits clog FiveGLean.TS38214.Csi.ceilLog2
  split
  · omega
  · have h2 : nRB * (nRB + 1) / 2 - 1 < 2 ^ 16 := by omega
    have := (Nat.log2_lt (by omega)).2 h2
    omega

/-- The largest configurable size of format 4_2 is 140 bits. -/
@[req "REQ-38212-7.3.1.5.3-044"]
def size42Ok (n : Nat) : Bool := 20 ≤ n && n ≤ 140

/-- Every in-range configuration fits the largest size, the remaining bits being reserved. -/
@[req "REQ-38212-7.3.1.5.3-045"]
theorem size42_le_max (c : Cfg42) (h : c.InRange) : c.widths.sum ≤ 140 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hf : fdra42 c.alloc c.nRB c.nRBG ≤ 19 := by
    have := fdraBits_le_16 c.nRB h1
    cases c.alloc <;> simp only [fdra42] <;> omega
  have hv : c.vrbBits ≤ 1 := by
    unfold Cfg42.vrbBits
    split <;> omega
  have ite_le : ∀ (p : Prop) [Decidable p] (k : Nat), (if p then k else 0) ≤ k := by
    intro p _ k
    split <;> omega
  have b1 := ite_le (c.dynamicBundling = true) 1
  have b2 := ite_le (c.dynamicCodebook = true) 2
  have b3 := ite_le (c.tciPresent = true) 3
  have b4 := ite_le (c.priorityConfigured = true) 1
  have b5 := ite_le (c.dciEnabler = true) 1
  have h2cw : (if c.twoCodewords then [5, 1, 2] else []).sum ≤ 8 := by
    cases c.twoCodewords <;> decide
  unfold Cfg42.widths
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  omega

end FiveGLean.TS38212.Multicast
