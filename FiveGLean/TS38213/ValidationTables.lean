/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchValidation

/-!
# TS 38.213 clause 10.2: Tables 10.2-1 to 10.2-4 as data

The special fields of the activation and release validation, cell by cell, and a proof that
the predicates of `PdcchValidation` enforce the zero cells.
-/

namespace FiveGLean.TS38213.ValidationTables

open Validation

inductive Field | harqProcess | rv | mcs | fdra
  deriving Repr, DecidableEq

/-- DCI format columns of the activation tables. -/
inductive ActFormat | f00_02 | f01 | f10_12_41 | f11_42
  deriving Repr, DecidableEq

/-- DCI format columns of the release tables. -/
inductive RelFormat | uplink | downlink
  deriving Repr, DecidableEq

inductive Requirement
  | allZeros
  | allOnes
  /-- all zeros for the enabled transport block -/
  | enabledTbZeros
  /-- zeros for FDRA type 2 with `μ = 1`, ones otherwise -/
  | zerosForType2Mu1
  /-- zeros for FDRA type 0 or `dynamicSwitch`, ones for type 1 -/
  | byResourceType
  deriving Repr, DecidableEq

/-- Table 10.2-1: single configuration, activation. -/
@[req "REQ-38213-10.2-017" "REQ-38213-10.2-018" "REQ-38213-10.2-019" "REQ-38213-10.2-020"]
def table1 : Field → ActFormat → Option Requirement
  | .harqProcess, _ => some .allZeros
  | .rv, .f01 | .rv, .f11_42 => some .enabledTbZeros
  | .rv, _ => some .allZeros
  | _, _ => none

/-- The HARQ process number row of Table 10.2-1. -/
@[req "REQ-38213-10.2-021" "REQ-38213-10.2-022" "REQ-38213-10.2-023" "REQ-38213-10.2-024"]
theorem table1_harq (f : ActFormat) : table1 .harqProcess f = some .allZeros := rfl

@[req "REQ-38213-10.2-025" "REQ-38213-10.2-026" "REQ-38213-10.2-027"]
theorem table1_harq_uplink :
    table1 .harqProcess .f10_12_41 = some .allZeros ∧
      table1 .harqProcess .f11_42 = some .allZeros := ⟨rfl, rfl⟩

/-- The redundancy version row of Table 10.2-1. -/
@[req "REQ-38213-10.2-028" "REQ-38213-10.2-029" "REQ-38213-10.2-030" "REQ-38213-10.2-031"]
theorem table1_rv :
    table1 .rv .f00_02 = some .allZeros ∧ table1 .rv .f01 = some .enabledTbZeros := ⟨rfl, rfl⟩

@[req "REQ-38213-10.2-032" "REQ-38213-10.2-033"]
theorem table1_rv_dl :
    table1 .rv .f10_12_41 = some .allZeros ∧ table1 .rv .f11_42 = some .enabledTbZeros :=
  ⟨rfl, rfl⟩

/-- Table 10.2-2: single configuration, release. -/
@[req "REQ-38213-10.2-034" "REQ-38213-10.2-035" "REQ-38213-10.2-036" "REQ-38213-10.2-037"]
def table2 : Field → RelFormat → Option Requirement
  | .harqProcess, _ | .rv, _ => some .allZeros
  | .mcs, _ => some .allOnes
  | .fdra, .uplink => some .zerosForType2Mu1
  | .fdra, .downlink => some .byResourceType

@[req "REQ-38213-10.2-038" "REQ-38213-10.2-039" "REQ-38213-10.2-040"]
theorem table2_harq (f : RelFormat) : table2 .harqProcess f = some .allZeros := by
  cases f <;> rfl

@[req "REQ-38213-10.2-041" "REQ-38213-10.2-042" "REQ-38213-10.2-043" "REQ-38213-10.2-044"]
theorem table2_rv (f : RelFormat) : table2 .rv f = some .allZeros := by cases f <;> rfl

@[req "REQ-38213-10.2-045" "REQ-38213-10.2-046" "REQ-38213-10.2-047"]
theorem table2_mcs (f : RelFormat) : table2 .mcs f = some .allOnes := by cases f <;> rfl

@[req "REQ-38213-10.2-048" "REQ-38213-10.2-050"]
theorem table2_fdra_uplink : table2 .fdra .uplink = some .zerosForType2Mu1 := rfl

@[req "REQ-38213-10.2-051" "REQ-38213-10.2-052"]
theorem table2_fdra_downlink : table2 .fdra .downlink = some .byResourceType := rfl

/-- Table 10.2-3: several configurations, activation; no HARQ process number row. -/
@[req "REQ-38213-10.2-053" "REQ-38213-10.2-054" "REQ-38213-10.2-055" "REQ-38213-10.2-056"]
def table3 : Field → ActFormat → Option Requirement
  | .rv, .f01 | .rv, .f11_42 => some .enabledTbZeros
  | .rv, _ => some .allZeros
  | _, _ => none

@[req "REQ-38213-10.2-057" "REQ-38213-10.2-058" "REQ-38213-10.2-059" "REQ-38213-10.2-060"]
theorem table3_rv_only (f : ActFormat) (field : Field) (h : field ≠ .rv) : table3 field f = none := by
  cases field <;> cases f <;> simp_all [table3]

@[req "REQ-38213-10.2-061" "REQ-38213-10.2-062" "REQ-38213-10.2-063"]
theorem table3_rv_cells :
    table3 .rv .f01 = some .enabledTbZeros ∧ table3 .rv .f10_12_41 = some .allZeros ∧
      table3 .rv .f11_42 = some .enabledTbZeros := ⟨rfl, rfl, rfl⟩

/-- Table 10.2-4: several configurations, release; no HARQ process number row. -/
@[req "REQ-38213-10.2-064" "REQ-38213-10.2-065" "REQ-38213-10.2-066" "REQ-38213-10.2-067"]
def table4 : Field → RelFormat → Option Requirement
  | .harqProcess, _ => none
  | f, c => table2 f c

@[req "REQ-38213-10.2-068" "REQ-38213-10.2-069" "REQ-38213-10.2-070"]
theorem table4_rv (c : RelFormat) : table4 .rv c = some .allZeros := by cases c <;> rfl

@[req "REQ-38213-10.2-071" "REQ-38213-10.2-072" "REQ-38213-10.2-073"]
theorem table4_mcs (c : RelFormat) : table4 .mcs c = some .allOnes := by cases c <;> rfl

@[req "REQ-38213-10.2-074" "REQ-38213-10.2-076"]
theorem table4_fdra_uplink : table4 .fdra .uplink = some .zerosForType2Mu1 := rfl

@[req "REQ-38213-10.2-077" "REQ-38213-10.2-078"]
theorem table4_fdra_downlink : table4 .fdra .downlink = some .byResourceType := rfl

/-- The validation predicate of a single configuration enforces the zero rows of
Table 10.2-1. -/
theorem validSingle_zeros (p : Purpose) (t : Fdra) (d : ActivationDci)
    (h : validSingle p t d = true) :
    Validation.allZeros d.harqProcess = true ∧ Validation.allZeros d.rv = true := by
  simp only [validSingle, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2⟩

/-- A release validated by the predicate has an all-ones MCS, as Table 10.2-2 requires. -/
theorem validSingle_release_mcs (t : Fdra) (d : ActivationDci)
    (h : validSingle .release t d = true) : allOnes d.mcs = true := by
  simp only [validSingle, Bool.and_eq_true] at h
  exact h.2.1

/-- The first sentence: activation or release by a PDCCH is validated only under the
conditions of this clause (CS-RNTI, NDI, DFI, single SLIV, applicable timing). -/
@[req "REQ-38213-10.2-001" "REQ-38213-10.2-005"]
theorem validated_single_sliv (p : Purpose) (d : ActivationDci) (h : preconditions p d = true) :
    d.singleSliv = true := by
  simp only [preconditions, Bool.and_eq_true] at h
  exact h.1.2

end FiveGLean.TS38213.ValidationTables
