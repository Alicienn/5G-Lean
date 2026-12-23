/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SidelinkCodebook

/-!
# TS 38.213 clauses 16.5.1 and 16.5.2.2: cases of the sidelink codebooks on PUCCH and PUSCH

The occasions and bit loops are in `SidelinkCodebook`.
-/

namespace FiveGLean.TS38213.SlCbRules

/-! ### Semi-static codebook cases (clauses 16.5.1, 16.5.1.1) -/

/-- The clause applies with the semi-static codebook. -/
@[req "REQ-38213-16.5.1-001"]
def applies (semiStatic : Bool) : Bool := semiStatic

/-- A Type 1 configured grant together with a Type 2 one, or DCI format 3_0 monitoring. -/
@[req "REQ-38213-16.5.1-002"]
def bothSources (type1 type2 monitors : Bool) : Bool := type1 && (type2 || monitors)

inductive Codebook | onlyOccasion | full
  deriving Repr, DecidableEq

/-- Only one PSFCH occasion (SAI 1, or a configured grant) gives a codebook for it alone, else
the codebooks of clauses 16.5.1.1 and 16.5.1.2. -/
@[req "REQ-38213-16.5.1-005" "REQ-38213-16.5.1-006" "REQ-38213-16.5.1-007"
  "REQ-38213-16.5.1-008"]
def codebookKind (firstSaiOnly grantOnly : Bool) : Codebook :=
  if firstSaiOnly || grantOnly then .onlyOccasion else .full

@[req "REQ-38213-16.5.1-009"]
theorem codebookKind_full : codebookKind false false = .full := rfl

/-- `M_A` is built for a slot `n_U` from the slot timing values `K_1` (of `sl-PSFCH-ToPUCCH`
or of the Type 1 grant), the resource pool bitmap and the PSFCH period. -/
structure Inputs where
  timingValues : List Nat
  poolBitmap : List Bool
  psfchPeriod : Nat

@[req "REQ-38213-16.5.1.1-001" "REQ-38213-16.5.1.1-002" "REQ-38213-16.5.1.1-003"
  "REQ-38213-16.5.1.1-005"]
def inputs (k1 : List Nat) (bitmap : List Bool) (period : Nat) : Inputs := ⟨k1, bitmap, period⟩

/-- `C(K_1)` is the number of timing values and `N_PSFCH` the period. -/
@[req "REQ-38213-16.5.1.1-006" "REQ-38213-16.5.1.1-010" "REQ-38213-16.5.1.1-012"]
def cardinality (i : Inputs) : Nat × Nat := (i.timingValues.length, i.psfchPeriod)

/-- With several candidate PSFCH occasions of one transmission (shared spectrum) a candidate is
placed by its last PSFCH occasion. -/
@[req "REQ-38213-16.5.1.1-035"]
def lastOccasion (occasions : List Nat) : Option Nat := occasions.max?

/-! ### On PUSCH (clauses 16.5.1.2, 16.5.2.2) -/

/-- On a PUSCH without a SAI field: nothing is multiplexed without any DCI format 3_0 or
configured grant occasion for this PUSCH. -/
@[req "REQ-38213-16.5.1.2-001" "REQ-38213-16.5.1.2-002" "REQ-38213-16.5.1.2-003"
  "REQ-38213-16.5.1.2-004"]
def multiplexed (receivedDci configuredGrantBits : Bool) : Bool := receivedDci || configuredGrantBits

/-- Else the codebook of clause 16.5.1.1, restricted to the occasions of a configured grant or
of a DCI with SAI 1 when only these occur. -/
@[req "REQ-38213-16.5.1.2-005" "REQ-38213-16.5.1.2-006" "REQ-38213-16.5.1.2-007"
  "REQ-38213-16.5.1.2-008"]
def restricted (onlyGrant onlyFirstSai : Bool) : Bool := onlyGrant || onlyFirstSai

@[req "REQ-38213-16.5.1.2-009" "REQ-38213-16.5.1.2-015"]
def occasionsKept (restrict : Bool) (all special : List Nat) : List Nat :=
  if restrict then special else all

/-- The dynamic codebook on PUSCH without SAI field: nothing when there is neither a DCI format
3_0 nor a configured grant bit, else the codebook of clause 16.5.2.1. -/
@[req "REQ-38213-16.5.2.2-001" "REQ-38213-16.5.2.2-002" "REQ-38213-16.5.2.2-003"
  "REQ-38213-16.5.2.2-004"]
def dynamicMultiplexed (receivedDci grantBits : Bool) : Bool := receivedDci || grantBits

@[req "REQ-38213-16.5.2.2-005" "REQ-38213-16.5.2.2-006" "REQ-38213-16.5.2.2-012"]
def dynamicBits (bits : List Bool) (multiplex : Bool) : List Bool := if multiplex then bits else []

theorem dynamicBits_none (b : List Bool) : dynamicBits b false = [] := rfl

/-- Table 16.5.2.2-1: the 2 bit UL SAI value is `((X − 1) mod 4) + 1` of the number `X ≥ 1` of
occasions with a DCI format 3_0. -/
@[req "REQ-38213-16.5.2.2-014" "REQ-38213-16.5.2.2-015" "REQ-38213-16.5.2.2-016"
  "REQ-38213-16.5.2.2-017"]
def ulSai (x : Nat) : Nat := Sidelink.saiValue x

@[req "REQ-38213-16.5.2.2-018"]
theorem ulSai_range (x : Nat) : 1 ≤ ulSai x ∧ ulSai x ≤ 4 := by
  simp [ulSai, Sidelink.saiValue]
  omega

end FiveGLean.TS38213.SlCbRules
