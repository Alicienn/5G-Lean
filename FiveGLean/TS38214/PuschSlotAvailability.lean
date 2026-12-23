/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.PuschTdra

/-!
# TS 38.214 clause 6.1.2.1: which slots and symbols a PUSCH can use

The symbol-level conditions behind `PuschSlotSymbols.blocked` of `PuschTdra`, the
accounting of dropped slots, the invalid symbols of repetition type B that are not
covered by `invalidSymbol`, and the conditions of directional collision handling.
-/

namespace FiveGLean.TS38214

/-- A slot is not counted for a PUSCH scheduled by a RAR UL grant, or by DCI
format 0_0 scrambled by TC-RNTI, if an allocated symbol (`s` to `s + l - 1`) is
DL in `tdd-UL-DL-ConfigurationCommon` or carries an SS/PBCH block. The dedicated
TDD configuration is not consulted. -/
@[req "REQ-38214-6.1.2.1-082" "REQ-38214-6.1.2.1-084"]
def rarSlotBlocked (dlCommon ssb : Nat → Bool) (s l : Nat) : Bool :=
  (List.range' s l).any fun x => dlCommon x || ssb x

theorem rarSlotBlocked_iff (dlCommon ssb : Nat → Bool) (s l : Nat) :
    rarSlotBlocked dlCommon ssb s l = true ↔
      ∃ x, s ≤ x ∧ x < s + l ∧ (dlCommon x = true ∨ ssb x = true) := by
  simp only [rarSlotBlocked, List.any_eq_true, List.mem_range'_1, Bool.or_eq_true, and_assoc]

/-- Whether the allocation `[start, stop)` of a half duplex UE is too close to an
SS/PBCH block `[first, last)`: it neither starts at least `rxTx` after the last
symbol of the block nor ends at least `txRx` before its first symbol. Times are
in units of `T_c`. -/
@[req "REQ-38214-6.1.2.1-088" "REQ-38214-6.1.2.1-145"]
def tooCloseToSsb (start stop first last rxTx txRx : Nat) : Bool :=
  !(decide (last + rxTx ≤ start) || decide (stop + txRx ≤ first))

/-- An allocation that overlaps the block is always too close. -/
theorem tooCloseToSsb_of_overlap {start stop first last : Nat} (rxTx txRx : Nat)
    (h₁ : start < last) (h₂ : first < stop) :
    tooCloseToSsb start stop first last rxTx txRx = true := by
  simp only [tooCloseToSsb, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- A dropped slot stays counted among the `N · K` slots: the transmitted and the
dropped slots together make up the counted ones. -/
@[req "REQ-38214-6.1.2.1-091"]
theorem puschTransmittedSlots_length (slots : List Nat) (dropped : Nat → Bool) :
    (puschTransmittedSlots slots dropped).length + (slots.filter dropped).length =
      slots.length := by
  unfold puschTransmittedSlots
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    cases h : dropped x <;> simp [h] <;> omega

/-- Every one of the `N · K` slots carries the same start and length. -/
@[req "REQ-38214-6.1.2.1-098" "REQ-38214-6.1.2.1-106" "REQ-38214-6.1.2.1-107"
  "REQ-38214-6.1.2.1-108"]
theorem puschMultiSlot_same_allocation (row : PuschTdRow) (slots : List Nat) :
    (puschMultiSlot row slots).length = slots.length ∧
      ∀ x ∈ puschMultiSlot row slots, x.2 = (row.start, row.length) := by
  refine ⟨by simp [puschMultiSlot], fun x hx => ?_⟩
  simp only [puschMultiSlot, List.mem_map] at hx
  obtain ⟨s, _, rfl⟩ := hx
  rfl

/-- `numberOfInvalidSymbolsForDL-UL-Switching` counts symbols of the reference
subcarrier spacing `μref`; this is the same duration in symbols of spacing
`μ ≥ μref`. -/
@[req "REQ-38214-6.1.2.1-148"]
def switchingSymbols (n muRef mu : Nat) : Nat := n * 2 ^ (mu - muRef)

theorem switchingSymbols_self (n mu : Nat) : switchingSymbols n mu mu = n := by
  simp [switchingSymbols]

/-- Symbols in the idle duration of a semi-static channel occupancy are invalid
for repetition type B. -/
@[req "REQ-38214-6.1.2.1-149"]
theorem invalidSymbol_of_idle (c : InvalidSymbolSources) (applyPattern : Bool) (x : Nat)
    (h : c.idle x = true) : invalidSymbol c applyPattern x = true := by
  simp [invalidSymbol, h]

/-- With the indicator field configured, the pattern is applied exactly when the
field is 1, for DCI formats 0_1 and 0_2 alike. -/
@[req "REQ-38214-6.1.2.1-158" "REQ-38214-6.1.2.1-159" "REQ-38214-6.1.2.1-161"
  "REQ-38214-6.1.2.1-162"]
theorem invalidPatternApplies_field (field : Bool) :
    invalidPatternApplies (some field) = field := rfl

/-- The invalid-symbol rule across serving cells applies to a UE with several
serving cells and `directionalCollisionHandling-r16` enabled, which indicates
`half-DuplexTDD-CA-SameSCS-r16` and monitors DCI format 2_0 on none of them. -/
@[req "REQ-38214-6.1.2.1-164" "REQ-38214-6.1.2.1-166" "REQ-38214-6.1.2.1-167"]
def directionalRuleApplies (severalCellsEnabled halfDuplexCa monitorsDci20 : Bool) : Bool :=
  severalCellsEnabled && halfDuplexCa && !monitorsDci20

theorem directionalRule_not_with_dci20 (a b : Bool) : directionalRuleApplies a b true = false := by
  simp [directionalRuleApplies]

end FiveGLean.TS38214
