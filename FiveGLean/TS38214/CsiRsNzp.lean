/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.2.3.1: NZP CSI-RS resource sets

Ranges of the power offsets, `trs-Info`, and the slot offsets of resources that are aggregated
or measured jointly.
-/

namespace FiveGLean.TS38214.CsiRsNzp

/-! ### Parameters -/

/-- `powerControlOffset`, the assumed PDSCH to CSI-RS EPRE ratio: -8 to 15 dB in 1 dB steps. -/
@[req "REQ-38214-5.2.2.3.1-013"]
def powerControlOffsetValid (db : Int) : Bool := decide (-8 ≤ db ∧ db ≤ 15)

/-- The report quantities that allow `trs-Info` on a set linked to a report setting. -/
inductive Quantity where
  | tdcp | cjtcDd | cjtcF | cjtcDdF | noReport | other
  deriving DecidableEq, Repr

/-- `trs-Info` needs every linked report setting, if any, to be `tdcp`, a delay or frequency
calibration report, or `none`. -/
@[req "REQ-38214-5.2.2.3.1-021"]
def trsInfoAllowed (linked : List Quantity) : Bool := linked.all (· != .other)

theorem trsInfoAllowed_unlinked : trsInfoAllowed [] = true := rfl

/-- The resources aggregated by a Release 19 codebook share QCL, `powerControlOffset` and
`powerControlOffsetSS`. -/
@[req "REQ-38214-5.2.2.3.1-024"]
def aggregatedParameters (resources : List (Nat × Int × Int)) : Bool :=
  resources.all fun a => resources.all (a == ·)

theorem aggregatedParameters_eq (l : List (Nat × Int × Int)) (h : aggregatedParameters l = true)
    (a b : Nat × Int × Int) (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb

/-! ### Slot offsets -/

/-- Resources configured within `X ∈ {1, 2}` slots: all in one slot, or in two adjacent
ones. -/
@[req "REQ-38214-5.2.2.3.1-025" "REQ-38214-5.2.2.3.1-026" "REQ-38214-5.2.2.3.1-027"]
def withinSlots (x : Nat) (slots : List Nat) : Bool :=
  decide (1 ≤ x ∧ x ≤ 2) && slots.all fun a => slots.all fun b => decide (a < b + x)

/-- With `X = 1` all resources are in the same slot. -/
theorem withinSlots_one (l : List Nat) (h : withinSlots 1 l = true) (a b : Nat) (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  simp only [withinSlots, Bool.and_eq_true] at h
  have h1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.2 a ha) b hb)
  have h2 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.2 b hb) a ha)
  omega

/-- The slot of an aperiodic resource: the triggering offset of the set, plus the one slot
`additionalOneSlotOffset` of the resource when configured. -/
@[req "REQ-38214-5.2.2.3.1-028"]
def aperiodicSlot (triggeringOffset : Nat) (additionalOne : Bool) : Nat :=
  triggeringOffset + if additionalOne then 1 else 0

/-- Predicted PMI with `K_DOPP ∈ {4, 8, 12}` groups: the `k`-th resource of every group may get
the same additional slot. -/
@[req "REQ-38214-5.2.2.3.1-029"]
def dopplerSlot (triggeringOffset groupOffset : Nat) (additional : List Bool) (k : Nat) : Nat :=
  triggeringOffset + groupOffset + if additional[k]?.getD false then 1 else 0

/-- With `valueOfM` each of the `K_s` resources has 0 to 7 additional slots. -/
@[req "REQ-38214-5.2.2.3.1-030"]
def multiCriSlot (triggeringOffset additional : Nat) : Option Nat :=
  if additional ≤ 7 then some (triggeringOffset + additional) else none

/-- Bandwidth and start of a CSI-RS in its BWP come from `nrofRBs` and `startingRB`. -/
@[req "REQ-38214-5.2.2.3.1-032"]
def resourceBlocks (startingRb nrofRbs : Nat) : List Nat :=
  (List.range nrofRbs).map (startingRb + ·)

theorem length_resourceBlocks (s n : Nat) : (resourceBlocks s n).length = n := by
  simp [resourceBlocks]

/-! ### Tests -/

example : powerControlOffsetValid (-8) = true := by decide
example : withinSlots 2 [4, 5, 4] = true := by decide
example : withinSlots 1 [4, 5] = false := by decide
example : dopplerSlot 2 4 [false, true] 1 = 7 := by decide

end FiveGLean.TS38214.CsiRsNzp
