/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.3: when Part 2 CSI is omitted on PUSCH with a transport block

The resources that the Part 2 CSI would take are compared with the resources that are left, and
priority levels are dropped, the lowest one first, until it fits. `β = betaNum / betaDen`,
`α = alphaNum / alphaDen`; ceilings are exact.
-/

namespace FiveGLean.TS38214.CsiPart2Omission

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

theorem ceilDiv_mono (a a' b : Nat) (h : a ≤ a') : ceilDiv a b ≤ ceilDiv a' b :=
  Nat.div_le_div_right (by omega)

/-- The parameters of the resource computation of one PUSCH. -/
structure Pusch where
  betaNum : Nat
  betaDen : Nat
  alphaNum : Nat
  alphaDen : Nat
  /-- `Σ M_sc^UCI(l)` over all (or the nominal) symbols. -/
  uciRe : Nat
  /-- `Σ K_r`, the bits of the code blocks. -/
  codeBlockBits : Nat
  /-- `N_s` of TB processing over multiple slots, 1 otherwise. -/
  slots : Nat
  ackRe : Nat
  csi1Re : Nat
  deriving Repr

/-- `⌈(O_CSI-2 + L_CSI-2) · β · ΣM / (ΣK_r / N_s)⌉`. -/
def demand (p : Pusch) (bits : Nat) : Nat :=
  ceilDiv (bits * p.betaNum * p.uciRe * p.slots) (p.betaDen * p.codeBlockBits)

/-- `⌈α · ΣM⌉ - Q'_ACK - Q'_CSI-1`; `Q'_ACK` is the one of CG-UCI or of UTO-UCI. -/
def budget (p : Pusch) : Nat :=
  ceilDiv (p.alphaNum * p.uciRe) p.alphaDen - p.ackRe - p.csi1Re

/-- With repetition type B the budget is also bounded by the resources of the actual
repetition. -/
@[req "REQ-38214-5.2.3-118"]
def budgetTypeB (p : Pusch) (actualRe : Nat) : Nat :=
  min (budget p) (actualRe - p.ackRe - p.csi1Re)

theorem budgetTypeB_le (p : Pusch) (a : Nat) : budgetTypeB p a ≤ budget p := Nat.min_le_left ..

/-- Fewer Part 2 bits never need more resources. -/
theorem demand_mono (p : Pusch) (a b : Nat) (h : a ≤ b) : demand p a ≤ demand p b :=
  ceilDiv_mono _ _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

/-- Drops levels from the end of the list (the lowest priority) until the demand fits. The
list holds the number of bits of each level, highest priority first. -/
def omitLevels (p : Pusch) (limit : Nat) (levels : List Nat) : List Nat :=
  if demand p levels.sum ≤ limit then levels
  else
    match levels with
    | [] => []
    | a :: t => omitLevels p limit (a :: t).dropLast
termination_by levels.length
decreasing_by simp

/-- What is sent is a prefix: only the lowest priority levels are omitted. -/
theorem omitLevels_prefix (p : Pusch) (limit : Nat) (levels : List Nat) :
    omitLevels p limit levels <+: levels := by
  fun_induction omitLevels p limit levels with
  | case1 => exact List.prefix_refl _
  | case2 => exact List.prefix_refl _
  | case3 a t _ ih => exact ih.trans (List.dropLast_prefix _)

/-- What is sent fits, unless everything is omitted. -/
theorem omitLevels_fits (p : Pusch) (limit : Nat) (levels : List Nat) :
    demand p (omitLevels p limit levels).sum ≤ limit ∨ omitLevels p limit levels = [] := by
  fun_induction omitLevels p limit levels with
  | case1 _ h => exact .inl h
  | case2 => exact .inr rfl
  | case3 a t _ ih => exact ih

/-- Nothing is omitted when everything fits. -/
theorem omitLevels_all (p : Pusch) (limit : Nat) (levels : List Nat)
    (h : demand p levels.sum ≤ limit) : omitLevels p limit levels = levels := by
  rw [omitLevels.eq_def]
  simp [h]

/-- `N_s`: that of TB processing over multiple slots when `numberOfSlotsTBoMS` of the indicated
row is present and larger than 1, otherwise 1. -/
def effectiveSlots (p : Pusch) : Option Nat → Pusch
  | some n => if 1 < n then p else { p with slots := 1 }
  | none => { p with slots := 1 }

/-- With a transport block not using repetition type B, Part 2 of `bits` bits is partly omitted
only when its demand exceeds the budget; `tboms` is `numberOfSlotsTBoMS` of the indicated row,
`none` if the table has none. -/
@[req "REQ-38214-5.2.3-110" "REQ-38214-5.2.3-112"]
def part2Omitted (p : Pusch) (tboms : Option Nat) (bits : Nat) : Bool :=
  decide (budget p < demand (effectiveSlots p tboms) bits)

/-- Levels are then omitted one by one, lowest priority first, until the demand is within the
budget. -/
@[req "REQ-38214-5.2.3-111" "REQ-38214-5.2.3-113"]
def omitPart2 (p : Pusch) (tboms : Option Nat) (levels : List Nat) : List Nat :=
  omitLevels (effectiveSlots p tboms) (budget p) levels

/-- With repetition type B, Part 2 is partly omitted only when its demand on the nominal
repetition exceeds the budget that the actual repetition also bounds. -/
@[req "REQ-38214-5.2.3-114"]
def part2OmittedTypeB (p : Pusch) (actualRe bits : Nat) : Bool :=
  decide (budgetTypeB p actualRe < demand { p with slots := 1 } bits)

/-- With repetition type B, levels are omitted one by one until the demand is within that
budget. -/
@[req "REQ-38214-5.2.3-128"]
def omitPart2TypeB (p : Pusch) (actualRe : Nat) (levels : List Nat) : List Nat :=
  omitLevels { p with slots := 1 } (budgetTypeB p actualRe) levels

/-! ### Tests -/

example : demand ⟨2, 1, 1, 1, 100, 1000, 1, 0, 0⟩ 30 = 6 := by decide
example : budget ⟨2, 1, 1, 2, 100, 1000, 1, 5, 10⟩ = 35 := by decide

end FiveGLean.TS38214.CsiPart2Omission
