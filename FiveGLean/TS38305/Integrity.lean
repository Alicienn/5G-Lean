/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.SidelinkOnly

/-!
# TS 38.305 clause 7.13: positioning integrity

The integrity bound `mean + K * stdDev` (Equation 7.13.2-2), the probability that a feared
event is present (7.13.2-3), the Do Not Use flags, the validity of the bounds and the network
condition of Equation 7.13.2-1.

Probabilities are natural numbers in units of `10⁻¹²`, distances in millimetres and `K` in
thousandths. `K` is a parameter: the text writes `normInv(IRallocation / 2)`, which is
negative for a small probability (AMB-3830501), so its magnitude is taken and required to
decrease when the allocation grows.

Main properties: `smaller_allocation_larger_bound`, `bound_covers_mean` and
`condition_with_residual`.
-/

namespace FiveGLean.TS38305.Integrity

open FiveGLean.Spec

/-- The methods for which integrity is supported. -/
inductive Supported where
  | gnss
  | multiRtt
  | dlAod
  | dlTdoa
  | ulTdoa
  | ulAoa
  | dlAiml
  deriving DecidableEq, Repr

/-- The integrity data of one error, from the assistance data. -/
structure ErrorData where
  meanMm : Nat
  stdDevMm : Nat
  residualRisk : Nat
  irMinimum : Nat
  irMaximum : Nat
  dnuFlags : List Bool := []
  validUntil : Nat
  deriving Repr

/-- The client may choose any allocation between the minimum and maximum of the service
parameters. -/
@[req "REQ-38305-7.13.2-006"]
def ErrorData.allowed (e : ErrorData) (ir : Nat) : Bool :=
  decide (e.irMinimum ≤ ir) && decide (ir ≤ e.irMaximum)

/-- The magnitude of `normInv (IR / 2)`, in thousandths, decreasing in `IR`. -/
structure KFactor where
  k : Nat → Nat
  antitone : ∀ a b, a ≤ b → k b ≤ k a

/-- The bound of an error, in thousandths of a millimetre: mean plus `K` times the standard
deviation. -/
@[req "REQ-38305-7.13.2-004"]
def ErrorData.bound (e : ErrorData) (f : KFactor) (ir : Nat) : Nat :=
  1000 * e.meanMm + f.k ir * e.stdDevMm

/-- The bound is at least the mean. -/
theorem bound_covers_mean (e : ErrorData) (f : KFactor) (ir : Nat) :
    1000 * e.meanMm ≤ e.bound f ir := Nat.le_add_right _ _

/-- A smaller allocation gives a larger bound: the client trades bound for risk. -/
theorem smaller_allocation_larger_bound (e : ErrorData) (f : KFactor) (a b : Nat)
    (h : a ≤ b) : e.bound f b ≤ e.bound f a := by
  unfold ErrorData.bound
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (f.antitone a b h)) _

/-- The condition is checked against the probability, for every bound, that the error exceeds
it while no flag is set. The network ensures it for all allocations in the range, since the
client chooses freely. -/
@[req "REQ-38305-7.13.2-001"]
def condition (e : ErrorData) (f : KFactor) (pExceed : Nat → Nat) : Prop :=
  ∀ ir, e.allowed ir = true → pExceed (e.bound f ir) ≤ e.residualRisk + ir

/-- When the fault free case alone respects the allocation, the condition holds: the residual
risk covers the fault case. Any other decomposition of the risk into the two parts is allowed
as long as their sum bounds the probability. -/
@[req "REQ-38305-7.13.2-002" "REQ-38305-7.13.2-005"]
theorem condition_with_residual (e : ErrorData) (f : KFactor) (p faultFree fault : Nat → Nat)
    (hsum : ∀ b, p b ≤ faultFree b + fault b)
    (hfree : ∀ ir, e.allowed ir = true → faultFree (e.bound f ir) ≤ ir)
    (hfault : ∀ b, fault b ≤ e.residualRisk) : condition e f p := by
  intro ir h
  have := hsum (e.bound f ir)
  have := hfree ir h
  have := hfault (e.bound f ir)
  omega

/-- The DNU condition is present when any of the flags of the error is true. -/
def ErrorData.doNotUse (e : ErrorData) : Bool := e.dnuFlags.any id

/-- A Time To Alert leaves a grace period to receive the next set of flags: an epoch without
flags is acceptable for that long after the last one. -/
@[req "REQ-38305-7.13.2-003"]
def withinGrace (lastFlags now tta : Nat) : Bool := decide (now ≤ lastFlags + tta)

/-- A grace period never shrinks when the Time To Alert grows. -/
theorem grace_mono (l n a b : Nat) (h : a ≤ b) (hg : withinGrace l n a = true) :
    withinGrace l n b = true := by
  simp only [withinGrace, decide_eq_true_eq] at *
  omega

/-- For GNSS with SSR the bounds are valid during twice the SSR update interval from the SSR
epoch time. -/
def ssrValidUntil (epoch interval : Nat) : Nat := epoch + 2 * interval

/-- Data past its validity time is not covered by the network condition: the corresponding DNU
flag must be set. -/
def mustFlag (e : ErrorData) (now : Nat) (conditionCanBeMet : Bool) : Bool :=
  decide (e.validUntil < now) || !conditionCanBeMet

/-- Only satellites and TRPs for which integrity data is provided are monitored and can be used
for integrity. -/
def usable (provided : List Nat) (source : Nat) : Bool := provided.contains source

/-- The probability that a feared event is present, from its probability of onset per unit of
time and mean duration (Equation 7.13.2-3). -/
def pFearedPresent (meanDuration onset : Nat) : Nat := meanDuration * onset

/-- A longer mean duration makes the event more likely to be present. -/
theorem pFeared_mono (a b p : Nat) (h : a ≤ b) : pFearedPresent a p ≤ pFearedPresent b p :=
  Nat.mul_le_mul_right _ h

/-- How local errors of UE and TRPs are determined is left to the implementation; an LMF may
address them from the measurement results. -/
@[req "REQ-38305-7.13.1-001"]
def localErrors (determine : List Int → List Int) (measurements : List Int) : List Int :=
  determine measurements

end FiveGLean.TS38305.Integrity
