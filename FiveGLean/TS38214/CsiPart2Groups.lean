/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.3: the three groups of Part 2 PMI

Which PMI indices of an enhanced Type II report are in group 0, 1 or 2, and the code rate
criterion for omitting Part 2 bits when there is no transport block.
-/

namespace FiveGLean.TS38214.CsiPart2Groups

/-- The report families that define their own group contents. -/
inductive Family where
  /-- Enhanced Type II, also predicted PMI with `N4 = 1` and refined eType II. -/
  | enhanced
  /-- Further enhanced Type II port selection. -/
  | portSelection
  | cjt
  | cjtPortSelection
  /-- Predicted PMI with `N4 > 1`. -/
  | doppler
  deriving DecidableEq, Repr

/-- The reported quantities that are distributed over the groups. -/
inductive Index where
  | i11 | i12 | i15 | i16 | i18 | i19 | i110 | i23
  /-- Highest priority part of `i1,7`, `i2,4`, `i2,5`. -/
  | i17high | i24high | i25high
  /-- Lowest priority part. -/
  | i17low | i24low | i25low
  | secondWidebandCqi | secondSubbandCqiEven | secondSubbandCqiOdd
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.3-067" "REQ-38214-5.2.3-073" "REQ-38214-5.2.3-079"
  "REQ-38214-5.2.3-085"]
def group0 : Family → List Index
  | .enhanced | .cjt => [.i11, .i12, .i18]
  | .portSelection | .cjtPortSelection => [.i12, .i18, .i16]
  | .doppler => [.i11, .i12, .i18, .secondWidebandCqi]

def group1 : Family → List Index
  | .enhanced => [.i15, .i16, .i17high, .i23, .i24high, .i25high]
  | .portSelection => [.i17high, .i23, .i24high, .i25high]
  | .cjt => [.i15, .i16, .i17high, .i23, .i24high, .i25high, .i19]
  | .cjtPortSelection => [.i17high, .i23, .i24high, .i25high, .i19]
  | .doppler => [.i15, .i16, .i17high, .i23, .i24high, .i25high, .i110, .secondSubbandCqiEven]

def group2 : Family → List Index
  | .enhanced | .portSelection | .cjt | .cjtPortSelection => [.i17low, .i24low, .i25low]
  | .doppler => [.i17low, .i24low, .i25low, .secondSubbandCqiOdd]

/-- The groups of one report do not overlap. -/
theorem groups_disjoint (f : Family) : (group0 f ++ group1 f ++ group2 f).Nodup := by
  cases f <;> decide

/-- Low priority coefficients are only in group 2, so they are omitted first. -/
theorem low_only_group2 (f : Family) (x : Index) (h : x = .i17low ∨ x = .i24low ∨ x = .i25low) :
    x ∈ group2 f ∧ x ∉ group0 f ∧ x ∉ group1 f := by
  rcases h with h | h | h <;> subst h <;> cases f <;> decide

/-- The second CQI is reported in three pieces by a Doppler report: wideband in group 0, even
sub-bands in group 1 and odd ones in group 2. -/
@[req "REQ-38214-5.2.3-091"]
theorem doppler_cqi_groups :
    .secondWidebandCqi ∈ group0 .doppler ∧ .secondSubbandCqiEven ∈ group1 .doppler ∧
      .secondSubbandCqiOdd ∈ group2 .doppler := by decide

/-- Omission stops as soon as the code rate `(O + L) / (N_L · Q' · Q_m)` of what is left is below
`R / β_offset`, a threshold that must be lower than one. `R = rNum / rDen` and
`β = betaNum / betaDen`. -/
structure RateThreshold where
  rNum : Nat
  rDen : Nat
  betaNum : Nat
  betaDen : Nat

/-- The threshold `R / β` is below one. -/
def RateThreshold.lowerThanOne (t : RateThreshold) : Bool :=
  decide (t.rNum * t.betaDen < t.rDen * t.betaNum)

@[req "REQ-38214-5.2.3-142" "REQ-38214-5.2.3-143" "REQ-38214-5.2.3-144"]
def rateBelow (t : RateThreshold) (bits resourceBits : Nat) : Bool :=
  decide (bits * t.rDen * t.betaNum < resourceBits * t.rNum * t.betaDen)

/-- Fewer bits stay below the threshold. -/
theorem rateBelow_mono (t : RateThreshold) (a b r : Nat) (h : a ≤ b)
    (e : rateBelow t b r = true) : rateBelow t a r = true := by
  simp only [rateBelow, decide_eq_true_eq] at e ⊢
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) e

/-- A change of the DL or the UL BWP deactivates semi-persistent reporting on PUSCH; only a new
activation command enables it again. -/
structure SpState where
  active : Bool
  deriving DecidableEq, Repr

inductive SpEvent where
  | activate
  | deactivate
  | dlBwpChange
  | ulBwpChange
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.3-007" "REQ-38214-5.2.3-008" "REQ-38214-5.2.3-145" "REQ-38214-5.2.3-146"]
def SpState.step (_s : SpState) : SpEvent → SpState
  | .activate => ⟨true⟩
  | .deactivate | .dlBwpChange | .ulBwpChange => ⟨false⟩

def SpState.run (s : SpState) (es : List SpEvent) : SpState := es.foldl SpState.step s

/-- After a BWP change, reporting stays off until another activation. -/
theorem off_without_activation (es : List SpEvent) (h : ∀ e ∈ es, e ≠ .activate) :
    (SpState.run ⟨false⟩ es).active = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : SpState.step ⟨false⟩ e = ⟨false⟩ := by
      cases e with
      | activate => exact absurd rfl (h .activate (List.mem_cons_self ..))
      | deactivate => rfl
      | dlBwpChange => rfl
      | ulBwpChange => rfl
    unfold SpState.run
    rw [List.foldl_cons, he]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-! ### Tests -/

example : rateBelow ⟨1, 2, 2, 1⟩ 100 500 = true := by decide
example : (SpState.run ⟨false⟩ [.activate, .ulBwpChange]).active = false := by decide
example : (RateThreshold.lowerThanOne ⟨1, 2, 2, 1⟩) = true := by decide

end FiveGLean.TS38214.CsiPart2Groups
