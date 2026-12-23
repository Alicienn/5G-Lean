/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.12 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A12

/-- Minimum rates of test clause A.12.1.1.1.2. -/
@[req "REQ-38133-A.12.1.1.1.2-002"]
def rates_A_12_1_1_1_2 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.12.2.1.1.2. -/
@[req "REQ-38133-A.12.2.1.1.2-002"]
def rates_A_12_2_1_1_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.12.4.2.1.2. -/
@[req "REQ-38133-A.12.4.2.1.2-003"]
def rates_A_12_4_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.12.4.2.2.2. -/
@[req "REQ-38133-A.12.4.2.2.2-003" "REQ-38133-A.12.4.2.2.2-006"]
def rates_A_12_4_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.12.4.2.3.2. -/
@[req "REQ-38133-A.12.4.2.3.2-003"]
def rates_A_12_4_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.12.4.2.4.2. -/
@[req "REQ-38133-A.12.4.2.4.2-003" "REQ-38133-A.12.4.2.4.2-006"]
def rates_A_12_4_2_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_12_1_1_1_2,
      rates_A_12_2_1_1_2,
      rates_A_12_4_2_1_2,
      rates_A_12_4_2_2_2,
      rates_A_12_4_2_3_2,
      rates_A_12_4_2_4_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A12
