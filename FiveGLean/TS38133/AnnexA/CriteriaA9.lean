/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.9 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A9

/-- Minimum rates of test clause A.9.1.5.2. -/
@[req "REQ-38133-A.9.1.5.2-003"]
def rates_A_9_1_5_2 : List Rate :=
  [⟨.events, 98⟩]

/-- Minimum rates of test clause A.9.1.6.2.2. -/
@[req "REQ-38133-A.9.1.6.2.2-005"]
def rates_A_9_1_6_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_9_1_5_2,
      rates_A_9_1_6_2_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A9
