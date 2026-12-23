/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.4A (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A4A

/-- Minimum rates of test clause A.4A.1.2.1.2. -/
@[req "REQ-38133-A.4A.1.2.1.2-005" "REQ-38133-A.4A.1.2.1.2-010"]
def rates_A_4A_1_2_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.4A.1.4.3.1. -/
@[req "REQ-38133-A.4A.1.4.3.1-002"]
def rates_A_4A_1_4_3_1 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.4A.1.4.3.1. -/
@[req "REQ-38133-A.4A.1.4.3.1-001"]
def delays_A_4A_1_4_3_1 : List Delay :=
  [{ event := .prachToCell2, limitMs := 83 }]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_4A_1_2_1_2,
      rates_A_4A_1_4_3_1].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A4A
