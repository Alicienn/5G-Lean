/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.21 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A21

/-- Minimum rates of test clause A.21.1.1.3. -/
@[req "REQ-38133-A.21.1.1.3-002"]
def rates_A_21_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.21.1.2.3. -/
@[req "REQ-38133-A.21.1.2.3-002"]
def rates_A_21_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.21.1.3.3. -/
@[req "REQ-38133-A.21.1.3.3-002"]
def rates_A_21_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.21.1.4.3. -/
@[req "REQ-38133-A.21.1.4.3-002"]
def rates_A_21_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.21.1.5.3. -/
@[req "REQ-38133-A.21.1.5.3-003"]
def rates_A_21_1_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.21.1.5.3. -/
@[req "REQ-38133-A.21.1.5.3-001" "REQ-38133-A.21.1.5.3-002"]
def delays_A_21_1_5_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 84000 },
    { event := .reselectAlreadyDetected, limitMs := 84000 }]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_21_1_1_3,
      rates_A_21_1_2_3,
      rates_A_21_1_3_3,
      rates_A_21_1_4_3,
      rates_A_21_1_5_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A21
