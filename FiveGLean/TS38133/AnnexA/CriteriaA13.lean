/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.13 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A13

/-- Minimum rates of test clause A.13.3.1.1.3. -/
@[req "REQ-38133-A.13.3.1.1.3-003"]
def rates_A_13_3_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.1.2.3. -/
@[req "REQ-38133-A.13.3.1.2.3-003"]
def rates_A_13_3_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.1.3.3. -/
@[req "REQ-38133-A.13.3.1.3.3-003"]
def rates_A_13_3_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.1.4.3. -/
@[req "REQ-38133-A.13.3.1.4.3-003"]
def rates_A_13_3_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.2.3.2. -/
@[req "REQ-38133-A.13.3.2.3.2-003" "REQ-38133-A.13.3.2.3.2-005"]
def rates_A_13_3_2_3_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.2.4.2. -/
@[req "REQ-38133-A.13.3.2.4.2-003" "REQ-38133-A.13.3.2.4.2-006"]
def rates_A_13_3_2_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.2.5.2. -/
@[req "REQ-38133-A.13.3.2.5.2-003"]
def rates_A_13_3_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.2.6.2. -/
@[req "REQ-38133-A.13.3.2.6.2-005"]
def rates_A_13_3_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.3.1.3. -/
@[req "REQ-38133-A.13.3.3.1.3-003"]
def rates_A_13_3_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.13.3.3.2.3. -/
@[req "REQ-38133-A.13.3.3.2.3-003"]
def rates_A_13_3_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_13_3_1_1_3,
      rates_A_13_3_1_2_3,
      rates_A_13_3_1_3_3,
      rates_A_13_3_1_4_3,
      rates_A_13_3_2_3_2,
      rates_A_13_3_2_4_2,
      rates_A_13_3_2_5_2,
      rates_A_13_3_2_6_2,
      rates_A_13_3_3_1_3,
      rates_A_13_3_3_2_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A13
