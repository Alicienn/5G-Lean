/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.5 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A5

/-- Minimum rates of test clause A.5.4.3.1.3. -/
@[req "REQ-38133-A.5.4.3.1.3-003"]
def rates_A_5_4_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.5.4.3.2.3. -/
@[req "REQ-38133-A.5.4.3.2.3-004"]
def rates_A_5_4_3_2_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.5.5.1.1.2. -/
@[req "REQ-38133-A.5.5.1.1.2-004"]
def rates_A_5_5_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.2.2. -/
@[req "REQ-38133-A.5.5.1.2.2-003"]
def rates_A_5_5_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.3.2. -/
@[req "REQ-38133-A.5.5.1.3.2-004"]
def rates_A_5_5_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.4.2. -/
@[req "REQ-38133-A.5.5.1.4.2-003"]
def rates_A_5_5_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.5. -/
@[req "REQ-38133-A.5.5.1.5-006"]
def rates_A_5_5_1_5 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.6. -/
@[req "REQ-38133-A.5.5.1.6-005"]
def rates_A_5_5_1_6 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.7. -/
@[req "REQ-38133-A.5.5.1.7-007"]
def rates_A_5_5_1_7 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.8.2. -/
@[req "REQ-38133-A.5.5.1.8.2-003"]
def rates_A_5_5_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.10.2. -/
@[req "REQ-38133-A.5.5.1.10.2-004"]
def rates_A_5_5_1_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.11.2. -/
@[req "REQ-38133-A.5.5.1.11.2-004"]
def rates_A_5_5_1_11_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.1.14.2. -/
@[req "REQ-38133-A.5.5.1.14.2-004"]
def rates_A_5_5_1_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.1.2. -/
@[req "REQ-38133-A.5.5.2.1.2-005"]
def rates_A_5_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.2.2. -/
@[req "REQ-38133-A.5.5.2.2.2-005"]
def rates_A_5_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.3.2. -/
@[req "REQ-38133-A.5.5.2.3.2-005"]
def rates_A_5_5_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.4.2. -/
@[req "REQ-38133-A.5.5.2.4.2-005"]
def rates_A_5_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.5.2. -/
@[req "REQ-38133-A.5.5.2.5.2-004"]
def rates_A_5_5_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.6.2. -/
@[req "REQ-38133-A.5.5.2.6.2-004"]
def rates_A_5_5_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.7.2. -/
@[req "REQ-38133-A.5.5.2.7.2-003"]
def rates_A_5_5_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.8.3. -/
@[req "REQ-38133-A.5.5.2.8.3-003"]
def rates_A_5_5_2_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.2.9.2. -/
@[req "REQ-38133-A.5.5.2.9.2-004"]
def rates_A_5_5_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.1.2. -/
@[req "REQ-38133-A.5.5.5.1.2-007"]
def rates_A_5_5_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.2.2. -/
@[req "REQ-38133-A.5.5.5.2.2-007"]
def rates_A_5_5_5_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.3.2. -/
@[req "REQ-38133-A.5.5.5.3.2-007"]
def rates_A_5_5_5_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.4.2. -/
@[req "REQ-38133-A.5.5.5.4.2-007"]
def rates_A_5_5_5_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.6.2. -/
@[req "REQ-38133-A.5.5.5.6.2-007"]
def rates_A_5_5_5_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.7.2. -/
@[req "REQ-38133-A.5.5.5.7.2-007"]
def rates_A_5_5_5_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.8.2. -/
@[req "REQ-38133-A.5.5.5.8.2-007"]
def rates_A_5_5_5_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.5.9.2. -/
@[req "REQ-38133-A.5.5.5.9.2-007"]
def rates_A_5_5_5_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.1.1.2. -/
@[req "REQ-38133-A.5.5.6.1.1.2-005"]
def rates_A_5_5_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.1.2.2. -/
@[req "REQ-38133-A.5.5.6.1.2.2-004" "REQ-38133-A.5.5.6.1.2.2-012"]
def rates_A_5_5_6_1_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.2.1.2. -/
@[req "REQ-38133-A.5.5.6.2.1.2-003"]
def rates_A_5_5_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.3.1.2. -/
@[req "REQ-38133-A.5.5.6.3.1.2-005"]
def rates_A_5_5_6_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.4.1.2. -/
@[req "REQ-38133-A.5.5.6.4.1.2-005"]
def rates_A_5_5_6_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.4.2.2. -/
@[req "REQ-38133-A.5.5.6.4.2.2-004"]
def rates_A_5_5_6_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.6.5.1.2. -/
@[req "REQ-38133-A.5.5.6.5.1.2-003"]
def rates_A_5_5_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.8.1.1.2. -/
@[req "REQ-38133-A.5.5.8.1.1.2-005"]
def rates_A_5_5_8_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.8.2.1.2. -/
@[req "REQ-38133-A.5.5.8.2.1.2-003"]
def rates_A_5_5_8_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.9.1.1.2. -/
@[req "REQ-38133-A.5.5.9.1.1.2-005"]
def rates_A_5_5_9_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.9.2.1.2. -/
@[req "REQ-38133-A.5.5.9.2.1.2-003"]
def rates_A_5_5_9_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.10.1.2. -/
@[req "REQ-38133-A.5.5.10.1.2-003"]
def rates_A_5_5_10_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.11.1.1.3. -/
@[req "REQ-38133-A.5.5.11.1.1.3-005"]
def rates_A_5_5_11_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.11.2.1.3. -/
@[req "REQ-38133-A.5.5.11.2.1.3-005"]
def rates_A_5_5_11_2_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.5.11.3.1.3. -/
@[req "REQ-38133-A.5.5.11.3.1.3-005"]
def rates_A_5_5_11_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.1.1.2. -/
@[req "REQ-38133-A.5.6.1.1.2-003"]
def rates_A_5_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.1.2.2. -/
@[req "REQ-38133-A.5.6.1.2.2-004"]
def rates_A_5_6_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.1.3.2. -/
@[req "REQ-38133-A.5.6.1.3.2-003"]
def rates_A_5_6_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.1.4.2. -/
@[req "REQ-38133-A.5.6.1.4.2-004"]
def rates_A_5_6_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.1.6.2. -/
@[req "REQ-38133-A.5.6.1.6.2-003"]
def rates_A_5_6_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.1.7.2. -/
@[req "REQ-38133-A.5.6.1.7.2-003"]
def rates_A_5_6_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.1.2. -/
@[req "REQ-38133-A.5.6.2.1.2-003"]
def rates_A_5_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.2.2. -/
@[req "REQ-38133-A.5.6.2.2.2-004"]
def rates_A_5_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.3.2. -/
@[req "REQ-38133-A.5.6.2.3.2-003"]
def rates_A_5_6_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.4.2. -/
@[req "REQ-38133-A.5.6.2.4.2-004"]
def rates_A_5_6_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.5.2. -/
@[req "REQ-38133-A.5.6.2.5.2-003"]
def rates_A_5_6_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.6.2. -/
@[req "REQ-38133-A.5.6.2.6.2-004"]
def rates_A_5_6_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.7.2. -/
@[req "REQ-38133-A.5.6.2.7.2-003"]
def rates_A_5_6_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.8.2. -/
@[req "REQ-38133-A.5.6.2.8.2-004"]
def rates_A_5_6_2_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.2.9.3. -/
@[req "REQ-38133-A.5.6.2.9.3-003"]
def rates_A_5_6_2_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.3.1.3. -/
@[req "REQ-38133-A.5.6.3.1.3-004"]
def rates_A_5_6_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.3.2.3. -/
@[req "REQ-38133-A.5.6.3.2.3-004"]
def rates_A_5_6_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.3.7.3. -/
@[req "REQ-38133-A.5.6.3.7.3-004"]
def rates_A_5_6_3_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.4.1.3. -/
@[req "REQ-38133-A.5.6.4.1.3-003"]
def rates_A_5_6_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.4.2.3. -/
@[req "REQ-38133-A.5.6.4.2.3-004"]
def rates_A_5_6_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.5.1.2. -/
@[req "REQ-38133-A.5.6.5.1.2-003"]
def rates_A_5_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.6. -/
@[req "REQ-38133-A.5.6.6-003"]
def rates_A_5_6_6 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.6.2.3. -/
@[req "REQ-38133-A.5.6.6.2.3-003"]
def rates_A_5_6_6_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.6.3.3. -/
@[req "REQ-38133-A.5.6.6.3.3-004"]
def rates_A_5_6_6_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.7.1.2. -/
@[req "REQ-38133-A.5.6.7.1.2-003"]
def rates_A_5_6_7_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.5.6.8.1.2. -/
@[req "REQ-38133-A.5.6.8.1.2-003"]
def rates_A_5_6_8_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_5_4_3_1_3,
      rates_A_5_4_3_2_3,
      rates_A_5_5_1_1_2,
      rates_A_5_5_1_2_2,
      rates_A_5_5_1_3_2,
      rates_A_5_5_1_4_2,
      rates_A_5_5_1_5,
      rates_A_5_5_1_6,
      rates_A_5_5_1_7,
      rates_A_5_5_1_8_2,
      rates_A_5_5_1_10_2,
      rates_A_5_5_1_11_2,
      rates_A_5_5_1_14_2,
      rates_A_5_5_2_1_2,
      rates_A_5_5_2_2_2,
      rates_A_5_5_2_3_2,
      rates_A_5_5_2_4_2,
      rates_A_5_5_2_5_2,
      rates_A_5_5_2_6_2,
      rates_A_5_5_2_7_2,
      rates_A_5_5_2_8_3,
      rates_A_5_5_2_9_2,
      rates_A_5_5_5_1_2,
      rates_A_5_5_5_2_2,
      rates_A_5_5_5_3_2,
      rates_A_5_5_5_4_2,
      rates_A_5_5_5_6_2,
      rates_A_5_5_5_7_2,
      rates_A_5_5_5_8_2,
      rates_A_5_5_5_9_2,
      rates_A_5_5_6_1_1_2,
      rates_A_5_5_6_1_2_2,
      rates_A_5_5_6_2_1_2,
      rates_A_5_5_6_3_1_2,
      rates_A_5_5_6_4_1_2,
      rates_A_5_5_6_4_2_2,
      rates_A_5_5_6_5_1_2,
      rates_A_5_5_8_1_1_2,
      rates_A_5_5_8_2_1_2,
      rates_A_5_5_9_1_1_2,
      rates_A_5_5_9_2_1_2,
      rates_A_5_5_10_1_2,
      rates_A_5_5_11_1_1_3,
      rates_A_5_5_11_2_1_3,
      rates_A_5_5_11_3_1_3,
      rates_A_5_6_1_1_2,
      rates_A_5_6_1_2_2,
      rates_A_5_6_1_3_2,
      rates_A_5_6_1_4_2,
      rates_A_5_6_1_6_2,
      rates_A_5_6_1_7_2,
      rates_A_5_6_2_1_2,
      rates_A_5_6_2_2_2,
      rates_A_5_6_2_3_2,
      rates_A_5_6_2_4_2,
      rates_A_5_6_2_5_2,
      rates_A_5_6_2_6_2,
      rates_A_5_6_2_7_2,
      rates_A_5_6_2_8_2,
      rates_A_5_6_2_9_3,
      rates_A_5_6_3_1_3,
      rates_A_5_6_3_2_3,
      rates_A_5_6_3_7_3,
      rates_A_5_6_4_1_3,
      rates_A_5_6_4_2_3,
      rates_A_5_6_5_1_2,
      rates_A_5_6_6,
      rates_A_5_6_6_2_3,
      rates_A_5_6_6_3_3,
      rates_A_5_6_7_1_2,
      rates_A_5_6_8_1_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A5
