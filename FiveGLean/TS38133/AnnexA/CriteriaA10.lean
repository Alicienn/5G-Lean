/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.10 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A10

/-- Minimum rates of test clause A.10.1.2.2. -/
@[req "REQ-38133-A.10.1.2.2-002" "REQ-38133-A.10.1.2.2-005"]
def rates_A_10_1_2_2 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.pscellAdditions, 90⟩]

/-- Delay bounds of test clause A.10.1.2.2. -/
@[req "REQ-38133-A.10.1.2.2-001"]
def delays_A_10_1_2_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 60 }]

/-- Minimum rates of test clause A.10.2.2.1.3. -/
@[req "REQ-38133-A.10.2.2.1.3-003"]
def rates_A_10_2_2_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.10.3.1.2.2. -/
@[req "REQ-38133-A.10.3.1.2.2-004"]
def rates_A_10_3_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.1.3.2. -/
@[req "REQ-38133-A.10.3.1.3.2-003"]
def rates_A_10_3_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.4.1.2. -/
@[req "REQ-38133-A.10.3.4.1.2-007"]
def rates_A_10_3_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.4.2.2. -/
@[req "REQ-38133-A.10.3.4.2.2-007"]
def rates_A_10_3_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.5.1.2. -/
@[req "REQ-38133-A.10.3.5.1.2-003"]
def rates_A_10_3_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.5.2.1.2. -/
@[req "REQ-38133-A.10.3.5.2.1.2-005" "REQ-38133-A.10.3.5.2.1.2-010"]
def rates_A_10_3_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.5.2.2.2. -/
@[req "REQ-38133-A.10.3.5.2.2.2-004" "REQ-38133-A.10.3.5.2.2.2-012"]
def rates_A_10_3_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.3.5.3.1.2. -/
@[req "REQ-38133-A.10.3.5.3.1.2-003"]
def rates_A_10_3_5_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.1.1.3. -/
@[req "REQ-38133-A.10.4.1.1.3-003"]
def rates_A_10_4_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.1.4.3. -/
@[req "REQ-38133-A.10.4.1.4.3-003"]
def rates_A_10_4_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.3.2. -/
@[req "REQ-38133-A.10.4.2.3.2-003"]
def rates_A_10_4_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.4.2. -/
@[req "REQ-38133-A.10.4.2.4.2-003" "REQ-38133-A.10.4.2.4.2-006"]
def rates_A_10_4_2_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.5.2. -/
@[req "REQ-38133-A.10.4.2.5.2-003"]
def rates_A_10_4_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.6.2. -/
@[req "REQ-38133-A.10.4.2.6.2-003" "REQ-38133-A.10.4.2.6.2-006"]
def rates_A_10_4_2_6_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.7.2. -/
@[req "REQ-38133-A.10.4.2.7.2-003"]
def rates_A_10_4_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.8.2. -/
@[req "REQ-38133-A.10.4.2.8.2-003" "REQ-38133-A.10.4.2.8.2-006"]
def rates_A_10_4_2_8_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.9.2. -/
@[req "REQ-38133-A.10.4.2.9.2-003"]
def rates_A_10_4_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.2.10.2. -/
@[req "REQ-38133-A.10.4.2.10.2-003" "REQ-38133-A.10.4.2.10.2-006"]
def rates_A_10_4_2_10_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.3.1.3. -/
@[req "REQ-38133-A.10.4.3.1.3-003"]
def rates_A_10_4_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.3.2.3. -/
@[req "REQ-38133-A.10.4.3.2.3-003"]
def rates_A_10_4_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.3.3.3. -/
@[req "REQ-38133-A.10.4.3.3.3-003"]
def rates_A_10_4_3_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.3.4.3. -/
@[req "REQ-38133-A.10.4.3.4.3-003"]
def rates_A_10_4_3_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.4.1.2. -/
@[req "REQ-38133-A.10.4.4.1.2-003"]
def rates_A_10_4_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.4.2.2. -/
@[req "REQ-38133-A.10.4.4.2.2-003" "REQ-38133-A.10.4.4.2.2-006"]
def rates_A_10_4_4_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.4.3.2. -/
@[req "REQ-38133-A.10.4.4.3.2-003"]
def rates_A_10_4_4_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.10.4.4.4.2. -/
@[req "REQ-38133-A.10.4.4.4.2-003" "REQ-38133-A.10.4.4.4.2-006"]
def rates_A_10_4_4_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_10_1_2_2,
      rates_A_10_2_2_1_3,
      rates_A_10_3_1_2_2,
      rates_A_10_3_1_3_2,
      rates_A_10_3_4_1_2,
      rates_A_10_3_4_2_2,
      rates_A_10_3_5_1_2,
      rates_A_10_3_5_2_1_2,
      rates_A_10_3_5_2_2_2,
      rates_A_10_3_5_3_1_2,
      rates_A_10_4_1_1_3,
      rates_A_10_4_1_4_3,
      rates_A_10_4_2_3_2,
      rates_A_10_4_2_4_2,
      rates_A_10_4_2_5_2,
      rates_A_10_4_2_6_2,
      rates_A_10_4_2_7_2,
      rates_A_10_4_2_8_2,
      rates_A_10_4_2_9_2,
      rates_A_10_4_2_10_2,
      rates_A_10_4_3_1_3,
      rates_A_10_4_3_2_3,
      rates_A_10_4_3_3_3,
      rates_A_10_4_3_4_3,
      rates_A_10_4_4_1_2,
      rates_A_10_4_4_2_2,
      rates_A_10_4_4_3_2,
      rates_A_10_4_4_4_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A10
