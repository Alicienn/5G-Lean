/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.8 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A8

/-- Minimum rates of test clause A.8.2.1.1.2. -/
@[req "REQ-38133-A.8.2.1.1.2-002"]
def rates_A_8_2_1_1_2 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.8.2.1.1.2. -/
@[req "REQ-38133-A.8.2.1.1.2-001"]
def delays_A_8_2_1_1_2 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.8.2.1.2.2. -/
@[req "REQ-38133-A.8.2.1.2.2-002"]
def rates_A_8_2_1_2_2 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.8.2.1.2.2. -/
@[req "REQ-38133-A.8.2.1.2.2-001"]
def delays_A_8_2_1_2_2 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 3000 }]

/-- Minimum rates of test clause A.8.2.2.1.2. -/
@[req "REQ-38133-A.8.2.2.1.2-005"]
def rates_A_8_2_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.2.2.2.2. -/
@[req "REQ-38133-A.8.2.2.2.2-005"]
def rates_A_8_2_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.3.1.1.2. -/
@[req "REQ-38133-A.8.3.1.1.2-002"]
def rates_A_8_3_1_1_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.8.3.1.1.2. -/
@[req "REQ-38133-A.8.3.1.1.2-001"]
def delays_A_8_3_1_1_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 112 }]

/-- Minimum rates of test clause A.8.4.2.1.2. -/
@[req "REQ-38133-A.8.4.2.1.2-003"]
def rates_A_8_4_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.2.2. -/
@[req "REQ-38133-A.8.4.2.2.2-003" "REQ-38133-A.8.4.2.2.2-006"]
def rates_A_8_4_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.3.2. -/
@[req "REQ-38133-A.8.4.2.3.2-003"]
def rates_A_8_4_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.4.2. -/
@[req "REQ-38133-A.8.4.2.4.2-003" "REQ-38133-A.8.4.2.4.2-006"]
def rates_A_8_4_2_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.5.2. -/
@[req "REQ-38133-A.8.4.2.5.2-003"]
def rates_A_8_4_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.6.2. -/
@[req "REQ-38133-A.8.4.2.6.2-003" "REQ-38133-A.8.4.2.6.2-006"]
def rates_A_8_4_2_6_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.7.2. -/
@[req "REQ-38133-A.8.4.2.7.2-003"]
def rates_A_8_4_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.2.8.2. -/
@[req "REQ-38133-A.8.4.2.8.2-003" "REQ-38133-A.8.4.2.8.2-006"]
def rates_A_8_4_2_8_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.3.1.2. -/
@[req "REQ-38133-A.8.4.3.1.2-004"]
def rates_A_8_4_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.8.4.3.2.2. -/
@[req "REQ-38133-A.8.4.3.2.2-005"]
def rates_A_8_4_3_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_8_2_1_1_2,
      rates_A_8_2_1_2_2,
      rates_A_8_2_2_1_2,
      rates_A_8_2_2_2_2,
      rates_A_8_3_1_1_2,
      rates_A_8_4_2_1_2,
      rates_A_8_4_2_2_2,
      rates_A_8_4_2_3_2,
      rates_A_8_4_2_4_2,
      rates_A_8_4_2_5_2,
      rates_A_8_4_2_6_2,
      rates_A_8_4_2_7_2,
      rates_A_8_4_2_8_2,
      rates_A_8_4_3_1_2,
      rates_A_8_4_3_2_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A8
