/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.18 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A18

/-- Minimum rates of test clause A.18.1.1.1.2. -/
@[req "REQ-38133-A.18.1.1.1.2-002"]
def rates_A_18_1_1_1_2 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.18.1.1.1.2. -/
@[req "REQ-38133-A.18.1.1.1.2-001"]
def delays_A_18_1_1_1_2 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.18.2.1.1.2. -/
@[req "REQ-38133-A.18.2.1.1.2-002"]
def rates_A_18_2_1_1_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.18.2.1.1.2. -/
@[req "REQ-38133-A.18.2.1.1.2-001"]
def delays_A_18_2_1_1_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 112 }]

/-- Minimum rates of test clause A.18.2.2.1.3. -/
@[req "REQ-38133-A.18.2.2.1.3-002"]
def rates_A_18_2_2_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.18.2.2.1.3. -/
@[req "REQ-38133-A.18.2.2.1.3-001"]
def delays_A_18_2_2_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.18.3.1.1.2. -/
@[req "REQ-38133-A.18.3.1.1.2-003"]
def rates_A_18_3_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.2.2. -/
@[req "REQ-38133-A.18.3.1.2.2-003" "REQ-38133-A.18.3.1.2.2-006"]
def rates_A_18_3_1_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.3.2. -/
@[req "REQ-38133-A.18.3.1.3.2-003"]
def rates_A_18_3_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.4.2. -/
@[req "REQ-38133-A.18.3.1.4.2-003" "REQ-38133-A.18.3.1.4.2-006"]
def rates_A_18_3_1_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.5.2. -/
@[req "REQ-38133-A.18.3.1.5.2-003" "REQ-38133-A.18.3.1.5.2-006"]
def rates_A_18_3_1_5_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.6.2. -/
@[req "REQ-38133-A.18.3.1.6.2-003" "REQ-38133-A.18.3.1.6.2-006" "REQ-38133-A.18.3.1.6.2-009"
  "REQ-38133-A.18.3.1.6.2-012"]
def rates_A_18_3_1_6_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩,
    ⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.7.2. -/
@[req "REQ-38133-A.18.3.1.7.2-003" "REQ-38133-A.18.3.1.7.2-006"]
def rates_A_18_3_1_7_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.18.3.1.8.2. -/
@[req "REQ-38133-A.18.3.1.8.2-003" "REQ-38133-A.18.3.1.8.2-006" "REQ-38133-A.18.3.1.8.2-009"
  "REQ-38133-A.18.3.1.8.2-012"]
def rates_A_18_3_1_8_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩,
    ⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_18_1_1_1_2,
      rates_A_18_2_1_1_2,
      rates_A_18_2_2_1_3,
      rates_A_18_3_1_1_2,
      rates_A_18_3_1_2_2,
      rates_A_18_3_1_3_2,
      rates_A_18_3_1_4_2,
      rates_A_18_3_1_5_2,
      rates_A_18_3_1_6_2,
      rates_A_18_3_1_7_2,
      rates_A_18_3_1_8_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A18
