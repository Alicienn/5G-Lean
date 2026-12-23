/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.11 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A11

/-- Minimum rates of test clause A.11.1.1.1.3. -/
@[req "REQ-38133-A.11.1.1.1.3-003"]
def rates_A_11_1_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.11.1.1.2.3. -/
@[req "REQ-38133-A.11.1.1.2.3-003"]
def rates_A_11_1_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.11.1.2.1.3. -/
@[req "REQ-38133-A.11.1.2.1.3-003"]
def rates_A_11_1_2_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.11.1.2.1.3. -/
@[req "REQ-38133-A.11.1.2.1.3-002"]
def delays_A_11_1_2_1_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.11.1.3.1.3. -/
@[req "REQ-38133-A.11.1.3.1.3-002"]
def rates_A_11_1_3_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.11.1.3.1.3. -/
@[req "REQ-38133-A.11.1.3.1.3-001"]
def delays_A_11_1_3_1_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.11.1.4.1.3. -/
@[req "REQ-38133-A.11.1.4.1.3-002"]
def rates_A_11_1_4_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.11.1.4.1.3. -/
@[req "REQ-38133-A.11.1.4.1.3-001"]
def delays_A_11_1_4_1_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.11.1.4.2.2. -/
@[req "REQ-38133-A.11.1.4.2.2-002"]
def rates_A_11_1_4_2_2 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.11.1.4.2.2. -/
@[req "REQ-38133-A.11.1.4.2.2-001"]
def delays_A_11_1_4_2_2 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.11.2.1.1.3. -/
@[req "REQ-38133-A.11.2.1.1.3-002"]
def rates_A_11_2_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.11.2.1.2.3. -/
@[req "REQ-38133-A.11.2.1.2.3-002"]
def rates_A_11_2_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.11.2.1.3.3. -/
@[req "REQ-38133-A.11.2.1.3.3-002"]
def rates_A_11_2_1_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.11.2.1.4.3. -/
@[req "REQ-38133-A.11.2.1.4.3-002"]
def rates_A_11_2_1_4_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.11.2.1.4.3. -/
@[req "REQ-38133-A.11.2.1.4.3-001"]
def delays_A_11_2_1_4_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 112 }]

/-- Minimum rates of test clause A.11.2.1.5.3. -/
@[req "REQ-38133-A.11.2.1.5.3-002"]
def rates_A_11_2_1_5_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.11.2.1.5.3. -/
@[req "REQ-38133-A.11.2.1.5.3-001"]
def delays_A_11_2_1_5_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.11.2.1.6.3. -/
@[req "REQ-38133-A.11.2.1.6.3-002"]
def rates_A_11_2_1_6_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.11.2.1.7.2. -/
@[req "REQ-38133-A.11.2.1.7.2-002"]
def rates_A_11_2_1_7_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.11.2.1.7.2. -/
@[req "REQ-38133-A.11.2.1.7.2-001"]
def delays_A_11_2_1_7_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 85 }]

/-- Minimum rates of test clause A.11.2.1.8.2. -/
@[req "REQ-38133-A.11.2.1.8.2-002"]
def rates_A_11_2_1_8_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.11.2.1.8.2. -/
@[req "REQ-38133-A.11.2.1.8.2-001"]
def delays_A_11_2_1_8_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 165 }]

/-- Minimum rates of test clause A.11.2.1.9.2. -/
@[req "REQ-38133-A.11.2.1.9.2-008"]
def rates_A_11_2_1_9_2 : List Rate :=
  [⟨.pscellAdditions, 90⟩]

/-- Minimum rates of test clause A.11.2.2.1.1.2. -/
@[req "REQ-38133-A.11.2.2.1.1.2-002"]
def rates_A_11_2_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.11.2.2.1.2.1. -/
@[req "REQ-38133-A.11.2.2.1.2.1-003" "REQ-38133-A.11.2.2.1.2.1-005"]
def rates_A_11_2_2_1_2_1 : List Rate :=
  [⟨.rrcReestablishments, 90⟩,
    ⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.11.2.2.1.4.2. -/
@[req "REQ-38133-A.11.2.2.1.4.2-002"]
def rates_A_11_2_2_1_4_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.11.2.2.3.1.3. -/
@[req "REQ-38133-A.11.2.2.3.1.3-002"]
def rates_A_11_2_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Minimum rates of test clause A.11.2.2.3.2.3. -/
@[req "REQ-38133-A.11.2.2.3.2.3-002"]
def rates_A_11_2_2_3_2_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Minimum rates of test clause A.11.3.2.1.3. -/
@[req "REQ-38133-A.11.3.2.1.3-003"]
def rates_A_11_3_2_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.11.4.1.2.2. -/
@[req "REQ-38133-A.11.4.1.2.2-004"]
def rates_A_11_4_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.1.3.2. -/
@[req "REQ-38133-A.11.4.1.3.2-003"]
def rates_A_11_4_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.4.1.2. -/
@[req "REQ-38133-A.11.4.4.1.2-007"]
def rates_A_11_4_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.4.2.2. -/
@[req "REQ-38133-A.11.4.4.2.2-007"]
def rates_A_11_4_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.5.1.2. -/
@[req "REQ-38133-A.11.4.5.1.2-003"]
def rates_A_11_4_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.5.2.1.2. -/
@[req "REQ-38133-A.11.4.5.2.1.2-005" "REQ-38133-A.11.4.5.2.1.2-009"]
def rates_A_11_4_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.5.2.2.2. -/
@[req "REQ-38133-A.11.4.5.2.2.2-005"]
def rates_A_11_4_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.4.5.3.1.2. -/
@[req "REQ-38133-A.11.4.5.3.1.2-003"]
def rates_A_11_4_5_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.1.1.3. -/
@[req "REQ-38133-A.11.5.1.1.3-003"]
def rates_A_11_5_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.11.5.1.1.3. -/
@[req "REQ-38133-A.11.5.1.1.3-001"]
def delays_A_11_5_1_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 840 }]

/-- Minimum rates of test clause A.11.5.1.2.3. -/
@[req "REQ-38133-A.11.5.1.2.3-004"]
def rates_A_11_5_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.3.2. -/
@[req "REQ-38133-A.11.5.2.3.2-003"]
def rates_A_11_5_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.4.2. -/
@[req "REQ-38133-A.11.5.2.4.2-003" "REQ-38133-A.11.5.2.4.2-006"]
def rates_A_11_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.5.2. -/
@[req "REQ-38133-A.11.5.2.5.2-003"]
def rates_A_11_5_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.6.2. -/
@[req "REQ-38133-A.11.5.2.6.2-003" "REQ-38133-A.11.5.2.6.2-006"]
def rates_A_11_5_2_6_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.7.2. -/
@[req "REQ-38133-A.11.5.2.7.2-003"]
def rates_A_11_5_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.8.2. -/
@[req "REQ-38133-A.11.5.2.8.2-003" "REQ-38133-A.11.5.2.8.2-006"]
def rates_A_11_5_2_8_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.9.2. -/
@[req "REQ-38133-A.11.5.2.9.2-003"]
def rates_A_11_5_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.2.10.2. -/
@[req "REQ-38133-A.11.5.2.10.2-003" "REQ-38133-A.11.5.2.10.2-006"]
def rates_A_11_5_2_10_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.3.1.2. -/
@[req "REQ-38133-A.11.5.3.1.2-003"]
def rates_A_11_5_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.3.2.2. -/
@[req "REQ-38133-A.11.5.3.2.2-004"]
def rates_A_11_5_3_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.4.1.3. -/
@[req "REQ-38133-A.11.5.4.1.3-003"]
def rates_A_11_5_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.4.2.3. -/
@[req "REQ-38133-A.11.5.4.2.3-003"]
def rates_A_11_5_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.4.3.3. -/
@[req "REQ-38133-A.11.5.4.3.3-003"]
def rates_A_11_5_4_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.11.5.4.4.3. -/
@[req "REQ-38133-A.11.5.4.4.3-003"]
def rates_A_11_5_4_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_11_1_1_1_3,
      rates_A_11_1_1_2_3,
      rates_A_11_1_2_1_3,
      rates_A_11_1_3_1_3,
      rates_A_11_1_4_1_3,
      rates_A_11_1_4_2_2,
      rates_A_11_2_1_1_3,
      rates_A_11_2_1_2_3,
      rates_A_11_2_1_3_3,
      rates_A_11_2_1_4_3,
      rates_A_11_2_1_5_3,
      rates_A_11_2_1_6_3,
      rates_A_11_2_1_7_2,
      rates_A_11_2_1_8_2,
      rates_A_11_2_1_9_2,
      rates_A_11_2_2_1_1_2,
      rates_A_11_2_2_1_2_1,
      rates_A_11_2_2_1_4_2,
      rates_A_11_2_2_3_1_3,
      rates_A_11_2_2_3_2_3,
      rates_A_11_3_2_1_3,
      rates_A_11_4_1_2_2,
      rates_A_11_4_1_3_2,
      rates_A_11_4_4_1_2,
      rates_A_11_4_4_2_2,
      rates_A_11_4_5_1_2,
      rates_A_11_4_5_2_1_2,
      rates_A_11_4_5_2_2_2,
      rates_A_11_4_5_3_1_2,
      rates_A_11_5_1_1_3,
      rates_A_11_5_1_2_3,
      rates_A_11_5_2_3_2,
      rates_A_11_5_2_4_2,
      rates_A_11_5_2_5_2,
      rates_A_11_5_2_6_2,
      rates_A_11_5_2_7_2,
      rates_A_11_5_2_8_2,
      rates_A_11_5_2_9_2,
      rates_A_11_5_2_10_2,
      rates_A_11_5_3_1_2,
      rates_A_11_5_3_2_2,
      rates_A_11_5_4_1_3,
      rates_A_11_5_4_2_3,
      rates_A_11_5_4_3_3,
      rates_A_11_5_4_4_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A11
