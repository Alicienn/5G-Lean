/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.14 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A14

/-- Minimum rates of test clause A.14.1.1.3. -/
@[req "REQ-38133-A.14.1.1.3-003"]
def rates_A_14_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.2.3. -/
@[req "REQ-38133-A.14.1.2.3-003"]
def rates_A_14_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.3.3. -/
@[req "REQ-38133-A.14.1.3.3-002"]
def rates_A_14_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.4.3. -/
@[req "REQ-38133-A.14.1.4.3-003"]
def rates_A_14_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.5.3. -/
@[req "REQ-38133-A.14.1.5.3-003"]
def rates_A_14_1_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.14.1.5.3. -/
@[req "REQ-38133-A.14.1.5.3-001" "REQ-38133-A.14.1.5.3-002"]
def delays_A_14_1_5_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 },
    { event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.14.1.6.3. -/
@[req "REQ-38133-A.14.1.6.3-003"]
def rates_A_14_1_6_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.14.1.6.3. -/
@[req "REQ-38133-A.14.1.6.3-001" "REQ-38133-A.14.1.6.3-002"]
def delays_A_14_1_6_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 66000 },
    { event := .reselectLowerPriority, limitMs := 6000 }]

/-- Minimum rates of test clause A.14.1.7.3. -/
@[req "REQ-38133-A.14.1.7.3-002"]
def rates_A_14_1_7_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.14.1.7.3. -/
@[req "REQ-38133-A.14.1.7.3-001"]
def delays_A_14_1_7_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 36000 }]

/-- Minimum rates of test clause A.14.1.8.3. -/
@[req "REQ-38133-A.14.1.8.3-003"]
def rates_A_14_1_8_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.9.3. -/
@[req "REQ-38133-A.14.1.9.3-003"]
def rates_A_14_1_9_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.10.3. -/
@[req "REQ-38133-A.14.1.10.3-003"]
def rates_A_14_1_10_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.1.11.3. -/
@[req "REQ-38133-A.14.1.11.3-002"]
def rates_A_14_1_11_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.14.1.11.3. -/
@[req "REQ-38133-A.14.1.11.3-001"]
def delays_A_14_1_11_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.14.1.12.3. -/
@[req "REQ-38133-A.14.1.12.3-002"]
def rates_A_14_1_12_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.14.1.12.3. -/
@[req "REQ-38133-A.14.1.12.3-001"]
def delays_A_14_1_12_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.14.1.13.3. -/
@[req "REQ-38133-A.14.1.13.3-003"]
def rates_A_14_1_13_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.14.2.1.1.3. -/
@[req "REQ-38133-A.14.2.1.1.3-002"]
def rates_A_14_2_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.1.1.3. -/
@[req "REQ-38133-A.14.2.1.1.3-001"]
def delays_A_14_2_1_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.14.2.1.2.3. -/
@[req "REQ-38133-A.14.2.1.2.3-002"]
def rates_A_14_2_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.1.2.3. -/
@[req "REQ-38133-A.14.2.1.2.3-001"]
def delays_A_14_2_1_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.14.2.1.3.3. -/
@[req "REQ-38133-A.14.2.1.3.3-002"]
def rates_A_14_2_1_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.1.3.3. -/
@[req "REQ-38133-A.14.2.1.3.3-001"]
def delays_A_14_2_1_3_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 872 }]

/-- Minimum rates of test clause A.14.2.1.4.3. -/
@[req "REQ-38133-A.14.2.1.4.3-002"]
def rates_A_14_2_1_4_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.1.5.3. -/
@[req "REQ-38133-A.14.2.1.5.3-002"]
def rates_A_14_2_1_5_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.1.5.3. -/
@[req "REQ-38133-A.14.2.1.5.3-001"]
def delays_A_14_2_1_5_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 872 }]

/-- Minimum rates of test clause A.14.2.1.6.3. -/
@[req "REQ-38133-A.14.2.1.6.3-002"]
def rates_A_14_2_1_6_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.1.7.3. -/
@[req "REQ-38133-A.14.2.1.7.3-002"]
def rates_A_14_2_1_7_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.1.8.3. -/
@[req "REQ-38133-A.14.2.1.8.3-002"]
def rates_A_14_2_1_8_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.1.9.3. -/
@[req "REQ-38133-A.14.2.1.9.3-002"]
def rates_A_14_2_1_9_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.1.10.3. -/
@[req "REQ-38133-A.14.2.1.10.3-002"]
def rates_A_14_2_1_10_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.1.10.3. -/
@[req "REQ-38133-A.14.2.1.10.3-001"]
def delays_A_14_2_1_10_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.14.2.2.1.1.2. -/
@[req "REQ-38133-A.14.2.2.1.1.2-002"]
def rates_A_14_2_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.14.2.2.1.2.2. -/
@[req "REQ-38133-A.14.2.2.1.2.2-002"]
def rates_A_14_2_2_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.14.2.2.1.3.2. -/
@[req "REQ-38133-A.14.2.2.1.3.2-002"]
def rates_A_14_2_2_1_3_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.14.2.2.3.1.3. -/
@[req "REQ-38133-A.14.2.2.3.1.3-002"]
def rates_A_14_2_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.14.2.2.3.1.3. -/
@[req "REQ-38133-A.14.2.2.3.1.3-001"]
def delays_A_14_2_2_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.14.2.2.4.3. -/
@[req "REQ-38133-A.14.2.2.4.3-002"]
def rates_A_14_2_2_4_3 : List Rate :=
  [⟨.satelliteSwitches, 90⟩]

/-- Minimum rates of test clause A.14.2.2.5.3. -/
@[req "REQ-38133-A.14.2.2.5.3-002"]
def rates_A_14_2_2_5_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.2.6.3. -/
@[req "REQ-38133-A.14.2.2.6.3-002"]
def rates_A_14_2_2_6_3 : List Rate :=
  [⟨.satelliteSwitches, 90⟩]

/-- Minimum rates of test clause A.14.2.2.7.3. -/
@[req "REQ-38133-A.14.2.2.7.3-002"]
def rates_A_14_2_2_7_3 : List Rate :=
  [⟨.satelliteSwitches, 90⟩]

/-- Minimum rates of test clause A.14.2.2.8.3. -/
@[req "REQ-38133-A.14.2.2.8.3-002"]
def rates_A_14_2_2_8_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.14.2.3.3. -/
@[req "REQ-38133-A.14.2.3.3-002"]
def rates_A_14_2_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.3.3. -/
@[req "REQ-38133-A.14.2.3.3-001"]
def delays_A_14_2_3_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 92 }]

/-- Minimum rates of test clause A.14.2.4.3. -/
@[req "REQ-38133-A.14.2.4.3-002"]
def rates_A_14_2_4_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.4.3. -/
@[req "REQ-38133-A.14.2.4.3-001"]
def delays_A_14_2_4_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.14.2.11.3. -/
@[req "REQ-38133-A.14.2.11.3-002"]
def rates_A_14_2_11_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.14.2.11.3. -/
@[req "REQ-38133-A.14.2.11.3-001"]
def delays_A_14_2_11_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 892 }]

/-- Minimum rates of test clause A.14.3.2.1.3. -/
@[req "REQ-38133-A.14.3.2.1.3-003" "REQ-38133-A.14.3.2.1.3-006"]
def rates_A_14_3_2_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩,
    ⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.14.4.1.1.2. -/
@[req "REQ-38133-A.14.4.1.1.2-004"]
def rates_A_14_4_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.2.2. -/
@[req "REQ-38133-A.14.4.1.2.2-003"]
def rates_A_14_4_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.3.2. -/
@[req "REQ-38133-A.14.4.1.3.2-004"]
def rates_A_14_4_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.4.2. -/
@[req "REQ-38133-A.14.4.1.4.2-003"]
def rates_A_14_4_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.5.2. -/
@[req "REQ-38133-A.14.4.1.5.2-004"]
def rates_A_14_4_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.6.2. -/
@[req "REQ-38133-A.14.4.1.6.2-003"]
def rates_A_14_4_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.7.2. -/
@[req "REQ-38133-A.14.4.1.7.2-004"]
def rates_A_14_4_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.8.2. -/
@[req "REQ-38133-A.14.4.1.8.2-003"]
def rates_A_14_4_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.9.2. -/
@[req "REQ-38133-A.14.4.1.9.2-004"]
def rates_A_14_4_1_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.1.10.2. -/
@[req "REQ-38133-A.14.4.1.10.2-003"]
def rates_A_14_4_1_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.2.1.2. -/
@[req "REQ-38133-A.14.4.2.1.2-007"]
def rates_A_14_4_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.2.2.2. -/
@[req "REQ-38133-A.14.4.2.2.2-007"]
def rates_A_14_4_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.2.3.2. -/
@[req "REQ-38133-A.14.4.2.3.2-007"]
def rates_A_14_4_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.2.4.2. -/
@[req "REQ-38133-A.14.4.2.4.2-007"]
def rates_A_14_4_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.3.1.1.2. -/
@[req "REQ-38133-A.14.4.3.1.1.2-005"]
def rates_A_14_4_3_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.3.2.1.2. -/
@[req "REQ-38133-A.14.4.3.2.1.2-003"]
def rates_A_14_4_3_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.4.1.2. -/
@[req "REQ-38133-A.14.4.4.1.2-003"]
def rates_A_14_4_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.4.5.1.2. -/
@[req "REQ-38133-A.14.4.5.1.2-005"]
def rates_A_14_4_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.1.1.3. -/
@[req "REQ-38133-A.14.5.1.1.3-003"]
def rates_A_14_5_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.14.5.1.1.3. -/
@[req "REQ-38133-A.14.5.1.1.3-001"]
def delays_A_14_5_1_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.14.5.1.2.3. -/
@[req "REQ-38133-A.14.5.1.2.3-004"]
def rates_A_14_5_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.1.3.3. -/
@[req "REQ-38133-A.14.5.1.3.3-003"]
def rates_A_14_5_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.1.4.3. -/
@[req "REQ-38133-A.14.5.1.4.3-003"]
def rates_A_14_5_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.1.6.3. -/
@[req "REQ-38133-A.14.5.1.6.3-003"]
def rates_A_14_5_1_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.14.5.1.6.3. -/
@[req "REQ-38133-A.14.5.1.6.3-001"]
def delays_A_14_5_1_6_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1240 }]

/-- Minimum rates of test clause A.14.5.1.7.3. -/
@[req "REQ-38133-A.14.5.1.7.3-003"]
def rates_A_14_5_1_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.14.5.1.7.3. -/
@[req "REQ-38133-A.14.5.1.7.3-001"]
def delays_A_14_5_1_7_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.14.5.1.8.3. -/
@[req "REQ-38133-A.14.5.1.8.3-003"]
def rates_A_14_5_1_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.1.9.3. -/
@[req "REQ-38133-A.14.5.1.9.3-003"]
def rates_A_14_5_1_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.2.1.2. -/
@[req "REQ-38133-A.14.5.2.1.2-003"]
def rates_A_14_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.2.2.2. -/
@[req "REQ-38133-A.14.5.2.2.2-003" "REQ-38133-A.14.5.2.2.2-006"]
def rates_A_14_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.2.3.2. -/
@[req "REQ-38133-A.14.5.2.3.2-003"]
def rates_A_14_5_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.2.4.2. -/
@[req "REQ-38133-A.14.5.2.4.2-003"]
def rates_A_14_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.2.6.2. -/
@[req "REQ-38133-A.14.5.2.6.2-003"]
def rates_A_14_5_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.14.5.2.6.2. -/
@[req "REQ-38133-A.14.5.2.6.2-001"]
def delays_A_14_5_2_6_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280 }]

/-- Minimum rates of test clause A.14.5.2.7.3. -/
@[req "REQ-38133-A.14.5.2.7.3-003"]
def rates_A_14_5_2_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.14.5.2.7.3. -/
@[req "REQ-38133-A.14.5.2.7.3-001"]
def delays_A_14_5_2_7_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.14.5.2.8.3. -/
@[req "REQ-38133-A.14.5.2.8.3-004"]
def rates_A_14_5_2_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.2.9.2. -/
@[req "REQ-38133-A.14.5.2.9.2-003"]
def rates_A_14_5_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.3.1.3. -/
@[req "REQ-38133-A.14.5.3.1.3-003"]
def rates_A_14_5_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.3.2.3. -/
@[req "REQ-38133-A.14.5.3.2.3-003"]
def rates_A_14_5_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.3.3.3. -/
@[req "REQ-38133-A.14.5.3.3.3-003"]
def rates_A_14_5_3_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.3.4.3. -/
@[req "REQ-38133-A.14.5.3.4.3-003"]
def rates_A_14_5_3_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.5.3.5.3. -/
@[req "REQ-38133-A.14.5.3.5.3-004"]
def rates_A_14_5_3_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.14.6.4.3.3. -/
@[req "REQ-38133-A.14.6.4.3.3-004"]
def rates_A_14_6_4_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_14_1_1_3,
      rates_A_14_1_2_3,
      rates_A_14_1_3_3,
      rates_A_14_1_4_3,
      rates_A_14_1_5_3,
      rates_A_14_1_6_3,
      rates_A_14_1_7_3,
      rates_A_14_1_8_3,
      rates_A_14_1_9_3,
      rates_A_14_1_10_3,
      rates_A_14_1_11_3,
      rates_A_14_1_12_3,
      rates_A_14_1_13_3,
      rates_A_14_2_1_1_3,
      rates_A_14_2_1_2_3,
      rates_A_14_2_1_3_3,
      rates_A_14_2_1_4_3,
      rates_A_14_2_1_5_3,
      rates_A_14_2_1_6_3,
      rates_A_14_2_1_7_3,
      rates_A_14_2_1_8_3,
      rates_A_14_2_1_9_3,
      rates_A_14_2_1_10_3,
      rates_A_14_2_2_1_1_2,
      rates_A_14_2_2_1_2_2,
      rates_A_14_2_2_1_3_2,
      rates_A_14_2_2_3_1_3,
      rates_A_14_2_2_4_3,
      rates_A_14_2_2_5_3,
      rates_A_14_2_2_6_3,
      rates_A_14_2_2_7_3,
      rates_A_14_2_2_8_3,
      rates_A_14_2_3_3,
      rates_A_14_2_4_3,
      rates_A_14_2_11_3,
      rates_A_14_3_2_1_3,
      rates_A_14_4_1_1_2,
      rates_A_14_4_1_2_2,
      rates_A_14_4_1_3_2,
      rates_A_14_4_1_4_2,
      rates_A_14_4_1_5_2,
      rates_A_14_4_1_6_2,
      rates_A_14_4_1_7_2,
      rates_A_14_4_1_8_2,
      rates_A_14_4_1_9_2,
      rates_A_14_4_1_10_2,
      rates_A_14_4_2_1_2,
      rates_A_14_4_2_2_2,
      rates_A_14_4_2_3_2,
      rates_A_14_4_2_4_2,
      rates_A_14_4_3_1_1_2,
      rates_A_14_4_3_2_1_2,
      rates_A_14_4_4_1_2,
      rates_A_14_4_5_1_2,
      rates_A_14_5_1_1_3,
      rates_A_14_5_1_2_3,
      rates_A_14_5_1_3_3,
      rates_A_14_5_1_4_3,
      rates_A_14_5_1_6_3,
      rates_A_14_5_1_7_3,
      rates_A_14_5_1_8_3,
      rates_A_14_5_1_9_3,
      rates_A_14_5_2_1_2,
      rates_A_14_5_2_2_2,
      rates_A_14_5_2_3_2,
      rates_A_14_5_2_4_2,
      rates_A_14_5_2_6_2,
      rates_A_14_5_2_7_3,
      rates_A_14_5_2_8_3,
      rates_A_14_5_2_9_2,
      rates_A_14_5_3_1_3,
      rates_A_14_5_3_2_3,
      rates_A_14_5_3_3_3,
      rates_A_14_5_3_4_3,
      rates_A_14_5_3_5_3,
      rates_A_14_6_4_3_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A14
