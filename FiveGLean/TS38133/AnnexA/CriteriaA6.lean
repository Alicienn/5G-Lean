/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.6 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A6

/-- Minimum rates of test clause A.6.1.1.1.3. -/
@[req "REQ-38133-A.6.1.1.1.3-003"]
def rates_A_6_1_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.1.1.3. -/
@[req "REQ-38133-A.6.1.1.1.3-001" "REQ-38133-A.6.1.1.1.3-002"]
def delays_A_6_1_1_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 34000 },
    { event := .reselectAlreadyDetected, limitMs := 8000 }]

/-- Minimum rates of test clause A.6.1.1.2.3. -/
@[req "REQ-38133-A.6.1.1.2.3-003"]
def rates_A_6_1_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.1.2.3. -/
@[req "REQ-38133-A.6.1.1.2.3-001" "REQ-38133-A.6.1.1.2.3-002"]
def delays_A_6_1_1_2_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 },
    { event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.6.1.1.3.3. -/
@[req "REQ-38133-A.6.1.1.3.3-003"]
def rates_A_6_1_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.1.3.3. -/
@[req "REQ-38133-A.6.1.1.3.3-001" "REQ-38133-A.6.1.1.3.3-002"]
def delays_A_6_1_1_3_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 17000 },
    { event := .reselectAlreadyDetected, limitMs := 17000 }]

/-- Minimum rates of test clause A.6.1.1.4.3. -/
@[req "REQ-38133-A.6.1.1.4.3-002"]
def rates_A_6_1_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.6.1.1.5.3. -/
@[req "REQ-38133-A.6.1.1.5.3-003"]
def rates_A_6_1_1_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.6.1.1.6.3. -/
@[req "REQ-38133-A.6.1.1.6.3-003"]
def rates_A_6_1_1_6_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.6.1.1.7.3. -/
@[req "REQ-38133-A.6.1.1.7.3-003"]
def rates_A_6_1_1_7_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.1.7.3. -/
@[req "REQ-38133-A.6.1.1.7.3-001" "REQ-38133-A.6.1.1.7.3-002"]
def delays_A_6_1_1_7_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 4000 },
    { event := .reselectAlreadyDetected, limitMs := 3000 }]

/-- Minimum rates of test clause A.6.1.1.8.3. -/
@[req "REQ-38133-A.6.1.1.8.3-003"]
def rates_A_6_1_1_8_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.1.8.3. -/
@[req "REQ-38133-A.6.1.1.8.3-001" "REQ-38133-A.6.1.1.8.3-002"]
def delays_A_6_1_1_8_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 5000 },
    { event := .reselectAlreadyDetected, limitMs := 3000 }]

/-- Minimum rates of test clause A.6.1.1.9.3. -/
@[req "REQ-38133-A.6.1.1.9.3-003"]
def rates_A_6_1_1_9_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.6.1.1.10.3. -/
@[req "REQ-38133-A.6.1.1.10.3-002"]
def rates_A_6_1_1_10_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.6.1.1.11.3. -/
@[req "REQ-38133-A.6.1.1.11.3-002"]
def rates_A_6_1_1_11_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.6.1.2.1.3. -/
@[req "REQ-38133-A.6.1.2.1.3-002"]
def rates_A_6_1_2_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.2.1.3. -/
@[req "REQ-38133-A.6.1.2.1.3-001"]
def delays_A_6_1_2_1_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.6.1.2.2.3. -/
@[req "REQ-38133-A.6.1.2.2.3-002"]
def rates_A_6_1_2_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.2.2.3. -/
@[req "REQ-38133-A.6.1.2.2.3-001"]
def delays_A_6_1_2_2_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.6.1.2.3.3. -/
@[req "REQ-38133-A.6.1.2.3.3-002"]
def rates_A_6_1_2_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.2.3.3. -/
@[req "REQ-38133-A.6.1.2.3.3-001"]
def delays_A_6_1_2_3_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 17000 }]

/-- Minimum rates of test clause A.6.1.2.4.3. -/
@[req "REQ-38133-A.6.1.2.4.3-002"]
def rates_A_6_1_2_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.2.4.3. -/
@[req "REQ-38133-A.6.1.2.4.3-001"]
def delays_A_6_1_2_4_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 17000 }]

/-- Minimum rates of test clause A.6.1.2.5.3. -/
@[req "REQ-38133-A.6.1.2.5.3-002"]
def rates_A_6_1_2_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.1.2.5.3. -/
@[req "REQ-38133-A.6.1.2.5.3-001"]
def delays_A_6_1_2_5_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 3000 }]

/-- Minimum rates of test clause A.6.2.1.3. -/
@[req "REQ-38133-A.6.2.1.3-004"]
def rates_A_6_2_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.2.2.1.3. -/
@[req "REQ-38133-A.6.2.2.1.3-002"]
def rates_A_6_2_2_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.6.2.2.1.3. -/
@[req "REQ-38133-A.6.2.2.1.3-001"]
def delays_A_6_2_2_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 119000 }]

/-- Minimum rates of test clause A.6.3.1.1.3. -/
@[req "REQ-38133-A.6.3.1.1.3-002"]
def rates_A_6_3_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.1.3. -/
@[req "REQ-38133-A.6.3.1.1.3-001"]
def delays_A_6_3_1_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.2.3. -/
@[req "REQ-38133-A.6.3.1.2.3-002"]
def rates_A_6_3_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.2.3. -/
@[req "REQ-38133-A.6.3.1.2.3-001"]
def delays_A_6_3_1_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 92 }]

/-- Minimum rates of test clause A.6.3.1.3.3. -/
@[req "REQ-38133-A.6.3.1.3.3-002"]
def rates_A_6_3_1_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.3.3. -/
@[req "REQ-38133-A.6.3.1.3.3-001"]
def delays_A_6_3_1_3_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.6.3.1.4.2. -/
@[req "REQ-38133-A.6.3.1.4.2-002"]
def rates_A_6_3_1_4_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.4.2. -/
@[req "REQ-38133-A.6.3.1.4.2-001"]
def delays_A_6_3_1_4_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 85 }]

/-- Minimum rates of test clause A.6.3.1.5.2. -/
@[req "REQ-38133-A.6.3.1.5.2-002"]
def rates_A_6_3_1_5_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.5.2. -/
@[req "REQ-38133-A.6.3.1.5.2-001"]
def delays_A_6_3_1_5_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 165 }]

/-- Minimum rates of test clause A.6.3.1.6.2. -/
@[req "REQ-38133-A.6.3.1.6.2-002"]
def rates_A_6_3_1_6_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.6.3.1.7.3. -/
@[req "REQ-38133-A.6.3.1.7.3-002"]
def rates_A_6_3_1_7_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.7.3. -/
@[req "REQ-38133-A.6.3.1.7.3-001"]
def delays_A_6_3_1_7_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.8.3. -/
@[req "REQ-38133-A.6.3.1.8.3-002"]
def rates_A_6_3_1_8_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.8.3. -/
@[req "REQ-38133-A.6.3.1.8.3-001"]
def delays_A_6_3_1_8_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.9.3. -/
@[req "REQ-38133-A.6.3.1.9.3-003"]
def rates_A_6_3_1_9_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.9.3. -/
@[req "REQ-38133-A.6.3.1.9.3-001"]
def delays_A_6_3_1_9_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.10.3. -/
@[req "REQ-38133-A.6.3.1.10.3-003"]
def rates_A_6_3_1_10_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.10.3. -/
@[req "REQ-38133-A.6.3.1.10.3-001"]
def delays_A_6_3_1_10_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.11.3. -/
@[req "REQ-38133-A.6.3.1.11.3-003" "REQ-38133-A.6.3.1.11.3-006"]
def rates_A_6_3_1_11_3 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.11.3. -/
@[req "REQ-38133-A.6.3.1.11.3-001"]
def delays_A_6_3_1_11_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.12.3. -/
@[req "REQ-38133-A.6.3.1.12.3-003" "REQ-38133-A.6.3.1.12.3-006"]
def rates_A_6_3_1_12_3 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.12.3. -/
@[req "REQ-38133-A.6.3.1.12.3-001"]
def delays_A_6_3_1_12_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.6.3.1.13.2. -/
@[req "REQ-38133-A.6.3.1.13.2-003"]
def rates_A_6_3_1_13_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.13.2. -/
@[req "REQ-38133-A.6.3.1.13.2-001" "REQ-38133-A.6.3.1.13.2-002"]
def delays_A_6_3_1_13_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 175 },
    { event := .prachToCell3, limitMs := 270 }]

/-- Minimum rates of test clause A.6.3.1.15.3. -/
@[req "REQ-38133-A.6.3.1.15.3-002"]
def rates_A_6_3_1_15_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.15.3. -/
@[req "REQ-38133-A.6.3.1.15.3-001"]
def delays_A_6_3_1_15_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.6.3.1.16.3. -/
@[req "REQ-38133-A.6.3.1.16.3-002"]
def rates_A_6_3_1_16_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.16.3. -/
@[req "REQ-38133-A.6.3.1.16.3-001"]
def delays_A_6_3_1_16_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 212 }]

/-- Minimum rates of test clause A.6.3.1.18.3. -/
@[req "REQ-38133-A.6.3.1.18.3-002"]
def rates_A_6_3_1_18_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.6.3.1.18.3. -/
@[req "REQ-38133-A.6.3.1.18.3-001"]
def delays_A_6_3_1_18_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.6.3.2.1.1.2. -/
@[req "REQ-38133-A.6.3.2.1.1.2-002"]
def rates_A_6_3_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.6.3.2.1.2.2. -/
@[req "REQ-38133-A.6.3.2.1.2.2-002"]
def rates_A_6_3_2_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.6.3.2.1.3.2. -/
@[req "REQ-38133-A.6.3.2.1.3.2-002"]
def rates_A_6_3_2_1_3_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.6.3.2.3.1.3. -/
@[req "REQ-38133-A.6.3.2.3.1.3-002"]
def rates_A_6_3_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.6.3.2.3.1.3. -/
@[req "REQ-38133-A.6.3.2.3.1.3-001"]
def delays_A_6_3_2_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.6.3.2.3.2.3. -/
@[req "REQ-38133-A.6.3.2.3.2.3-002"]
def rates_A_6_3_2_3_2_3 : List Rate :=
  [⟨.redirectionToEutran, 90⟩]

/-- Delay bounds of test clause A.6.3.2.3.2.3. -/
@[req "REQ-38133-A.6.3.2.3.2.3-001"]
def delays_A_6_3_2_3_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2205 }]

/-- Minimum rates of test clause A.6.3.2.4.1.3. -/
@[req "REQ-38133-A.6.3.2.4.1.3-005"]
def rates_A_6_3_2_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.3.2.4.2.3. -/
@[req "REQ-38133-A.6.3.2.4.2.3-004"]
def rates_A_6_3_2_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.3.2.4.3.3. -/
@[req "REQ-38133-A.6.3.2.4.3.3-005"]
def rates_A_6_3_2_4_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.3.3.3.2. -/
@[req "REQ-38133-A.6.3.3.3.2-004"]
def rates_A_6_3_3_3_2 : List Rate :=
  [⟨.conditionalHandovers, 90⟩]

/-- Minimum rates of test clause A.6.3.4.1.3. -/
@[req "REQ-38133-A.6.3.4.1.3-002"]
def rates_A_6_3_4_1_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.4.2.3. -/
@[req "REQ-38133-A.6.3.4.2.3-002"]
def rates_A_6_3_4_2_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.4.3.3. -/
@[req "REQ-38133-A.6.3.4.3.3-002"]
def rates_A_6_3_4_3_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.4.4.3. -/
@[req "REQ-38133-A.6.3.4.4.3-002"]
def rates_A_6_3_4_4_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.5.1.3. -/
@[req "REQ-38133-A.6.3.5.1.3-002"]
def rates_A_6_3_5_1_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.6.1.3. -/
@[req "REQ-38133-A.6.3.6.1.3-002"]
def rates_A_6_3_6_1_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.6.2.3. -/
@[req "REQ-38133-A.6.3.6.2.3-011"]
def rates_A_6_3_6_2_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.6.3.3. -/
@[req "REQ-38133-A.6.3.6.3.3-009"]
def rates_A_6_3_6_3_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.3.6.4.3. -/
@[req "REQ-38133-A.6.3.6.4.3-009"]
def rates_A_6_3_6_4_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.6.4.3.1.3. -/
@[req "REQ-38133-A.6.4.3.1.3-003"]
def rates_A_6_4_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.6.4.3.2.3. -/
@[req "REQ-38133-A.6.4.3.2.3-003"]
def rates_A_6_4_3_2_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.6.5.1.1.2. -/
@[req "REQ-38133-A.6.5.1.1.2-004"]
def rates_A_6_5_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.2.2. -/
@[req "REQ-38133-A.6.5.1.2.2-003"]
def rates_A_6_5_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.3.2. -/
@[req "REQ-38133-A.6.5.1.3.2-004"]
def rates_A_6_5_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.4.2. -/
@[req "REQ-38133-A.6.5.1.4.2-003"]
def rates_A_6_5_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.5.2. -/
@[req "REQ-38133-A.6.5.1.5.2-004"]
def rates_A_6_5_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.6.2. -/
@[req "REQ-38133-A.6.5.1.6.2-003"]
def rates_A_6_5_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.7.2. -/
@[req "REQ-38133-A.6.5.1.7.2-004"]
def rates_A_6_5_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.8.2. -/
@[req "REQ-38133-A.6.5.1.8.2-003"]
def rates_A_6_5_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.9.2. -/
@[req "REQ-38133-A.6.5.1.9.2-004"]
def rates_A_6_5_1_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.12.2. -/
@[req "REQ-38133-A.6.5.1.12.2-004"]
def rates_A_6_5_1_12_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.17.2. -/
@[req "REQ-38133-A.6.5.1.17.2-004"]
def rates_A_6_5_1_17_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.18.2. -/
@[req "REQ-38133-A.6.5.1.18.2-003"]
def rates_A_6_5_1_18_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.1.19.2. -/
@[req "REQ-38133-A.6.5.1.19.2-003"]
def rates_A_6_5_1_19_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.2.1A.2. -/
@[req "REQ-38133-A.6.5.2.1A.2-007"]
def rates_A_6_5_2_1A_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.2.1.2. -/
@[req "REQ-38133-A.6.5.2.1.2-007"]
def rates_A_6_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.2.2.3. -/
@[req "REQ-38133-A.6.5.2.2.3-003"]
def rates_A_6_5_2_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.2.3.3. -/
@[req "REQ-38133-A.6.5.2.3.3-004"]
def rates_A_6_5_2_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.2.4.3. -/
@[req "REQ-38133-A.6.5.2.4.3-003"]
def rates_A_6_5_2_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.2.5.2. -/
@[req "REQ-38133-A.6.5.2.5.2-004"]
def rates_A_6_5_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.3.4.2. -/
@[req "REQ-38133-A.6.5.3.4.2-004"]
def rates_A_6_5_3_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.3.21.2. -/
@[req "REQ-38133-A.6.5.3.21.2-004"]
def rates_A_6_5_3_21_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.3.22.2. -/
@[req "REQ-38133-A.6.5.3.22.2-004"]
def rates_A_6_5_3_22_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.3.24.2. -/
@[req "REQ-38133-A.6.5.3.24.2-004"]
def rates_A_6_5_3_24_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.3.25.2. -/
@[req "REQ-38133-A.6.5.3.25.2-003"]
def rates_A_6_5_3_25_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.1.2. -/
@[req "REQ-38133-A.6.5.5.1.2-007"]
def rates_A_6_5_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.2.2. -/
@[req "REQ-38133-A.6.5.5.2.2-007"]
def rates_A_6_5_5_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.3.2. -/
@[req "REQ-38133-A.6.5.5.3.2-007"]
def rates_A_6_5_5_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.4.2. -/
@[req "REQ-38133-A.6.5.5.4.2-007"]
def rates_A_6_5_5_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.5.2. -/
@[req "REQ-38133-A.6.5.5.5.2-009"]
def rates_A_6_5_5_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.6.2. -/
@[req "REQ-38133-A.6.5.5.6.2-009"]
def rates_A_6_5_5_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.7.2. -/
@[req "REQ-38133-A.6.5.5.7.2-007"]
def rates_A_6_5_5_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.5.9.2. -/
@[req "REQ-38133-A.6.5.5.9.2-007"]
def rates_A_6_5_5_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.1.1.2. -/
@[req "REQ-38133-A.6.5.6.1.1.2-005" "REQ-38133-A.6.5.6.1.1.2-009"]
def rates_A_6_5_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.1.2.2. -/
@[req "REQ-38133-A.6.5.6.1.2.2-005"]
def rates_A_6_5_6_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.2.1.2. -/
@[req "REQ-38133-A.6.5.6.2.1.2-003"]
def rates_A_6_5_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.3.1.2. -/
@[req "REQ-38133-A.6.5.6.3.1.2-005" "REQ-38133-A.6.5.6.3.1.2-009"]
def rates_A_6_5_6_3_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.4.1.2. -/
@[req "REQ-38133-A.6.5.6.4.1.2-005"]
def rates_A_6_5_6_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.4.2.2. -/
@[req "REQ-38133-A.6.5.6.4.2.2-005"]
def rates_A_6_5_6_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.6.5.1.2. -/
@[req "REQ-38133-A.6.5.6.5.1.2-004"]
def rates_A_6_5_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7A.1.2. -/
@[req "REQ-38133-A.6.5.7A.1.2-002"]
def rates_A_6_5_7A_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7A.2.2. -/
@[req "REQ-38133-A.6.5.7A.2.2-002"]
def rates_A_6_5_7A_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7B.1.2. -/
@[req "REQ-38133-A.6.5.7B.1.2-002"]
def rates_A_6_5_7B_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7B.2.2. -/
@[req "REQ-38133-A.6.5.7B.2.2-002"]
def rates_A_6_5_7B_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7C.1.2. -/
@[req "REQ-38133-A.6.5.7C.1.2-002"]
def rates_A_6_5_7C_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7C.2.2. -/
@[req "REQ-38133-A.6.5.7C.2.2-002"]
def rates_A_6_5_7C_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7D.1.2. -/
@[req "REQ-38133-A.6.5.7D.1.2-002"]
def rates_A_6_5_7D_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7D.2.2. -/
@[req "REQ-38133-A.6.5.7D.2.2-002"]
def rates_A_6_5_7D_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7D.3.2. -/
@[req "REQ-38133-A.6.5.7D.3.2-002"]
def rates_A_6_5_7D_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7D.4.2. -/
@[req "REQ-38133-A.6.5.7D.4.2-002"]
def rates_A_6_5_7D_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7.1.2. -/
@[req "REQ-38133-A.6.5.7.1.2-002"]
def rates_A_6_5_7_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.7.2.2. -/
@[req "REQ-38133-A.6.5.7.2.2-002"]
def rates_A_6_5_7_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.8.1.2. -/
@[req "REQ-38133-A.6.5.8.1.2-003"]
def rates_A_6_5_8_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.9.1.2. -/
@[req "REQ-38133-A.6.5.9.1.2-005"]
def rates_A_6_5_9_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.9.2.2. -/
@[req "REQ-38133-A.6.5.9.2.2-005"]
def rates_A_6_5_9_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.10.1.3. -/
@[req "REQ-38133-A.6.5.10.1.3-006"]
def rates_A_6_5_10_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.12.1.3. -/
@[req "REQ-38133-A.6.5.12.1.3-005"]
def rates_A_6_5_12_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.12.2.3. -/
@[req "REQ-38133-A.6.5.12.2.3-005"]
def rates_A_6_5_12_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.12.3.3. -/
@[req "REQ-38133-A.6.5.12.3.3-005"]
def rates_A_6_5_12_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.12.4.3. -/
@[req "REQ-38133-A.6.5.12.4.3-005"]
def rates_A_6_5_12_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.5.13.1.2. -/
@[req "REQ-38133-A.6.5.13.1.2-005"]
def rates_A_6_5_13_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.1.1.3. -/
@[req "REQ-38133-A.6.6.1.1.3-003"]
def rates_A_6_6_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.1.3. -/
@[req "REQ-38133-A.6.6.1.1.3-001"]
def delays_A_6_6_1_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.1.2.3. -/
@[req "REQ-38133-A.6.6.1.2.3-004"]
def rates_A_6_6_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.2.3. -/
@[req "REQ-38133-A.6.6.1.2.3-001" "REQ-38133-A.6.6.1.2.3-002"]
def delays_A_6_6_1_2_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Minimum rates of test clause A.6.6.1.3.3. -/
@[req "REQ-38133-A.6.6.1.3.3-003"]
def rates_A_6_6_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.3.3. -/
@[req "REQ-38133-A.6.6.1.3.3-001"]
def delays_A_6_6_1_3_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.1.4.3. -/
@[req "REQ-38133-A.6.6.1.4.3-004"]
def rates_A_6_6_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.4.3. -/
@[req "REQ-38133-A.6.6.1.4.3-001" "REQ-38133-A.6.6.1.4.3-002"]
def delays_A_6_6_1_4_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Minimum rates of test clause A.6.6.1.5.3. -/
@[req "REQ-38133-A.6.6.1.5.3-003"]
def rates_A_6_6_1_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.5.3. -/
@[req "REQ-38133-A.6.6.1.5.3-001"]
def delays_A_6_6_1_5_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.6.6.1.6.3. -/
@[req "REQ-38133-A.6.6.1.6.3-003"]
def rates_A_6_6_1_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.6.3. -/
@[req "REQ-38133-A.6.6.1.6.3-001"]
def delays_A_6_6_1_6_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.6.6.1.7.3. -/
@[req "REQ-38133-A.6.6.1.7.3-003"]
def rates_A_6_6_1_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.7.3. -/
@[req "REQ-38133-A.6.6.1.7.3-001"]
def delays_A_6_6_1_7_3 : List Delay :=
  [{ event := .a3Report, limitMs := 5120 }]

/-- Minimum rates of test clause A.6.6.1.8.3. -/
@[req "REQ-38133-A.6.6.1.8.3-003"]
def rates_A_6_6_1_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.8.3. -/
@[req "REQ-38133-A.6.6.1.8.3-001"]
def delays_A_6_6_1_8_3 : List Delay :=
  [{ event := .a6Report, limitMs := 5760 }]

/-- Minimum rates of test clause A.6.6.1.9.3. -/
@[req "REQ-38133-A.6.6.1.9.3-003"]
def rates_A_6_6_1_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.9.3. -/
@[req "REQ-38133-A.6.6.1.9.3-001"]
def delays_A_6_6_1_9_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.1.11.3. -/
@[req "REQ-38133-A.6.6.1.11.3-003"]
def rates_A_6_6_1_11_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.11.3. -/
@[req "REQ-38133-A.6.6.1.11.3-001"]
def delays_A_6_6_1_11_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.6.6.1.13.3. -/
@[req "REQ-38133-A.6.6.1.13.3-003"]
def rates_A_6_6_1_13_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.1.14.3. -/
@[req "REQ-38133-A.6.6.1.14.3-002"]
def rates_A_6_6_1_14_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.1.15.3. -/
@[req "REQ-38133-A.6.6.1.15.3-003"]
def rates_A_6_6_1_15_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.15.3. -/
@[req "REQ-38133-A.6.6.1.15.3-001"]
def delays_A_6_6_1_15_3 : List Delay :=
  [{ event := .a3Report, limitMs := 2720 }]

/-- Minimum rates of test clause A.6.6.1.16.2. -/
@[req "REQ-38133-A.6.6.1.16.2-006"]
def rates_A_6_6_1_16_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.1.17.2. -/
@[req "REQ-38133-A.6.6.1.17.2-003"]
def rates_A_6_6_1_17_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.1.18.3. -/
@[req "REQ-38133-A.6.6.1.18.3-003"]
def rates_A_6_6_1_18_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.18.3. -/
@[req "REQ-38133-A.6.6.1.18.3-001"]
def delays_A_6_6_1_18_3 : List Delay :=
  [{ event := .a6Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.1.19.3. -/
@[req "REQ-38133-A.6.6.1.19.3-004"]
def rates_A_6_6_1_19_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.1.19.3. -/
@[req "REQ-38133-A.6.6.1.19.3-001" "REQ-38133-A.6.6.1.19.3-002"]
def delays_A_6_6_1_19_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 },
    { event := .a6Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.1.20.3. -/
@[req "REQ-38133-A.6.6.1.20.3-003"]
def rates_A_6_6_1_20_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.2.1.2. -/
@[req "REQ-38133-A.6.6.2.1.2-003"]
def rates_A_6_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.1.2. -/
@[req "REQ-38133-A.6.6.2.1.2-001"]
def delays_A_6_6_2_1_2 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.6.6.2.2.2. -/
@[req "REQ-38133-A.6.6.2.2.2-003" "REQ-38133-A.6.6.2.2.2-006"]
def rates_A_6_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.2.5.2. -/
@[req "REQ-38133-A.6.6.2.5.2-003"]
def rates_A_6_6_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.5.2. -/
@[req "REQ-38133-A.6.6.2.5.2-001"]
def delays_A_6_6_2_5_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1040 }]

/-- Minimum rates of test clause A.6.6.2.6.2. -/
@[req "REQ-38133-A.6.6.2.6.2-003" "REQ-38133-A.6.6.2.6.2-006"]
def rates_A_6_6_2_6_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.2.9.2. -/
@[req "REQ-38133-A.6.6.2.9.2-003"]
def rates_A_6_6_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.9.2. -/
@[req "REQ-38133-A.6.6.2.9.2-001"]
def delays_A_6_6_2_9_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280 }]

/-- Minimum rates of test clause A.6.6.2.10.2. -/
@[req "REQ-38133-A.6.6.2.10.2-003" "REQ-38133-A.6.6.2.10.2-006" "REQ-38133-A.6.6.2.10.2-011"]
def rates_A_6_6_2_10_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.10.2. -/
@[req "REQ-38133-A.6.6.2.10.2-001" "REQ-38133-A.6.6.2.10.2-004" "REQ-38133-A.6.6.2.10.2-009"]
def delays_A_6_6_2_10_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1120 },
    { event := .a3Report, limitMs := 920 },
    { event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.2.12.2. -/
@[req "REQ-38133-A.6.6.2.12.2-003"]
def rates_A_6_6_2_12_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.12.2. -/
@[req "REQ-38133-A.6.6.2.12.2-001"]
def delays_A_6_6_2_12_2 : List Delay :=
  [{ event := .a3Report, limitMs := 2240 }]

/-- Minimum rates of test clause A.6.6.2.13.2. -/
@[req "REQ-38133-A.6.6.2.13.2-007"]
def rates_A_6_6_2_13_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.13.2. -/
@[req "REQ-38133-A.6.6.2.13.2-002" "REQ-38133-A.6.6.2.13.2-005"]
def delays_A_6_6_2_13_2 : List Delay :=
  [{ event := .a3Report, limitMs := 920 },
    { event := .a3Report, limitMs := 1280 }]

/-- Minimum rates of test clause A.6.6.2.14.2. -/
@[req "REQ-38133-A.6.6.2.14.2-003"]
def rates_A_6_6_2_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.14.2. -/
@[req "REQ-38133-A.6.6.2.14.2-001"]
def delays_A_6_6_2_14_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280 }]

/-- Minimum rates of test clause A.6.6.2.16.3. -/
@[req "REQ-38133-A.6.6.2.16.3-003"]
def rates_A_6_6_2_16_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.2.16.3. -/
@[req "REQ-38133-A.6.6.2.16.3-001"]
def delays_A_6_6_2_16_3 : List Delay :=
  [{ event := .a2Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.2.17.3. -/
@[req "REQ-38133-A.6.6.2.17.3-003"]
def rates_A_6_6_2_17_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.2.18.2. -/
@[req "REQ-38133-A.6.6.2.18.2-003"]
def rates_A_6_6_2_18_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.3.1.2. -/
@[req "REQ-38133-A.6.6.3.1.2-003"]
def rates_A_6_6_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.3.2.2. -/
@[req "REQ-38133-A.6.6.3.2.2-004"]
def rates_A_6_6_3_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.3.3.2. -/
@[req "REQ-38133-A.6.6.3.3.2-003"]
def rates_A_6_6_3_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.1.3. -/
@[req "REQ-38133-A.6.6.4.1.3-003"]
def rates_A_6_6_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.2.3. -/
@[req "REQ-38133-A.6.6.4.2.3-003"]
def rates_A_6_6_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.3.3. -/
@[req "REQ-38133-A.6.6.4.3.3-003"]
def rates_A_6_6_4_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.4.3. -/
@[req "REQ-38133-A.6.6.4.4.3-003"]
def rates_A_6_6_4_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.5.3. -/
@[req "REQ-38133-A.6.6.4.5.3-003"]
def rates_A_6_6_4_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.6.3. -/
@[req "REQ-38133-A.6.6.4.6.3-003"]
def rates_A_6_6_4_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.9.3. -/
@[req "REQ-38133-A.6.6.4.9.3-003"]
def rates_A_6_6_4_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.10.3. -/
@[req "REQ-38133-A.6.6.4.10.3-003"]
def rates_A_6_6_4_10_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.11.3. -/
@[req "REQ-38133-A.6.6.4.11.3-005"]
def rates_A_6_6_4_11_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.12.3. -/
@[req "REQ-38133-A.6.6.4.12.3-005"]
def rates_A_6_6_4_12_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.13.3. -/
@[req "REQ-38133-A.6.6.4.13.3-003"]
def rates_A_6_6_4_13_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.14.3. -/
@[req "REQ-38133-A.6.6.4.14.3-003"]
def rates_A_6_6_4_14_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.4.15.3. -/
@[req "REQ-38133-A.6.6.4.15.3-003"]
def rates_A_6_6_4_15_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.5.1.2. -/
@[req "REQ-38133-A.6.6.5.1.2-003"]
def rates_A_6_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.6.1.3. -/
@[req "REQ-38133-A.6.6.6.1.3-003"]
def rates_A_6_6_6_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.6.2.3. -/
@[req "REQ-38133-A.6.6.6.2.3-004"]
def rates_A_6_6_6_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.7.1.3. -/
@[req "REQ-38133-A.6.6.7.1.3-004"]
def rates_A_6_6_7_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.7.2.2. -/
@[req "REQ-38133-A.6.6.7.2.2-003"]
def rates_A_6_6_7_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.8.1.3. -/
@[req "REQ-38133-A.6.6.8.1.3-003"]
def rates_A_6_6_8_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.8.2.3. -/
@[req "REQ-38133-A.6.6.8.2.3-003"]
def rates_A_6_6_8_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.8.3.3. -/
@[req "REQ-38133-A.6.6.8.3.3-003"]
def rates_A_6_6_8_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.8.4.3. -/
@[req "REQ-38133-A.6.6.8.4.3-003"]
def rates_A_6_6_8_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.8.5.3. -/
@[req "REQ-38133-A.6.6.8.5.3-003"]
def rates_A_6_6_8_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.9.1.2. -/
@[req "REQ-38133-A.6.6.9.1.2-005"]
def rates_A_6_6_9_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.9.2.2. -/
@[req "REQ-38133-A.6.6.9.2.2-003"]
def rates_A_6_6_9_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.9.3.2. -/
@[req "REQ-38133-A.6.6.9.3.2-003"]
def rates_A_6_6_9_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.9.4.2. -/
@[req "REQ-38133-A.6.6.9.4.2-003"]
def rates_A_6_6_9_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.10.1.2. -/
@[req "REQ-38133-A.6.6.10.1.2-003"]
def rates_A_6_6_10_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.11.1.2. -/
@[req "REQ-38133-A.6.6.11.1.2-003"]
def rates_A_6_6_11_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.13.1.2. -/
@[req "REQ-38133-A.6.6.13.1.2-002"]
def rates_A_6_6_13_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.13.2.2. -/
@[req "REQ-38133-A.6.6.13.2.2-002"]
def rates_A_6_6_13_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.13.3.2. -/
@[req "REQ-38133-A.6.6.13.3.2-002"]
def rates_A_6_6_13_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.13.4.1. -/
@[req "REQ-38133-A.6.6.13.4.1-007"]
def rates_A_6_6_13_4_1 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.16.1.2. -/
@[req "REQ-38133-A.6.6.16.1.2-002"]
def rates_A_6_6_16_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.16.2.2. -/
@[req "REQ-38133-A.6.6.16.2.2-002"]
def rates_A_6_6_16_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.16.3.2. -/
@[req "REQ-38133-A.6.6.16.3.2-002"]
def rates_A_6_6_16_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.17.1.3. -/
@[req "REQ-38133-A.6.6.17.1.3-005"]
def rates_A_6_6_17_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.17.1.3. -/
@[req "REQ-38133-A.6.6.17.1.3-003"]
def delays_A_6_6_17_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.17.2.3. -/
@[req "REQ-38133-A.6.6.17.2.3-004"]
def rates_A_6_6_17_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.17.2.3. -/
@[req "REQ-38133-A.6.6.17.2.3-002"]
def delays_A_6_6_17_2_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.18.1.2. -/
@[req "REQ-38133-A.6.6.18.1.2-003"]
def rates_A_6_6_18_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.18.2.2. -/
@[req "REQ-38133-A.6.6.18.2.2-003"]
def rates_A_6_6_18_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.18.2.2. -/
@[req "REQ-38133-A.6.6.18.2.2-001"]
def delays_A_6_6_18_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280 }]

/-- Minimum rates of test clause A.6.6.18.3.2. -/
@[req "REQ-38133-A.6.6.18.3.2-004"]
def rates_A_6_6_18_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.18.4.2. -/
@[req "REQ-38133-A.6.6.18.4.2-005"]
def rates_A_6_6_18_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.18.4.2. -/
@[req "REQ-38133-A.6.6.18.4.2-001"]
def delays_A_6_6_18_4_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280 }]

/-- Minimum rates of test clause A.6.6.19.1.3. -/
@[req "REQ-38133-A.6.6.19.1.3-003"]
def rates_A_6_6_19_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.19.1.3. -/
@[req "REQ-38133-A.6.6.19.1.3-001"]
def delays_A_6_6_19_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.19.2.3. -/
@[req "REQ-38133-A.6.6.19.2.3-004"]
def rates_A_6_6_19_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.19.3.3. -/
@[req "REQ-38133-A.6.6.19.3.3-004"]
def rates_A_6_6_19_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.19.4.3. -/
@[req "REQ-38133-A.6.6.19.4.3-005"]
def rates_A_6_6_19_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.19.4.3. -/
@[req "REQ-38133-A.6.6.19.4.3-001"]
def delays_A_6_6_19_4_3 : List Delay :=
  [{ event := .a6Report, limitMs := 1600 }]

/-- Minimum rates of test clause A.6.6.22.1.2. -/
@[req "REQ-38133-A.6.6.22.1.2-009"]
def rates_A_6_6_22_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.22.2.3. -/
@[req "REQ-38133-A.6.6.22.2.3-007"]
def rates_A_6_6_22_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.23.1.2. -/
@[req "REQ-38133-A.6.6.23.1.2-004"]
def rates_A_6_6_23_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.23.2.2. -/
@[req "REQ-38133-A.6.6.23.2.2-004"]
def rates_A_6_6_23_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.23.3.3. -/
@[req "REQ-38133-A.6.6.23.3.3-005"]
def rates_A_6_6_23_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.23.3.3. -/
@[req "REQ-38133-A.6.6.23.3.3-001"]
def delays_A_6_6_23_3_3 : List Delay :=
  [{ event := .a6Report, limitMs := 6400 }]

/-- Minimum rates of test clause A.6.6.24.1.3. -/
@[req "REQ-38133-A.6.6.24.1.3-004"]
def rates_A_6_6_24_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.24.1.3. -/
@[req "REQ-38133-A.6.6.24.1.3-002"]
def delays_A_6_6_24_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.6.6.24.2.3. -/
@[req "REQ-38133-A.6.6.24.2.3-003"]
def rates_A_6_6_24_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.24.2.3. -/
@[req "REQ-38133-A.6.6.24.2.3-001"]
def delays_A_6_6_24_2_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1520 }]

/-- Minimum rates of test clause A.6.6.24.3.2. -/
@[req "REQ-38133-A.6.6.24.3.2-004"]
def rates_A_6_6_24_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.24.4.3. -/
@[req "REQ-38133-A.6.6.24.4.3-004"]
def rates_A_6_6_24_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.24.4.3. -/
@[req "REQ-38133-A.6.6.24.4.3-001"]
def delays_A_6_6_24_4_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.24.5.3. -/
@[req "REQ-38133-A.6.6.24.5.3-003"]
def rates_A_6_6_24_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.6.6.24.5.3. -/
@[req "REQ-38133-A.6.6.24.5.3-001"]
def delays_A_6_6_24_5_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.6.6.25.3.2. -/
@[req "REQ-38133-A.6.6.25.3.2-003"]
def rates_A_6_6_25_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.26.1.3. -/
@[req "REQ-38133-A.6.6.26.1.3-004"]
def rates_A_6_6_26_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.26.2.3. -/
@[req "REQ-38133-A.6.6.26.2.3-003"]
def rates_A_6_6_26_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.27.1.3. -/
@[req "REQ-38133-A.6.6.27.1.3-005"]
def rates_A_6_6_27_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.27.2.3. -/
@[req "REQ-38133-A.6.6.27.2.3-004"]
def rates_A_6_6_27_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.28.1.3. -/
@[req "REQ-38133-A.6.6.28.1.3-003"]
def rates_A_6_6_28_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.28.2.3. -/
@[req "REQ-38133-A.6.6.28.2.3-003"]
def rates_A_6_6_28_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.32.1.3. -/
@[req "REQ-38133-A.6.6.32.1.3-002"]
def rates_A_6_6_32_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.32.2.3. -/
@[req "REQ-38133-A.6.6.32.2.3-004"]
def rates_A_6_6_32_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.6.33.1.3. -/
@[req "REQ-38133-A.6.6.33.1.3-005"]
def rates_A_6_6_33_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.8.2.1.2. -/
@[req "REQ-38133-A.6.8.2.1.2-002"]
def rates_A_6_8_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.8.2.2.2. -/
@[req "REQ-38133-A.6.8.2.2.2-002"]
def rates_A_6_8_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.8.2.3.2. -/
@[req "REQ-38133-A.6.8.2.3.2-002"]
def rates_A_6_8_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.8.4.1.2. -/
@[req "REQ-38133-A.6.8.4.1.2-002"]
def rates_A_6_8_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.8.4.2.2. -/
@[req "REQ-38133-A.6.8.4.2.2-002"]
def rates_A_6_8_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.6.8.4.3.2. -/
@[req "REQ-38133-A.6.8.4.3.2-002"]
def rates_A_6_8_4_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_6_1_1_1_3,
      rates_A_6_1_1_2_3,
      rates_A_6_1_1_3_3,
      rates_A_6_1_1_4_3,
      rates_A_6_1_1_5_3,
      rates_A_6_1_1_6_3,
      rates_A_6_1_1_7_3,
      rates_A_6_1_1_8_3,
      rates_A_6_1_1_9_3,
      rates_A_6_1_1_10_3,
      rates_A_6_1_1_11_3,
      rates_A_6_1_2_1_3,
      rates_A_6_1_2_2_3,
      rates_A_6_1_2_3_3,
      rates_A_6_1_2_4_3,
      rates_A_6_1_2_5_3,
      rates_A_6_2_1_3,
      rates_A_6_2_2_1_3,
      rates_A_6_3_1_1_3,
      rates_A_6_3_1_2_3,
      rates_A_6_3_1_3_3,
      rates_A_6_3_1_4_2,
      rates_A_6_3_1_5_2,
      rates_A_6_3_1_6_2,
      rates_A_6_3_1_7_3,
      rates_A_6_3_1_8_3,
      rates_A_6_3_1_9_3,
      rates_A_6_3_1_10_3,
      rates_A_6_3_1_11_3,
      rates_A_6_3_1_12_3,
      rates_A_6_3_1_13_2,
      rates_A_6_3_1_15_3,
      rates_A_6_3_1_16_3,
      rates_A_6_3_1_18_3,
      rates_A_6_3_2_1_1_2,
      rates_A_6_3_2_1_2_2,
      rates_A_6_3_2_1_3_2,
      rates_A_6_3_2_3_1_3,
      rates_A_6_3_2_3_2_3,
      rates_A_6_3_2_4_1_3,
      rates_A_6_3_2_4_2_3,
      rates_A_6_3_2_4_3_3,
      rates_A_6_3_3_3_2,
      rates_A_6_3_4_1_3,
      rates_A_6_3_4_2_3,
      rates_A_6_3_4_3_3,
      rates_A_6_3_4_4_3,
      rates_A_6_3_5_1_3,
      rates_A_6_3_6_1_3,
      rates_A_6_3_6_2_3,
      rates_A_6_3_6_3_3,
      rates_A_6_3_6_4_3,
      rates_A_6_4_3_1_3,
      rates_A_6_4_3_2_3,
      rates_A_6_5_1_1_2,
      rates_A_6_5_1_2_2,
      rates_A_6_5_1_3_2,
      rates_A_6_5_1_4_2,
      rates_A_6_5_1_5_2,
      rates_A_6_5_1_6_2,
      rates_A_6_5_1_7_2,
      rates_A_6_5_1_8_2,
      rates_A_6_5_1_9_2,
      rates_A_6_5_1_12_2,
      rates_A_6_5_1_17_2,
      rates_A_6_5_1_18_2,
      rates_A_6_5_1_19_2,
      rates_A_6_5_2_1A_2,
      rates_A_6_5_2_1_2,
      rates_A_6_5_2_2_3,
      rates_A_6_5_2_3_3,
      rates_A_6_5_2_4_3,
      rates_A_6_5_2_5_2,
      rates_A_6_5_3_4_2,
      rates_A_6_5_3_21_2,
      rates_A_6_5_3_22_2,
      rates_A_6_5_3_24_2,
      rates_A_6_5_3_25_2,
      rates_A_6_5_5_1_2,
      rates_A_6_5_5_2_2,
      rates_A_6_5_5_3_2,
      rates_A_6_5_5_4_2,
      rates_A_6_5_5_5_2,
      rates_A_6_5_5_6_2,
      rates_A_6_5_5_7_2,
      rates_A_6_5_5_9_2,
      rates_A_6_5_6_1_1_2,
      rates_A_6_5_6_1_2_2,
      rates_A_6_5_6_2_1_2,
      rates_A_6_5_6_3_1_2,
      rates_A_6_5_6_4_1_2,
      rates_A_6_5_6_4_2_2,
      rates_A_6_5_6_5_1_2,
      rates_A_6_5_7A_1_2,
      rates_A_6_5_7A_2_2,
      rates_A_6_5_7B_1_2,
      rates_A_6_5_7B_2_2,
      rates_A_6_5_7C_1_2,
      rates_A_6_5_7C_2_2,
      rates_A_6_5_7D_1_2,
      rates_A_6_5_7D_2_2,
      rates_A_6_5_7D_3_2,
      rates_A_6_5_7D_4_2,
      rates_A_6_5_7_1_2,
      rates_A_6_5_7_2_2,
      rates_A_6_5_8_1_2,
      rates_A_6_5_9_1_2,
      rates_A_6_5_9_2_2,
      rates_A_6_5_10_1_3,
      rates_A_6_5_12_1_3,
      rates_A_6_5_12_2_3,
      rates_A_6_5_12_3_3,
      rates_A_6_5_12_4_3,
      rates_A_6_5_13_1_2,
      rates_A_6_6_1_1_3,
      rates_A_6_6_1_2_3,
      rates_A_6_6_1_3_3,
      rates_A_6_6_1_4_3,
      rates_A_6_6_1_5_3,
      rates_A_6_6_1_6_3,
      rates_A_6_6_1_7_3,
      rates_A_6_6_1_8_3,
      rates_A_6_6_1_9_3,
      rates_A_6_6_1_11_3,
      rates_A_6_6_1_13_3,
      rates_A_6_6_1_14_3,
      rates_A_6_6_1_15_3,
      rates_A_6_6_1_16_2,
      rates_A_6_6_1_17_2,
      rates_A_6_6_1_18_3,
      rates_A_6_6_1_19_3,
      rates_A_6_6_1_20_3,
      rates_A_6_6_2_1_2,
      rates_A_6_6_2_2_2,
      rates_A_6_6_2_5_2,
      rates_A_6_6_2_6_2,
      rates_A_6_6_2_9_2,
      rates_A_6_6_2_10_2,
      rates_A_6_6_2_12_2,
      rates_A_6_6_2_13_2,
      rates_A_6_6_2_14_2,
      rates_A_6_6_2_16_3,
      rates_A_6_6_2_17_3,
      rates_A_6_6_2_18_2,
      rates_A_6_6_3_1_2,
      rates_A_6_6_3_2_2,
      rates_A_6_6_3_3_2,
      rates_A_6_6_4_1_3,
      rates_A_6_6_4_2_3,
      rates_A_6_6_4_3_3,
      rates_A_6_6_4_4_3,
      rates_A_6_6_4_5_3,
      rates_A_6_6_4_6_3,
      rates_A_6_6_4_9_3,
      rates_A_6_6_4_10_3,
      rates_A_6_6_4_11_3,
      rates_A_6_6_4_12_3,
      rates_A_6_6_4_13_3,
      rates_A_6_6_4_14_3,
      rates_A_6_6_4_15_3,
      rates_A_6_6_5_1_2,
      rates_A_6_6_6_1_3,
      rates_A_6_6_6_2_3,
      rates_A_6_6_7_1_3,
      rates_A_6_6_7_2_2,
      rates_A_6_6_8_1_3,
      rates_A_6_6_8_2_3,
      rates_A_6_6_8_3_3,
      rates_A_6_6_8_4_3,
      rates_A_6_6_8_5_3,
      rates_A_6_6_9_1_2,
      rates_A_6_6_9_2_2,
      rates_A_6_6_9_3_2,
      rates_A_6_6_9_4_2,
      rates_A_6_6_10_1_2,
      rates_A_6_6_11_1_2,
      rates_A_6_6_13_1_2,
      rates_A_6_6_13_2_2,
      rates_A_6_6_13_3_2,
      rates_A_6_6_13_4_1,
      rates_A_6_6_16_1_2,
      rates_A_6_6_16_2_2,
      rates_A_6_6_16_3_2,
      rates_A_6_6_17_1_3,
      rates_A_6_6_17_2_3,
      rates_A_6_6_18_1_2,
      rates_A_6_6_18_2_2,
      rates_A_6_6_18_3_2,
      rates_A_6_6_18_4_2,
      rates_A_6_6_19_1_3,
      rates_A_6_6_19_2_3,
      rates_A_6_6_19_3_3,
      rates_A_6_6_19_4_3,
      rates_A_6_6_22_1_2,
      rates_A_6_6_22_2_3,
      rates_A_6_6_23_1_2,
      rates_A_6_6_23_2_2,
      rates_A_6_6_23_3_3,
      rates_A_6_6_24_1_3,
      rates_A_6_6_24_2_3,
      rates_A_6_6_24_3_2,
      rates_A_6_6_24_4_3,
      rates_A_6_6_24_5_3,
      rates_A_6_6_25_3_2,
      rates_A_6_6_26_1_3,
      rates_A_6_6_26_2_3,
      rates_A_6_6_27_1_3,
      rates_A_6_6_27_2_3,
      rates_A_6_6_28_1_3,
      rates_A_6_6_28_2_3,
      rates_A_6_6_32_1_3,
      rates_A_6_6_32_2_3,
      rates_A_6_6_33_1_3,
      rates_A_6_8_2_1_2,
      rates_A_6_8_2_2_2,
      rates_A_6_8_2_3_2,
      rates_A_6_8_4_1_2,
      rates_A_6_8_4_2_2,
      rates_A_6_8_4_3_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A6
