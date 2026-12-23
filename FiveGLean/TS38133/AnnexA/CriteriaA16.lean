/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.16 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A16

/-- Minimum rates of test clause A.16.1.1.1.3. -/
@[req "REQ-38133-A.16.1.1.1.3-003"]
def rates_A_16_1_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.1.1.3. -/
@[req "REQ-38133-A.16.1.1.1.3-001" "REQ-38133-A.16.1.1.1.3-002"]
def delays_A_16_1_1_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 34000 },
    { event := .reselectAlreadyDetected, limitMs := 8000 }]

/-- Minimum rates of test clause A.16.1.1.2.3. -/
@[req "REQ-38133-A.16.1.1.2.3-003"]
def rates_A_16_1_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.1.2.3. -/
@[req "REQ-38133-A.16.1.1.2.3-001" "REQ-38133-A.16.1.1.2.3-002"]
def delays_A_16_1_1_2_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 34000 },
    { event := .reselectAlreadyDetected, limitMs := 8000 }]

/-- Minimum rates of test clause A.16.1.1.3.3. -/
@[req "REQ-38133-A.16.1.1.3.3-003"]
def rates_A_16_1_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.1.3.3. -/
@[req "REQ-38133-A.16.1.1.3.3-001" "REQ-38133-A.16.1.1.3.3-002"]
def delays_A_16_1_1_3_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 },
    { event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.16.1.1.4.3. -/
@[req "REQ-38133-A.16.1.1.4.3-003"]
def rates_A_16_1_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.1.4.3. -/
@[req "REQ-38133-A.16.1.1.4.3-001" "REQ-38133-A.16.1.1.4.3-002"]
def delays_A_16_1_1_4_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 },
    { event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.16.1.1.5.3. -/
@[req "REQ-38133-A.16.1.1.5.3-003"]
def rates_A_16_1_1_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.1.5.3. -/
@[req "REQ-38133-A.16.1.1.5.3-001" "REQ-38133-A.16.1.1.5.3-002"]
def delays_A_16_1_1_5_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 32000 },
    { event := .reselectAlreadyDetected, limitMs := 32000 }]

/-- Minimum rates of test clause A.16.1.1.6.3. -/
@[req "REQ-38133-A.16.1.1.6.3-003"]
def rates_A_16_1_1_6_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.1.6.3. -/
@[req "REQ-38133-A.16.1.1.6.3-001" "REQ-38133-A.16.1.1.6.3-002"]
def delays_A_16_1_1_6_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 32000 },
    { event := .reselectAlreadyDetected, limitMs := 32000 }]

/-- Minimum rates of test clause A.16.1.1.7.3. -/
@[req "REQ-38133-A.16.1.1.7.3-003"]
def rates_A_16_1_1_7_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.16.1.1.8.3. -/
@[req "REQ-38133-A.16.1.1.8.3-003"]
def rates_A_16_1_1_8_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.16.1.2.1.3. -/
@[req "REQ-38133-A.16.1.2.1.3-002"]
def rates_A_16_1_2_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.2.1.3. -/
@[req "REQ-38133-A.16.1.2.1.3-001"]
def delays_A_16_1_2_1_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.16.1.2.2.3. -/
@[req "REQ-38133-A.16.1.2.2.3-002"]
def rates_A_16_1_2_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.2.2.3. -/
@[req "REQ-38133-A.16.1.2.2.3-001"]
def delays_A_16_1_2_2_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 }]

/-- Minimum rates of test clause A.16.1.2.3.3. -/
@[req "REQ-38133-A.16.1.2.3.3-002"]
def rates_A_16_1_2_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.2.3.3. -/
@[req "REQ-38133-A.16.1.2.3.3-001"]
def delays_A_16_1_2_3_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.16.1.2.5.3. -/
@[req "REQ-38133-A.16.1.2.5.3-002"]
def rates_A_16_1_2_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.2.5.3. -/
@[req "REQ-38133-A.16.1.2.5.3-001"]
def delays_A_16_1_2_5_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 32000 }]

/-- Minimum rates of test clause A.16.1.2.6.3. -/
@[req "REQ-38133-A.16.1.2.6.3-002"]
def rates_A_16_1_2_6_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.2.6.3. -/
@[req "REQ-38133-A.16.1.2.6.3-001"]
def delays_A_16_1_2_6_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 32000 }]

/-- Minimum rates of test clause A.16.1.3.1.3. -/
@[req "REQ-38133-A.16.1.3.1.3-002"]
def rates_A_16_1_3_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.1.3.1.3. -/
@[req "REQ-38133-A.16.1.3.1.3-001"]
def delays_A_16_1_3_1_3 : List Delay :=
  [{ event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.16.2.1.1.3. -/
@[req "REQ-38133-A.16.2.1.1.3-004"]
def rates_A_16_2_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.2.1.2.3. -/
@[req "REQ-38133-A.16.2.1.2.3-004"]
def rates_A_16_2_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.2.2.1.3. -/
@[req "REQ-38133-A.16.2.2.1.3-002"]
def rates_A_16_2_2_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.16.2.2.1.3. -/
@[req "REQ-38133-A.16.2.2.1.3-001"]
def delays_A_16_2_2_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 119000 }]

/-- Minimum rates of test clause A.16.3.1.1.3. -/
@[req "REQ-38133-A.16.3.1.1.3-002"]
def rates_A_16_3_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.1.3. -/
@[req "REQ-38133-A.16.3.1.1.3-001"]
def delays_A_16_3_1_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.16.3.1.2.3. -/
@[req "REQ-38133-A.16.3.1.2.3-002"]
def rates_A_16_3_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.2.3. -/
@[req "REQ-38133-A.16.3.1.2.3-001"]
def delays_A_16_3_1_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 }]

/-- Minimum rates of test clause A.16.3.1.3.3. -/
@[req "REQ-38133-A.16.3.1.3.3-002"]
def rates_A_16_3_1_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.3.3. -/
@[req "REQ-38133-A.16.3.1.3.3-001"]
def delays_A_16_3_1_3_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 292 }]

/-- Minimum rates of test clause A.16.3.1.4.2. -/
@[req "REQ-38133-A.16.3.1.4.2-002"]
def rates_A_16_3_1_4_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.4.2. -/
@[req "REQ-38133-A.16.3.1.4.2-001"]
def delays_A_16_3_1_4_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 212 }]

/-- Minimum rates of test clause A.16.3.1.5.3. -/
@[req "REQ-38133-A.16.3.1.5.3-002"]
def rates_A_16_3_1_5_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.5.3. -/
@[req "REQ-38133-A.16.3.1.5.3-001"]
def delays_A_16_3_1_5_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 532 }]

/-- Minimum rates of test clause A.16.3.1.6.3. -/
@[req "REQ-38133-A.16.3.1.6.3-002"]
def rates_A_16_3_1_6_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.6.3. -/
@[req "REQ-38133-A.16.3.1.6.3-001"]
def delays_A_16_3_1_6_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 372 }]

/-- Minimum rates of test clause A.16.3.1.7.2. -/
@[req "REQ-38133-A.16.3.1.7.2-002"]
def rates_A_16_3_1_7_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.7.2. -/
@[req "REQ-38133-A.16.3.1.7.2-001"]
def delays_A_16_3_1_7_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 85 }]

/-- Minimum rates of test clause A.16.3.1.8.2. -/
@[req "REQ-38133-A.16.3.1.8.2-002"]
def rates_A_16_3_1_8_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.8.2. -/
@[req "REQ-38133-A.16.3.1.8.2-001"]
def delays_A_16_3_1_8_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 85 }]

/-- Minimum rates of test clause A.16.3.1.9.2. -/
@[req "REQ-38133-A.16.3.1.9.2-002"]
def rates_A_16_3_1_9_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.9.2. -/
@[req "REQ-38133-A.16.3.1.9.2-001"]
def delays_A_16_3_1_9_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 165 }]

/-- Minimum rates of test clause A.16.3.1.10.2. -/
@[req "REQ-38133-A.16.3.1.10.2-002"]
def rates_A_16_3_1_10_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.16.3.1.10.2. -/
@[req "REQ-38133-A.16.3.1.10.2-001"]
def delays_A_16_3_1_10_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 165 }]

/-- Minimum rates of test clause A.16.3.2.1.1.2. -/
@[req "REQ-38133-A.16.3.2.1.1.2-002"]
def rates_A_16_3_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.16.3.2.1.2.2. -/
@[req "REQ-38133-A.16.3.2.1.2.2-002"]
def rates_A_16_3_2_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.16.3.2.1.3.2. -/
@[req "REQ-38133-A.16.3.2.1.3.2-002"]
def rates_A_16_3_2_1_3_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.16.3.2.1.4.2. -/
@[req "REQ-38133-A.16.3.2.1.4.2-002"]
def rates_A_16_3_2_1_4_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.16.3.2.1.5.2. -/
@[req "REQ-38133-A.16.3.2.1.5.2-002"]
def rates_A_16_3_2_1_5_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.16.3.2.1.6.2. -/
@[req "REQ-38133-A.16.3.2.1.6.2-002"]
def rates_A_16_3_2_1_6_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.16.3.2.3.1.3. -/
@[req "REQ-38133-A.16.3.2.3.1.3-002"]
def rates_A_16_3_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.16.3.2.3.1.3. -/
@[req "REQ-38133-A.16.3.2.3.1.3-001"]
def delays_A_16_3_2_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.16.3.2.3.2.3. -/
@[req "REQ-38133-A.16.3.2.3.2.3-002"]
def rates_A_16_3_2_3_2_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.16.3.2.3.2.3. -/
@[req "REQ-38133-A.16.3.2.3.2.3-001"]
def delays_A_16_3_2_3_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.16.3.2.3.3.3. -/
@[req "REQ-38133-A.16.3.2.3.3.3-002"]
def rates_A_16_3_2_3_3_3 : List Rate :=
  [⟨.redirectionToEutran, 90⟩]

/-- Delay bounds of test clause A.16.3.2.3.3.3. -/
@[req "REQ-38133-A.16.3.2.3.3.3-001"]
def delays_A_16_3_2_3_3_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2205 }]

/-- Minimum rates of test clause A.16.3.2.3.4.3. -/
@[req "REQ-38133-A.16.3.2.3.4.3-002"]
def rates_A_16_3_2_3_4_3 : List Rate :=
  [⟨.redirectionToEutran, 90⟩]

/-- Delay bounds of test clause A.16.3.2.3.4.3. -/
@[req "REQ-38133-A.16.3.2.3.4.3-001"]
def delays_A_16_3_2_3_4_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2205 }]

/-- Minimum rates of test clause A.16.4.3.1.3. -/
@[req "REQ-38133-A.16.4.3.1.3-003"]
def rates_A_16_4_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.16.4.3.2.3. -/
@[req "REQ-38133-A.16.4.3.2.3-003"]
def rates_A_16_4_3_2_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.16.5.1.1.2. -/
@[req "REQ-38133-A.16.5.1.1.2-004"]
def rates_A_16_5_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.2.2. -/
@[req "REQ-38133-A.16.5.1.2.2-004"]
def rates_A_16_5_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.3.2. -/
@[req "REQ-38133-A.16.5.1.3.2-003"]
def rates_A_16_5_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.4.2. -/
@[req "REQ-38133-A.16.5.1.4.2-003"]
def rates_A_16_5_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.5.2. -/
@[req "REQ-38133-A.16.5.1.5.2-004"]
def rates_A_16_5_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.6.2. -/
@[req "REQ-38133-A.16.5.1.6.2-004"]
def rates_A_16_5_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.7.2. -/
@[req "REQ-38133-A.16.5.1.7.2-003"]
def rates_A_16_5_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.8.2. -/
@[req "REQ-38133-A.16.5.1.8.2-003"]
def rates_A_16_5_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.9.2. -/
@[req "REQ-38133-A.16.5.1.9.2-005"]
def rates_A_16_5_1_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.10.2. -/
@[req "REQ-38133-A.16.5.1.10.2-005"]
def rates_A_16_5_1_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.11.2. -/
@[req "REQ-38133-A.16.5.1.11.2-003"]
def rates_A_16_5_1_11_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.12.2. -/
@[req "REQ-38133-A.16.5.1.12.2-003"]
def rates_A_16_5_1_12_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.13.2. -/
@[req "REQ-38133-A.16.5.1.13.2-005"]
def rates_A_16_5_1_13_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.14.2. -/
@[req "REQ-38133-A.16.5.1.14.2-005"]
def rates_A_16_5_1_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.15.2. -/
@[req "REQ-38133-A.16.5.1.15.2-003"]
def rates_A_16_5_1_15_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.1.16.2. -/
@[req "REQ-38133-A.16.5.1.16.2-003"]
def rates_A_16_5_1_16_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.1.2. -/
@[req "REQ-38133-A.16.5.2.1.2-007"]
def rates_A_16_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.2.2. -/
@[req "REQ-38133-A.16.5.2.2.2-007"]
def rates_A_16_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.3.2. -/
@[req "REQ-38133-A.16.5.2.3.2-007"]
def rates_A_16_5_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.4.2. -/
@[req "REQ-38133-A.16.5.2.4.2-007"]
def rates_A_16_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.5.2. -/
@[req "REQ-38133-A.16.5.2.5.2-007"]
def rates_A_16_5_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.6.2. -/
@[req "REQ-38133-A.16.5.2.6.2-007"]
def rates_A_16_5_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.7.2. -/
@[req "REQ-38133-A.16.5.2.7.2-007"]
def rates_A_16_5_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.2.8.2. -/
@[req "REQ-38133-A.16.5.2.8.2-007"]
def rates_A_16_5_2_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.3.1.1.2. -/
@[req "REQ-38133-A.16.5.3.1.1.2-005"]
def rates_A_16_5_3_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.3.1.2.2. -/
@[req "REQ-38133-A.16.5.3.1.2.2-005"]
def rates_A_16_5_3_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.3.2.1.2. -/
@[req "REQ-38133-A.16.5.3.2.1.2-003"]
def rates_A_16_5_3_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.3.2.2.2. -/
@[req "REQ-38133-A.16.5.3.2.2.2-003"]
def rates_A_16_5_3_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.4.1.2. -/
@[req "REQ-38133-A.16.5.4.1.2-003"]
def rates_A_16_5_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.5.4.2.2. -/
@[req "REQ-38133-A.16.5.4.2.2-003"]
def rates_A_16_5_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.1.1.3. -/
@[req "REQ-38133-A.16.6.1.1.3-003"]
def rates_A_16_6_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.1.3. -/
@[req "REQ-38133-A.16.6.1.1.3-001"]
def delays_A_16_6_1_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.16.6.1.2.3. -/
@[req "REQ-38133-A.16.6.1.2.3-003"]
def rates_A_16_6_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.2.3. -/
@[req "REQ-38133-A.16.6.1.2.3-001"]
def delays_A_16_6_1_2_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.16.6.1.3.3. -/
@[req "REQ-38133-A.16.6.1.3.3-004"]
def rates_A_16_6_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.3.3. -/
@[req "REQ-38133-A.16.6.1.3.3-001" "REQ-38133-A.16.6.1.3.3-002"]
def delays_A_16_6_1_3_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 7680, test := some 2 }]

/-- Minimum rates of test clause A.16.6.1.4.3. -/
@[req "REQ-38133-A.16.6.1.4.3-004"]
def rates_A_16_6_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.4.3. -/
@[req "REQ-38133-A.16.6.1.4.3-001" "REQ-38133-A.16.6.1.4.3-002"]
def delays_A_16_6_1_4_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Minimum rates of test clause A.16.6.1.5.3. -/
@[req "REQ-38133-A.16.6.1.5.3-003"]
def rates_A_16_6_1_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.5.3. -/
@[req "REQ-38133-A.16.6.1.5.3-001"]
def delays_A_16_6_1_5_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.16.6.1.6.3. -/
@[req "REQ-38133-A.16.6.1.6.3-003"]
def rates_A_16_6_1_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.6.3. -/
@[req "REQ-38133-A.16.6.1.6.3-001"]
def delays_A_16_6_1_6_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.16.6.1.7.3. -/
@[req "REQ-38133-A.16.6.1.7.3-004"]
def rates_A_16_6_1_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.7.3. -/
@[req "REQ-38133-A.16.6.1.7.3-001" "REQ-38133-A.16.6.1.7.3-002"]
def delays_A_16_6_1_7_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 7680, test := some 2 }]

/-- Minimum rates of test clause A.16.6.1.8.3. -/
@[req "REQ-38133-A.16.6.1.8.3-004"]
def rates_A_16_6_1_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.8.3. -/
@[req "REQ-38133-A.16.6.1.8.3-001" "REQ-38133-A.16.6.1.8.3-002"]
def delays_A_16_6_1_8_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Minimum rates of test clause A.16.6.1.9.3. -/
@[req "REQ-38133-A.16.6.1.9.3-003"]
def rates_A_16_6_1_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.9.3. -/
@[req "REQ-38133-A.16.6.1.9.3-001"]
def delays_A_16_6_1_9_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1480 }]

/-- Minimum rates of test clause A.16.6.1.10.3. -/
@[req "REQ-38133-A.16.6.1.10.3-003"]
def rates_A_16_6_1_10_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.10.3. -/
@[req "REQ-38133-A.16.6.1.10.3-001"]
def delays_A_16_6_1_10_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1240 }]

/-- Minimum rates of test clause A.16.6.1.11.3. -/
@[req "REQ-38133-A.16.6.1.11.3-003"]
def rates_A_16_6_1_11_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.11.3. -/
@[req "REQ-38133-A.16.6.1.11.3-001"]
def delays_A_16_6_1_11_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1040 }]

/-- Minimum rates of test clause A.16.6.1.12.3. -/
@[req "REQ-38133-A.16.6.1.12.3-003"]
def rates_A_16_6_1_12_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.1.12.3. -/
@[req "REQ-38133-A.16.6.1.12.3-001"]
def delays_A_16_6_1_12_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.16.6.2.1.2. -/
@[req "REQ-38133-A.16.6.2.1.2-003" "REQ-38133-A.16.6.2.1.2-006"]
def rates_A_16_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.2.2.2. -/
@[req "REQ-38133-A.16.6.2.2.2-003" "REQ-38133-A.16.6.2.2.2-006"]
def rates_A_16_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.2.3.2. -/
@[req "REQ-38133-A.16.6.2.3.2-003"]
def rates_A_16_6_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.3.2. -/
@[req "REQ-38133-A.16.6.2.3.2-001"]
def delays_A_16_6_2_3_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.16.6.2.4.2. -/
@[req "REQ-38133-A.16.6.2.4.2-003"]
def rates_A_16_6_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.4.2. -/
@[req "REQ-38133-A.16.6.2.4.2-001"]
def delays_A_16_6_2_4_2 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.16.6.2.5.2. -/
@[req "REQ-38133-A.16.6.2.5.2-003"]
def rates_A_16_6_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.5.2. -/
@[req "REQ-38133-A.16.6.2.5.2-001"]
def delays_A_16_6_2_5_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1240 }]

/-- Minimum rates of test clause A.16.6.2.6.2. -/
@[req "REQ-38133-A.16.6.2.6.2-003"]
def rates_A_16_6_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.6.2. -/
@[req "REQ-38133-A.16.6.2.6.2-001"]
def delays_A_16_6_2_6_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1040 }]

/-- Minimum rates of test clause A.16.6.2.7.2. -/
@[req "REQ-38133-A.16.6.2.7.2-003" "REQ-38133-A.16.6.2.7.2-006"]
def rates_A_16_6_2_7_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.7.2. -/
@[req "REQ-38133-A.16.6.2.7.2-001" "REQ-38133-A.16.6.2.7.2-004"]
def delays_A_16_6_2_7_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1440, test := some 1 },
    { event := .a3Report, limitMs := 15360, test := some 2 }]

/-- Minimum rates of test clause A.16.6.2.8.2. -/
@[req "REQ-38133-A.16.6.2.8.2-003" "REQ-38133-A.16.6.2.8.2-006"]
def rates_A_16_6_2_8_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.2.9.2. -/
@[req "REQ-38133-A.16.6.2.9.2-003"]
def rates_A_16_6_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.9.2. -/
@[req "REQ-38133-A.16.6.2.9.2-001"]
def delays_A_16_6_2_9_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1440 }]

/-- Minimum rates of test clause A.16.6.2.10.2. -/
@[req "REQ-38133-A.16.6.2.10.2-003"]
def rates_A_16_6_2_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.10.2. -/
@[req "REQ-38133-A.16.6.2.10.2-001"]
def delays_A_16_6_2_10_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1440 }]

/-- Minimum rates of test clause A.16.6.2.11.2. -/
@[req "REQ-38133-A.16.6.2.11.2-003" "REQ-38133-A.16.6.2.11.2-006"]
def rates_A_16_6_2_11_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.11.2. -/
@[req "REQ-38133-A.16.6.2.11.2-001" "REQ-38133-A.16.6.2.11.2-004"]
def delays_A_16_6_2_11_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280 },
    { event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.16.6.2.12.2. -/
@[req "REQ-38133-A.16.6.2.12.2-003" "REQ-38133-A.16.6.2.12.2-006"]
def rates_A_16_6_2_12_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Delay bounds of test clause A.16.6.2.12.2. -/
@[req "REQ-38133-A.16.6.2.12.2-001" "REQ-38133-A.16.6.2.12.2-004"]
def delays_A_16_6_2_12_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1120 },
    { event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.16.6.3.1.2. -/
@[req "REQ-38133-A.16.6.3.1.2-003"]
def rates_A_16_6_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.3.2.2. -/
@[req "REQ-38133-A.16.6.3.2.2-003"]
def rates_A_16_6_3_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.3.3.2. -/
@[req "REQ-38133-A.16.6.3.3.2-004"]
def rates_A_16_6_3_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.3.4.2. -/
@[req "REQ-38133-A.16.6.3.4.2-004"]
def rates_A_16_6_3_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.1.3. -/
@[req "REQ-38133-A.16.6.4.1.3-003"]
def rates_A_16_6_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.2.3. -/
@[req "REQ-38133-A.16.6.4.2.3-003"]
def rates_A_16_6_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.3.3. -/
@[req "REQ-38133-A.16.6.4.3.3-003"]
def rates_A_16_6_4_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.4.3. -/
@[req "REQ-38133-A.16.6.4.4.3-003"]
def rates_A_16_6_4_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.5.3. -/
@[req "REQ-38133-A.16.6.4.5.3-003"]
def rates_A_16_6_4_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.6.3. -/
@[req "REQ-38133-A.16.6.4.6.3-003"]
def rates_A_16_6_4_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.7.3. -/
@[req "REQ-38133-A.16.6.4.7.3-003"]
def rates_A_16_6_4_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.4.8.3. -/
@[req "REQ-38133-A.16.6.4.8.3-003"]
def rates_A_16_6_4_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.5.1.3. -/
@[req "REQ-38133-A.16.6.5.1.3-004"]
def rates_A_16_6_5_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.5.2.3. -/
@[req "REQ-38133-A.16.6.5.2.3-004"]
def rates_A_16_6_5_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.5.3.2. -/
@[req "REQ-38133-A.16.6.5.3.2-003"]
def rates_A_16_6_5_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.16.6.5.4.2. -/
@[req "REQ-38133-A.16.6.5.4.2-003"]
def rates_A_16_6_5_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_16_1_1_1_3,
      rates_A_16_1_1_2_3,
      rates_A_16_1_1_3_3,
      rates_A_16_1_1_4_3,
      rates_A_16_1_1_5_3,
      rates_A_16_1_1_6_3,
      rates_A_16_1_1_7_3,
      rates_A_16_1_1_8_3,
      rates_A_16_1_2_1_3,
      rates_A_16_1_2_2_3,
      rates_A_16_1_2_3_3,
      rates_A_16_1_2_5_3,
      rates_A_16_1_2_6_3,
      rates_A_16_1_3_1_3,
      rates_A_16_2_1_1_3,
      rates_A_16_2_1_2_3,
      rates_A_16_2_2_1_3,
      rates_A_16_3_1_1_3,
      rates_A_16_3_1_2_3,
      rates_A_16_3_1_3_3,
      rates_A_16_3_1_4_2,
      rates_A_16_3_1_5_3,
      rates_A_16_3_1_6_3,
      rates_A_16_3_1_7_2,
      rates_A_16_3_1_8_2,
      rates_A_16_3_1_9_2,
      rates_A_16_3_1_10_2,
      rates_A_16_3_2_1_1_2,
      rates_A_16_3_2_1_2_2,
      rates_A_16_3_2_1_3_2,
      rates_A_16_3_2_1_4_2,
      rates_A_16_3_2_1_5_2,
      rates_A_16_3_2_1_6_2,
      rates_A_16_3_2_3_1_3,
      rates_A_16_3_2_3_2_3,
      rates_A_16_3_2_3_3_3,
      rates_A_16_3_2_3_4_3,
      rates_A_16_4_3_1_3,
      rates_A_16_4_3_2_3,
      rates_A_16_5_1_1_2,
      rates_A_16_5_1_2_2,
      rates_A_16_5_1_3_2,
      rates_A_16_5_1_4_2,
      rates_A_16_5_1_5_2,
      rates_A_16_5_1_6_2,
      rates_A_16_5_1_7_2,
      rates_A_16_5_1_8_2,
      rates_A_16_5_1_9_2,
      rates_A_16_5_1_10_2,
      rates_A_16_5_1_11_2,
      rates_A_16_5_1_12_2,
      rates_A_16_5_1_13_2,
      rates_A_16_5_1_14_2,
      rates_A_16_5_1_15_2,
      rates_A_16_5_1_16_2,
      rates_A_16_5_2_1_2,
      rates_A_16_5_2_2_2,
      rates_A_16_5_2_3_2,
      rates_A_16_5_2_4_2,
      rates_A_16_5_2_5_2,
      rates_A_16_5_2_6_2,
      rates_A_16_5_2_7_2,
      rates_A_16_5_2_8_2,
      rates_A_16_5_3_1_1_2,
      rates_A_16_5_3_1_2_2,
      rates_A_16_5_3_2_1_2,
      rates_A_16_5_3_2_2_2,
      rates_A_16_5_4_1_2,
      rates_A_16_5_4_2_2,
      rates_A_16_6_1_1_3,
      rates_A_16_6_1_2_3,
      rates_A_16_6_1_3_3,
      rates_A_16_6_1_4_3,
      rates_A_16_6_1_5_3,
      rates_A_16_6_1_6_3,
      rates_A_16_6_1_7_3,
      rates_A_16_6_1_8_3,
      rates_A_16_6_1_9_3,
      rates_A_16_6_1_10_3,
      rates_A_16_6_1_11_3,
      rates_A_16_6_1_12_3,
      rates_A_16_6_2_1_2,
      rates_A_16_6_2_2_2,
      rates_A_16_6_2_3_2,
      rates_A_16_6_2_4_2,
      rates_A_16_6_2_5_2,
      rates_A_16_6_2_6_2,
      rates_A_16_6_2_7_2,
      rates_A_16_6_2_8_2,
      rates_A_16_6_2_9_2,
      rates_A_16_6_2_10_2,
      rates_A_16_6_2_11_2,
      rates_A_16_6_2_12_2,
      rates_A_16_6_3_1_2,
      rates_A_16_6_3_2_2,
      rates_A_16_6_3_3_2,
      rates_A_16_6_3_4_2,
      rates_A_16_6_4_1_3,
      rates_A_16_6_4_2_3,
      rates_A_16_6_4_3_3,
      rates_A_16_6_4_4_3,
      rates_A_16_6_4_5_3,
      rates_A_16_6_4_6_3,
      rates_A_16_6_4_7_3,
      rates_A_16_6_4_8_3,
      rates_A_16_6_5_1_3,
      rates_A_16_6_5_2_3,
      rates_A_16_6_5_3_2,
      rates_A_16_6_5_4_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A16
