/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.7 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A7

/-- Minimum rates of test clause A.7.1.1.1.3. -/
@[req "REQ-38133-A.7.1.1.1.3-004"]
def rates_A_7_1_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.7.1.1.1.3. -/
@[req "REQ-38133-A.7.1.1.1.3-003"]
def delays_A_7_1_1_1_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 27000 }]

/-- Minimum rates of test clause A.7.1.1.2.3. -/
@[req "REQ-38133-A.7.1.1.2.3-003"]
def rates_A_7_1_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.7.1.1.3.3. -/
@[req "REQ-38133-A.7.1.1.3.3-002"]
def rates_A_7_1_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.7.1.1.3.3. -/
@[req "REQ-38133-A.7.1.1.3.3-001"]
def delays_A_7_1_1_3_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 79000 }]

/-- Minimum rates of test clause A.7.1.1.4.3. -/
@[req "REQ-38133-A.7.1.1.4.3-002"]
def rates_A_7_1_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.7.1.1.4.3. -/
@[req "REQ-38133-A.7.1.1.4.3-001"]
def delays_A_7_1_1_4_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 79000 }]

/-- Minimum rates of test clause A.7.1.1.5.3. -/
@[req "REQ-38133-A.7.1.1.5.3-003"]
def rates_A_7_1_1_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.7.1.1.6.3. -/
@[req "REQ-38133-A.7.1.1.6.3-003"]
def rates_A_7_1_1_6_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.7.1.1.7.3. -/
@[req "REQ-38133-A.7.1.1.7.3-003"]
def rates_A_7_1_1_7_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.7.1.1.7.3. -/
@[req "REQ-38133-A.7.1.1.7.3-001" "REQ-38133-A.7.1.1.7.3-002"]
def delays_A_7_1_1_7_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 7000 },
    { event := .reselectAlreadyDetected, limitMs := 4000 }]

/-- Minimum rates of test clause A.7.1.1.8.3. -/
@[req "REQ-38133-A.7.1.1.8.3-003"]
def rates_A_7_1_1_8_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.7.1.1.8.3. -/
@[req "REQ-38133-A.7.1.1.8.3-001" "REQ-38133-A.7.1.1.8.3-002"]
def delays_A_7_1_1_8_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 68000 },
    { event := .reselectLowerPriority, limitMs := 8000 }]

/-- Minimum rates of test clause A.7.1.1.9.3. -/
@[req "REQ-38133-A.7.1.1.9.3-002"]
def rates_A_7_1_1_9_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.7.1.1.10.3. -/
@[req "REQ-38133-A.7.1.1.10.3-002"]
def rates_A_7_1_1_10_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.7.2.1.1.2. -/
@[req "REQ-38133-A.7.2.1.1.2-004"]
def rates_A_7_2_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.2.2.1.3. -/
@[req "REQ-38133-A.7.2.2.1.3-002"]
def rates_A_7_2_2_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.7.2.2.1.3. -/
@[req "REQ-38133-A.7.2.2.1.3-001"]
def delays_A_7_2_2_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 355000 }]

/-- Minimum rates of test clause A.7.3.1.1.3. -/
@[req "REQ-38133-A.7.3.1.1.3-002"]
def rates_A_7_3_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.1.3. -/
@[req "REQ-38133-A.7.3.1.1.3-001"]
def delays_A_7_3_1_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 572 }]

/-- Minimum rates of test clause A.7.3.1.2.3. -/
@[req "REQ-38133-A.7.3.1.2.3-002"]
def rates_A_7_3_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.2.3. -/
@[req "REQ-38133-A.7.3.1.2.3-001"]
def delays_A_7_3_1_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 232 }]

/-- Minimum rates of test clause A.7.3.1.3.3. -/
@[req "REQ-38133-A.7.3.1.3.3-002"]
def rates_A_7_3_1_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.3.3. -/
@[req "REQ-38133-A.7.3.1.3.3-001"]
def delays_A_7_3_1_3_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 552 }]

/-- Minimum rates of test clause A.7.3.1.4.3. -/
@[req "REQ-38133-A.7.3.1.4.3-003" "REQ-38133-A.7.3.1.4.3-006"]
def rates_A_7_3_1_4_3 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.4.3. -/
@[req "REQ-38133-A.7.3.1.4.3-001"]
def delays_A_7_3_1_4_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 92 }]

/-- Minimum rates of test clause A.7.3.1.5.3. -/
@[req "REQ-38133-A.7.3.1.5.3-003" "REQ-38133-A.7.3.1.5.3-006"]
def rates_A_7_3_1_5_3 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.5.3. -/
@[req "REQ-38133-A.7.3.1.5.3-001"]
def delays_A_7_3_1_5_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 92 }]

/-- Minimum rates of test clause A.7.3.1.6.3. -/
@[req "REQ-38133-A.7.3.1.6.3-003"]
def rates_A_7_3_1_6_3 : List Rate :=
  [⟨.pscellAdditions, 90⟩]

/-- Minimum rates of test clause A.7.3.1.8.2. -/
@[req "REQ-38133-A.7.3.1.8.2-002"]
def rates_A_7_3_1_8_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.7.3.1.9.3. -/
@[req "REQ-38133-A.7.3.1.9.3-002"]
def rates_A_7_3_1_9_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.9.3. -/
@[req "REQ-38133-A.7.3.1.9.3-001"]
def delays_A_7_3_1_9_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 772 }]

/-- Minimum rates of test clause A.7.3.1.10.3. -/
@[req "REQ-38133-A.7.3.1.10.3-002"]
def rates_A_7_3_1_10_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.10.3. -/
@[req "REQ-38133-A.7.3.1.10.3-001"]
def delays_A_7_3_1_10_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 772 }]

/-- Minimum rates of test clause A.7.3.1.11.3. -/
@[req "REQ-38133-A.7.3.1.11.3-002"]
def rates_A_7_3_1_11_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.11.3. -/
@[req "REQ-38133-A.7.3.1.11.3-001"]
def delays_A_7_3_1_11_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 772 }]

/-- Minimum rates of test clause A.7.3.1.12.3. -/
@[req "REQ-38133-A.7.3.1.12.3-002"]
def rates_A_7_3_1_12_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.12.3. -/
@[req "REQ-38133-A.7.3.1.12.3-001"]
def delays_A_7_3_1_12_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 92 }]

/-- Minimum rates of test clause A.7.3.1.13.3. -/
@[req "REQ-38133-A.7.3.1.13.3-002"]
def rates_A_7_3_1_13_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.7.3.1.13.3. -/
@[req "REQ-38133-A.7.3.1.13.3-001"]
def delays_A_7_3_1_13_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.7.3.1.14.2. -/
@[req "REQ-38133-A.7.3.1.14.2-003" "REQ-38133-A.7.3.1.14.2-004"]
def rates_A_7_3_1_14_2 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.pscellAdditions, 90⟩]

/-- Delay bounds of test clause A.7.3.1.14.2. -/
@[req "REQ-38133-A.7.3.1.14.2-001"]
def delays_A_7_3_1_14_2 : List Delay :=
  [{ event := .prachToCell3, limitMs := 77 }]

/-- Minimum rates of test clause A.7.3.1.15.2. -/
@[req "REQ-38133-A.7.3.1.15.2-002"]
def rates_A_7_3_1_15_2 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.7.3.1.16.3. -/
@[req "REQ-38133-A.7.3.1.16.3-002"]
def rates_A_7_3_1_16_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.7.3.1.17.3. -/
@[req "REQ-38133-A.7.3.1.17.3-002"]
def rates_A_7_3_1_17_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.1.2. -/
@[req "REQ-38133-A.7.3.2.1.1.2-002"]
def rates_A_7_3_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.2.2. -/
@[req "REQ-38133-A.7.3.2.1.2.2-002"]
def rates_A_7_3_2_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.3.2. -/
@[req "REQ-38133-A.7.3.2.1.3.2-002"]
def rates_A_7_3_2_1_3_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.4.2. -/
@[req "REQ-38133-A.7.3.2.1.4.2-002"]
def rates_A_7_3_2_1_4_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.5.2. -/
@[req "REQ-38133-A.7.3.2.1.5.2-002"]
def rates_A_7_3_2_1_5_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.6.2. -/
@[req "REQ-38133-A.7.3.2.1.6.2-002"]
def rates_A_7_3_2_1_6_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.7.2. -/
@[req "REQ-38133-A.7.3.2.1.7.2-002"]
def rates_A_7_3_2_1_7_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.1.8.2. -/
@[req "REQ-38133-A.7.3.2.1.8.2-002"]
def rates_A_7_3_2_1_8_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.7.3.2.3.1.3. -/
@[req "REQ-38133-A.7.3.2.3.1.3-002"]
def rates_A_7_3_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.7.3.2.3.1.3. -/
@[req "REQ-38133-A.7.3.2.3.1.3-001"]
def delays_A_7_3_2_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 3160 }]

/-- Minimum rates of test clause A.7.3.2.3.2.3. -/
@[req "REQ-38133-A.7.3.2.3.2.3-002"]
def rates_A_7_3_2_3_2_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Minimum rates of test clause A.7.3.2.4.1.3. -/
@[req "REQ-38133-A.7.3.2.4.1.3-005"]
def rates_A_7_3_2_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.3.2.4.2.3. -/
@[req "REQ-38133-A.7.3.2.4.2.3-004"]
def rates_A_7_3_2_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.3.3.5.2.1. -/
@[req "REQ-38133-A.7.3.3.5.2.1-003"]
def rates_A_7_3_3_5_2_1 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.7.3.4.1.3. -/
@[req "REQ-38133-A.7.3.4.1.3-002"]
def rates_A_7_3_4_1_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.7.3.4.2.3. -/
@[req "REQ-38133-A.7.3.4.2.3-002"]
def rates_A_7_3_4_2_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.7.3.4.3.3. -/
@[req "REQ-38133-A.7.3.4.3.3-002"]
def rates_A_7_3_4_3_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.7.3.4.4.3. -/
@[req "REQ-38133-A.7.3.4.4.3-002"]
def rates_A_7_3_4_4_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.7.3.4.5.3. -/
@[req "REQ-38133-A.7.3.4.5.3-002"]
def rates_A_7_3_4_5_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.7.3.5.1.3. -/
@[req "REQ-38133-A.7.3.5.1.3-002"]
def rates_A_7_3_5_1_3 : List Rate :=
  [⟨.cellSwitches, 90⟩]

/-- Minimum rates of test clause A.7.4.1.2.2. -/
@[req "REQ-38133-A.7.4.1.2.2-006"]
def rates_A_7_4_1_2_2 : List Rate :=
  [⟨.transmitTiming, 90⟩]

/-- Minimum rates of test clause A.7.4.3.1.3. -/
@[req "REQ-38133-A.7.4.3.1.3-003"]
def rates_A_7_4_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.7.4.3.2.3. -/
@[req "REQ-38133-A.7.4.3.2.3-003"]
def rates_A_7_4_3_2_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.7.4.3.3.2. -/
@[req "REQ-38133-A.7.4.3.3.2-009"]
def rates_A_7_4_3_3_2 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.7.5.1.1.2. -/
@[req "REQ-38133-A.7.5.1.1.2-004"]
def rates_A_7_5_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.2.2. -/
@[req "REQ-38133-A.7.5.1.2.2-003"]
def rates_A_7_5_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.3.2. -/
@[req "REQ-38133-A.7.5.1.3.2-004"]
def rates_A_7_5_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.4.2. -/
@[req "REQ-38133-A.7.5.1.4.2-003"]
def rates_A_7_5_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.5.2. -/
@[req "REQ-38133-A.7.5.1.5.2-004"]
def rates_A_7_5_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.6.2. -/
@[req "REQ-38133-A.7.5.1.6.2-003"]
def rates_A_7_5_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.7.2. -/
@[req "REQ-38133-A.7.5.1.7.2-004"]
def rates_A_7_5_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.8.2. -/
@[req "REQ-38133-A.7.5.1.8.2-003"]
def rates_A_7_5_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.10.2. -/
@[req "REQ-38133-A.7.5.1.10.2-004"]
def rates_A_7_5_1_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.13.2. -/
@[req "REQ-38133-A.7.5.1.13.2-004"]
def rates_A_7_5_1_13_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.1.14.2. -/
@[req "REQ-38133-A.7.5.1.14.2-003"]
def rates_A_7_5_1_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.2.1.2. -/
@[req "REQ-38133-A.7.5.2.1.2-005"]
def rates_A_7_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.2.2.3. -/
@[req "REQ-38133-A.7.5.2.2.3-002"]
def rates_A_7_5_2_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.3.25.2. -/
@[req "REQ-38133-A.7.5.3.25.2-003"]
def rates_A_7_5_3_25_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.1.2. -/
@[req "REQ-38133-A.7.5.5.1.2-007"]
def rates_A_7_5_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.2.2. -/
@[req "REQ-38133-A.7.5.5.2.2-007"]
def rates_A_7_5_5_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.3.2. -/
@[req "REQ-38133-A.7.5.5.3.2-007"]
def rates_A_7_5_5_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.4.2. -/
@[req "REQ-38133-A.7.5.5.4.2-007"]
def rates_A_7_5_5_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.6.2. -/
@[req "REQ-38133-A.7.5.5.6.2-007"]
def rates_A_7_5_5_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.7.2. -/
@[req "REQ-38133-A.7.5.5.7.2-007"]
def rates_A_7_5_5_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.8.2. -/
@[req "REQ-38133-A.7.5.5.8.2-007"]
def rates_A_7_5_5_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.9.2. -/
@[req "REQ-38133-A.7.5.5.9.2-008"]
def rates_A_7_5_5_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.10.2. -/
@[req "REQ-38133-A.7.5.5.10.2-008"]
def rates_A_7_5_5_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.11.2. -/
@[req "REQ-38133-A.7.5.5.11.2-007"]
def rates_A_7_5_5_11_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.12.2. -/
@[req "REQ-38133-A.7.5.5.12.2-007"]
def rates_A_7_5_5_12_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.14.2. -/
@[req "REQ-38133-A.7.5.5.14.2-009"]
def rates_A_7_5_5_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.5.15.2. -/
@[req "REQ-38133-A.7.5.5.15.2-007"]
def rates_A_7_5_5_15_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.1.1.2. -/
@[req "REQ-38133-A.7.5.6.1.1.2-005" "REQ-38133-A.7.5.6.1.1.2-009"]
def rates_A_7_5_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.1.2.2. -/
@[req "REQ-38133-A.7.5.6.1.2.2-005" "REQ-38133-A.7.5.6.1.2.2-009"]
def rates_A_7_5_6_1_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.1.3.2. -/
@[req "REQ-38133-A.7.5.6.1.3.2-005"]
def rates_A_7_5_6_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.1.4.2. -/
@[req "REQ-38133-A.7.5.6.1.4.2-005" "REQ-38133-A.7.5.6.1.4.2-009"]
def rates_A_7_5_6_1_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.2.1.2. -/
@[req "REQ-38133-A.7.5.6.2.1.2-003"]
def rates_A_7_5_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.2.2.2. -/
@[req "REQ-38133-A.7.5.6.2.2.2-003"]
def rates_A_7_5_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.3.1.2. -/
@[req "REQ-38133-A.7.5.6.3.1.2-005"]
def rates_A_7_5_6_3_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.7.5.6.4.1.1. -/
@[req "REQ-38133-A.7.5.6.4.1.1-010"]
def delays_A_7_5_6_4_1_1 : List Delay :=
  [{ event := .a6Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.7.5.6.4.2.2. -/
@[req "REQ-38133-A.7.5.6.4.2.2-006"]
def rates_A_7_5_6_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.5.1.2. -/
@[req "REQ-38133-A.7.5.6.5.1.2-003"]
def rates_A_7_5_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.6.5.2.2. -/
@[req "REQ-38133-A.7.5.6.5.2.2-003"]
def rates_A_7_5_6_5_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.7.1.2. -/
@[req "REQ-38133-A.7.5.7.1.2-005"]
def rates_A_7_5_7_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.7.2.2. -/
@[req "REQ-38133-A.7.5.7.2.2-005"]
def rates_A_7_5_7_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.7.3.2. -/
@[req "REQ-38133-A.7.5.7.3.2-005"]
def rates_A_7_5_7_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.7.4.2. -/
@[req "REQ-38133-A.7.5.7.4.2-005"]
def rates_A_7_5_7_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.8.1.1.2. -/
@[req "REQ-38133-A.7.5.8.1.1.2-005"]
def rates_A_7_5_8_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.8.2.1.2. -/
@[req "REQ-38133-A.7.5.8.2.1.2-003"]
def rates_A_7_5_8_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.8.3.2.2. -/
@[req "REQ-38133-A.7.5.8.3.2.2-006"]
def rates_A_7_5_8_3_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.8.4.2. -/
@[req "REQ-38133-A.7.5.8.4.2-003"]
def rates_A_7_5_8_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.8.5.1.2. -/
@[req "REQ-38133-A.7.5.8.5.1.2-003"]
def rates_A_7_5_8_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.9.1.1.2. -/
@[req "REQ-38133-A.7.5.9.1.1.2-005"]
def rates_A_7_5_9_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.9.2.1.2. -/
@[req "REQ-38133-A.7.5.9.2.1.2-004"]
def rates_A_7_5_9_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.10.1.2. -/
@[req "REQ-38133-A.7.5.10.1.2-003"]
def rates_A_7_5_10_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.12.1.3. -/
@[req "REQ-38133-A.7.5.12.1.3-006"]
def rates_A_7_5_12_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.13.1.1.3. -/
@[req "REQ-38133-A.7.5.13.1.1.3-005"]
def rates_A_7_5_13_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.13.3.1.3. -/
@[req "REQ-38133-A.7.5.13.3.1.3-005"]
def rates_A_7_5_13_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.13.4.1.3. -/
@[req "REQ-38133-A.7.5.13.4.1.3-004"]
def rates_A_7_5_13_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.13.5.1.3. -/
@[req "REQ-38133-A.7.5.13.5.1.3-004"]
def rates_A_7_5_13_5_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.5.13.6.1.3. -/
@[req "REQ-38133-A.7.5.13.6.1.3-005"]
def rates_A_7_5_13_6_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.1.2. -/
@[req "REQ-38133-A.7.6.1.1.2-003"]
def rates_A_7_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.2.2. -/
@[req "REQ-38133-A.7.6.1.2.2-004" "REQ-38133-A.7.6.1.2.2-008"]
def rates_A_7_6_1_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.3.2. -/
@[req "REQ-38133-A.7.6.1.3.2-003"]
def rates_A_7_6_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.4.2. -/
@[req "REQ-38133-A.7.6.1.4.2-004"]
def rates_A_7_6_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.5.2. -/
@[req "REQ-38133-A.7.6.1.5.2-003"]
def rates_A_7_6_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.7.6.1.5.2. -/
@[req "REQ-38133-A.7.6.1.5.2-001"]
def delays_A_7_6_1_5_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1140 }]

/-- Minimum rates of test clause A.7.6.1.6.2. -/
@[req "REQ-38133-A.7.6.1.6.2-003"]
def rates_A_7_6_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.7.2. -/
@[req "REQ-38133-A.7.6.1.7.2-004"]
def rates_A_7_6_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.8.2. -/
@[req "REQ-38133-A.7.6.1.8.2-003"]
def rates_A_7_6_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.9.2. -/
@[req "REQ-38133-A.7.6.1.9.2-004"]
def rates_A_7_6_1_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.10.2. -/
@[req "REQ-38133-A.7.6.1.10.2-003"]
def rates_A_7_6_1_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.11.2. -/
@[req "REQ-38133-A.7.6.1.11.2-003"]
def rates_A_7_6_1_11_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.13.2. -/
@[req "REQ-38133-A.7.6.1.13.2-003"]
def rates_A_7_6_1_13_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.14.2. -/
@[req "REQ-38133-A.7.6.1.14.2-003"]
def rates_A_7_6_1_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.7.6.1.14.2. -/
@[req "REQ-38133-A.7.6.1.14.2-001"]
def delays_A_7_6_1_14_2 : List Delay :=
  [{ event := .a6Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.7.6.1.15.2. -/
@[req "REQ-38133-A.7.6.1.15.2-003"]
def rates_A_7_6_1_15_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.16.2. -/
@[req "REQ-38133-A.7.6.1.16.2-003"]
def rates_A_7_6_1_16_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.17.2. -/
@[req "REQ-38133-A.7.6.1.17.2-003"]
def rates_A_7_6_1_17_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.18.2. -/
@[req "REQ-38133-A.7.6.1.18.2-004"]
def rates_A_7_6_1_18_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.1.19.2. -/
@[req "REQ-38133-A.7.6.1.19.2-003"]
def rates_A_7_6_1_19_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.1.2. -/
@[req "REQ-38133-A.7.6.2.1.2-003"]
def rates_A_7_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.2.2. -/
@[req "REQ-38133-A.7.6.2.2.2-004"]
def rates_A_7_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.3.2. -/
@[req "REQ-38133-A.7.6.2.3.2-003"]
def rates_A_7_6_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.4.2. -/
@[req "REQ-38133-A.7.6.2.4.2-004"]
def rates_A_7_6_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.5.2. -/
@[req "REQ-38133-A.7.6.2.5.2-004"]
def rates_A_7_6_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.6.2. -/
@[req "REQ-38133-A.7.6.2.6.2-004"]
def rates_A_7_6_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.7.2. -/
@[req "REQ-38133-A.7.6.2.7.2-004"]
def rates_A_7_6_2_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.8.2. -/
@[req "REQ-38133-A.7.6.2.8.2-004"]
def rates_A_7_6_2_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.9.2. -/
@[req "REQ-38133-A.7.6.2.9.2-003"]
def rates_A_7_6_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.10.2. -/
@[req "REQ-38133-A.7.6.2.10.2-003"]
def rates_A_7_6_2_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.11.2. -/
@[req "REQ-38133-A.7.6.2.11.2-003"]
def rates_A_7_6_2_11_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.12.2. -/
@[req "REQ-38133-A.7.6.2.12.2-003"]
def rates_A_7_6_2_12_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.13.2. -/
@[req "REQ-38133-A.7.6.2.13.2-004"]
def rates_A_7_6_2_13_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.14.2. -/
@[req "REQ-38133-A.7.6.2.14.2-003"]
def rates_A_7_6_2_14_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.15.2. -/
@[req "REQ-38133-A.7.6.2.15.2-004"]
def rates_A_7_6_2_15_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.16.2. -/
@[req "REQ-38133-A.7.6.2.16.2-004"]
def rates_A_7_6_2_16_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.17.2. -/
@[req "REQ-38133-A.7.6.2.17.2-004"]
def rates_A_7_6_2_17_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.18.2. -/
@[req "REQ-38133-A.7.6.2.18.2-004"]
def rates_A_7_6_2_18_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.19.2. -/
@[req "REQ-38133-A.7.6.2.19.2-004"]
def rates_A_7_6_2_19_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.20.2. -/
@[req "REQ-38133-A.7.6.2.20.2-003"]
def rates_A_7_6_2_20_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.21.2. -/
@[req "REQ-38133-A.7.6.2.21.2-003"]
def rates_A_7_6_2_21_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.22.2. -/
@[req "REQ-38133-A.7.6.2.22.2-003"]
def rates_A_7_6_2_22_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.23.2. -/
@[req "REQ-38133-A.7.6.2.23.2-003"]
def rates_A_7_6_2_23_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.24.2. -/
@[req "REQ-38133-A.7.6.2.24.2-004"]
def rates_A_7_6_2_24_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.25.3. -/
@[req "REQ-38133-A.7.6.2.25.3-003"]
def rates_A_7_6_2_25_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.26.3. -/
@[req "REQ-38133-A.7.6.2.26.3-004"]
def rates_A_7_6_2_26_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.27.2. -/
@[req "REQ-38133-A.7.6.2.27.2-004"]
def rates_A_7_6_2_27_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.2.28.2. -/
@[req "REQ-38133-A.7.6.2.28.2-004"]
def rates_A_7_6_2_28_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.1.3. -/
@[req "REQ-38133-A.7.6.3.1.3-004"]
def rates_A_7_6_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.2.3. -/
@[req "REQ-38133-A.7.6.3.2.3-004"]
def rates_A_7_6_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.5.3. -/
@[req "REQ-38133-A.7.6.3.5.3-004"]
def rates_A_7_6_3_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.6.3. -/
@[req "REQ-38133-A.7.6.3.6.3-004"]
def rates_A_7_6_3_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.7.3. -/
@[req "REQ-38133-A.7.6.3.7.3-004"]
def rates_A_7_6_3_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.10.3. -/
@[req "REQ-38133-A.7.6.3.10.3-004"]
def rates_A_7_6_3_10_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.11.3. -/
@[req "REQ-38133-A.7.6.3.11.3-004"]
def rates_A_7_6_3_11_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.12.3. -/
@[req "REQ-38133-A.7.6.3.12.3-006"]
def rates_A_7_6_3_12_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.13.3. -/
@[req "REQ-38133-A.7.6.3.13.3-003"]
def rates_A_7_6_3_13_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.14.3. -/
@[req "REQ-38133-A.7.6.3.14.3-002"]
def rates_A_7_6_3_14_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.3.15.3. -/
@[req "REQ-38133-A.7.6.3.15.3-003"]
def rates_A_7_6_3_15_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.4.1.3. -/
@[req "REQ-38133-A.7.6.4.1.3-003"]
def rates_A_7_6_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.4.2.3. -/
@[req "REQ-38133-A.7.6.4.2.3-004"]
def rates_A_7_6_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.5.1.2. -/
@[req "REQ-38133-A.7.6.5.1.2-002" "REQ-38133-A.7.6.5.1.2-004"]
def rates_A_7_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.6. -/
@[req "REQ-38133-A.7.6.6-003"]
def rates_A_7_6_6 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.6.2.3. -/
@[req "REQ-38133-A.7.6.6.2.3-003"]
def rates_A_7_6_6_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.6.3.3. -/
@[req "REQ-38133-A.7.6.6.3.3-004"]
def rates_A_7_6_6_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.6.4.3. -/
@[req "REQ-38133-A.7.6.6.4.3-003"]
def rates_A_7_6_6_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.7.1.2. -/
@[req "REQ-38133-A.7.6.7.1.2-003"]
def rates_A_7_6_7_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.8.1.2. -/
@[req "REQ-38133-A.7.6.8.1.2-003"]
def rates_A_7_6_8_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.14.1.3. -/
@[req "REQ-38133-A.7.6.14.1.3-005"]
def rates_A_7_6_14_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.14.2.3. -/
@[req "REQ-38133-A.7.6.14.2.3-005"]
def rates_A_7_6_14_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.15.1.2. -/
@[req "REQ-38133-A.7.6.15.1.2-003"]
def rates_A_7_6_15_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.15.2.2. -/
@[req "REQ-38133-A.7.6.15.2.2-003"]
def rates_A_7_6_15_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.15.3.2. -/
@[req "REQ-38133-A.7.6.15.3.2-005"]
def rates_A_7_6_15_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.16.1.2. -/
@[req "REQ-38133-A.7.6.16.1.2-003"]
def rates_A_7_6_16_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.16.2.2. -/
@[req "REQ-38133-A.7.6.16.2.2-003"]
def rates_A_7_6_16_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.16.3.2. -/
@[req "REQ-38133-A.7.6.16.3.2-003"]
def rates_A_7_6_16_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.17.1.2. -/
@[req "REQ-38133-A.7.6.17.1.2-009"]
def rates_A_7_6_17_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.17.2.3. -/
@[req "REQ-38133-A.7.6.17.2.3-005"]
def rates_A_7_6_17_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.18.1.2. -/
@[req "REQ-38133-A.7.6.18.1.2-003"]
def rates_A_7_6_18_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.19.1.2. -/
@[req "REQ-38133-A.7.6.19.1.2-003"]
def rates_A_7_6_19_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.19.2.2. -/
@[req "REQ-38133-A.7.6.19.2.2-003"]
def rates_A_7_6_19_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.19.3.2. -/
@[req "REQ-38133-A.7.6.19.3.2-004"]
def rates_A_7_6_19_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.20.1.3. -/
@[req "REQ-38133-A.7.6.20.1.3-004"]
def rates_A_7_6_20_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.20.2.3. -/
@[req "REQ-38133-A.7.6.20.2.3-004"]
def rates_A_7_6_20_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.20.3.3. -/
@[req "REQ-38133-A.7.6.20.3.3-007"]
def rates_A_7_6_20_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.20.4.3. -/
@[req "REQ-38133-A.7.6.20.4.3-007"]
def rates_A_7_6_20_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.21.1.3. -/
@[req "REQ-38133-A.7.6.21.1.3-005"]
def rates_A_7_6_21_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.21.2.3. -/
@[req "REQ-38133-A.7.6.21.2.3-004"]
def rates_A_7_6_21_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.22.1.3. -/
@[req "REQ-38133-A.7.6.22.1.3-004"]
def rates_A_7_6_22_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.23.1.2. -/
@[req "REQ-38133-A.7.6.23.1.2-003"]
def rates_A_7_6_23_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.23.2.2. -/
@[req "REQ-38133-A.7.6.23.2.2-003"]
def rates_A_7_6_23_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.23.3.2. -/
@[req "REQ-38133-A.7.6.23.3.2-003"]
def rates_A_7_6_23_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.26.1.2. -/
@[req "REQ-38133-A.7.6.26.1.2-003"]
def rates_A_7_6_26_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.27.1.3. -/
@[req "REQ-38133-A.7.6.27.1.3-002"]
def rates_A_7_6_27_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.27.2.3. -/
@[req "REQ-38133-A.7.6.27.2.3-004"]
def rates_A_7_6_27_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.28.1.3. -/
@[req "REQ-38133-A.7.6.28.1.3-003"]
def rates_A_7_6_28_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.6.29.1.3. -/
@[req "REQ-38133-A.7.6.29.1.3-006"]
def rates_A_7_6_29_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.7.8.2.2.2. -/
@[req "REQ-38133-A.7.8.2.2.2-002"]
def rates_A_7_8_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_7_1_1_1_3,
      rates_A_7_1_1_2_3,
      rates_A_7_1_1_3_3,
      rates_A_7_1_1_4_3,
      rates_A_7_1_1_5_3,
      rates_A_7_1_1_6_3,
      rates_A_7_1_1_7_3,
      rates_A_7_1_1_8_3,
      rates_A_7_1_1_9_3,
      rates_A_7_1_1_10_3,
      rates_A_7_2_1_1_2,
      rates_A_7_2_2_1_3,
      rates_A_7_3_1_1_3,
      rates_A_7_3_1_2_3,
      rates_A_7_3_1_3_3,
      rates_A_7_3_1_4_3,
      rates_A_7_3_1_5_3,
      rates_A_7_3_1_6_3,
      rates_A_7_3_1_8_2,
      rates_A_7_3_1_9_3,
      rates_A_7_3_1_10_3,
      rates_A_7_3_1_11_3,
      rates_A_7_3_1_12_3,
      rates_A_7_3_1_13_3,
      rates_A_7_3_1_14_2,
      rates_A_7_3_1_15_2,
      rates_A_7_3_1_16_3,
      rates_A_7_3_1_17_3,
      rates_A_7_3_2_1_1_2,
      rates_A_7_3_2_1_2_2,
      rates_A_7_3_2_1_3_2,
      rates_A_7_3_2_1_4_2,
      rates_A_7_3_2_1_5_2,
      rates_A_7_3_2_1_6_2,
      rates_A_7_3_2_1_7_2,
      rates_A_7_3_2_1_8_2,
      rates_A_7_3_2_3_1_3,
      rates_A_7_3_2_3_2_3,
      rates_A_7_3_2_4_1_3,
      rates_A_7_3_2_4_2_3,
      rates_A_7_3_3_5_2_1,
      rates_A_7_3_4_1_3,
      rates_A_7_3_4_2_3,
      rates_A_7_3_4_3_3,
      rates_A_7_3_4_4_3,
      rates_A_7_3_4_5_3,
      rates_A_7_3_5_1_3,
      rates_A_7_4_1_2_2,
      rates_A_7_4_3_1_3,
      rates_A_7_4_3_2_3,
      rates_A_7_4_3_3_2,
      rates_A_7_5_1_1_2,
      rates_A_7_5_1_2_2,
      rates_A_7_5_1_3_2,
      rates_A_7_5_1_4_2,
      rates_A_7_5_1_5_2,
      rates_A_7_5_1_6_2,
      rates_A_7_5_1_7_2,
      rates_A_7_5_1_8_2,
      rates_A_7_5_1_10_2,
      rates_A_7_5_1_13_2,
      rates_A_7_5_1_14_2,
      rates_A_7_5_2_1_2,
      rates_A_7_5_2_2_3,
      rates_A_7_5_3_25_2,
      rates_A_7_5_5_1_2,
      rates_A_7_5_5_2_2,
      rates_A_7_5_5_3_2,
      rates_A_7_5_5_4_2,
      rates_A_7_5_5_6_2,
      rates_A_7_5_5_7_2,
      rates_A_7_5_5_8_2,
      rates_A_7_5_5_9_2,
      rates_A_7_5_5_10_2,
      rates_A_7_5_5_11_2,
      rates_A_7_5_5_12_2,
      rates_A_7_5_5_14_2,
      rates_A_7_5_5_15_2,
      rates_A_7_5_6_1_1_2,
      rates_A_7_5_6_1_2_2,
      rates_A_7_5_6_1_3_2,
      rates_A_7_5_6_1_4_2,
      rates_A_7_5_6_2_1_2,
      rates_A_7_5_6_2_2_2,
      rates_A_7_5_6_3_1_2,
      rates_A_7_5_6_4_2_2,
      rates_A_7_5_6_5_1_2,
      rates_A_7_5_6_5_2_2,
      rates_A_7_5_7_1_2,
      rates_A_7_5_7_2_2,
      rates_A_7_5_7_3_2,
      rates_A_7_5_7_4_2,
      rates_A_7_5_8_1_1_2,
      rates_A_7_5_8_2_1_2,
      rates_A_7_5_8_3_2_2,
      rates_A_7_5_8_4_2,
      rates_A_7_5_8_5_1_2,
      rates_A_7_5_9_1_1_2,
      rates_A_7_5_9_2_1_2,
      rates_A_7_5_10_1_2,
      rates_A_7_5_12_1_3,
      rates_A_7_5_13_1_1_3,
      rates_A_7_5_13_3_1_3,
      rates_A_7_5_13_4_1_3,
      rates_A_7_5_13_5_1_3,
      rates_A_7_5_13_6_1_3,
      rates_A_7_6_1_1_2,
      rates_A_7_6_1_2_2,
      rates_A_7_6_1_3_2,
      rates_A_7_6_1_4_2,
      rates_A_7_6_1_5_2,
      rates_A_7_6_1_6_2,
      rates_A_7_6_1_7_2,
      rates_A_7_6_1_8_2,
      rates_A_7_6_1_9_2,
      rates_A_7_6_1_10_2,
      rates_A_7_6_1_11_2,
      rates_A_7_6_1_13_2,
      rates_A_7_6_1_14_2,
      rates_A_7_6_1_15_2,
      rates_A_7_6_1_16_2,
      rates_A_7_6_1_17_2,
      rates_A_7_6_1_18_2,
      rates_A_7_6_1_19_2,
      rates_A_7_6_2_1_2,
      rates_A_7_6_2_2_2,
      rates_A_7_6_2_3_2,
      rates_A_7_6_2_4_2,
      rates_A_7_6_2_5_2,
      rates_A_7_6_2_6_2,
      rates_A_7_6_2_7_2,
      rates_A_7_6_2_8_2,
      rates_A_7_6_2_9_2,
      rates_A_7_6_2_10_2,
      rates_A_7_6_2_11_2,
      rates_A_7_6_2_12_2,
      rates_A_7_6_2_13_2,
      rates_A_7_6_2_14_2,
      rates_A_7_6_2_15_2,
      rates_A_7_6_2_16_2,
      rates_A_7_6_2_17_2,
      rates_A_7_6_2_18_2,
      rates_A_7_6_2_19_2,
      rates_A_7_6_2_20_2,
      rates_A_7_6_2_21_2,
      rates_A_7_6_2_22_2,
      rates_A_7_6_2_23_2,
      rates_A_7_6_2_24_2,
      rates_A_7_6_2_25_3,
      rates_A_7_6_2_26_3,
      rates_A_7_6_2_27_2,
      rates_A_7_6_2_28_2,
      rates_A_7_6_3_1_3,
      rates_A_7_6_3_2_3,
      rates_A_7_6_3_5_3,
      rates_A_7_6_3_6_3,
      rates_A_7_6_3_7_3,
      rates_A_7_6_3_10_3,
      rates_A_7_6_3_11_3,
      rates_A_7_6_3_12_3,
      rates_A_7_6_3_13_3,
      rates_A_7_6_3_14_3,
      rates_A_7_6_3_15_3,
      rates_A_7_6_4_1_3,
      rates_A_7_6_4_2_3,
      rates_A_7_6_5_1_2,
      rates_A_7_6_6,
      rates_A_7_6_6_2_3,
      rates_A_7_6_6_3_3,
      rates_A_7_6_6_4_3,
      rates_A_7_6_7_1_2,
      rates_A_7_6_8_1_2,
      rates_A_7_6_14_1_3,
      rates_A_7_6_14_2_3,
      rates_A_7_6_15_1_2,
      rates_A_7_6_15_2_2,
      rates_A_7_6_15_3_2,
      rates_A_7_6_16_1_2,
      rates_A_7_6_16_2_2,
      rates_A_7_6_16_3_2,
      rates_A_7_6_17_1_2,
      rates_A_7_6_17_2_3,
      rates_A_7_6_18_1_2,
      rates_A_7_6_19_1_2,
      rates_A_7_6_19_2_2,
      rates_A_7_6_19_3_2,
      rates_A_7_6_20_1_3,
      rates_A_7_6_20_2_3,
      rates_A_7_6_20_3_3,
      rates_A_7_6_20_4_3,
      rates_A_7_6_21_1_3,
      rates_A_7_6_21_2_3,
      rates_A_7_6_22_1_3,
      rates_A_7_6_23_1_2,
      rates_A_7_6_23_2_2,
      rates_A_7_6_23_3_2,
      rates_A_7_6_26_1_2,
      rates_A_7_6_27_1_3,
      rates_A_7_6_27_2_3,
      rates_A_7_6_28_1_3,
      rates_A_7_6_29_1_3,
      rates_A_7_8_2_2_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A7
