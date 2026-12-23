/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.17 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A17

/-- Minimum rates of test clause A.17.1.1.1.3. -/
@[req "REQ-38133-A.17.1.1.1.3-003"]
def rates_A_17_1_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.17.1.1.1.3. -/
@[req "REQ-38133-A.17.1.1.1.3-001" "REQ-38133-A.17.1.1.1.3-002"]
def delays_A_17_1_1_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 130000 },
    { event := .reselectAlreadyDetected, limitMs := 27000 }]

/-- Minimum rates of test clause A.17.1.1.2.3. -/
@[req "REQ-38133-A.17.1.1.2.3-003"]
def rates_A_17_1_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.17.1.1.2.3. -/
@[req "REQ-38133-A.17.1.1.2.3-001" "REQ-38133-A.17.1.1.2.3-002"]
def delays_A_17_1_1_2_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 87000 },
    { event := .reselectLowerPriority, limitMs := 27000 }]

/-- Minimum rates of test clause A.17.1.1.3.3. -/
@[req "REQ-38133-A.17.1.1.3.3-002"]
def rates_A_17_1_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.17.1.1.3.3. -/
@[req "REQ-38133-A.17.1.1.3.3-001"]
def delays_A_17_1_1_3_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 155000 }]

/-- Minimum rates of test clause A.17.1.1.4.3. -/
@[req "REQ-38133-A.17.1.1.4.3-003"]
def rates_A_17_1_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.17.2.1.1.2. -/
@[req "REQ-38133-A.17.2.1.1.2-004"]
def rates_A_17_2_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.3.1.1.3. -/
@[req "REQ-38133-A.17.3.1.1.3-002"]
def rates_A_17_3_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.17.3.1.1.3. -/
@[req "REQ-38133-A.17.3.1.1.3-001"]
def delays_A_17_3_1_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 232 }]

/-- Minimum rates of test clause A.17.3.1.2.3. -/
@[req "REQ-38133-A.17.3.1.2.3-002"]
def rates_A_17_3_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.17.3.1.2.3. -/
@[req "REQ-38133-A.17.3.1.2.3-001"]
def delays_A_17_3_1_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2052 }]

/-- Minimum rates of test clause A.17.3.2.1.1.2. -/
@[req "REQ-38133-A.17.3.2.1.1.2-002"]
def rates_A_17_3_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.17.3.2.1.2.2. -/
@[req "REQ-38133-A.17.3.2.1.2.2-002"]
def rates_A_17_3_2_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.17.3.2.1.3.2. -/
@[req "REQ-38133-A.17.3.2.1.3.2-002"]
def rates_A_17_3_2_1_3_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.17.3.2.3.1.3. -/
@[req "REQ-38133-A.17.3.2.3.1.3-002"]
def rates_A_17_3_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.17.3.2.3.1.3. -/
@[req "REQ-38133-A.17.3.2.3.1.3-001"]
def delays_A_17_3_2_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 3160 }]

/-- Minimum rates of test clause A.17.4.3.1.3. -/
@[req "REQ-38133-A.17.4.3.1.3-003"]
def rates_A_17_4_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.17.5.1.1.2. -/
@[req "REQ-38133-A.17.5.1.1.2-004"]
def rates_A_17_5_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.2.2. -/
@[req "REQ-38133-A.17.5.1.2.2-003"]
def rates_A_17_5_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.3.2. -/
@[req "REQ-38133-A.17.5.1.3.2-004"]
def rates_A_17_5_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.4.2. -/
@[req "REQ-38133-A.17.5.1.4.2-003"]
def rates_A_17_5_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.5.2. -/
@[req "REQ-38133-A.17.5.1.5.2-005"]
def rates_A_17_5_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.6.2. -/
@[req "REQ-38133-A.17.5.1.6.2-003"]
def rates_A_17_5_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.7.2. -/
@[req "REQ-38133-A.17.5.1.7.2-005"]
def rates_A_17_5_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.1.8.2. -/
@[req "REQ-38133-A.17.5.1.8.2-003"]
def rates_A_17_5_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.2.1.2. -/
@[req "REQ-38133-A.17.5.2.1.2-007"]
def rates_A_17_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.2.2.2. -/
@[req "REQ-38133-A.17.5.2.2.2-007"]
def rates_A_17_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.2.3.2. -/
@[req "REQ-38133-A.17.5.2.3.2-007"]
def rates_A_17_5_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.2.4.2. -/
@[req "REQ-38133-A.17.5.2.4.2-007"]
def rates_A_17_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.3.1.1.2. -/
@[req "REQ-38133-A.17.5.3.1.1.2-005"]
def rates_A_17_5_3_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.3.2.1.2. -/
@[req "REQ-38133-A.17.5.3.2.1.2-003"]
def rates_A_17_5_3_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.5.2.1.2. -/
@[req "REQ-38133-A.17.5.5.2.1.2-004"]
def rates_A_17_5_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.5.6.1.2. -/
@[req "REQ-38133-A.17.5.6.1.2-003"]
def rates_A_17_5_6_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.1.1.2. -/
@[req "REQ-38133-A.17.6.1.1.2-003"]
def rates_A_17_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.1.3.2. -/
@[req "REQ-38133-A.17.6.1.3.2-003"]
def rates_A_17_6_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.1.4.2. -/
@[req "REQ-38133-A.17.6.1.4.2-004"]
def rates_A_17_6_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.2.1.2. -/
@[req "REQ-38133-A.17.6.2.1.2-003"]
def rates_A_17_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.2.2.2. -/
@[req "REQ-38133-A.17.6.2.2.2-004"]
def rates_A_17_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.2.3.2. -/
@[req "REQ-38133-A.17.6.2.3.2-003"]
def rates_A_17_6_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.2.4.2. -/
@[req "REQ-38133-A.17.6.2.4.2-003" "REQ-38133-A.17.6.2.4.2-006"]
def rates_A_17_6_2_4_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.3.1.3. -/
@[req "REQ-38133-A.17.6.3.1.3-004"]
def rates_A_17_6_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.3.2.3. -/
@[req "REQ-38133-A.17.6.3.2.3-004"]
def rates_A_17_6_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.17.6.4.1.2. -/
@[req "REQ-38133-A.17.6.4.1.2-002" "REQ-38133-A.17.6.4.1.2-004"]
def rates_A_17_6_4_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_17_1_1_1_3,
      rates_A_17_1_1_2_3,
      rates_A_17_1_1_3_3,
      rates_A_17_1_1_4_3,
      rates_A_17_2_1_1_2,
      rates_A_17_3_1_1_3,
      rates_A_17_3_1_2_3,
      rates_A_17_3_2_1_1_2,
      rates_A_17_3_2_1_2_2,
      rates_A_17_3_2_1_3_2,
      rates_A_17_3_2_3_1_3,
      rates_A_17_4_3_1_3,
      rates_A_17_5_1_1_2,
      rates_A_17_5_1_2_2,
      rates_A_17_5_1_3_2,
      rates_A_17_5_1_4_2,
      rates_A_17_5_1_5_2,
      rates_A_17_5_1_6_2,
      rates_A_17_5_1_7_2,
      rates_A_17_5_1_8_2,
      rates_A_17_5_2_1_2,
      rates_A_17_5_2_2_2,
      rates_A_17_5_2_3_2,
      rates_A_17_5_2_4_2,
      rates_A_17_5_3_1_1_2,
      rates_A_17_5_3_2_1_2,
      rates_A_17_5_5_2_1_2,
      rates_A_17_5_6_1_2,
      rates_A_17_6_1_1_2,
      rates_A_17_6_1_3_2,
      rates_A_17_6_1_4_2,
      rates_A_17_6_2_1_2,
      rates_A_17_6_2_2_2,
      rates_A_17_6_2_3_2,
      rates_A_17_6_2_4_2,
      rates_A_17_6_3_1_3,
      rates_A_17_6_3_2_3,
      rates_A_17_6_4_1_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A17
