/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.15 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A15

/-- Minimum rates of test clause A.15.1.1.1.3. -/
@[req "REQ-38133-A.15.1.1.1.3-003"]
def rates_A_15_1_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.15.1.1.1.3. -/
@[req "REQ-38133-A.15.1.1.1.3-001" "REQ-38133-A.15.1.1.1.3-002"]
def delays_A_15_1_1_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 386000 },
    { event := .reselectAlreadyDetected, limitMs := 78000 }]

/-- Minimum rates of test clause A.15.1.2.3. -/
@[req "REQ-38133-A.15.1.2.3-003"]
def rates_A_15_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.15.1.2.3. -/
@[req "REQ-38133-A.15.1.2.3-001" "REQ-38133-A.15.1.2.3-002"]
def delays_A_15_1_2_3 : List Delay :=
  [{ event := .reselectHigherPriority, limitMs := 138000 },
    { event := .reselectLowerPriority, limitMs := 78000 }]

/-- Minimum rates of test clause A.15.1.3.3. -/
@[req "REQ-38133-A.15.1.3.3-002"]
def rates_A_15_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.15.1.3.3. -/
@[req "REQ-38133-A.15.1.3.3-001"]
def delays_A_15_1_3_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 232000 }]

/-- Minimum rates of test clause A.15.1.4.3. -/
@[req "REQ-38133-A.15.1.4.3-002"]
def rates_A_15_1_4_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.15.1.4.3. -/
@[req "REQ-38133-A.15.1.4.3-001"]
def delays_A_15_1_4_3 : List Delay :=
  [{ event := .reselectAlreadyDetected, limitMs := 232000 }]

/-- Minimum rates of test clause A.15.1.5.3. -/
@[req "REQ-38133-A.15.1.5.3-003"]
def rates_A_15_1_5_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.15.1.6.3. -/
@[req "REQ-38133-A.15.1.6.3-003"]
def rates_A_15_1_6_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Minimum rates of test clause A.15.3.1.1.3. -/
@[req "REQ-38133-A.15.3.1.1.3-002"]
def rates_A_15_3_1_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.15.3.1.2.3. -/
@[req "REQ-38133-A.15.3.1.2.3-002"]
def rates_A_15_3_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.15.4.1.1.2. -/
@[req "REQ-38133-A.15.4.1.1.2-003"]
def rates_A_15_4_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.15.4.2.1.2. -/
@[req "REQ-38133-A.15.4.2.1.2-003"]
def rates_A_15_4_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.15.5.1.5.3. -/
@[req "REQ-38133-A.15.5.1.5.3-004"]
def rates_A_15_5_1_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.15.5.1.5.3. -/
@[req "REQ-38133-A.15.5.1.5.3-001" "REQ-38133-A.15.5.1.5.3-002"]
def delays_A_15_5_1_5_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_15_1_1_1_3,
      rates_A_15_1_2_3,
      rates_A_15_1_3_3,
      rates_A_15_1_4_3,
      rates_A_15_1_5_3,
      rates_A_15_1_6_3,
      rates_A_15_3_1_1_3,
      rates_A_15_3_1_2_3,
      rates_A_15_4_1_1_2,
      rates_A_15_4_2_1_2,
      rates_A_15_5_1_5_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A15
