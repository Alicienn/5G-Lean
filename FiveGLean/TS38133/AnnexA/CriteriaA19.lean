/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.19 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A19

/-- Minimum rates of test clause A.19.1.1.3. -/
@[req "REQ-38133-A.19.1.1.3-003"]
def rates_A_19_1_1_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.19.1.1.3. -/
@[req "REQ-38133-A.19.1.1.3-001" "REQ-38133-A.19.1.1.3-002"]
def delays_A_19_1_1_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 34000 },
    { event := .reselectAlreadyDetected, limitMs := 8000 }]

/-- Minimum rates of test clause A.19.1.2.3. -/
@[req "REQ-38133-A.19.1.2.3-003"]
def rates_A_19_1_2_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.19.1.2.3. -/
@[req "REQ-38133-A.19.1.2.3-001" "REQ-38133-A.19.1.2.3-002"]
def delays_A_19_1_2_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 34000 },
    { event := .reselectAlreadyDetected, limitMs := 8000 }]

/-- Minimum rates of test clause A.19.1.3.3. -/
@[req "REQ-38133-A.19.1.3.3-002"]
def rates_A_19_1_3_3 : List Rate :=
  [⟨.cellReselections, 90⟩]

/-- Delay bounds of test clause A.19.1.3.3. -/
@[req "REQ-38133-A.19.1.3.3-001"]
def delays_A_19_1_3_3 : List Delay :=
  [{ event := .reselectNewlyDetectable, limitMs := 12000 }]

/-- Minimum rates of test clause A.19.2.1.2.3. -/
@[req "REQ-38133-A.19.2.1.2.3-002" "REQ-38133-A.19.2.1.2.3-004"]
def rates_A_19_2_1_2_3 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.19.2.1.2.3. -/
@[req "REQ-38133-A.19.2.1.2.3-001" "REQ-38133-A.19.2.1.2.3-003"]
def delays_A_19_2_1_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 72 },
    { event := .prachToCell2, limitMs := 132 }]

/-- Minimum rates of test clause A.19.2.2.1.3. -/
@[req "REQ-38133-A.19.2.2.1.3-002"]
def rates_A_19_2_2_1_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Delay bounds of test clause A.19.2.2.1.3. -/
@[req "REQ-38133-A.19.2.2.1.3-001"]
def delays_A_19_2_2_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 872 }]

/-- Minimum rates of test clause A.19.2.2.2.3. -/
@[req "REQ-38133-A.19.2.2.2.3-002"]
def rates_A_19_2_2_2_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.19.2.3.1.2.2. -/
@[req "REQ-38133-A.19.2.3.1.2.2-002"]
def rates_A_19_2_3_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.19.2.3.3.1.3. -/
@[req "REQ-38133-A.19.2.3.3.1.3-002"]
def rates_A_19_2_3_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.19.2.3.3.1.3. -/
@[req "REQ-38133-A.19.2.3.3.1.3-001"]
def delays_A_19_2_3_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.19.3.3.1.3. -/
@[req "REQ-38133-A.19.3.3.1.3-003"]
def rates_A_19_3_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.19.4.1.1.2. -/
@[req "REQ-38133-A.19.4.1.1.2-004"]
def rates_A_19_4_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.1.2.2. -/
@[req "REQ-38133-A.19.4.1.2.2-003"]
def rates_A_19_4_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.1.3.2. -/
@[req "REQ-38133-A.19.4.1.3.2-004"]
def rates_A_19_4_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.1.4.2. -/
@[req "REQ-38133-A.19.4.1.4.2-003"]
def rates_A_19_4_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.2.1.2. -/
@[req "REQ-38133-A.19.4.2.1.2-007"]
def rates_A_19_4_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.2.2.2. -/
@[req "REQ-38133-A.19.4.2.2.2-007"]
def rates_A_19_4_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.2.3.2. -/
@[req "REQ-38133-A.19.4.2.3.2-009"]
def rates_A_19_4_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.3.1.1.2. -/
@[req "REQ-38133-A.19.4.3.1.1.2-005"]
def rates_A_19_4_3_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.3.2.1.2. -/
@[req "REQ-38133-A.19.4.3.2.1.2-003"]
def rates_A_19_4_3_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.4.1.2. -/
@[req "REQ-38133-A.19.4.4.1.2-003"]
def rates_A_19_4_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.5.1.2. -/
@[req "REQ-38133-A.19.4.5.1.2-005"]
def rates_A_19_4_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.6.1.3. -/
@[req "REQ-38133-A.19.4.6.1.3-003"]
def rates_A_19_4_6_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.6.2.3. -/
@[req "REQ-38133-A.19.4.6.2.3-003"]
def rates_A_19_4_6_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.4.7.4.2. -/
@[req "REQ-38133-A.19.4.7.4.2-004"]
def rates_A_19_4_7_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.19.5.1.1.3. -/
@[req "REQ-38133-A.19.5.1.1.3-003"]
def rates_A_19_5_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.1.1.3. -/
@[req "REQ-38133-A.19.5.1.1.3-001"]
def delays_A_19_5_1_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.19.5.1.2.3. -/
@[req "REQ-38133-A.19.5.1.2.3-003"]
def rates_A_19_5_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.1.2.3. -/
@[req "REQ-38133-A.19.5.1.2.3-001"]
def delays_A_19_5_1_2_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.19.5.1.3.3. -/
@[req "REQ-38133-A.19.5.1.3.3-003"]
def rates_A_19_5_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.1.3.3. -/
@[req "REQ-38133-A.19.5.1.3.3-001"]
def delays_A_19_5_1_3_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.19.5.1.4.3. -/
@[req "REQ-38133-A.19.5.1.4.3-003"]
def rates_A_19_5_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.1.4.3. -/
@[req "REQ-38133-A.19.5.1.4.3-001"]
def delays_A_19_5_1_4_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.19.5.1.5.3. -/
@[req "REQ-38133-A.19.5.1.5.3-007"]
def rates_A_19_5_1_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.1.5.3. -/
@[req "REQ-38133-A.19.5.1.5.3-001"]
def delays_A_19_5_1_5_3 : List Delay :=
  [{ event := .a6Report, limitMs := 6400 }]

/-- Minimum rates of test clause A.19.5.2.1.3. -/
@[req "REQ-38133-A.19.5.2.1.3-004"]
def rates_A_19_5_2_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.2.1.3. -/
@[req "REQ-38133-A.19.5.2.1.3-001" "REQ-38133-A.19.5.2.1.3-002"]
def delays_A_19_5_2_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1 },
    { event := .a3Report, limitMs := 10240, test := some 2 }]

/-- Minimum rates of test clause A.19.5.2.2.2. -/
@[req "REQ-38133-A.19.5.2.2.2-004"]
def rates_A_19_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.2.2.2. -/
@[req "REQ-38133-A.19.5.2.2.2-002"]
def delays_A_19_5_2_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1040 }]

/-- Minimum rates of test clause A.19.5.2.3.3. -/
@[req "REQ-38133-A.19.5.2.3.3-003"]
def rates_A_19_5_2_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.19.5.2.3.3. -/
@[req "REQ-38133-A.19.5.2.3.3-001"]
def delays_A_19_5_2_3_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_19_1_1_3,
      rates_A_19_1_2_3,
      rates_A_19_1_3_3,
      rates_A_19_2_1_2_3,
      rates_A_19_2_2_1_3,
      rates_A_19_2_2_2_3,
      rates_A_19_2_3_1_2_2,
      rates_A_19_2_3_3_1_3,
      rates_A_19_3_3_1_3,
      rates_A_19_4_1_1_2,
      rates_A_19_4_1_2_2,
      rates_A_19_4_1_3_2,
      rates_A_19_4_1_4_2,
      rates_A_19_4_2_1_2,
      rates_A_19_4_2_2_2,
      rates_A_19_4_2_3_2,
      rates_A_19_4_3_1_1_2,
      rates_A_19_4_3_2_1_2,
      rates_A_19_4_4_1_2,
      rates_A_19_4_5_1_2,
      rates_A_19_4_6_1_3,
      rates_A_19_4_6_2_3,
      rates_A_19_4_7_4_2,
      rates_A_19_5_1_1_3,
      rates_A_19_5_1_2_3,
      rates_A_19_5_1_3_3,
      rates_A_19_5_1_4_3,
      rates_A_19_5_1_5_3,
      rates_A_19_5_2_1_3,
      rates_A_19_5_2_2_2,
      rates_A_19_5_2_3_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A19
