/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.20 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A20

/-- Minimum rates of test clause A.20.2.2.1.1.2. -/
@[req "REQ-38133-A.20.2.2.1.1.2-002"]
def rates_A_20_2_2_1_1_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.20.2.2.1.2.2. -/
@[req "REQ-38133-A.20.2.2.1.2.2-002"]
def rates_A_20_2_2_1_2_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.20.2.2.1.3.2. -/
@[req "REQ-38133-A.20.2.2.1.3.2-002"]
def rates_A_20_2_2_1_3_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.20.2.2.1.4.2. -/
@[req "REQ-38133-A.20.2.2.1.4.2-002"]
def rates_A_20_2_2_1_4_2 : List Rate :=
  [⟨.rrcReestablishments, 90⟩]

/-- Minimum rates of test clause A.20.2.2.3.1.3. -/
@[req "REQ-38133-A.20.2.2.3.1.3-002"]
def rates_A_20_2_2_3_1_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.20.2.2.3.1.3. -/
@[req "REQ-38133-A.20.2.2.3.1.3-001"]
def delays_A_20_2_2_3_1_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.20.2.2.3.2.3. -/
@[req "REQ-38133-A.20.2.2.3.2.3-002"]
def rates_A_20_2_2_3_2_3 : List Rate :=
  [⟨.redirectionToNr, 90⟩]

/-- Delay bounds of test clause A.20.2.2.3.2.3. -/
@[req "REQ-38133-A.20.2.2.3.2.3-001"]
def delays_A_20_2_2_3_2_3 : List Delay :=
  [{ event := .prachToCell2, limitMs := 2240 }]

/-- Minimum rates of test clause A.20.2.3.1.3. -/
@[req "REQ-38133-A.20.2.3.1.3-002"]
def rates_A_20_2_3_1_3 : List Rate :=
  [⟨.satelliteSwitches, 90⟩]

/-- Minimum rates of test clause A.20.2.3.2.3. -/
@[req "REQ-38133-A.20.2.3.2.3-002"]
def rates_A_20_2_3_2_3 : List Rate :=
  [⟨.satelliteSwitches, 90⟩]

/-- Minimum rates of test clause A.20.2.3.3.3. -/
@[req "REQ-38133-A.20.2.3.3.3-002"]
def rates_A_20_2_3_3_3 : List Rate :=
  [⟨.handovers, 90⟩]

/-- Minimum rates of test clause A.20.5.1.3.3. -/
@[req "REQ-38133-A.20.5.1.3.3-004"]
def rates_A_20_5_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.1.5.3. -/
@[req "REQ-38133-A.20.5.1.5.3-003"]
def rates_A_20_5_1_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.1.9.3. -/
@[req "REQ-38133-A.20.5.1.9.3-004"]
def rates_A_20_5_1_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.20.5.1.9.3. -/
@[req "REQ-38133-A.20.5.1.9.3-001" "REQ-38133-A.20.5.1.9.3-002"]
def delays_A_20_5_1_9_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 7680, test := some 2 }]

/-- Minimum rates of test clause A.20.5.1.11.3. -/
@[req "REQ-38133-A.20.5.1.11.3-003"]
def rates_A_20_5_1_11_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.20.5.1.11.3. -/
@[req "REQ-38133-A.20.5.1.11.3-001"]
def delays_A_20_5_1_11_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1480 }]

/-- Minimum rates of test clause A.20.5.2.2.2. -/
@[req "REQ-38133-A.20.5.2.2.2-003" "REQ-38133-A.20.5.2.2.2-006"]
def rates_A_20_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.2.4.2. -/
@[req "REQ-38133-A.20.5.2.4.2-003"]
def rates_A_20_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.2.6.2. -/
@[req "REQ-38133-A.20.5.2.6.2-003"]
def rates_A_20_5_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.2.8.2. -/
@[req "REQ-38133-A.20.5.2.8.2-003"]
def rates_A_20_5_2_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.20.5.2.8.2. -/
@[req "REQ-38133-A.20.5.2.8.2-001"]
def delays_A_20_5_2_8_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1440 }]

/-- Minimum rates of test clause A.20.5.2.11.3. -/
@[req "REQ-38133-A.20.5.2.11.3-004"]
def rates_A_20_5_2_11_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.2.12.3. -/
@[req "REQ-38133-A.20.5.2.12.3-004"]
def rates_A_20_5_2_12_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.3.1.3. -/
@[req "REQ-38133-A.20.5.3.1.3-003"]
def rates_A_20_5_3_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.3.2.3. -/
@[req "REQ-38133-A.20.5.3.2.3-003"]
def rates_A_20_5_3_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.3.3.3. -/
@[req "REQ-38133-A.20.5.3.3.3-003"]
def rates_A_20_5_3_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.20.5.3.4.3. -/
@[req "REQ-38133-A.20.5.3.4.3-003"]
def rates_A_20_5_3_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_20_2_2_1_1_2,
      rates_A_20_2_2_1_2_2,
      rates_A_20_2_2_1_3_2,
      rates_A_20_2_2_1_4_2,
      rates_A_20_2_2_3_1_3,
      rates_A_20_2_2_3_2_3,
      rates_A_20_2_3_1_3,
      rates_A_20_2_3_2_3,
      rates_A_20_2_3_3_3,
      rates_A_20_5_1_3_3,
      rates_A_20_5_1_5_3,
      rates_A_20_5_1_9_3,
      rates_A_20_5_1_11_3,
      rates_A_20_5_2_2_2,
      rates_A_20_5_2_4_2,
      rates_A_20_5_2_6_2,
      rates_A_20_5_2_8_2,
      rates_A_20_5_2_11_3,
      rates_A_20_5_2_12_3,
      rates_A_20_5_3_1_3,
      rates_A_20_5_3_2_3,
      rates_A_20_5_3_3_3,
      rates_A_20_5_3_4_3].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A20
