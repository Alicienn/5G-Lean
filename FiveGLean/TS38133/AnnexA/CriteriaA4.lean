/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-! # Pass criteria of the test cases of clause A.4 (TS 38.133) -/

namespace FiveGLean.TS38133.AnnexA.A4

/-- Minimum rates of test clause A.4.3.3.2. -/
@[req "REQ-38133-A.4.3.3.2-003" "REQ-38133-A.4.3.3.2-004"]
def rates_A_4_3_3_2 : List Rate :=
  [⟨.handovers, 90⟩,
    ⟨.pscellAdditions, 90⟩]

/-- Delay bounds of test clause A.4.3.3.2. -/
@[req "REQ-38133-A.4.3.3.2-001"]
def delays_A_4_3_3_2 : List Delay :=
  [{ event := .prachToCell2, limitMs := 60 }]

/-- Minimum rates of test clause A.4.4.3.1.3. -/
@[req "REQ-38133-A.4.4.3.1.3-003"]
def rates_A_4_4_3_1_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.4.4.3.2.3. -/
@[req "REQ-38133-A.4.4.3.2.3-003"]
def rates_A_4_4_3_2_3 : List Rate :=
  [⟨.timingAdvanceAdjustments, 90⟩]

/-- Minimum rates of test clause A.4.5.1.1.2. -/
@[req "REQ-38133-A.4.5.1.1.2-004"]
def rates_A_4_5_1_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.2.2. -/
@[req "REQ-38133-A.4.5.1.2.2-003"]
def rates_A_4_5_1_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.3.2. -/
@[req "REQ-38133-A.4.5.1.3.2-004"]
def rates_A_4_5_1_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.4.2. -/
@[req "REQ-38133-A.4.5.1.4.2-003"]
def rates_A_4_5_1_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.5.2. -/
@[req "REQ-38133-A.4.5.1.5.2-004"]
def rates_A_4_5_1_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.6.2. -/
@[req "REQ-38133-A.4.5.1.6.2-003"]
def rates_A_4_5_1_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.7.2. -/
@[req "REQ-38133-A.4.5.1.7.2-004"]
def rates_A_4_5_1_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.8.2. -/
@[req "REQ-38133-A.4.5.1.8.2-003"]
def rates_A_4_5_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.9.1. -/
@[req "REQ-38133-A.4.5.1.9.1-007"]
def rates_A_4_5_1_9_1 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.1.12.2. -/
@[req "REQ-38133-A.4.5.1.12.2-004"]
def rates_A_4_5_1_12_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.1.2. -/
@[req "REQ-38133-A.4.5.2.1.2-005"]
def rates_A_4_5_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.2.2. -/
@[req "REQ-38133-A.4.5.2.2.2-005"]
def rates_A_4_5_2_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.3.2. -/
@[req "REQ-38133-A.4.5.2.3.2-007"]
def rates_A_4_5_2_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.4.2. -/
@[req "REQ-38133-A.4.5.2.4.2-006"]
def rates_A_4_5_2_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.5.2. -/
@[req "REQ-38133-A.4.5.2.5.2-005"]
def rates_A_4_5_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.6.2. -/
@[req "REQ-38133-A.4.5.2.6.2-005"]
def rates_A_4_5_2_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.8.2. -/
@[req "REQ-38133-A.4.5.2.8.2-003"]
def rates_A_4_5_2_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.9.2. -/
@[req "REQ-38133-A.4.5.2.9.2-003"]
def rates_A_4_5_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.10.2. -/
@[req "REQ-38133-A.4.5.2.10.2-003"]
def rates_A_4_5_2_10_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.11.2. -/
@[req "REQ-38133-A.4.5.2.11.2-005"]
def rates_A_4_5_2_11_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.2.12.1. -/
@[req "REQ-38133-A.4.5.2.12.1-003"]
def rates_A_4_5_2_12_1 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.1.2. -/
@[req "REQ-38133-A.4.5.5.1.2-007"]
def rates_A_4_5_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.2.2. -/
@[req "REQ-38133-A.4.5.5.2.2-007"]
def rates_A_4_5_5_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.3.2. -/
@[req "REQ-38133-A.4.5.5.3.2-007"]
def rates_A_4_5_5_3_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.4.2. -/
@[req "REQ-38133-A.4.5.5.4.2-007"]
def rates_A_4_5_5_4_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.5.2. -/
@[req "REQ-38133-A.4.5.5.5.2-009"]
def rates_A_4_5_5_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.6.2. -/
@[req "REQ-38133-A.4.5.5.6.2-009"]
def rates_A_4_5_5_6_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.7.2. -/
@[req "REQ-38133-A.4.5.5.7.2-007"]
def rates_A_4_5_5_7_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.5.8.2. -/
@[req "REQ-38133-A.4.5.5.8.2-007"]
def rates_A_4_5_5_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.1.1.2. -/
@[req "REQ-38133-A.4.5.6.1.1.2-005" "REQ-38133-A.4.5.6.1.1.2-010"]
def rates_A_4_5_6_1_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.1.2.2. -/
@[req "REQ-38133-A.4.5.6.1.2.2-004" "REQ-38133-A.4.5.6.1.2.2-012"]
def rates_A_4_5_6_1_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.2.1.2. -/
@[req "REQ-38133-A.4.5.6.2.1.2-003"]
def rates_A_4_5_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.3.1.2. -/
@[req "REQ-38133-A.4.5.6.3.1.2-005" "REQ-38133-A.4.5.6.3.1.2-010"]
def rates_A_4_5_6_3_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.4.1.2. -/
@[req "REQ-38133-A.4.5.6.4.1.2-003"]
def rates_A_4_5_6_4_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.4.2.2. -/
@[req "REQ-38133-A.4.5.6.4.2.2-004"]
def rates_A_4_5_6_4_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.5.1.2. -/
@[req "REQ-38133-A.4.5.6.5.1.2-008"]
def rates_A_4_5_6_5_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.6.5.2.2. -/
@[req "REQ-38133-A.4.5.6.5.2.2-004"]
def rates_A_4_5_6_5_2_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.8.2. -/
@[req "REQ-38133-A.4.5.8.2-002"]
def rates_A_4_5_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.9.1.2. -/
@[req "REQ-38133-A.4.5.9.1.2-003"]
def rates_A_4_5_9_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.5.11.1.3. -/
@[req "REQ-38133-A.4.5.11.1.3-006"]
def rates_A_4_5_11_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.1.1.3. -/
@[req "REQ-38133-A.4.6.1.1.3-003"]
def rates_A_4_6_1_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.1.3. -/
@[req "REQ-38133-A.4.6.1.1.3-001"]
def delays_A_4_6_1_1_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.4.6.1.2.3. -/
@[req "REQ-38133-A.4.6.1.2.3-004"]
def rates_A_4_6_1_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.2.3. -/
@[req "REQ-38133-A.4.6.1.2.3-001" "REQ-38133-A.4.6.1.2.3-002"]
def delays_A_4_6_1_2_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Minimum rates of test clause A.4.6.1.3.3. -/
@[req "REQ-38133-A.4.6.1.3.3-003"]
def rates_A_4_6_1_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.3.3. -/
@[req "REQ-38133-A.4.6.1.3.3-001"]
def delays_A_4_6_1_3_3 : List Delay :=
  [{ event := .a3Report, limitMs := 800 }]

/-- Minimum rates of test clause A.4.6.1.4.3. -/
@[req "REQ-38133-A.4.6.1.4.3-004"]
def rates_A_4_6_1_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.4.3. -/
@[req "REQ-38133-A.4.6.1.4.3-001" "REQ-38133-A.4.6.1.4.3-002"]
def delays_A_4_6_1_4_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1 },
    { event := .a3Report, limitMs := 6400, test := some 2 }]

/-- Minimum rates of test clause A.4.6.1.5.3. -/
@[req "REQ-38133-A.4.6.1.5.3-003"]
def rates_A_4_6_1_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.5.3. -/
@[req "REQ-38133-A.4.6.1.5.3-001"]
def delays_A_4_6_1_5_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.4.6.1.6.3. -/
@[req "REQ-38133-A.4.6.1.6.3-003"]
def rates_A_4_6_1_6_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.6.3. -/
@[req "REQ-38133-A.4.6.1.6.3-001"]
def delays_A_4_6_1_6_3 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.4.6.1.7.3. -/
@[req "REQ-38133-A.4.6.1.7.3-003"]
def rates_A_4_6_1_7_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.7.3. -/
@[req "REQ-38133-A.4.6.1.7.3-001"]
def delays_A_4_6_1_7_3 : List Delay :=
  [{ event := .a3Report, limitMs := 5120 }]

/-- Minimum rates of test clause A.4.6.1.8.2. -/
@[req "REQ-38133-A.4.6.1.8.2-003"]
def rates_A_4_6_1_8_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.8.2. -/
@[req "REQ-38133-A.4.6.1.8.2-001"]
def delays_A_4_6_1_8_2 : List Delay :=
  [{ event := .a6Report, limitMs := 1600 }]

/-- Minimum rates of test clause A.4.6.1.9.3. -/
@[req "REQ-38133-A.4.6.1.9.3-003"]
def rates_A_4_6_1_9_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.1.9.3. -/
@[req "REQ-38133-A.4.6.1.9.3-001"]
def delays_A_4_6_1_9_3 : List Delay :=
  [{ event := .a3Report, limitMs := 1000 }]

/-- Minimum rates of test clause A.4.6.2.1.2. -/
@[req "REQ-38133-A.4.6.2.1.2-003"]
def rates_A_4_6_2_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.2.1.2. -/
@[req "REQ-38133-A.4.6.2.1.2-001"]
def delays_A_4_6_2_1_2 : List Delay :=
  [{ event := .a3Report, limitMs := 920 }]

/-- Minimum rates of test clause A.4.6.2.2.2. -/
@[req "REQ-38133-A.4.6.2.2.2-003" "REQ-38133-A.4.6.2.2.2-006"]
def rates_A_4_6_2_2_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.2.5.2. -/
@[req "REQ-38133-A.4.6.2.5.2-003"]
def rates_A_4_6_2_5_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.2.5.2. -/
@[req "REQ-38133-A.4.6.2.5.2-001"]
def delays_A_4_6_2_5_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1040 }]

/-- Minimum rates of test clause A.4.6.2.6.2. -/
@[req "REQ-38133-A.4.6.2.6.2-003" "REQ-38133-A.4.6.2.6.2-006"]
def rates_A_4_6_2_6_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.2.9.2. -/
@[req "REQ-38133-A.4.6.2.9.2-003"]
def rates_A_4_6_2_9_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.2.9.2. -/
@[req "REQ-38133-A.4.6.2.9.2-001"]
def delays_A_4_6_2_9_2 : List Delay :=
  [{ event := .a3Report, limitMs := 2240 }]

/-- Minimum rates of test clause A.4.6.2.10.3. -/
@[req "REQ-38133-A.4.6.2.10.3-003"]
def rates_A_4_6_2_10_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.4.1.3. -/
@[req "REQ-38133-A.4.6.4.1.3-003"]
def rates_A_4_6_4_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.4.2.3. -/
@[req "REQ-38133-A.4.6.4.2.3-003"]
def rates_A_4_6_4_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.4.3.3. -/
@[req "REQ-38133-A.4.6.4.3.3-003"]
def rates_A_4_6_4_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.4.4.3. -/
@[req "REQ-38133-A.4.6.4.4.3-003"]
def rates_A_4_6_4_4_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.4.5.3. -/
@[req "REQ-38133-A.4.6.4.5.3-003"]
def rates_A_4_6_4_5_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.4.8.3. -/
@[req "REQ-38133-A.4.6.4.8.3-003"]
def rates_A_4_6_4_8_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.5.1.3. -/
@[req "REQ-38133-A.4.6.5.1.3-003"]
def rates_A_4_6_5_1_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.5.2.3. -/
@[req "REQ-38133-A.4.6.5.2.3-004"]
def rates_A_4_6_5_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.6.1.2. -/
@[req "REQ-38133-A.4.6.6.1.2-003"]
def rates_A_4_6_6_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.7. -/
@[req "REQ-38133-A.4.6.7-003"]
def rates_A_4_6_7 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.7.2.3. -/
@[req "REQ-38133-A.4.6.7.2.3-003"]
def rates_A_4_6_7_2_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.7.3.3. -/
@[req "REQ-38133-A.4.6.7.3.3-003"]
def rates_A_4_6_7_3_3 : List Rate :=
  [⟨.events, 90⟩]

/-- Minimum rates of test clause A.4.6.8.1.2. -/
@[req "REQ-38133-A.4.6.8.1.2-003"]
def rates_A_4_6_8_1_2 : List Rate :=
  [⟨.events, 90⟩]

/-- Delay bounds of test clause A.4.6.8.1.2. -/
@[req "REQ-38133-A.4.6.8.1.2-001"]
def delays_A_4_6_8_1_2 : List Delay :=
  [{ event := .a3Report, limitMs := 10240, test := some 1 }]

/-- Minimum rates of test clause A.4.6.9.1.2. -/
@[req "REQ-38133-A.4.6.9.1.2-003" "REQ-38133-A.4.6.9.1.2-006"]
def rates_A_4_6_9_1_2 : List Rate :=
  [⟨.events, 90⟩,
    ⟨.events, 90⟩]

/-- Every minimum rate above is a percentage that needs at least one correct run. -/
theorem rates_valid :
    [rates_A_4_3_3_2,
      rates_A_4_4_3_1_3,
      rates_A_4_4_3_2_3,
      rates_A_4_5_1_1_2,
      rates_A_4_5_1_2_2,
      rates_A_4_5_1_3_2,
      rates_A_4_5_1_4_2,
      rates_A_4_5_1_5_2,
      rates_A_4_5_1_6_2,
      rates_A_4_5_1_7_2,
      rates_A_4_5_1_8_2,
      rates_A_4_5_1_9_1,
      rates_A_4_5_1_12_2,
      rates_A_4_5_2_1_2,
      rates_A_4_5_2_2_2,
      rates_A_4_5_2_3_2,
      rates_A_4_5_2_4_2,
      rates_A_4_5_2_5_2,
      rates_A_4_5_2_6_2,
      rates_A_4_5_2_8_2,
      rates_A_4_5_2_9_2,
      rates_A_4_5_2_10_2,
      rates_A_4_5_2_11_2,
      rates_A_4_5_2_12_1,
      rates_A_4_5_5_1_2,
      rates_A_4_5_5_2_2,
      rates_A_4_5_5_3_2,
      rates_A_4_5_5_4_2,
      rates_A_4_5_5_5_2,
      rates_A_4_5_5_6_2,
      rates_A_4_5_5_7_2,
      rates_A_4_5_5_8_2,
      rates_A_4_5_6_1_1_2,
      rates_A_4_5_6_1_2_2,
      rates_A_4_5_6_2_1_2,
      rates_A_4_5_6_3_1_2,
      rates_A_4_5_6_4_1_2,
      rates_A_4_5_6_4_2_2,
      rates_A_4_5_6_5_1_2,
      rates_A_4_5_6_5_2_2,
      rates_A_4_5_8_2,
      rates_A_4_5_9_1_2,
      rates_A_4_5_11_1_3,
      rates_A_4_6_1_1_3,
      rates_A_4_6_1_2_3,
      rates_A_4_6_1_3_3,
      rates_A_4_6_1_4_3,
      rates_A_4_6_1_5_3,
      rates_A_4_6_1_6_3,
      rates_A_4_6_1_7_3,
      rates_A_4_6_1_8_2,
      rates_A_4_6_1_9_3,
      rates_A_4_6_2_1_2,
      rates_A_4_6_2_2_2,
      rates_A_4_6_2_5_2,
      rates_A_4_6_2_6_2,
      rates_A_4_6_2_9_2,
      rates_A_4_6_2_10_3,
      rates_A_4_6_4_1_3,
      rates_A_4_6_4_2_3,
      rates_A_4_6_4_3_3,
      rates_A_4_6_4_4_3,
      rates_A_4_6_4_5_3,
      rates_A_4_6_4_8_3,
      rates_A_4_6_5_1_3,
      rates_A_4_6_5_2_3,
      rates_A_4_6_6_1_2,
      rates_A_4_6_7,
      rates_A_4_6_7_2_3,
      rates_A_4_6_7_3_3,
      rates_A_4_6_8_1_2,
      rates_A_4_6_9_1_2].all (fun l => l.all Rate.valid) = true := by
  decide +kernel

end FiveGLean.TS38133.AnnexA.A4
