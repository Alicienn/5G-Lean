/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.PassCriteria

/-!
# Configured values of the RRM test cases (TS 38.133 annex A)

Reporting periodicities, first preamble powers, the number of preambles the system simulator
leaves unanswered, and the delay bounds restricted to per-UE gaps.
-/

namespace FiveGLean.TS38133.AnnexA

/-- A value a test case configures. -/
inductive Setting where
  | csiPeriodicityMs (ms : Nat)
  | l1RsrpPeriodSlots (slots : Nat)
  /-- first preamble power in tenths of dBm -/
  | firstPreamblePower (deciDbm : Int)
  | unansweredPreambles (count : Nat)
  deriving DecidableEq, Repr

/-- Periods and preamble counts are positive. -/
def Setting.valid : Setting → Bool
  | .csiPeriodicityMs n => decide (0 < n)
  | .l1RsrpPeriodSlots n => decide (0 < n)
  | .firstPreamblePower _ => true
  | .unansweredPreambles n => decide (0 < n)

namespace Settings

/-- Configured values of test clause A.4.3.2.2.1.2.1. -/
@[req "REQ-38133-A.4.3.2.2.1.2.1-003"]
def settings_A_4_3_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.4.3.2.2.1.2.2. -/
@[req "REQ-38133-A.4.3.2.2.1.2.2-006"]
def settings_A_4_3_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.4.3.2.2.1.2.3. -/
@[req "REQ-38133-A.4.3.2.2.1.2.3-005" "REQ-38133-A.4.3.2.2.1.2.3-002"]
def settings_A_4_3_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.4.3.2.2.2.2.1. -/
@[req "REQ-38133-A.4.3.2.2.2.2.1-004"]
def settings_A_4_3_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.4.3.2.2.2.2.2. -/
@[req "REQ-38133-A.4.3.2.2.2.2.2-004"]
def settings_A_4_3_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.4.3.2.2.2.2.3. -/
@[req "REQ-38133-A.4.3.2.2.2.2.3-006"]
def settings_A_4_3_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.4.3.2.2.2.2.4. -/
@[req "REQ-38133-A.4.3.2.2.2.2.4-005" "REQ-38133-A.4.3.2.2.2.2.4-002"]
def settings_A_4_3_2_2_2_2_4 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.4.3.2.2.3.2.3. -/
@[req "REQ-38133-A.4.3.2.2.3.2.3-002"]
def settings_A_4_3_2_2_3_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.4.3.2.2.4.2.1. -/
@[req "REQ-38133-A.4.3.2.2.4.2.1-004"]
def settings_A_4_3_2_2_4_2_1 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.4.3.2.2.4.2.2. -/
@[req "REQ-38133-A.4.3.2.2.4.2.2-006"]
def settings_A_4_3_2_2_4_2_2 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.4.3.2.2.4.2.3. -/
@[req "REQ-38133-A.4.3.2.2.4.2.3-005" "REQ-38133-A.4.3.2.2.4.2.3-002"]
def settings_A_4_3_2_2_4_2_3 : List Setting :=
  [.firstPreamblePower (-220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.4.5.1.1.1. -/
@[req "REQ-38133-A.4.5.1.1.1-002"]
def settings_A_4_5_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.2.1. -/
@[req "REQ-38133-A.4.5.1.2.1-002"]
def settings_A_4_5_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.3.1. -/
@[req "REQ-38133-A.4.5.1.3.1-002"]
def settings_A_4_5_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.4.1. -/
@[req "REQ-38133-A.4.5.1.4.1-002"]
def settings_A_4_5_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.5.1. -/
@[req "REQ-38133-A.4.5.1.5.1-002"]
def settings_A_4_5_1_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.6.1. -/
@[req "REQ-38133-A.4.5.1.6.1-002"]
def settings_A_4_5_1_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.7.1. -/
@[req "REQ-38133-A.4.5.1.7.1-002"]
def settings_A_4_5_1_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.9.1. -/
@[req "REQ-38133-A.4.5.1.9.1-002"]
def settings_A_4_5_1_9_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.1.12.1. -/
@[req "REQ-38133-A.4.5.1.12.1-002"]
def settings_A_4_5_1_12_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.1.1. -/
@[req "REQ-38133-A.4.5.5.1.1-002"]
def settings_A_4_5_5_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.2.1. -/
@[req "REQ-38133-A.4.5.5.2.1-002"]
def settings_A_4_5_5_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.3.1. -/
@[req "REQ-38133-A.4.5.5.3.1-002"]
def settings_A_4_5_5_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.4.1. -/
@[req "REQ-38133-A.4.5.5.4.1-002"]
def settings_A_4_5_5_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.5.1. -/
@[req "REQ-38133-A.4.5.5.5.1-003"]
def settings_A_4_5_5_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.6.1. -/
@[req "REQ-38133-A.4.5.5.6.1-003"]
def settings_A_4_5_5_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.7.1. -/
@[req "REQ-38133-A.4.5.5.7.1-002"]
def settings_A_4_5_5_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.4.5.5.8.1. -/
@[req "REQ-38133-A.4.5.5.8.1-002"]
def settings_A_4_5_5_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Per-UE gap delay bounds of test clause A.4.6.2.2.2. -/
@[req "REQ-38133-A.4.6.2.2.2-001" "REQ-38133-A.4.6.2.2.2-004"]
def gapDelays_A_4_6_2_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 10240, test := some 2, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.4.6.2.6.2. -/
@[req "REQ-38133-A.4.6.2.6.2-001" "REQ-38133-A.4.6.2.6.2-004"]
def gapDelays_A_4_6_2_6_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 12160, test := some 2, perUeGap := true }]

/-- Configured values of test clause A.4.6.4.1.3. -/
@[req "REQ-38133-A.4.6.4.1.3-001"]
def settings_A_4_6_4_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.4.6.4.2.3. -/
@[req "REQ-38133-A.4.6.4.2.3-001"]
def settings_A_4_6_4_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.4.6.4.5.3. -/
@[req "REQ-38133-A.4.6.4.5.3-001"]
def settings_A_4_6_4_5_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.4.6.4.8.3. -/
@[req "REQ-38133-A.4.6.4.8.3-001"]
def settings_A_4_6_4_8_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Per-UE gap delay bounds of test clause A.4.6.9.1.2. -/
@[req "REQ-38133-A.4.6.9.1.2-001"]
def gapDelays_A_4_6_9_1_2 : List Delay :=
  [{ event := .a3Report, limitMs := 2240, test := some 1, perUeGap := true }]

/-- Configured values of test clause A.5.3.2.2.1.2.1. -/
@[req "REQ-38133-A.5.3.2.2.1.2.1-003"]
def settings_A_5_3_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.1.2.2. -/
@[req "REQ-38133-A.5.3.2.2.1.2.2-006"]
def settings_A_5_3_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.1.2.3. -/
@[req "REQ-38133-A.5.3.2.2.1.2.3-005" "REQ-38133-A.5.3.2.2.1.2.3-002"]
def settings_A_5_3_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.5.3.2.2.2.2.1. -/
@[req "REQ-38133-A.5.3.2.2.2.2.1-004"]
def settings_A_5_3_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.2.2.2. -/
@[req "REQ-38133-A.5.3.2.2.2.2.2-004"]
def settings_A_5_3_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.2.2.3. -/
@[req "REQ-38133-A.5.3.2.2.2.2.3-006"]
def settings_A_5_3_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.2.2.4. -/
@[req "REQ-38133-A.5.3.2.2.2.2.4-005" "REQ-38133-A.5.3.2.2.2.2.4-002"]
def settings_A_5_3_2_2_2_2_4 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 4]

/-- Configured values of test clause A.5.3.2.2.3.2.3. -/
@[req "REQ-38133-A.5.3.2.2.3.2.3-002"]
def settings_A_5_3_2_2_3_2_3 : List Setting :=
  [.unansweredPreambles 2]

/-- Configured values of test clause A.5.3.2.2.4.2.1. -/
@[req "REQ-38133-A.5.3.2.2.4.2.1-004"]
def settings_A_5_3_2_2_4_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.4.2.3. -/
@[req "REQ-38133-A.5.3.2.2.4.2.3-004"]
def settings_A_5_3_2_2_4_2_3 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.5.3.2.2.4.2.4. -/
@[req "REQ-38133-A.5.3.2.2.4.2.4-005" "REQ-38133-A.5.3.2.2.4.2.4-002"]
def settings_A_5_3_2_2_4_2_4 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 4]

/-- Configured values of test clause A.5.5.1.1.1. -/
@[req "REQ-38133-A.5.5.1.1.1-002"]
def settings_A_5_5_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.2.1. -/
@[req "REQ-38133-A.5.5.1.2.1-002"]
def settings_A_5_5_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.3.1. -/
@[req "REQ-38133-A.5.5.1.3.1-002"]
def settings_A_5_5_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.4.1. -/
@[req "REQ-38133-A.5.5.1.4.1-002"]
def settings_A_5_5_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.5. -/
@[req "REQ-38133-A.5.5.1.5-002"]
def settings_A_5_5_1_5 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.6. -/
@[req "REQ-38133-A.5.5.1.6-002"]
def settings_A_5_5_1_6 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.7. -/
@[req "REQ-38133-A.5.5.1.7-002"]
def settings_A_5_5_1_7 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.8. -/
@[req "REQ-38133-A.5.5.1.8-002"]
def settings_A_5_5_1_8 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.10.1. -/
@[req "REQ-38133-A.5.5.1.10.1-002"]
def settings_A_5_5_1_10_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.11.1. -/
@[req "REQ-38133-A.5.5.1.11.1-002"]
def settings_A_5_5_1_11_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.1.14.1. -/
@[req "REQ-38133-A.5.5.1.14.1-002"]
def settings_A_5_5_1_14_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.1.1. -/
@[req "REQ-38133-A.5.5.5.1.1-002"]
def settings_A_5_5_5_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.2.1. -/
@[req "REQ-38133-A.5.5.5.2.1-002"]
def settings_A_5_5_5_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.3.1. -/
@[req "REQ-38133-A.5.5.5.3.1-002"]
def settings_A_5_5_5_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.4.1. -/
@[req "REQ-38133-A.5.5.5.4.1-002"]
def settings_A_5_5_5_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.5.1. -/
@[req "REQ-38133-A.5.5.5.5.1-002"]
def settings_A_5_5_5_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.6.1. -/
@[req "REQ-38133-A.5.5.5.6.1-002"]
def settings_A_5_5_5_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.7.1. -/
@[req "REQ-38133-A.5.5.5.7.1-002"]
def settings_A_5_5_5_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.8.1. -/
@[req "REQ-38133-A.5.5.5.8.1-002"]
def settings_A_5_5_5_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.5.5.9.1. -/
@[req "REQ-38133-A.5.5.5.9.1-002"]
def settings_A_5_5_5_9_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.5.6.3.1.3. -/
@[req "REQ-38133-A.5.6.3.1.3-001"]
def settings_A_5_6_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.5.6.3.2.3. -/
@[req "REQ-38133-A.5.6.3.2.3-001"]
def settings_A_5_6_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.5.6.3.7.3. -/
@[req "REQ-38133-A.5.6.3.7.3-001"]
def settings_A_5_6_3_7_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.6.3.2.2.1.2.1. -/
@[req "REQ-38133-A.6.3.2.2.1.2.1-003"]
def settings_A_6_3_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.6.3.2.2.1.2.2. -/
@[req "REQ-38133-A.6.3.2.2.1.2.2-006"]
def settings_A_6_3_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.6.3.2.2.1.2.3. -/
@[req "REQ-38133-A.6.3.2.2.1.2.3-005" "REQ-38133-A.6.3.2.2.1.2.3-002"]
def settings_A_6_3_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.6.3.2.2.2.2.1. -/
@[req "REQ-38133-A.6.3.2.2.2.2.1-004"]
def settings_A_6_3_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.6.3.2.2.2.2.2. -/
@[req "REQ-38133-A.6.3.2.2.2.2.2-004"]
def settings_A_6_3_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.6.3.2.2.2.2.3. -/
@[req "REQ-38133-A.6.3.2.2.2.2.3-006"]
def settings_A_6_3_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.6.3.2.2.2.2.4. -/
@[req "REQ-38133-A.6.3.2.2.2.2.4-005" "REQ-38133-A.6.3.2.2.2.2.4-002"]
def settings_A_6_3_2_2_2_2_4 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.6.3.2.2.3.2.2. -/
@[req "REQ-38133-A.6.3.2.2.3.2.2-007"]
def settings_A_6_3_2_2_3_2_2 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.6.3.2.2.3.2.3. -/
@[req "REQ-38133-A.6.3.2.2.3.2.3-005" "REQ-38133-A.6.3.2.2.3.2.3-002"]
def settings_A_6_3_2_2_3_2_3 : List Setting :=
  [.firstPreamblePower (-220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.6.3.2.2.4.2.1. -/
@[req "REQ-38133-A.6.3.2.2.4.2.1-004"]
def settings_A_6_3_2_2_4_2_1 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.6.3.2.2.4.2.2. -/
@[req "REQ-38133-A.6.3.2.2.4.2.2-007"]
def settings_A_6_3_2_2_4_2_2 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.6.3.2.2.4.2.3. -/
@[req "REQ-38133-A.6.3.2.2.4.2.3-005" "REQ-38133-A.6.3.2.2.4.2.3-002"]
def settings_A_6_3_2_2_4_2_3 : List Setting :=
  [.firstPreamblePower (-220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.6.5.1.1.1. -/
@[req "REQ-38133-A.6.5.1.1.1-002"]
def settings_A_6_5_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.2.1. -/
@[req "REQ-38133-A.6.5.1.2.1-003"]
def settings_A_6_5_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.3.1. -/
@[req "REQ-38133-A.6.5.1.3.1-002"]
def settings_A_6_5_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.4.1. -/
@[req "REQ-38133-A.6.5.1.4.1-002"]
def settings_A_6_5_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.6.1. -/
@[req "REQ-38133-A.6.5.1.6.1-002"]
def settings_A_6_5_1_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.7.1. -/
@[req "REQ-38133-A.6.5.1.7.1-002"]
def settings_A_6_5_1_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.8.1. -/
@[req "REQ-38133-A.6.5.1.8.1-002"]
def settings_A_6_5_1_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.9.1. -/
@[req "REQ-38133-A.6.5.1.9.1-002"]
def settings_A_6_5_1_9_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.12.1. -/
@[req "REQ-38133-A.6.5.1.12.1-002"]
def settings_A_6_5_1_12_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.17.1. -/
@[req "REQ-38133-A.6.5.1.17.1-002"]
def settings_A_6_5_1_17_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.18.1. -/
@[req "REQ-38133-A.6.5.1.18.1-002"]
def settings_A_6_5_1_18_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.1.19.1. -/
@[req "REQ-38133-A.6.5.1.19.1-002"]
def settings_A_6_5_1_19_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.1.1. -/
@[req "REQ-38133-A.6.5.5.1.1-002"]
def settings_A_6_5_5_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.2.1. -/
@[req "REQ-38133-A.6.5.5.2.1-002"]
def settings_A_6_5_5_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.3.1. -/
@[req "REQ-38133-A.6.5.5.3.1-002"]
def settings_A_6_5_5_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.4.1. -/
@[req "REQ-38133-A.6.5.5.4.1-002"]
def settings_A_6_5_5_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.5.1. -/
@[req "REQ-38133-A.6.5.5.5.1-003"]
def settings_A_6_5_5_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.6.1. -/
@[req "REQ-38133-A.6.5.5.6.1-003"]
def settings_A_6_5_5_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.6.5.5.7.1. -/
@[req "REQ-38133-A.6.5.5.7.1-002"]
def settings_A_6_5_5_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Per-UE gap delay bounds of test clause A.6.6.2.2.2. -/
@[req "REQ-38133-A.6.6.2.2.2-001" "REQ-38133-A.6.6.2.2.2-004"]
def gapDelays_A_6_6_2_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 10240, test := some 2, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.6.6.2.6.2. -/
@[req "REQ-38133-A.6.6.2.6.2-001" "REQ-38133-A.6.6.2.6.2-004"]
def gapDelays_A_6_6_2_6_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 12160, test := some 2, perUeGap := true }]

/-- Configured values of test clause A.6.6.4.1.3. -/
@[req "REQ-38133-A.6.6.4.1.3-001"]
def settings_A_6_6_4_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.6.6.4.2.3. -/
@[req "REQ-38133-A.6.6.4.2.3-001"]
def settings_A_6_6_4_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.6.6.4.5.3. -/
@[req "REQ-38133-A.6.6.4.5.3-001"]
def settings_A_6_6_4_5_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.6.6.4.6.3. -/
@[req "REQ-38133-A.6.6.4.6.3-001"]
def settings_A_6_6_4_6_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.6.6.4.9.3. -/
@[req "REQ-38133-A.6.6.4.9.3-001"]
def settings_A_6_6_4_9_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.6.6.4.10.3. -/
@[req "REQ-38133-A.6.6.4.10.3-001"]
def settings_A_6_6_4_10_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.6.6.26.1.3. -/
@[req "REQ-38133-A.6.6.26.1.3-001"]
def settings_A_6_6_26_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 20]

/-- Configured values of test clause A.6.6.28.1.3. -/
@[req "REQ-38133-A.6.6.28.1.3-001"]
def settings_A_6_6_28_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 20]

/-- Configured values of test clause A.7.3.2.2.1.2.1. -/
@[req "REQ-38133-A.7.3.2.2.1.2.1-003"]
def settings_A_7_3_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.1.2.2. -/
@[req "REQ-38133-A.7.3.2.2.1.2.2-006"]
def settings_A_7_3_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.1.2.3. -/
@[req "REQ-38133-A.7.3.2.2.1.2.3-005" "REQ-38133-A.7.3.2.2.1.2.3-002"]
def settings_A_7_3_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.7.3.2.2.2.2.1. -/
@[req "REQ-38133-A.7.3.2.2.2.2.1-004"]
def settings_A_7_3_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.2.2.2. -/
@[req "REQ-38133-A.7.3.2.2.2.2.2-004" "REQ-38133-A.7.3.2.2.2.2.2-010"]
def settings_A_7_3_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (6),
    .firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.2.2.3. -/
@[req "REQ-38133-A.7.3.2.2.2.2.3-006"]
def settings_A_7_3_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.2.2.4. -/
@[req "REQ-38133-A.7.3.2.2.2.2.4-005" "REQ-38133-A.7.3.2.2.2.2.4-002"]
def settings_A_7_3_2_2_2_2_4 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.7.3.2.2.3.2.3. -/
@[req "REQ-38133-A.7.3.2.2.3.2.3-002"]
def settings_A_7_3_2_2_3_2_3 : List Setting :=
  [.unansweredPreambles 2]

/-- Configured values of test clause A.7.3.2.2.4.2.1. -/
@[req "REQ-38133-A.7.3.2.2.4.2.1-004"]
def settings_A_7_3_2_2_4_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.4.2.2. -/
@[req "REQ-38133-A.7.3.2.2.4.2.2-006"]
def settings_A_7_3_2_2_4_2_2 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.7.3.2.2.4.2.3. -/
@[req "REQ-38133-A.7.3.2.2.4.2.3-005" "REQ-38133-A.7.3.2.2.4.2.3-002"]
def settings_A_7_3_2_2_4_2_3 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.7.5.1.1.1. -/
@[req "REQ-38133-A.7.5.1.1.1-002"]
def settings_A_7_5_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.1.2.1. -/
@[req "REQ-38133-A.7.5.1.2.1-003"]
def settings_A_7_5_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.1.3.1. -/
@[req "REQ-38133-A.7.5.1.3.1-002"]
def settings_A_7_5_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.1.4.1. -/
@[req "REQ-38133-A.7.5.1.4.1-002"]
def settings_A_7_5_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.1.5.1. -/
@[req "REQ-38133-A.7.5.1.5.1-002"]
def settings_A_7_5_1_5_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.7.5.1.6.1. -/
@[req "REQ-38133-A.7.5.1.6.1-002"]
def settings_A_7_5_1_6_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.7.5.1.7.1. -/
@[req "REQ-38133-A.7.5.1.7.1-002"]
def settings_A_7_5_1_7_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.7.5.1.8.1. -/
@[req "REQ-38133-A.7.5.1.8.1-002"]
def settings_A_7_5_1_8_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.7.5.1.10.1. -/
@[req "REQ-38133-A.7.5.1.10.1-002"]
def settings_A_7_5_1_10_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.1.13.1. -/
@[req "REQ-38133-A.7.5.1.13.1-002"]
def settings_A_7_5_1_13_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.1.14.1. -/
@[req "REQ-38133-A.7.5.1.14.1-002"]
def settings_A_7_5_1_14_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.7.5.5.1.1. -/
@[req "REQ-38133-A.7.5.5.1.1-002"]
def settings_A_7_5_5_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.2.1. -/
@[req "REQ-38133-A.7.5.5.2.1-002"]
def settings_A_7_5_5_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.3.1. -/
@[req "REQ-38133-A.7.5.5.3.1-002"]
def settings_A_7_5_5_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.4.1. -/
@[req "REQ-38133-A.7.5.5.4.1-002"]
def settings_A_7_5_5_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.5.1. -/
@[req "REQ-38133-A.7.5.5.5.1-002"]
def settings_A_7_5_5_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.6.1. -/
@[req "REQ-38133-A.7.5.5.6.1-002"]
def settings_A_7_5_5_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.7.1. -/
@[req "REQ-38133-A.7.5.5.7.1-002"]
def settings_A_7_5_5_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.8.1. -/
@[req "REQ-38133-A.7.5.5.8.1-002"]
def settings_A_7_5_5_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.9.1. -/
@[req "REQ-38133-A.7.5.5.9.1-002"]
def settings_A_7_5_5_9_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.7.5.5.10.1. -/
@[req "REQ-38133-A.7.5.5.10.1-002"]
def settings_A_7_5_5_10_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.11.1. -/
@[req "REQ-38133-A.7.5.5.11.1-002"]
def settings_A_7_5_5_11_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.12.1. -/
@[req "REQ-38133-A.7.5.5.12.1-002"]
def settings_A_7_5_5_12_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.13.1. -/
@[req "REQ-38133-A.7.5.5.13.1-002"]
def settings_A_7_5_5_13_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.7.5.5.14.1. -/
@[req "REQ-38133-A.7.5.5.14.1-002"]
def settings_A_7_5_5_14_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.7.6.3.1.3. -/
@[req "REQ-38133-A.7.6.3.1.3-001"]
def settings_A_7_6_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.7.6.3.2.3. -/
@[req "REQ-38133-A.7.6.3.2.3-001"]
def settings_A_7_6_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.7.6.3.5.3. -/
@[req "REQ-38133-A.7.6.3.5.3-001"]
def settings_A_7_6_3_5_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.7.6.3.6.3. -/
@[req "REQ-38133-A.7.6.3.6.3-001"]
def settings_A_7_6_3_6_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.7.6.3.10.3. -/
@[req "REQ-38133-A.7.6.3.10.3-001"]
def settings_A_7_6_3_10_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.7.6.3.11.3. -/
@[req "REQ-38133-A.7.6.3.11.3-001"]
def settings_A_7_6_3_11_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.7.6.3.12.3. -/
@[req "REQ-38133-A.7.6.3.12.3-001"]
def settings_A_7_6_3_12_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.10.1.1.1.1.2.1. -/
@[req "REQ-38133-A.10.1.1.1.1.2.1-007"]
def settings_A_10_1_1_1_1_2_1 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.10.1.1.1.1.2.2. -/
@[req "REQ-38133-A.10.1.1.1.1.2.2-008"]
def settings_A_10_1_1_1_1_2_2 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.10.1.1.1.1.2.3. -/
@[req "REQ-38133-A.10.1.1.1.1.2.3-006" "REQ-38133-A.10.1.1.1.1.2.3-002"]
def settings_A_10_1_1_1_1_2_3 : List Setting :=
  [.firstPreamblePower (-160),
    .unansweredPreambles 4]

/-- Configured values of test clause A.10.1.1.1.2.2.1. -/
@[req "REQ-38133-A.10.1.1.1.2.2.1-008"]
def settings_A_10_1_1_1_2_2_1 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.10.1.1.1.2.2.2. -/
@[req "REQ-38133-A.10.1.1.1.2.2.2-008"]
def settings_A_10_1_1_1_2_2_2 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.10.1.1.1.2.2.3. -/
@[req "REQ-38133-A.10.1.1.1.2.2.3-006" "REQ-38133-A.10.1.1.1.2.2.3-002"]
def settings_A_10_1_1_1_2_2_3 : List Setting :=
  [.firstPreamblePower (-160),
    .unansweredPreambles 4]

/-- Configured values of test clause A.10.1.1.1.3.2.3. -/
@[req "REQ-38133-A.10.1.1.1.3.2.3-002"]
def settings_A_10_1_1_1_3_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.10.1.1.1.4.2.3. -/
@[req "REQ-38133-A.10.1.1.1.4.2.3-002"]
def settings_A_10_1_1_1_4_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.10.3.1.2.1. -/
@[req "REQ-38133-A.10.3.1.2.1-002"]
def settings_A_10_3_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.10.3.1.3.1. -/
@[req "REQ-38133-A.10.3.1.3.1-002"]
def settings_A_10_3_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.10.3.4.1.1. -/
@[req "REQ-38133-A.10.3.4.1.1-002"]
def settings_A_10_3_4_1_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.10.3.4.2.1. -/
@[req "REQ-38133-A.10.3.4.2.1-002"]
def settings_A_10_3_4_2_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.10.4.3.1.3. -/
@[req "REQ-38133-A.10.4.3.1.3-001"]
def settings_A_10_4_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.10.4.3.2.3. -/
@[req "REQ-38133-A.10.4.3.2.3-001"]
def settings_A_10_4_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.10.4.3.3.3. -/
@[req "REQ-38133-A.10.4.3.3.3-001"]
def settings_A_10_4_3_3_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.10.4.3.4.3. -/
@[req "REQ-38133-A.10.4.3.4.3-001"]
def settings_A_10_4_3_4_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.11.2.2.2.1.2.1. -/
@[req "REQ-38133-A.11.2.2.2.1.2.1-007"]
def settings_A_11_2_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.11.2.2.2.1.2.2. -/
@[req "REQ-38133-A.11.2.2.2.1.2.2-008"]
def settings_A_11_2_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.11.2.2.2.1.2.3. -/
@[req "REQ-38133-A.11.2.2.2.1.2.3-006" "REQ-38133-A.11.2.2.2.1.2.3-002"]
def settings_A_11_2_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (-160),
    .unansweredPreambles 4]

/-- Configured values of test clause A.11.2.2.2.2.2.1. -/
@[req "REQ-38133-A.11.2.2.2.2.2.1-008"]
def settings_A_11_2_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.11.2.2.2.2.2.2. -/
@[req "REQ-38133-A.11.2.2.2.2.2.2-008"]
def settings_A_11_2_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (-160)]

/-- Configured values of test clause A.11.2.2.2.2.2.3. -/
@[req "REQ-38133-A.11.2.2.2.2.2.3-006" "REQ-38133-A.11.2.2.2.2.2.3-002"]
def settings_A_11_2_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (-160),
    .unansweredPreambles 4]

/-- Configured values of test clause A.11.2.2.2.3.2.3. -/
@[req "REQ-38133-A.11.2.2.2.3.2.3-002"]
def settings_A_11_2_2_2_3_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.11.2.2.2.4.2.3. -/
@[req "REQ-38133-A.11.2.2.2.4.2.3-002"]
def settings_A_11_2_2_2_4_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.11.4.1.2.1. -/
@[req "REQ-38133-A.11.4.1.2.1-002"]
def settings_A_11_4_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.11.4.1.3.1. -/
@[req "REQ-38133-A.11.4.1.3.1-002"]
def settings_A_11_4_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.11.4.4.1.1. -/
@[req "REQ-38133-A.11.4.4.1.1-002"]
def settings_A_11_4_4_1_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.11.4.4.2.1. -/
@[req "REQ-38133-A.11.4.4.2.1-002"]
def settings_A_11_4_4_2_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.11.5.4.1.3. -/
@[req "REQ-38133-A.11.5.4.1.3-001"]
def settings_A_11_5_4_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.11.5.4.2.3. -/
@[req "REQ-38133-A.11.5.4.2.3-001"]
def settings_A_11_5_4_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.11.5.4.3.3. -/
@[req "REQ-38133-A.11.5.4.3.3-001"]
def settings_A_11_5_4_3_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.11.5.4.4.3. -/
@[req "REQ-38133-A.11.5.4.4.3-001"]
def settings_A_11_5_4_4_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.13.3.3.1.3. -/
@[req "REQ-38133-A.13.3.3.1.3-001"]
def settings_A_13_3_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.13.3.3.2.3. -/
@[req "REQ-38133-A.13.3.3.2.3-001"]
def settings_A_13_3_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.14.2.2.2.1.2.1. -/
@[req "REQ-38133-A.14.2.2.2.1.2.1-003"]
def settings_A_14_2_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.14.2.2.2.1.2.2. -/
@[req "REQ-38133-A.14.2.2.2.1.2.2-006"]
def settings_A_14_2_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.14.2.2.2.1.2.3. -/
@[req "REQ-38133-A.14.2.2.2.1.2.3-005" "REQ-38133-A.14.2.2.2.1.2.3-002"]
def settings_A_14_2_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.14.2.2.2.2.2.1. -/
@[req "REQ-38133-A.14.2.2.2.2.2.1-004"]
def settings_A_14_2_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.14.2.2.2.2.2.2. -/
@[req "REQ-38133-A.14.2.2.2.2.2.2-004"]
def settings_A_14_2_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.14.2.2.2.2.2.3. -/
@[req "REQ-38133-A.14.2.2.2.2.2.3-006"]
def settings_A_14_2_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.14.2.2.2.2.2.4. -/
@[req "REQ-38133-A.14.2.2.2.2.2.4-005" "REQ-38133-A.14.2.2.2.2.2.4-002"]
def settings_A_14_2_2_2_2_2_4 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.14.4.1.1.1. -/
@[req "REQ-38133-A.14.4.1.1.1-002"]
def settings_A_14_4_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.2.1. -/
@[req "REQ-38133-A.14.4.1.2.1-003"]
def settings_A_14_4_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.3.1. -/
@[req "REQ-38133-A.14.4.1.3.1-002"]
def settings_A_14_4_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.4.1. -/
@[req "REQ-38133-A.14.4.1.4.1-002"]
def settings_A_14_4_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.6.1. -/
@[req "REQ-38133-A.14.4.1.6.1-002"]
def settings_A_14_4_1_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.7.1. -/
@[req "REQ-38133-A.14.4.1.7.1-002"]
def settings_A_14_4_1_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.8.1. -/
@[req "REQ-38133-A.14.4.1.8.1-002"]
def settings_A_14_4_1_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.9.1. -/
@[req "REQ-38133-A.14.4.1.9.1-002"]
def settings_A_14_4_1_9_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.1.10.1. -/
@[req "REQ-38133-A.14.4.1.10.1-003"]
def settings_A_14_4_1_10_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.2.1.1. -/
@[req "REQ-38133-A.14.4.2.1.1-002"]
def settings_A_14_4_2_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.2.2.1. -/
@[req "REQ-38133-A.14.4.2.2.1-002"]
def settings_A_14_4_2_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.2.3.1. -/
@[req "REQ-38133-A.14.4.2.3.1-002"]
def settings_A_14_4_2_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.14.4.2.4.1. -/
@[req "REQ-38133-A.14.4.2.4.1-002"]
def settings_A_14_4_2_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Per-UE gap delay bounds of test clause A.14.5.2.1.2. -/
@[req "REQ-38133-A.14.5.2.1.2-001"]
def gapDelays_A_14_5_2_1_2 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.14.5.2.2.2. -/
@[req "REQ-38133-A.14.5.2.2.2-001" "REQ-38133-A.14.5.2.2.2-004"]
def gapDelays_A_14_5_2_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 10240, test := some 2, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.14.5.2.3.2. -/
@[req "REQ-38133-A.14.5.2.3.2-001"]
def gapDelays_A_14_5_2_3_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1040, test := some 1, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.14.5.2.4.2. -/
@[req "REQ-38133-A.14.5.2.4.2-001"]
def gapDelays_A_14_5_2_4_2 : List Delay :=
  [{ event := .a3Report, limitMs := 920, test := some 1, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.14.5.2.9.2. -/
@[req "REQ-38133-A.14.5.2.9.2-001"]
def gapDelays_A_14_5_2_9_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1440, test := some 1, perUeGap := true }]

/-- Configured values of test clause A.14.5.3.1.3. -/
@[req "REQ-38133-A.14.5.3.1.3-001"]
def settings_A_14_5_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.14.5.3.2.3. -/
@[req "REQ-38133-A.14.5.3.2.3-001"]
def settings_A_14_5_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.14.5.3.5.3. -/
@[req "REQ-38133-A.14.5.3.5.3-001"]
def settings_A_14_5_3_5_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.14.6.4.3.3. -/
@[req "REQ-38133-A.14.6.4.3.3-001"]
def settings_A_14_6_4_3_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.16.3.2.2.1.2.3. -/
@[req "REQ-38133-A.16.3.2.2.1.2.3-002"]
def settings_A_16_3_2_2_1_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.2.2.3. -/
@[req "REQ-38133-A.16.3.2.2.2.2.3-002"]
def settings_A_16_3_2_2_2_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.3.2.4. -/
@[req "REQ-38133-A.16.3.2.2.3.2.4-002"]
def settings_A_16_3_2_2_3_2_4 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.4.2.4. -/
@[req "REQ-38133-A.16.3.2.2.4.2.4-002"]
def settings_A_16_3_2_2_4_2_4 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.5.2.3. -/
@[req "REQ-38133-A.16.3.2.2.5.2.3-002"]
def settings_A_16_3_2_2_5_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.6.2.3. -/
@[req "REQ-38133-A.16.3.2.2.6.2.3-002"]
def settings_A_16_3_2_2_6_2_3 : List Setting :=
  [.unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.7.2.1. -/
@[req "REQ-38133-A.16.3.2.2.7.2.1-004"]
def settings_A_16_3_2_2_7_2_1 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.16.3.2.2.7.2.2. -/
@[req "REQ-38133-A.16.3.2.2.7.2.2-007"]
def settings_A_16_3_2_2_7_2_2 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.16.3.2.2.7.2.3. -/
@[req "REQ-38133-A.16.3.2.2.7.2.3-005" "REQ-38133-A.16.3.2.2.7.2.3-002"]
def settings_A_16_3_2_2_7_2_3 : List Setting :=
  [.firstPreamblePower (-220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.16.3.2.2.8.2.1. -/
@[req "REQ-38133-A.16.3.2.2.8.2.1-004"]
def settings_A_16_3_2_2_8_2_1 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.16.3.2.2.8.2.2. -/
@[req "REQ-38133-A.16.3.2.2.8.2.2-007"]
def settings_A_16_3_2_2_8_2_2 : List Setting :=
  [.firstPreamblePower (-220)]

/-- Configured values of test clause A.16.3.2.2.8.2.3. -/
@[req "REQ-38133-A.16.3.2.2.8.2.3-005" "REQ-38133-A.16.3.2.2.8.2.3-002"]
def settings_A_16_3_2_2_8_2_3 : List Setting :=
  [.firstPreamblePower (-220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.16.5.1.1.1. -/
@[req "REQ-38133-A.16.5.1.1.1-002"]
def settings_A_16_5_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.2.1. -/
@[req "REQ-38133-A.16.5.1.2.1-002"]
def settings_A_16_5_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.3.1. -/
@[req "REQ-38133-A.16.5.1.3.1-003"]
def settings_A_16_5_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.4.1. -/
@[req "REQ-38133-A.16.5.1.4.1-003"]
def settings_A_16_5_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.5.1. -/
@[req "REQ-38133-A.16.5.1.5.1-002"]
def settings_A_16_5_1_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.6.1. -/
@[req "REQ-38133-A.16.5.1.6.1-002"]
def settings_A_16_5_1_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.7.1. -/
@[req "REQ-38133-A.16.5.1.7.1-002"]
def settings_A_16_5_1_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.8.1. -/
@[req "REQ-38133-A.16.5.1.8.1-002"]
def settings_A_16_5_1_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.11.1. -/
@[req "REQ-38133-A.16.5.1.11.1-002"]
def settings_A_16_5_1_11_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.12.1. -/
@[req "REQ-38133-A.16.5.1.12.1-002"]
def settings_A_16_5_1_12_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.13.1. -/
@[req "REQ-38133-A.16.5.1.13.1-002"]
def settings_A_16_5_1_13_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.14.1. -/
@[req "REQ-38133-A.16.5.1.14.1-002"]
def settings_A_16_5_1_14_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.15.1. -/
@[req "REQ-38133-A.16.5.1.15.1-002"]
def settings_A_16_5_1_15_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.1.16.1. -/
@[req "REQ-38133-A.16.5.1.16.1-002"]
def settings_A_16_5_1_16_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.2.1.1. -/
@[req "REQ-38133-A.16.5.2.1.1-002"]
def settings_A_16_5_2_1_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.16.5.2.2.1. -/
@[req "REQ-38133-A.16.5.2.2.1-002"]
def settings_A_16_5_2_2_1 : List Setting :=
  [.csiPeriodicityMs 2]

/-- Configured values of test clause A.16.5.2.3.1. -/
@[req "REQ-38133-A.16.5.2.3.1-002"]
def settings_A_16_5_2_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.2.4.1. -/
@[req "REQ-38133-A.16.5.2.4.1-002"]
def settings_A_16_5_2_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.2.5.1. -/
@[req "REQ-38133-A.16.5.2.5.1-002"]
def settings_A_16_5_2_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.2.6.1. -/
@[req "REQ-38133-A.16.5.2.6.1-002"]
def settings_A_16_5_2_6_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.2.7.1. -/
@[req "REQ-38133-A.16.5.2.7.1-002"]
def settings_A_16_5_2_7_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.16.5.2.8.1. -/
@[req "REQ-38133-A.16.5.2.8.1-002"]
def settings_A_16_5_2_8_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Per-UE gap delay bounds of test clause A.16.6.2.1.2. -/
@[req "REQ-38133-A.16.6.2.1.2-001" "REQ-38133-A.16.6.2.1.2-004"]
def gapDelays_A_16_6_2_1_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 11520, test := some 2, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.16.6.2.2.2. -/
@[req "REQ-38133-A.16.6.2.2.2-001" "REQ-38133-A.16.6.2.2.2-004"]
def gapDelays_A_16_6_2_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 10240, test := some 2, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.16.6.2.8.2. -/
@[req "REQ-38133-A.16.6.2.8.2-001" "REQ-38133-A.16.6.2.8.2-004"]
def gapDelays_A_16_6_2_8_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1280, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 12160, test := some 2, perUeGap := true }]

/-- Configured values of test clause A.16.6.4.1.3. -/
@[req "REQ-38133-A.16.6.4.1.3-001"]
def settings_A_16_6_4_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.16.6.4.2.3. -/
@[req "REQ-38133-A.16.6.4.2.3-001"]
def settings_A_16_6_4_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.16.6.4.3.3. -/
@[req "REQ-38133-A.16.6.4.3.3-001"]
def settings_A_16_6_4_3_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.16.6.4.4.3. -/
@[req "REQ-38133-A.16.6.4.4.3-001"]
def settings_A_16_6_4_4_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.17.3.2.2.1.2.1. -/
@[req "REQ-38133-A.17.3.2.2.1.2.1-003"]
def settings_A_17_3_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.17.3.2.2.1.2.2. -/
@[req "REQ-38133-A.17.3.2.2.1.2.2-006"]
def settings_A_17_3_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.17.3.2.2.1.2.3. -/
@[req "REQ-38133-A.17.3.2.2.1.2.3-005" "REQ-38133-A.17.3.2.2.1.2.3-002"]
def settings_A_17_3_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.17.3.2.2.2.2.1. -/
@[req "REQ-38133-A.17.3.2.2.2.2.1-004"]
def settings_A_17_3_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.17.3.2.2.2.2.3. -/
@[req "REQ-38133-A.17.3.2.2.2.2.3-006"]
def settings_A_17_3_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.17.3.2.2.2.2.4. -/
@[req "REQ-38133-A.17.3.2.2.2.2.4-005" "REQ-38133-A.17.3.2.2.2.2.4-002"]
def settings_A_17_3_2_2_2_2_4 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.17.3.2.2.3.2.3. -/
@[req "REQ-38133-A.17.3.2.2.3.2.3-002"]
def settings_A_17_3_2_2_3_2_3 : List Setting :=
  [.unansweredPreambles 2]

/-- Configured values of test clause A.17.3.2.2.4.2.1. -/
@[req "REQ-38133-A.17.3.2.2.4.2.1-004"]
def settings_A_17_3_2_2_4_2_1 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.17.3.2.2.4.2.2. -/
@[req "REQ-38133-A.17.3.2.2.4.2.2-006"]
def settings_A_17_3_2_2_4_2_2 : List Setting :=
  [.firstPreamblePower (6)]

/-- Configured values of test clause A.17.3.2.2.4.2.3. -/
@[req "REQ-38133-A.17.3.2.2.4.2.3-005" "REQ-38133-A.17.3.2.2.4.2.3-002"]
def settings_A_17_3_2_2_4_2_3 : List Setting :=
  [.firstPreamblePower (6),
    .unansweredPreambles 2]

/-- Configured values of test clause A.17.5.1.1.1. -/
@[req "REQ-38133-A.17.5.1.1.1-002"]
def settings_A_17_5_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.1.2.1. -/
@[req "REQ-38133-A.17.5.1.2.1-003"]
def settings_A_17_5_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.1.3.1. -/
@[req "REQ-38133-A.17.5.1.3.1-002"]
def settings_A_17_5_1_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.1.4.1. -/
@[req "REQ-38133-A.17.5.1.4.1-002"]
def settings_A_17_5_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.1.5.1. -/
@[req "REQ-38133-A.17.5.1.5.1-002"]
def settings_A_17_5_1_5_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.17.5.1.6.1. -/
@[req "REQ-38133-A.17.5.1.6.1-002"]
def settings_A_17_5_1_6_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.17.5.1.7.1. -/
@[req "REQ-38133-A.17.5.1.7.1-002"]
def settings_A_17_5_1_7_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.17.5.1.8.1. -/
@[req "REQ-38133-A.17.5.1.8.1-002"]
def settings_A_17_5_1_8_1 : List Setting :=
  [.csiPeriodicityMs 10]

/-- Configured values of test clause A.17.5.2.1.1. -/
@[req "REQ-38133-A.17.5.2.1.1-002"]
def settings_A_17_5_2_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.2.2.1. -/
@[req "REQ-38133-A.17.5.2.2.1-002"]
def settings_A_17_5_2_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.2.3.1. -/
@[req "REQ-38133-A.17.5.2.3.1-002"]
def settings_A_17_5_2_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.2.4.1. -/
@[req "REQ-38133-A.17.5.2.4.1-002"]
def settings_A_17_5_2_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.5.2.5.1. -/
@[req "REQ-38133-A.17.5.2.5.1-002"]
def settings_A_17_5_2_5_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.17.6.3.1.3. -/
@[req "REQ-38133-A.17.6.3.1.3-001"]
def settings_A_17_6_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.17.6.3.2.3. -/
@[req "REQ-38133-A.17.6.3.2.3-001"]
def settings_A_17_6_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 320]

/-- Configured values of test clause A.19.4.1.1.1. -/
@[req "REQ-38133-A.19.4.1.1.1-002"]
def settings_A_19_4_1_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.19.4.1.2.1. -/
@[req "REQ-38133-A.19.4.1.2.1-003"]
def settings_A_19_4_1_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.19.4.1.4.1. -/
@[req "REQ-38133-A.19.4.1.4.1-002"]
def settings_A_19_4_1_4_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.19.4.2.1.1. -/
@[req "REQ-38133-A.19.4.2.1.1-002"]
def settings_A_19_4_2_1_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.19.4.2.2.1. -/
@[req "REQ-38133-A.19.4.2.2.1-002"]
def settings_A_19_4_2_2_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.19.4.2.3.1. -/
@[req "REQ-38133-A.19.4.2.3.1-003"]
def settings_A_19_4_2_3_1 : List Setting :=
  [.csiPeriodicityMs 5]

/-- Configured values of test clause A.20.2.2.2.1.2.1. -/
@[req "REQ-38133-A.20.2.2.2.1.2.1-003"]
def settings_A_20_2_2_2_1_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.1.2.2. -/
@[req "REQ-38133-A.20.2.2.2.1.2.2-006"]
def settings_A_20_2_2_2_1_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.1.2.3. -/
@[req "REQ-38133-A.20.2.2.2.1.2.3-005" "REQ-38133-A.20.2.2.2.1.2.3-002"]
def settings_A_20_2_2_2_1_2_3 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.20.2.2.2.2.2.1. -/
@[req "REQ-38133-A.20.2.2.2.2.2.1-003"]
def settings_A_20_2_2_2_2_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.2.2.2. -/
@[req "REQ-38133-A.20.2.2.2.2.2.2-006"]
def settings_A_20_2_2_2_2_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.2.2.3. -/
@[req "REQ-38133-A.20.2.2.2.2.2.3-005" "REQ-38133-A.20.2.2.2.2.2.3-002"]
def settings_A_20_2_2_2_2_2_3 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.20.2.2.2.3.2.1. -/
@[req "REQ-38133-A.20.2.2.2.3.2.1-004"]
def settings_A_20_2_2_2_3_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.3.2.2. -/
@[req "REQ-38133-A.20.2.2.2.3.2.2-004"]
def settings_A_20_2_2_2_3_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.3.2.3. -/
@[req "REQ-38133-A.20.2.2.2.3.2.3-006"]
def settings_A_20_2_2_2_3_2_3 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.3.2.4. -/
@[req "REQ-38133-A.20.2.2.2.3.2.4-005" "REQ-38133-A.20.2.2.2.3.2.4-002"]
def settings_A_20_2_2_2_3_2_4 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Configured values of test clause A.20.2.2.2.4.2.1. -/
@[req "REQ-38133-A.20.2.2.2.4.2.1-004"]
def settings_A_20_2_2_2_4_2_1 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.4.2.2. -/
@[req "REQ-38133-A.20.2.2.2.4.2.2-004"]
def settings_A_20_2_2_2_4_2_2 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.4.2.3. -/
@[req "REQ-38133-A.20.2.2.2.4.2.3-006"]
def settings_A_20_2_2_2_4_2_3 : List Setting :=
  [.firstPreamblePower (220)]

/-- Configured values of test clause A.20.2.2.2.4.2.4. -/
@[req "REQ-38133-A.20.2.2.2.4.2.4-005" "REQ-38133-A.20.2.2.2.4.2.4-002"]
def settings_A_20_2_2_2_4_2_4 : List Setting :=
  [.firstPreamblePower (220),
    .unansweredPreambles 4]

/-- Per-UE gap delay bounds of test clause A.20.5.2.2.2. -/
@[req "REQ-38133-A.20.5.2.2.2-001" "REQ-38133-A.20.5.2.2.2-004"]
def gapDelays_A_20_5_2_2_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1080, test := some 1, perUeGap := true },
    { event := .a3Report, limitMs := 11520, test := some 2, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.20.5.2.4.2. -/
@[req "REQ-38133-A.20.5.2.4.2-001"]
def gapDelays_A_20_5_2_4_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1240, test := some 1, perUeGap := true }]

/-- Per-UE gap delay bounds of test clause A.20.5.2.6.2. -/
@[req "REQ-38133-A.20.5.2.6.2-001"]
def gapDelays_A_20_5_2_6_2 : List Delay :=
  [{ event := .a3Report, limitMs := 1000, test := some 1, perUeGap := true }]

/-- Configured values of test clause A.20.5.3.1.3. -/
@[req "REQ-38133-A.20.5.3.1.3-001"]
def settings_A_20_5_3_1_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Configured values of test clause A.20.5.3.2.3. -/
@[req "REQ-38133-A.20.5.3.2.3-001"]
def settings_A_20_5_3_2_3 : List Setting :=
  [.l1RsrpPeriodSlots 80]

/-- Every configured period and preamble count above is positive. -/
theorem all_valid :
    [settings_A_4_3_2_2_1_2_1,
      settings_A_4_3_2_2_1_2_2,
      settings_A_4_3_2_2_1_2_3,
      settings_A_4_3_2_2_2_2_1,
      settings_A_4_3_2_2_2_2_2,
      settings_A_4_3_2_2_2_2_3,
      settings_A_4_3_2_2_2_2_4,
      settings_A_4_3_2_2_3_2_3,
      settings_A_4_3_2_2_4_2_1,
      settings_A_4_3_2_2_4_2_2,
      settings_A_4_3_2_2_4_2_3,
      settings_A_4_5_1_1_1,
      settings_A_4_5_1_2_1,
      settings_A_4_5_1_3_1,
      settings_A_4_5_1_4_1,
      settings_A_4_5_1_5_1,
      settings_A_4_5_1_6_1,
      settings_A_4_5_1_7_1,
      settings_A_4_5_1_9_1,
      settings_A_4_5_1_12_1,
      settings_A_4_5_5_1_1,
      settings_A_4_5_5_2_1,
      settings_A_4_5_5_3_1,
      settings_A_4_5_5_4_1,
      settings_A_4_5_5_5_1,
      settings_A_4_5_5_6_1,
      settings_A_4_5_5_7_1,
      settings_A_4_5_5_8_1,
      settings_A_4_6_4_1_3,
      settings_A_4_6_4_2_3,
      settings_A_4_6_4_5_3,
      settings_A_4_6_4_8_3,
      settings_A_5_3_2_2_1_2_1,
      settings_A_5_3_2_2_1_2_2,
      settings_A_5_3_2_2_1_2_3,
      settings_A_5_3_2_2_2_2_1,
      settings_A_5_3_2_2_2_2_2,
      settings_A_5_3_2_2_2_2_3,
      settings_A_5_3_2_2_2_2_4,
      settings_A_5_3_2_2_3_2_3,
      settings_A_5_3_2_2_4_2_1,
      settings_A_5_3_2_2_4_2_3,
      settings_A_5_3_2_2_4_2_4,
      settings_A_5_5_1_1_1,
      settings_A_5_5_1_2_1,
      settings_A_5_5_1_3_1,
      settings_A_5_5_1_4_1,
      settings_A_5_5_1_5,
      settings_A_5_5_1_6,
      settings_A_5_5_1_7,
      settings_A_5_5_1_8,
      settings_A_5_5_1_10_1,
      settings_A_5_5_1_11_1,
      settings_A_5_5_1_14_1,
      settings_A_5_5_5_1_1,
      settings_A_5_5_5_2_1,
      settings_A_5_5_5_3_1,
      settings_A_5_5_5_4_1,
      settings_A_5_5_5_5_1,
      settings_A_5_5_5_6_1,
      settings_A_5_5_5_7_1,
      settings_A_5_5_5_8_1,
      settings_A_5_5_5_9_1,
      settings_A_5_6_3_1_3,
      settings_A_5_6_3_2_3,
      settings_A_5_6_3_7_3,
      settings_A_6_3_2_2_1_2_1,
      settings_A_6_3_2_2_1_2_2,
      settings_A_6_3_2_2_1_2_3,
      settings_A_6_3_2_2_2_2_1,
      settings_A_6_3_2_2_2_2_2,
      settings_A_6_3_2_2_2_2_3,
      settings_A_6_3_2_2_2_2_4,
      settings_A_6_3_2_2_3_2_2,
      settings_A_6_3_2_2_3_2_3,
      settings_A_6_3_2_2_4_2_1,
      settings_A_6_3_2_2_4_2_2,
      settings_A_6_3_2_2_4_2_3,
      settings_A_6_5_1_1_1,
      settings_A_6_5_1_2_1,
      settings_A_6_5_1_3_1,
      settings_A_6_5_1_4_1,
      settings_A_6_5_1_6_1,
      settings_A_6_5_1_7_1,
      settings_A_6_5_1_8_1,
      settings_A_6_5_1_9_1,
      settings_A_6_5_1_12_1,
      settings_A_6_5_1_17_1,
      settings_A_6_5_1_18_1,
      settings_A_6_5_1_19_1,
      settings_A_6_5_5_1_1,
      settings_A_6_5_5_2_1,
      settings_A_6_5_5_3_1,
      settings_A_6_5_5_4_1,
      settings_A_6_5_5_5_1,
      settings_A_6_5_5_6_1,
      settings_A_6_5_5_7_1,
      settings_A_6_6_4_1_3,
      settings_A_6_6_4_2_3,
      settings_A_6_6_4_5_3,
      settings_A_6_6_4_6_3,
      settings_A_6_6_4_9_3,
      settings_A_6_6_4_10_3,
      settings_A_6_6_26_1_3,
      settings_A_6_6_28_1_3,
      settings_A_7_3_2_2_1_2_1,
      settings_A_7_3_2_2_1_2_2,
      settings_A_7_3_2_2_1_2_3,
      settings_A_7_3_2_2_2_2_1,
      settings_A_7_3_2_2_2_2_2,
      settings_A_7_3_2_2_2_2_3,
      settings_A_7_3_2_2_2_2_4,
      settings_A_7_3_2_2_3_2_3,
      settings_A_7_3_2_2_4_2_1,
      settings_A_7_3_2_2_4_2_2,
      settings_A_7_3_2_2_4_2_3,
      settings_A_7_5_1_1_1,
      settings_A_7_5_1_2_1,
      settings_A_7_5_1_3_1,
      settings_A_7_5_1_4_1,
      settings_A_7_5_1_5_1,
      settings_A_7_5_1_6_1,
      settings_A_7_5_1_7_1,
      settings_A_7_5_1_8_1,
      settings_A_7_5_1_10_1,
      settings_A_7_5_1_13_1,
      settings_A_7_5_1_14_1,
      settings_A_7_5_5_1_1,
      settings_A_7_5_5_2_1,
      settings_A_7_5_5_3_1,
      settings_A_7_5_5_4_1,
      settings_A_7_5_5_5_1,
      settings_A_7_5_5_6_1,
      settings_A_7_5_5_7_1,
      settings_A_7_5_5_8_1,
      settings_A_7_5_5_9_1,
      settings_A_7_5_5_10_1,
      settings_A_7_5_5_11_1,
      settings_A_7_5_5_12_1,
      settings_A_7_5_5_13_1,
      settings_A_7_5_5_14_1,
      settings_A_7_6_3_1_3,
      settings_A_7_6_3_2_3,
      settings_A_7_6_3_5_3,
      settings_A_7_6_3_6_3,
      settings_A_7_6_3_10_3,
      settings_A_7_6_3_11_3,
      settings_A_7_6_3_12_3,
      settings_A_10_1_1_1_1_2_1,
      settings_A_10_1_1_1_1_2_2,
      settings_A_10_1_1_1_1_2_3,
      settings_A_10_1_1_1_2_2_1,
      settings_A_10_1_1_1_2_2_2,
      settings_A_10_1_1_1_2_2_3,
      settings_A_10_1_1_1_3_2_3,
      settings_A_10_1_1_1_4_2_3,
      settings_A_10_3_1_2_1,
      settings_A_10_3_1_3_1,
      settings_A_10_3_4_1_1,
      settings_A_10_3_4_2_1,
      settings_A_10_4_3_1_3,
      settings_A_10_4_3_2_3,
      settings_A_10_4_3_3_3,
      settings_A_10_4_3_4_3,
      settings_A_11_2_2_2_1_2_1,
      settings_A_11_2_2_2_1_2_2,
      settings_A_11_2_2_2_1_2_3,
      settings_A_11_2_2_2_2_2_1,
      settings_A_11_2_2_2_2_2_2,
      settings_A_11_2_2_2_2_2_3,
      settings_A_11_2_2_2_3_2_3,
      settings_A_11_2_2_2_4_2_3,
      settings_A_11_4_1_2_1,
      settings_A_11_4_1_3_1,
      settings_A_11_4_4_1_1,
      settings_A_11_4_4_2_1,
      settings_A_11_5_4_1_3,
      settings_A_11_5_4_2_3,
      settings_A_11_5_4_3_3,
      settings_A_11_5_4_4_3,
      settings_A_13_3_3_1_3,
      settings_A_13_3_3_2_3,
      settings_A_14_2_2_2_1_2_1,
      settings_A_14_2_2_2_1_2_2,
      settings_A_14_2_2_2_1_2_3,
      settings_A_14_2_2_2_2_2_1,
      settings_A_14_2_2_2_2_2_2,
      settings_A_14_2_2_2_2_2_3,
      settings_A_14_2_2_2_2_2_4,
      settings_A_14_4_1_1_1,
      settings_A_14_4_1_2_1,
      settings_A_14_4_1_3_1,
      settings_A_14_4_1_4_1,
      settings_A_14_4_1_6_1,
      settings_A_14_4_1_7_1,
      settings_A_14_4_1_8_1,
      settings_A_14_4_1_9_1,
      settings_A_14_4_1_10_1,
      settings_A_14_4_2_1_1,
      settings_A_14_4_2_2_1,
      settings_A_14_4_2_3_1,
      settings_A_14_4_2_4_1,
      settings_A_14_5_3_1_3,
      settings_A_14_5_3_2_3,
      settings_A_14_5_3_5_3,
      settings_A_14_6_4_3_3,
      settings_A_16_3_2_2_1_2_3,
      settings_A_16_3_2_2_2_2_3,
      settings_A_16_3_2_2_3_2_4,
      settings_A_16_3_2_2_4_2_4,
      settings_A_16_3_2_2_5_2_3,
      settings_A_16_3_2_2_6_2_3,
      settings_A_16_3_2_2_7_2_1,
      settings_A_16_3_2_2_7_2_2,
      settings_A_16_3_2_2_7_2_3,
      settings_A_16_3_2_2_8_2_1,
      settings_A_16_3_2_2_8_2_2,
      settings_A_16_3_2_2_8_2_3,
      settings_A_16_5_1_1_1,
      settings_A_16_5_1_2_1,
      settings_A_16_5_1_3_1,
      settings_A_16_5_1_4_1,
      settings_A_16_5_1_5_1,
      settings_A_16_5_1_6_1,
      settings_A_16_5_1_7_1,
      settings_A_16_5_1_8_1,
      settings_A_16_5_1_11_1,
      settings_A_16_5_1_12_1,
      settings_A_16_5_1_13_1,
      settings_A_16_5_1_14_1,
      settings_A_16_5_1_15_1,
      settings_A_16_5_1_16_1,
      settings_A_16_5_2_1_1,
      settings_A_16_5_2_2_1,
      settings_A_16_5_2_3_1,
      settings_A_16_5_2_4_1,
      settings_A_16_5_2_5_1,
      settings_A_16_5_2_6_1,
      settings_A_16_5_2_7_1,
      settings_A_16_5_2_8_1,
      settings_A_16_6_4_1_3,
      settings_A_16_6_4_2_3,
      settings_A_16_6_4_3_3,
      settings_A_16_6_4_4_3,
      settings_A_17_3_2_2_1_2_1,
      settings_A_17_3_2_2_1_2_2,
      settings_A_17_3_2_2_1_2_3,
      settings_A_17_3_2_2_2_2_1,
      settings_A_17_3_2_2_2_2_3,
      settings_A_17_3_2_2_2_2_4,
      settings_A_17_3_2_2_3_2_3,
      settings_A_17_3_2_2_4_2_1,
      settings_A_17_3_2_2_4_2_2,
      settings_A_17_3_2_2_4_2_3,
      settings_A_17_5_1_1_1,
      settings_A_17_5_1_2_1,
      settings_A_17_5_1_3_1,
      settings_A_17_5_1_4_1,
      settings_A_17_5_1_5_1,
      settings_A_17_5_1_6_1,
      settings_A_17_5_1_7_1,
      settings_A_17_5_1_8_1,
      settings_A_17_5_2_1_1,
      settings_A_17_5_2_2_1,
      settings_A_17_5_2_3_1,
      settings_A_17_5_2_4_1,
      settings_A_17_5_2_5_1,
      settings_A_17_6_3_1_3,
      settings_A_17_6_3_2_3,
      settings_A_19_4_1_1_1,
      settings_A_19_4_1_2_1,
      settings_A_19_4_1_4_1,
      settings_A_19_4_2_1_1,
      settings_A_19_4_2_2_1,
      settings_A_19_4_2_3_1,
      settings_A_20_2_2_2_1_2_1,
      settings_A_20_2_2_2_1_2_2,
      settings_A_20_2_2_2_1_2_3,
      settings_A_20_2_2_2_2_2_1,
      settings_A_20_2_2_2_2_2_2,
      settings_A_20_2_2_2_2_2_3,
      settings_A_20_2_2_2_3_2_1,
      settings_A_20_2_2_2_3_2_2,
      settings_A_20_2_2_2_3_2_3,
      settings_A_20_2_2_2_3_2_4,
      settings_A_20_2_2_2_4_2_1,
      settings_A_20_2_2_2_4_2_2,
      settings_A_20_2_2_2_4_2_3,
      settings_A_20_2_2_2_4_2_4,
      settings_A_20_5_3_1_3,
      settings_A_20_5_3_2_3].all (fun l => l.all Setting.valid) = true := by
  decide +kernel

end Settings

end FiveGLean.TS38133.AnnexA
