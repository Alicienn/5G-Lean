/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38215.Meas

/-!
# TS 38.215: applicability of the remaining measurement quantities

For every quantity of clauses 5.1 and 5.2 that is not already handled in `Meas.lean`, the
"Applicable for" list of its definition table: the RRC states and the frequency scope in which
the measurement shall be possible, with the condition label of the list ("If ... used for ...",
"Otherwise") where present. The lists are generated from the requirement lines of the
specification; each declaration links at most four of them.
-/

namespace FiveGLean.TS38215.ApplTables

open Meas

/-- One line of an "Applicable for" list. `state = none` stands for the sidelink lines. -/
structure Entry where
  cond : String
  state : Option State
  scope : Scope
  deriving DecidableEq, Repr

/-- Clause 5.1.5, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.5-015"]
def appl5_1_5_0 : List Entry := []

/-- Applicability of the measurement of clause 5.1.5. -/
def appl5_1_5 : List Entry :=
  appl5_1_5_0

/-- Clause 5.1.6, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.6-014" "REQ-38215-5.1.6-015" "REQ-38215-5.1.6-016"]
def appl5_1_6_0 : List Entry := [⟨"Otherwise", some .connected, .intraFreq⟩, ⟨"Otherwise", some .connected, .interFreq⟩]

/-- Applicability of the measurement of clause 5.1.6. -/
def appl5_1_6 : List Entry :=
  appl5_1_6_0

/-- Clause 5.1.12, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.12-004" "REQ-38215-5.1.12-005" "REQ-38215-5.1.12-006"]
def appl5_1_12_0 : List Entry := [⟨"", some .connected, .interRat⟩, ⟨"", some .inactive, .interRat⟩, ⟨"", some .idle, .interRat⟩]

/-- Applicability of the measurement of clause 5.1.12. -/
def appl5_1_12 : List Entry :=
  appl5_1_12_0

/-- Clause 5.1.14, applicability lines 1 to 2. -/
@[req "REQ-38215-5.1.14-007" "REQ-38215-5.1.14-008"]
def appl5_1_14_0 : List Entry := [⟨"", some .connected, .intraFreq⟩, ⟨"", some .connected, .interFreq⟩]

/-- Applicability of the measurement of clause 5.1.14. -/
def appl5_1_14 : List Entry :=
  appl5_1_14_0

/-- Clause 5.1.15, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.15-010" "REQ-38215-5.1.15-011" "REQ-38215-5.1.15-012"]
def appl5_1_15_0 : List Entry := [⟨"", some .idle, .interRat⟩, ⟨"", some .inactive, .interRat⟩, ⟨"", some .connected, .interRat⟩]

/-- Applicability of the measurement of clause 5.1.15. -/
def appl5_1_15 : List Entry :=
  appl5_1_15_0

/-- Clause 5.1.16, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.16-012" "REQ-38215-5.1.16-013" "REQ-38215-5.1.16-014"]
def appl5_1_16_0 : List Entry := [⟨"", some .idle, .interRat⟩, ⟨"", some .inactive, .interRat⟩, ⟨"", some .connected, .interRat⟩]

/-- Applicability of the measurement of clause 5.1.16. -/
def appl5_1_16 : List Entry :=
  appl5_1_16_0

/-- Clause 5.1.17, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.17-008"]
def appl5_1_17_0 : List Entry := [⟨"", some .connected, .interRat⟩]

/-- Applicability of the measurement of clause 5.1.17. -/
def appl5_1_17 : List Entry :=
  appl5_1_17_0

/-- Clause 5.1.22, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.22-009"]
def appl5_1_22_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.22. -/
def appl5_1_22 : List Entry :=
  appl5_1_22_0

/-- Clause 5.1.23, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.23-008"]
def appl5_1_23_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.23. -/
def appl5_1_23 : List Entry :=
  appl5_1_23_0

/-- Clause 5.1.24, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.24-007"]
def appl5_1_24_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.24. -/
def appl5_1_24 : List Entry :=
  appl5_1_24_0

/-- Clause 5.1.25, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.25-008"]
def appl5_1_25_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.25. -/
def appl5_1_25 : List Entry :=
  appl5_1_25_0

/-- Clause 5.1.28, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.28-007" "REQ-38215-5.1.28-008" "REQ-38215-5.1.28-009"]
def appl5_1_28_0 : List Entry := [⟨"", some .connected, .any⟩, ⟨"", some .inactive, .any⟩, ⟨"", some .idle, .any⟩]

/-- Applicability of the measurement of clause 5.1.28. -/
def appl5_1_28 : List Entry :=
  appl5_1_28_0

/-- Clause 5.1.29, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.29-010" "REQ-38215-5.1.29-011" "REQ-38215-5.1.29-012"]
def appl5_1_29_0 : List Entry := [⟨"", some .connected, .any⟩, ⟨"", some .inactive, .any⟩, ⟨"", some .idle, .any⟩]

/-- Applicability of the measurement of clause 5.1.29. -/
def appl5_1_29 : List Entry :=
  appl5_1_29_0

/-- Clause 5.1.30, applicability lines 1 to 2. -/
@[req "REQ-38215-5.1.30-011" "REQ-38215-5.1.30-012"]
def appl5_1_30_0 : List Entry := [⟨"", some .connected, .any⟩, ⟨"", some .inactive, .any⟩]

/-- Applicability of the measurement of clause 5.1.30. -/
def appl5_1_30 : List Entry :=
  appl5_1_30_0

/-- Clause 5.1.31, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.31-010"]
def appl5_1_31_0 : List Entry := [⟨"", some .connected, .intraFreq⟩]

/-- Applicability of the measurement of clause 5.1.31. -/
def appl5_1_31 : List Entry :=
  appl5_1_31_0

/-- Clause 5.1.35, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.35-007" "REQ-38215-5.1.35-008" "REQ-38215-5.1.35-009"]
def appl5_1_35_0 : List Entry := [⟨"", some .connected, .any⟩, ⟨"", some .inactive, .any⟩, ⟨"", some .idle, .any⟩]

/-- Applicability of the measurement of clause 5.1.35. -/
def appl5_1_35 : List Entry :=
  appl5_1_35_0

/-- Clause 5.1.36, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.36-008"]
def appl5_1_36_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.36. -/
def appl5_1_36 : List Entry :=
  appl5_1_36_0

/-- Clause 5.1.37, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.37-006"]
def appl5_1_37_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.37. -/
def appl5_1_37 : List Entry :=
  appl5_1_37_0

/-- Clause 5.1.38, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.38-009"]
def appl5_1_38_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.38. -/
def appl5_1_38 : List Entry :=
  appl5_1_38_0

/-- Clause 5.1.39, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.39-008"]
def appl5_1_39_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.39. -/
def appl5_1_39 : List Entry :=
  appl5_1_39_0

/-- Clause 5.1.40, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.40-012"]
def appl5_1_40_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.40. -/
def appl5_1_40 : List Entry :=
  appl5_1_40_0

/-- Clause 5.1.41, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.41-008"]
def appl5_1_41_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.41. -/
def appl5_1_41 : List Entry :=
  appl5_1_41_0

/-- Clause 5.1.42, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.42-007" "REQ-38215-5.1.42-008" "REQ-38215-5.1.42-009"]
def appl5_1_42_0 : List Entry := [⟨"", some .connected, .any⟩, ⟨"", some .inactive, .any⟩, ⟨"", some .idle, .any⟩]

/-- Applicability of the measurement of clause 5.1.42. -/
def appl5_1_42 : List Entry :=
  appl5_1_42_0

/-- Clause 5.1.43, applicability lines 1 to 3. -/
@[req "REQ-38215-5.1.43-007" "REQ-38215-5.1.43-008" "REQ-38215-5.1.43-009"]
def appl5_1_43_0 : List Entry := [⟨"", some .connected, .any⟩, ⟨"", some .inactive, .any⟩, ⟨"", some .idle, .any⟩]

/-- Applicability of the measurement of clause 5.1.43. -/
def appl5_1_43 : List Entry :=
  appl5_1_43_0

/-- Clause 5.1.44, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.44-007"]
def appl5_1_44_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.44. -/
def appl5_1_44 : List Entry :=
  appl5_1_44_0

/-- Clause 5.1.45, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.45-008"]
def appl5_1_45_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.45. -/
def appl5_1_45 : List Entry :=
  appl5_1_45_0

/-- Clause 5.1.46, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.46-006"]
def appl5_1_46_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.46. -/
def appl5_1_46 : List Entry :=
  appl5_1_46_0

/-- Clause 5.1.47, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.47-006"]
def appl5_1_47_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.47. -/
def appl5_1_47 : List Entry :=
  appl5_1_47_0

/-- Clause 5.1.49, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.49-006"]
def appl5_1_49_0 : List Entry := [⟨"", none, .sidelink⟩]

/-- Applicability of the measurement of clause 5.1.49. -/
def appl5_1_49 : List Entry :=
  appl5_1_49_0

/-- Clause 5.1.50, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.50-007"]
def appl5_1_50_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.50. -/
def appl5_1_50 : List Entry :=
  appl5_1_50_0

/-- Clause 5.1.51, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.51-007"]
def appl5_1_51_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.51. -/
def appl5_1_51 : List Entry :=
  appl5_1_51_0

/-- Clause 5.1.52, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.52-007"]
def appl5_1_52_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.52. -/
def appl5_1_52 : List Entry :=
  appl5_1_52_0

/-- Clause 5.1.54, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.54-010"]
def appl5_1_54_0 : List Entry := [⟨"", some .inactive, .servingCell⟩]

/-- Applicability of the measurement of clause 5.1.54. -/
def appl5_1_54 : List Entry :=
  appl5_1_54_0

/-- Clause 5.1.55, applicability lines 1 to 1. -/
@[req "REQ-38215-5.1.55-007"]
def appl5_1_55_0 : List Entry := [⟨"", some .connected, .any⟩]

/-- Applicability of the measurement of clause 5.1.55. -/
def appl5_1_55 : List Entry :=
  appl5_1_55_0

/-- The sidelink entries are exactly those without an RRC state. -/
theorem sidelink_no_state : [appl5_1_5, appl5_1_6, appl5_1_12, appl5_1_14, appl5_1_15, appl5_1_16, appl5_1_17, appl5_1_22, appl5_1_23, appl5_1_24, appl5_1_25, appl5_1_28, appl5_1_29, appl5_1_30, appl5_1_31, appl5_1_35, appl5_1_36, appl5_1_37, appl5_1_38, appl5_1_39, appl5_1_40, appl5_1_41, appl5_1_42, appl5_1_43, appl5_1_44, appl5_1_45, appl5_1_46, appl5_1_47, appl5_1_49, appl5_1_50, appl5_1_51, appl5_1_52, appl5_1_54, appl5_1_55].all (fun l => l.all fun e => (e.scope == Scope.sidelink) == e.state.isNone) = true := by decide

end FiveGLean.TS38215.ApplTables
