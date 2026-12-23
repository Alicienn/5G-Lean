/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213: cell groups and PUCCH groups

Many clauses start by saying that with an SCG the procedures apply to both the MCG and the
SCG, and with a PUCCH-SCell to both PUCCH groups. The declarations below give the groups a
procedure is run for, and the cell that plays the role of the primary cell in each of them.
-/

namespace FiveGLean.TS36213

/-- A cell group of a dual connectivity configuration. -/
inductive CellGroup where
  | mcg
  | scg
deriving DecidableEq, Repr

/-- A PUCCH group of a configuration with a PUCCH SCell. -/
inductive PucchGroup where
  | primary
  | secondary
deriving DecidableEq, Repr

/-- The cell groups for which the power control (5.1.1, 5.1.2), random access (6) and PDSCH
(7) procedures are applied: both groups when an SCG is configured, the MCG otherwise. -/
@[req "REQ-36213-5.1.1-001" "REQ-36213-5.1.2-001" "REQ-36213-6-001" "REQ-36213-7-001"]
def cellGroups (scgConfigured : Bool) : List CellGroup :=
  if scgConfigured then [.mcg, .scg] else [.mcg]

/-- The PUCCH groups for which the power control and CSI reporting procedures are applied:
both when a PUCCH SCell is configured. -/
@[req "REQ-36213-5.1.1-002" "REQ-36213-5.1.2-002" "REQ-36213-7.2-001"]
def pucchGroups (pucchSCell : Bool) : List PucchGroup :=
  if pucchSCell then [.primary, .secondary] else [.primary]

/-- The cell that the term "primary cell" denotes while a procedure is applied to a cell
group: the PCell for the MCG and the PSCell for the SCG. -/
inductive PrimaryRole where
  | pcell
  | pscell
deriving DecidableEq, Repr

/-- See `PrimaryRole`. -/
def primaryRole : CellGroup → PrimaryRole
  | .mcg => .pcell
  | .scg => .pscell

/-- The MCG is always served. -/
theorem mcg_mem_cellGroups (b : Bool) : CellGroup.mcg ∈ cellGroups b := by
  cases b <;> simp [cellGroups]

/-- A LAA SCell is treated with frame structure type 1 in the PUSCH, SRS and PDSCH
procedures. -/
@[req "REQ-36213-5.1-001" "REQ-36213-7-002"]
def assumedStructure (isLaaScell : Bool) (own : FrameStructure) : FrameStructure :=
  if isLaaScell then .type1 else own

/-- The maximum number of downlink HARQ processes per serving cell, for a BL/CE UE in FDD:
14 with `ce-PDSCH-14HARQ-Config`, 10 with `ce-pdsch-tenProcesses`, both only in CEModeA,
and 8 otherwise. -/
@[req "REQ-36213-7-003" "REQ-36213-7-004" "REQ-36213-7-005"]
def maxDlHarqFdd (ceModeA supportsTen tenOn cfg14 : Bool) : Nat :=
  if ceModeA ∧ cfg14 then 14
  else if ceModeA ∧ supportsTen ∧ tenOn then 10
  else 8

/-- The FDD limit is always one of 8, 10 and 14. -/
theorem maxDlHarqFdd_values (a b c d : Bool) :
    maxDlHarqFdd a b c d = 8 ∨ maxDlHarqFdd a b c d = 10 ∨ maxDlHarqFdd a b c d = 14 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Table 7-1: the maximum number of downlink HARQ processes per TDD UL/DL configuration. -/
def harqTable7_1 (cfg : Fin 7) : Nat := [4, 7, 10, 9, 12, 15, 6].getD cfg.val 0

/-- Table 7-2: the same for FDD-TDD with a TDD primary cell and an FDD serving cell, per
DL-reference UL/DL configuration. -/
def harqTable7_2 (ref : Fin 7) : Nat := [10, 11, 12, 15, 16, 16, 12].getD ref.val 0

/-- Table 7-3: the maximum for a BL/CE UE in CEModeA on TDD. -/
def harqTable7_3 (cfg : Fin 7) : Nat := [6, 9, 12, 11, 14, 16, 8].getD cfg.val 0

/-- The TDD limit: 16 for a cell with `dl-TTI-Length`, else Table 7-1 applied to the cell's own
UL/DL configuration, or to its DL-reference configuration when the configurations differ,
eIMTA is configured or the primary cell of FDD-TDD is TDD. -/
@[req "REQ-36213-7-007" "REQ-36213-7-008"]
def maxDlHarqTdd (ttiLength useReference : Bool) (own ref : Fin 7) : Nat :=
  if ttiLength then 16 else harqTable7_1 (if useReference then ref else own)

/-- The limit of an FDD serving cell of FDD-TDD with a TDD primary cell, and of an FDD cell
under an EN-DC or NE-DC TDM pattern: 16 with `dl-TTI-Length`, else Table 7-2. -/
@[req "REQ-36213-7-009" "REQ-36213-7-011"]
def maxDlHarqFddWithTddReference (ttiLength : Bool) (ref : Fin 7) : Nat :=
  if ttiLength then 16 else harqTable7_2 ref

/-- The limit of a CEModeA BL/CE UE on TDD. -/
@[req "REQ-36213-7-010"]
def maxDlHarqTddCeModeA (cfg : Fin 7) : Nat := harqTable7_3 cfg

/-- FDD-TDD with a primary cell of frame structure type 1: 16 processes for a cell with
`dl-TTI-Length`, 8 otherwise. -/
@[req "REQ-36213-7-006"]
def maxDlHarqFddTddFddPCell (ttiLength : Bool) : Nat := if ttiLength then 16 else 8

/-- No table goes beyond 16 processes, and Table 7-3 allows two processes more than Table 7-1,
up to 16. -/
theorem harqTables_bounds : ∀ c : Fin 7,
    harqTable7_1 c ≤ 16 ∧ harqTable7_2 c ≤ 16 ∧
      harqTable7_3 c = min (harqTable7_1 c + 2) 16 := by
  decide

end FiveGLean.TS36213
