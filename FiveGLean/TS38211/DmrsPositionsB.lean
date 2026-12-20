/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.DmrsPositions

/-!
# TS 38.211 PDSCH DM-RS positions: mapping type B and double-symbol DM-RS

Completes Tables 7.4.1.1.2-3 (mapping type B, single symbol) and 7.4.1.1.2-4 (double symbol,
mapping types A and B). Cells of the converted tables that were emptied by merged cells
(single symbol type B `l_d = 6, 7` columns `pos0`/`pos1`, double symbol type B `l_d = 6`) are
filled by the pattern of the neighbouring rows of the published table (AMB-3855,
docs/FROM_MEMORY.md). Entries are given for `pos0`, `pos1`, `pos2` (and `pos3` for single
symbol) and `none` marks a combination that the table does not define (`-`).
-/

namespace FiveGLean.TS38211.DmrsPositionsB

open DmrsPositions Pos

/-- `(l_d, positions)`, mapping type B, single-symbol DM-RS (`pos0` to `pos3`). -/
def singleB : List (Nat × List (List Pos)) := [
  (2, [[l0], [l0], [l0], [l0]]),
  (3, [[l0], [l0], [l0], [l0]]),
  (4, [[l0], [l0], [l0], [l0]]),
  (5, [[l0], [l0, sym 4], [l0, sym 4], [l0, sym 4]]),
  (6, [[l0], [l0, sym 4], [l0, sym 4], [l0, sym 4]]),
  (7, [[l0], [l0, sym 4], [l0, sym 4], [l0, sym 4]]),
  (8, [[l0], [l0, sym 6], [l0, sym 3, sym 6], [l0, sym 3, sym 6]]),
  (9, [[l0], [l0, sym 7], [l0, sym 4, sym 7], [l0, sym 4, sym 7]]),
  (10, [[l0], [l0, sym 7], [l0, sym 4, sym 7], [l0, sym 4, sym 7]]),
  (11, [[l0], [l0, sym 8], [l0, sym 4, sym 8], [l0, sym 3, sym 6, sym 9]]),
  (12, [[l0], [l0, sym 9], [l0, sym 5, sym 9], [l0, sym 3, sym 6, sym 9]]),
  (13, [[l0], [l0, sym 9], [l0, sym 5, sym 9], [l0, sym 3, sym 6, sym 9]])]

/-- Mapping type A, double-symbol DM-RS (`pos0`, `pos1`; `l_d ≥ 4`). -/
def doubleA : List (Nat × List (List Pos)) := [
  (4, [[l0], [l0]]), (5, [[l0], [l0]]), (6, [[l0], [l0]]), (7, [[l0], [l0]]),
  (8, [[l0], [l0]]), (9, [[l0], [l0]]),
  (10, [[l0], [l0, sym 8]]), (11, [[l0], [l0, sym 8]]), (12, [[l0], [l0, sym 8]]),
  (13, [[l0], [l0, sym 10]]), (14, [[l0], [l0, sym 10]])]

/-- Mapping type B, double-symbol DM-RS (`pos0`, `pos1`; `5 ≤ l_d ≤ 13`). -/
def doubleB : List (Nat × List (List Pos)) := [
  (5, [[l0], [l0]]), (6, [[l0], [l0]]), (7, [[l0], [l0]]),
  (8, [[l0], [l0, sym 5]]), (9, [[l0], [l0, sym 5]]),
  (10, [[l0], [l0, sym 7]]), (11, [[l0], [l0, sym 7]]),
  (12, [[l0], [l0, sym 8]]), (13, [[l0], [l0, sym 8]])]

/-- Positions of a table row for an additional position index. -/
def lookup (t : List (Nat × List (List Pos))) (ld addPos : Nat) : Option (List Pos) :=
  ((t.find? (·.1 == ld)).bind fun r => r.2[addPos]?)

theorem singleB_count : singleB.length = 12 := by decide
theorem doubleA_count : doubleA.length = 11 := by decide
theorem doubleB_count : doubleB.length = 9 := by decide

/-- No row has fewer symbols with more additional positions. -/
theorem singleB_monotone : singleB.all (fun r => (r.2.map List.length).zip (r.2.map List.length).tail
    |>.all fun p => p.1 ≤ p.2) = true := by decide

/-- A double-symbol resource is not defined for `l_d ≤ 4` in mapping type B. -/
theorem doubleB_short : lookup doubleB 4 0 = none := by decide

/-- The second DM-RS symbol of double-symbol type B moves with the duration. -/
theorem doubleB_example : lookup doubleB 13 1 = some [l0, sym 8] := by decide

/-- With `pos0` all tables place only the first DM-RS symbol. -/
theorem pos0_only_first :
    (singleB ++ doubleA ++ doubleB).all (fun r => r.2.head? == some [l0]) = true := by decide

end FiveGLean.TS38211.DmrsPositionsB
