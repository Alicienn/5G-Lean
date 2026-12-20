/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 PDSCH DM-RS positions, mapping type A, single symbol (Table 7.4.1.1.2-3)

The columns `pos0` to `pos3` (`dmrs-AdditionalPosition`) of PDSCH mapping type A, read from
the converted table for `l_d = 3 .. 14`. A position is `l_0`, the symbol `l_1` named in the
table for `l_d = 13, 14` with `pos1`, or a fixed symbol index. The mapping type B columns of
the converted table are damaged by merged cells and are not encoded (AMB-3855).
-/

namespace FiveGLean.TS38211.DmrsPositions

inductive Pos | l0 | l1 | sym (n : Nat)
  deriving DecidableEq, Repr

open Pos

/-- `(l_d, [pos0, pos1, pos2, pos3])`, mapping type A, single-symbol DM-RS. -/
def typeA : List (Nat × List (List Pos)) := [
  (3, [[l0], [l0], [l0], [l0]]),
  (4, [[l0], [l0], [l0], [l0]]),
  (5, [[l0], [l0], [l0], [l0]]),
  (6, [[l0], [l0], [l0], [l0]]),
  (7, [[l0], [l0], [l0], [l0]]),
  (8, [[l0], [l0, sym 7], [l0, sym 7], [l0, sym 7]]),
  (9, [[l0], [l0, sym 7], [l0, sym 7], [l0, sym 7]]),
  (10, [[l0], [l0, sym 9], [l0, sym 6, sym 9], [l0, sym 6, sym 9]]),
  (11, [[l0], [l0, sym 9], [l0, sym 6, sym 9], [l0, sym 6, sym 9]]),
  (12, [[l0], [l0, sym 9], [l0, sym 6, sym 9], [l0, sym 5, sym 8, sym 11]]),
  (13, [[l0], [l0, l1], [l0, sym 7, sym 11], [l0, sym 5, sym 8, sym 11]]),
  (14, [[l0], [l0, l1], [l0, sym 7, sym 11], [l0, sym 5, sym 8, sym 11]])]

/-- The longest row has 1, 2, 3 and 4 DM-RS symbols for `pos0` to `pos3`. -/
symbols: `1, 2, 3, 4` in the longest rows. -/
theorem longest_counts : (typeA.getLast?.map fun r => r.2.map List.length) = some [1, 2, 3, 4] := by
  decide

/-- Never fewer symbols with more additional positions. -/
theorem monotone : typeA.all (fun r => (r.2.map List.length).zip (r.2.map List.length).tail
    |>.all fun p => p.1 ≤ p.2) = true := by decide

end FiveGLean.TS38211.DmrsPositions
