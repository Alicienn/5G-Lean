/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Types of the configured output power tolerance tables
-/

namespace FiveGLean.TS38101

/-- One row of a tolerance table: the range of P_CMAX (bounds in tenths of dBm,
strict or not) and the lower and upper tolerances. -/
structure ToleranceRow where
  lo : Db
  loStrict : Bool
  hi : Db
  hiStrict : Bool
  low : Db
  high : Db
  deriving DecidableEq, Repr, Inhabited

/-- Whether a value of P_CMAX falls in the range of a row. -/
def ToleranceRow.contains (r : ToleranceRow) (p : Db) : Bool :=
  (if r.loStrict then decide (r.lo < p) else decide (r.lo ≤ p)) &&
  (if r.hiStrict then decide (p < r.hi) else decide (p ≤ r.hi))

end FiveGLean.TS38101
