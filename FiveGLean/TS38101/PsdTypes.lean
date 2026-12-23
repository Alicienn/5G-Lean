/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Types of the transmit power density tables
-/

namespace FiveGLean.TS38101

/-- The maximum mean power density for a band, network signalling value,
channel bandwidths (MHz) and frequency ranges (MHz), in tenths of dBm/MHz. -/
structure PsdRow where
  band : Nat
  ns : String
  bandwidthsMHz : List Nat
  rangesMHz : List (Nat × Nat)
  limit : Db
  deriving DecidableEq, Repr, Inhabited

end FiveGLean.TS38101
