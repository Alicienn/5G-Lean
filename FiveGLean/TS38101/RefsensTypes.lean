/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Types of the reference sensitivity tables of clause 7.3.2
-/

namespace FiveGLean.TS38101

/-- A tabulated value (tenths of dBm or dB) with the numbers of the table notes
attached to it. -/
structure RefsensValue where
  level : Int
  notes : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- One row of Table 7.3.2-1a, -1c or -1d: a band, a subcarrier spacing (0 when
the table has none) and per channel bandwidth (MHz) its values. Several values
of one bandwidth are for different uplink capabilities. -/
structure RefsensRow where
  band : Nat
  scs : Nat
  cells : List (Nat × List RefsensValue)
  deriving Repr, Inhabited

/-- Duplex mode column of Table 7.3.2-1b. -/
inductive RefsensDuplex
  | tdd
  | fdd
  | sdl
  deriving DecidableEq, Repr, Inhabited

/-- One row of Table 7.3.2-1b: `base + 10 log10(NRB / refNrb)` dBm (only `base`
when `refNrb` is `none`) for the listed channel bandwidths. -/
structure RefsensFormula where
  bands : List Nat
  scs : Nat
  bandwidths : List Nat
  base : Int
  refNrb : Option Nat
  duplex : RefsensDuplex
  deriving Repr, Inhabited

end FiveGLean.TS38101
