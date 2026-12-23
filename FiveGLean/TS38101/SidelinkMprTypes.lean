/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.MprTypes

/-!
# Types of the sidelink and shared spectrum MPR tables
-/

namespace FiveGLean.TS38101

/-- A sidelink MPR row: one modulation and the values of its allocation regions
in the column order of the table. -/
structure SlMprRow where
  modulation : Modulation
  values : List Db
  deriving DecidableEq, Repr, Inhabited

/-- A shared spectrum MPR row: full and partial allocations and, for some rows,
an exception for a full 100 MHz allocation. -/
structure SharedMprRow where
  waveform : Waveform
  modulation : Modulation
  full : Option Db
  partialAlloc : Option Db
  full100Exception : Option Db
  deriving DecidableEq, Repr, Inhabited

end FiveGLean.TS38101
