/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Common

/-!
# TS 38.104 clause 7: types of the receiver tables
-/

namespace FiveGLean.TS38104

/-- The band groups with their own receiver tables. -/
inductive RxVariant where
  /-- Every band without a table of its own. -/
  | general
  /-- Band n46. -/
  | n46
  /-- Bands n96 and n102. -/
  | n96n102
  /-- Band n104. -/
  | n104
  deriving DecidableEq, Repr

/-- A row of a reference sensitivity table. -/
structure SensRow where
  /-- BS class. -/
  cls : BsClass
  /-- Band group. -/
  variant : RxVariant
  /-- BS channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- Subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- Number of the reference measurement channel (annex A.1). -/
  frc : Nat
  /-- `P_REFSENS` in tenths of dBm. -/
  level : Int
  deriving DecidableEq, Repr

/-- A row of a dynamic range or in-channel selectivity table. -/
structure WantedRow where
  /-- BS class. -/
  cls : BsClass
  /-- Band group. -/
  variant : RxVariant
  /-- BS channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- Subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- Number of the reference measurement channel. -/
  frc : Nat
  /-- Wanted signal mean power in tenths of dBm. -/
  wanted : Int
  /-- Interfering signal mean power in tenths of dBm. -/
  interferer : Int
  deriving DecidableEq, Repr

end FiveGLean.TS38104
