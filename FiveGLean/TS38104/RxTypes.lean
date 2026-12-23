/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Common

/-!
# TS 38.104: types of the receiver tables (clauses 7 and 10)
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

/-- The centre offset of an interfering signal for one bandwidth of the received carrier. -/
structure BwOffset where
  /-- BS channel bandwidth of the received carrier in MHz. -/
  bwMHz : Nat
  /-- Offset from the RF Bandwidth edge; the unit is stated by the table. -/
  offset : Nat
  deriving DecidableEq, Repr

/-- The offsets of a narrowband interfering resource block: `base + m * 180` kHz. -/
structure NbOffset where
  /-- BS channel bandwidth of the received carrier in MHz. -/
  bwMHz : Nat
  /-- Base offset in kHz. -/
  baseKHz : Nat
  /-- The values of `m`. -/
  ms : List Nat
  deriving DecidableEq, Repr

/-- The two interferer offsets of an intermodulation requirement. -/
structure ImdPair where
  /-- BS channel bandwidth of the received carrier in MHz. -/
  bwMHz : Nat
  /-- Offset of the carrier wave from the RF Bandwidth edge in kHz. -/
  cwKHz : Nat
  /-- Offset of the modulated interferer from the RF Bandwidth edge in kHz. -/
  modKHz : Nat
  deriving DecidableEq, Repr

/-- The step frequencies `F_step,1` to `F_step,6` of a band, in MHz. -/
structure FStep where
  /-- Band number. -/
  band : Nat
  /-- `F_step,1`. -/
  f1 : Nat
  /-- `F_step,2`. -/
  f2 : Nat
  /-- `F_step,3`. -/
  f3 : Nat
  /-- `F_step,4`. -/
  f4 : Nat
  /-- `F_step,5`. -/
  f5 : Nat
  /-- `F_step,6`. -/
  f6 : Nat
  deriving DecidableEq, Repr

end FiveGLean.TS38104
