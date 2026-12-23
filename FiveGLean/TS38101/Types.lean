/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.101-1: common types

All power quantities are exact fixed-point numbers: levels in dBm and ratios in
dB are integers in tenths (`Db`), so `3.5 dB` is `35` and `-100 dBm` is
`-1000`. No floating point is used anywhere.
-/

namespace FiveGLean.TS38101

/-- `Db` is a level (dBm) or a ratio (dB) in tenths. It is a notation for `Int`
rather than a definition so that `omega` sees linear integer arithmetic. -/
scoped notation "Db" => Int

/-- UE power classes of FR1. -/
inductive PowerClass
  | pc1
  | pc1_5
  | pc2
  | pc3
  | pc5
  deriving DecidableEq, Repr, Inhabited

/-- One cell of a power class table: nominal maximum output power and the
upper and lower tolerances (both given as non-negative numbers), with the
table notes attached to the entry. -/
structure PowerEntry where
  cls : PowerClass
  power : Db
  tolUp : Db
  tolDown : Db
  notes : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- One row of a power class table: an operating band (`n41`) or a band
combination (`CA_n1A-n3A`) with the power classes it supports. -/
structure PowerRow where
  config : String
  entries : List PowerEntry
  deriving DecidableEq, Repr, Inhabited

/-- The row of a band or configuration. -/
def findRow (t : List PowerRow) (config : String) : Option PowerRow :=
  t.find? (·.config == config)

/-- The entry of a band or configuration for a power class. -/
def findEntry (t : List PowerRow) (config : String) (c : PowerClass) : Option PowerEntry :=
  (findRow t config).bind fun r => r.entries.find? (·.cls == c)

/-- Every entry of a table has non-negative tolerances. -/
def tolerancesNonneg (t : List PowerRow) : Bool :=
  t.all fun r => r.entries.all fun e => 0 ≤ e.tolUp && 0 ≤ e.tolDown

/-- No band or configuration appears twice. -/
def rowsDistinct : List PowerRow → Bool
  | [] => true
  | r :: rs => (rs.all fun r' => r'.config != r.config) && rowsDistinct rs

/-- A measured level is inside the nominal power window of an entry. -/
def PowerEntry.within (e : PowerEntry) (measured : Db) : Bool :=
  decide (e.power - e.tolDown ≤ measured) && decide (measured ≤ e.power + e.tolUp)

end FiveGLean.TS38101
