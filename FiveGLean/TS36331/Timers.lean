/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Timer

/-!
# TS 36.331 clause 7.3: E-UTRA RRC timers and their configured values

Timers of the procedures of `FiveGLean.TS36331.UE`. Each configured value is
the meaning, in milliseconds, of one index of the ASN.1 enumeration of clause 6
(`UE-TimersAndConstants`, `MobilityControlInfo`, the `t316-r16` field). One tick
of the timed machine is one millisecond.
-/

namespace FiveGLean.TS36331

open FiveGLean.Core

/-- The timers of the modelled procedures (clause 7.3.1). -/
inductive T where
  | t300 | t301 | t302 | t304 | t310 | t311 | t316
  deriving Repr, DecidableEq

instance : Enum T where
  all := [.t300, .t301, .t302, .t304, .t310, .t311, .t316]
  complete t := by cases t <;> simp
  nodup := by simp

/-- `t300`, `t301`: `ENUMERATED {ms100, ms200, ms300, ms400, ms600, ms1000,
ms1500, ms2000}`. -/
def msOfT300 (i : Fin 8) : Nat := #[100, 200, 300, 400, 600, 1000, 1500, 2000][i]

/-- `t310`: `ENUMERATED {ms0, ms50, ms100, ms200, ms500, ms1000, ms2000}`. -/
def msOfT310 (i : Fin 7) : Nat := #[0, 50, 100, 200, 500, 1000, 2000][i]

/-- `t311`: `ENUMERATED {ms1000, ms3000, ms5000, ms10000, ms15000, ms20000,
ms30000}`. -/
def msOfT311 (i : Fin 7) : Nat := #[1000, 3000, 5000, 10000, 15000, 20000, 30000][i]

/-- `n310`: `ENUMERATED {n1, n2, n3, n4, n6, n8, n10, n20}`. -/
def countOfN310 (i : Fin 8) : Nat := #[1, 2, 3, 4, 6, 8, 10, 20][i]

/-- `n311`: `ENUMERATED {n1, n2, n3, n4, n5, n6, n8, n10}`. -/
def countOfN311 (i : Fin 8) : Nat := #[1, 2, 3, 4, 5, 6, 8, 10][i]

/-- `t304` of `MobilityControlInfo`: `ENUMERATED {ms50, ms100, ms150, ms200,
ms500, ms1000, ms2000, ms10000-v1310}`. -/
def msOfT304 (i : Fin 8) : Nat := #[50, 100, 150, 200, 500, 1000, 2000, 10000][i]

/-- `t316-r16`: `ENUMERATED {ms50, ms100, ms200, ms300, ms400, ms500, ms600,
ms1000, ms1500, ms2000}`. -/
def msOfT316 (i : Fin 10) : Nat := #[50, 100, 200, 300, 400, 500, 600, 1000, 1500, 2000][i]

/-- `waitTime INTEGER (1..16)` seconds, as an index `0..15`, in milliseconds. -/
def msOfWaitTime (i : Fin 16) : Nat := 1000 * (i.val + 1)

/-- `UE-TimersAndConstants` broadcast in `SystemInformationBlockType2`. -/
structure UETimersAndConstants where
  t300 : Fin 8
  t301 : Fin 8
  t310 : Fin 7
  n310 : Fin 8
  t311 : Fin 7
  n311 : Fin 8
  deriving Repr, DecidableEq

end FiveGLean.TS36331
