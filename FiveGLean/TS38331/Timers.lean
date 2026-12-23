/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Timer

/-!
# TS 38.331 clause 7: UE timers and their configured values

Timers of the RRC procedures modelled in `FiveGLean.TS38331.UE`, and the values
the network can give them. Values are not free natural numbers: they come from
the ASN.1 enumerations of TS 38.331 clause 6 (for example `t300 ENUMERATED
{ms100, ..., ms2000}` in `UE-TimersAndConstants`), so every configured value is
one entry of a finite table. This makes "timers are bounded" a theorem.

Time unit: one tick of the timed machine is one millisecond (see
`docs/LTS.md`, "How long a tick lasts is chosen by each model").

The ASN.1 enumerations are carried as `Fin n` indices (the PER-visible value of
an `ENUMERATED` is its index, see `docs/ASN1.md`); the functions `msOf...`
give their meaning in milliseconds.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core FiveGLean.Spec

/-- The RRC timers of the UE state machine (clause 7.1.1). `t380` is the
periodic RNA update timer, `t302` the wait time after a reject or a release
with `waitTime`, `t312` the shortened radio link failure timer started by a
measurement report, `t316` the guard of fast MCG link recovery and `t319a` the
guard of a resume for small data transmission. T320 (lifetime of dedicated cell
reselection priorities) and T321 (`reportCGI`) do not change the RRC state and
are modelled with their own procedures. -/
inductive T where
  | t300
  | t301
  | t302
  | t304
  | t310
  | t311
  | t319
  | t380
  | t312
  | t316
  | t319a
  deriving Repr, DecidableEq

instance : Enum T where
  all := [.t300, .t301, .t302, .t304, .t310, .t311, .t319, .t380, .t312, .t316, .t319a]
  complete t := by cases t <;> simp
  nodup := by simp

/-- `t300`, `t301`, `t319`: `ENUMERATED {ms100, ms200, ms300, ms400, ms600,
ms1000, ms1500, ms2000}` (`UE-TimersAndConstants`). -/
def msOfT300 (i : Fin 8) : Nat :=
  #[100, 200, 300, 400, 600, 1000, 1500, 2000][i]

/-- `t310`: `ENUMERATED {ms0, ms50, ms100, ms200, ms500, ms1000, ms2000}`. -/
def msOfT310 (i : Fin 7) : Nat :=
  #[0, 50, 100, 200, 500, 1000, 2000][i]

/-- `t311`: `ENUMERATED {ms1000, ms3000, ms5000, ms10000, ms15000, ms20000,
ms30000}`. -/
def msOfT311 (i : Fin 7) : Nat :=
  #[1000, 3000, 5000, 10000, 15000, 20000, 30000][i]

/-- `n310`: `ENUMERATED {n1, n2, n3, n4, n6, n8, n10, n20}`. -/
def countOfN310 (i : Fin 8) : Nat :=
  #[1, 2, 3, 4, 6, 8, 10, 20][i]

/-- `n311`: `ENUMERATED {n1, n2, n3, n4, n5, n6, n8, n10}`. -/
def countOfN311 (i : Fin 8) : Nat :=
  #[1, 2, 3, 4, 5, 6, 8, 10][i]

/-- `t304` in `ReconfigurationWithSync`: `ENUMERATED {ms50, ms100, ms150,
ms200, ms500, ms1000, ms2000, ms10000}`. -/
def msOfT304 (i : Fin 8) : Nat :=
  #[50, 100, 150, 200, 500, 1000, 2000, 10000][i]

/-- `PeriodicRNAU-TimerValue ::= ENUMERATED {min5, min10, min20, min30,
min60, min120, min360, min720}`, in milliseconds. -/
def msOfT380 (i : Fin 8) : Nat :=
  60000 * #[5, 10, 20, 30, 60, 120, 360, 720][i]

/-- `RejectWaitTime ::= INTEGER (1..16)`, in seconds; given here as an offset
`0..15` from 1, in milliseconds. -/
def msOfWaitTime (i : Fin 16) : Nat :=
  1000 * (i.val + 1)

/-- `T312-r16 ::= ENUMERATED {ms0, ms50, ms100, ms200, ms300, ms400, ms500,
ms1000}` (`measObjectNR`). -/
def msOfT312 (i : Fin 8) : Nat :=
  #[0, 50, 100, 200, 300, 400, 500, 1000][i]

/-- `T316-r16 ::= ENUMERATED {ms50, ms100, ms200, ms300, ms400, ms500, ms600,
ms1000, ms1500, ms2000}`. -/
def msOfT316 (i : Fin 10) : Nat :=
  #[50, 100, 200, 300, 400, 500, 600, 1000, 1500, 2000][i]

/-- `t319a` of `sdt-ConfigCommonSIB`: `ENUMERATED {ms100, ms200, ms300, ms400,
ms600, ms1000, ms2000, ms3000, ms4000, ...spares}`; the spare values are not
representable. -/
def msOfT319a (i : Fin 9) : Nat :=
  #[100, 200, 300, 400, 600, 1000, 2000, 3000, 4000][i]

/-- `UE-TimersAndConstants` broadcast in SIB1 (clause 6.3.2): the values the UE
uses for T300, T301, T310, N310, T311, N311 and T319 in the current cell. -/
structure UETimersAndConstants where
  t300 : Fin 8
  t301 : Fin 8
  t310 : Fin 7
  n310 : Fin 8
  t311 : Fin 7
  n311 : Fin 8
  t319 : Fin 8
  deriving Repr, DecidableEq

/-- The largest value each timer can be started with, in milliseconds: the
largest entry of its ASN.1 table. -/
def maxMs : T → Nat
  | .t300 | .t301 | .t319 => 2000
  | .t302 => 16000
  | .t304 => 10000
  | .t310 => 2000
  | .t311 => 30000
  | .t380 => 43200000
  | .t312 => 1000
  | .t316 => 2000
  | .t319a => 4000

theorem msOfT312_le (i : Fin 8) : msOfT312 i ≤ 1000 := by
  revert i; decide

theorem msOfT316_le (i : Fin 10) : msOfT316 i ≤ 2000 := by
  revert i; decide

theorem msOfT319a_le (i : Fin 9) : msOfT319a i ≤ 4000 := by
  revert i; decide

theorem msOfT300_le (i : Fin 8) : msOfT300 i ≤ 2000 := by
  revert i; decide

theorem msOfT310_le (i : Fin 7) : msOfT310 i ≤ 2000 := by
  revert i; decide

theorem msOfT311_le (i : Fin 7) : msOfT311 i ≤ 30000 := by
  revert i; decide

theorem msOfT304_le (i : Fin 8) : msOfT304 i ≤ 10000 := by
  revert i; decide

theorem msOfT380_le (i : Fin 8) : msOfT380 i ≤ 43200000 := by
  revert i; decide

theorem msOfWaitTime_le (i : Fin 16) : msOfWaitTime i ≤ 16000 := by
  revert i; decide

/-- Every value in the tables is positive except `t310 = ms0`, which the
framework handles as "expires at the next tick" (`docs/LTS.md`). -/
theorem msOfT300_pos (i : Fin 8) : 0 < msOfT300 i := by
  revert i; decide

/-- A timer command is admissible when it starts a timer with a value its ASN.1
table allows (at most `maxMs`), or stops a timer. -/
def cmdBounded : TimerCmd T → Prop
  | .start t v => v ≤ maxMs t
  | .stop _ => True

end FiveGLean.TS38331
