/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Types of the maximum power reduction tables (clause 6.2.2)
-/

namespace FiveGLean.TS38101

/-- Uplink waveform: transform precoded or not. -/
inductive Waveform
  | dftS
  | cp
  deriving DecidableEq, Repr, Inhabited

/-- Uplink modulation; the two pi/2 BPSK variants differ by their DM-RS. -/
inductive Modulation
  | pi2BpskRel15Dmrs
  | pi2BpskPi2Dmrs
  | qpsk
  | qam16
  | qam64
  | qam256
  deriving DecidableEq, Repr, Inhabited

/-- Region of an uplink resource block allocation. -/
inductive Region
  | edge
  | outer
  | inner
  deriving DecidableEq, Repr, Inhabited

/-- One row of an MPR table: the allowed MPR per region. `edge = none` means
that the table gives a formula instead of a number. `notes` lists the table
notes attached to the row. -/
structure MprRow where
  waveform : Waveform
  modulation : Modulation
  notes : List Nat
  edge : Option Db
  outer : Option Db
  inner : Option Db
  deriving DecidableEq, Repr, Inhabited

/-- One row of Table 6.2.2-3 (∆MPR for large relative channel bandwidths). -/
structure DeltaMprRow where
  bands : List Nat
  classes : List PowerClass
  bandwidthsMHz : List Nat
  delta : Db
  deriving DecidableEq, Repr, Inhabited

/-- The value of a row for a region. -/
def MprRow.value (r : MprRow) : Region → Option Db
  | .edge => r.edge
  | .outer => r.outer
  | .inner => r.inner

end FiveGLean.TS38101
