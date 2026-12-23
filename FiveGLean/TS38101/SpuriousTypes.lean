/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Types of the additional spurious emission tables
-/

namespace FiveGLean.TS38101

/-- One row of an additional spurious emission table. Frequencies are in kHz,
levels in tenths of dBm. -/
structure SpuriousRow where
  /-- Channel bandwidths (MHz) the row applies to; empty means all. -/
  bandwidths : List Nat := []
  lo : Nat
  /-- `true` for `lo < f`, `false` for `lo ≤ f`. -/
  loStrict : Bool := false
  /-- `none` is the fifth harmonic of the upper edge of the uplink band. -/
  hi : Option Nat
  hiStrict : Bool := false
  /-- The limit at `lo`. -/
  limit : Int
  /-- Slope of the limit in dB per MHz, `slopeNum / slopeDen`. -/
  slopeNum : Nat := 0
  slopeDen : Nat := 1
  /-- Measurement bandwidth in Hz; `0` means 1 % of the channel bandwidth. -/
  mbwHz : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An additional spurious emission requirement, signalled by one of the
network signalling values `ns`. -/
structure NsSpurious where
  ns : List String
  rows : List SpuriousRow
  deriving Repr, Inhabited

end FiveGLean.TS38101
