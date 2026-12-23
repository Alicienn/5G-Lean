/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 38.104: rows of the demodulation performance tables

Used by the generated data of clauses 8 and 11.
-/

namespace FiveGLean.TS38104.Perf

/-- One required SNR of a performance table. -/
structure PerfRow where
  /-- Number of transmit antennas. -/
  tx : Nat
  /-- Number of receive antennas (clause 8) or demodulation branches (clause 11). -/
  rx : Nat
  /-- Channel bandwidth in MHz, or 0 when the table does not state it. -/
  bwMHz : Nat
  /-- Subcarrier spacing in Hz. -/
  scsHz : Nat
  /-- Propagation condition and correlation matrix (Annex G). -/
  channel : String
  /-- Fixed reference channel (Annex A), empty when the table names none. -/
  frc : String
  /-- Other test conditions, written `name=value`. -/
  other : List String
  /-- Fraction of maximum throughput or target BLER printed in the table, in parts per million. -/
  targetPpm : Option Nat
  /-- Required SNR in tenths of a dB. -/
  snrDdB : Int
  deriving DecidableEq, Repr

/-- A printed table: its number within the clause and its rows. -/
structure PerfTable where
  /-- Last part of the table number. -/
  number : Nat
  /-- One row per required SNR. -/
  rows : List PerfRow
  deriving Repr

end FiveGLean.TS38104.Perf
