/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 38.104: types of the tabulated data

Frequencies are in kHz unless a name says otherwise.
-/

namespace FiveGLean.TS38104

/-- Duplex mode of an operating band: frequency division, time division, supplementary
downlink or supplementary uplink. -/
inductive Duplex where
  | fdd | tdd | sdl | sul
  deriving DecidableEq, Repr

/-- A tabulated range `First – <Step> – Last` of channel or synchronisation numbers. -/
structure NRange where
  /-- First number of the range. -/
  first : Nat
  /-- Step between two applicable numbers. -/
  step : Nat
  /-- Last number of the range. -/
  last : Nat
  deriving DecidableEq, Repr

/-- `n` is one of the numbers designated by the range. -/
def NRange.Mem (r : NRange) (n : Nat) : Prop :=
  r.first ≤ n ∧ n ≤ r.last ∧ (n - r.first) % r.step = 0

instance (r : NRange) (n : Nat) : Decidable (r.Mem n) := by
  unfold NRange.Mem; infer_instance

/-- An operating band; `ul` and `dl` are `[low, high]` in kHz, `none` when not applicable. -/
structure OpBand where
  /-- Band number `n`. -/
  num : Nat
  /-- Uplink operating band (BS receive). -/
  ul : Option (Nat × Nat)
  /-- Downlink operating band (BS transmit). -/
  dl : Option (Nat × Nat)
  /-- Duplex mode. -/
  duplex : Duplex
  deriving DecidableEq, Repr

/-- A row of the applicable NR-ARFCN tables. -/
structure RasterEntry where
  /-- Band number. -/
  band : Nat
  /-- Channel raster `ΔF_Raster` in kHz. -/
  deltaKHz : Nat
  /-- Uplink NR-ARFCN range. -/
  ul : Option NRange
  /-- Downlink NR-ARFCN range. -/
  dl : Option NRange
  deriving DecidableEq, Repr

/-- A row of the applicable SS raster tables. -/
structure SyncEntry where
  /-- Band number. -/
  band : Nat
  /-- SS block subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- GSCN range. -/
  gscn : NRange
  deriving DecidableEq, Repr

/-- The BS channel bandwidths (MHz) of one band and subcarrier spacing. -/
structure BwEntry where
  /-- Band number. -/
  band : Nat
  /-- Subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- Supported BS channel bandwidths in MHz. -/
  bws : List Nat
  deriving DecidableEq, Repr

/-- One cell of a table indexed by subcarrier spacing and channel bandwidth. -/
structure BwValue where
  /-- Subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- BS channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- The cell: a number of resource blocks, or a width in Hz. -/
  value : Nat
  deriving DecidableEq, Repr

/-- The value of a table at one subcarrier spacing and bandwidth. -/
def lookup (t : List BwValue) (scsKHz bwMHz : Nat) : Option Nat :=
  (t.find? fun c => c.scsKHz = scsKHz ∧ c.bwMHz = bwMHz).map (·.value)

/-- One row of an EVM window length table (clause B.5.2 or C.5.2). -/
structure EvmWindow where
  /-- Frequency range: 1 (annex B) or 2 (annex C). -/
  fr : Nat
  /-- Subcarrier spacing in kHz. -/
  scsKHz : Nat
  /-- Extended cyclic prefix. -/
  extendedCp : Bool
  /-- Channel bandwidth in MHz. -/
  bwMHz : Nat
  /-- FFT size. -/
  fft : Nat
  /-- Cyclic prefix length in FFT samples (of the shorter CP when it varies). -/
  cp : Nat
  /-- EVM window length `W` in FFT samples. -/
  w : Nat
  /-- Printed ratio of `W` to the CP length, in tenths of a percent (informative). -/
  ratioPermille : Nat
  /-- Some value of the row is in square brackets in the specification. -/
  bracketed : Bool
  deriving DecidableEq, Repr

end FiveGLean.TS38104
