/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Types of the UL MIMO test configuration tables
-/

namespace FiveGLean.TS38101

/-- A codebook based uplink configuration scheduled by DCI format 0_1. -/
structure CodebookConfig where
  layers : Nat
  tpmi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Uplink full power transmission modes (ULFPTx). -/
inductive FullPowerMode
  | mode1
  | mode2
  | fullPower
  deriving DecidableEq, Repr, Inhabited

/-- One PUSCH configuration for ULFPTx: the mode, whether DFT-s-OFDM is tested
besides CP-OFDM, the layers, the Tx ports and the alternative TPMI index sets. -/
structure FullPowerConfig where
  mode : FullPowerMode
  dftS : Bool
  layers : Nat
  ports : Nat
  tpmiChoices : List (List Nat)
  deriving DecidableEq, Repr, Inhabited

end FiveGLean.TS38101
