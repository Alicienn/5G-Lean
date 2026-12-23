/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Frame

/-!
# TS 38.211 clause 5.3.1: OFDM symbol positions

Discrete symbol timing of the OFDM baseband signal, in units of `T_c`:
`N_u^μ = 2048 κ 2^{-μ}`, `N_{CP,l}^μ` (normal and extended) and the start
`N_start^{μ,l}` of symbol `l` of a subframe. The equations were checked against the
rendered specification (AMB-3850).
-/

namespace FiveGLean.TS38211.Ofdm

open Frame

/-- `N_u^μ = 2048 · κ · 2^{-μ}` in `T_c`. -/
def nU (μ : Nat) : Nat := 2048 * kappa / 2 ^ μ

/-- Cyclic prefix length `N_{CP,l}^μ` in `T_c` for symbol `l` of a subframe:
normal `144 κ 2^{-μ}` (plus `16 κ` for `l = 0` and `l = 7 · 2^μ`),
extended `512 κ 2^{-μ}`. -/
@[req "REQ-38211-5.3.1-011" "REQ-38211-5.3.1-012" "REQ-38211-5.3.1-013"]
def nCp (μ : Nat) (cp : Cp) (l : Nat) : Nat :=
  match cp with
  | .extended => 512 * kappa / 2 ^ μ
  | .normal => 144 * kappa / 2 ^ μ + (if l = 0 ∨ l = 7 * 2 ^ μ then 16 * kappa else 0)

/-- Length of OFDM symbol `l` including its cyclic prefix. -/
def symLen (μ : Nat) (cp : Cp) (l : Nat) : Nat := nU μ + nCp μ cp l

/-- Number of OFDM symbols in a subframe. -/
def symsPerSubframe (μ : Nat) (cp : Cp) : Nat := symbolsPerSlot cp * 2 ^ μ

/-- Start of the OFDM symbol `l` in a subframe: `N_start^{μ,0} = 0`,
`N_start^{μ,l} = N_start^{μ,l-1} + (N_u^μ + N_{CP,l-1}^μ)`. -/
@[req "REQ-38211-5.3.1-020"]
def nStart (μ : Nat) (cp : Cp) : Nat → Nat
  | 0 => 0
  | l + 1 => nStart μ cp l + symLen μ cp l

/-- The symbols of a subframe tile exactly 1 ms (`N_start` of the end of the subframe). -/
theorem subframe_tiled : ∀ μ, μ ≤ 6 → nStart μ .normal (symsPerSubframe μ .normal) = tcPerSubframe := by
  decide +kernel

theorem subframe_tiled_ext : nStart 2 .extended (symsPerSubframe 2 .extended) = tcPerSubframe := by
  decide +kernel

/-- Symbols are strictly increasing in time. -/
theorem nStart_succ_gt (μ : Nat) (cp : Cp) (l : Nat) (h : 0 < nU μ) :
    nStart μ cp l < nStart μ cp (l + 1) := by
  simp only [nStart, symLen]; omega

/-- The first and the middle symbol of a normal-CP subframe carry the longer cyclic prefix. -/
theorem long_cp_symbols : ∀ μ, μ ≤ 6 →
    nCp μ .normal 0 = nCp μ .normal (7 * 2 ^ μ) ∧ nCp μ .normal 0 > nCp μ .normal 1 := by
  decide

/-- At `μ = 0` the cyclic prefix of symbol 0 is `160 κ`, as in LTE (`144 κ + 16 κ`). -/
example : nCp 0 .normal 0 = 160 * 64 := by decide
example : nCp 0 .normal 1 = 144 * 64 := by decide
example : nU 0 = 131072 := by decide
example : nStart 0 .normal 1 = 2208 * 64 := by decide

end FiveGLean.TS38211.Ofdm
