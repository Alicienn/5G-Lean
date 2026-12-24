/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.Sequences

/-!
# TS 38.211 CSI-RS sequence, resource element and port mapping (clause 7.4.1.5)

Transcribed from the converted text, which carries these equations: `c_init`, the sequence
`r(m)` (as integer pairs `(1 - 2c(2m), 1 - 2c(2m+1))` with a common factor `1/√2`), the index
`m' = ⌊nα⌋ + k' + ⌊k̄ρ/N_sc^RB⌋`, `k = n N_sc^RB + k̄ + k'`, `l = l̄ + l'`, `α`, and the
port numbering of aggregated resources. Tables 7.4.1.5.3-1 to -5 are encoded in `CsiRsTable`
and `CsiRsWeights`.
-/

namespace FiveGLean.TS38211.CsiRsSeq

open FiveGLean.TS38211

/-- `c_init = (2^10 (N_symb^slot n_s + l + 1)(2 n_ID + 1) + n_ID) mod 2^31`. -/
@[req "REQ-38211-7.4.1.5.2-005"]
def cinit (nSymbSlot ns l nId : Nat) : Nat :=
  (2 ^ 10 * (nSymbSlot * ns + l + 1) * (2 * nId + 1) + nId) % 2 ^ 31

theorem cinit_lt (a b c d : Nat) : cinit a b c d < 2 ^ 31 := Nat.mod_lt _ (by decide)

/-- The reference-signal sequence `r(m) = 1/√2 (1 - 2c(2m)) + j 1/√2 (1 - 2c(2m + 1))`, as
the QPSK point. -/
@[req "REQ-38211-7.4.1.5.2-001"]
def seqPoint (c : List Nat) (m : Nat) : Modulation.Pt :=
  Modulation.qpsk (c.getD (2 * m) 0 % 2) (c.getD (2 * m + 1) 0 % 2)

theorem seqPoint_unit (c : List Nat) (m : Nat) :
    (seqPoint c m).re * (seqPoint c m).re = 1 ∧ (seqPoint c m).im * (seqPoint c m).im = 1 := by
  have h : ∀ x : Nat, Modulation.sgn (x % 2) * Modulation.sgn (x % 2) = 1 := fun x => by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Modulation.sgn, h]
  exact ⟨h _, h _⟩

/-- `2α`, where `α = ρ` for one port and `2ρ` otherwise. The density `ρ` is given in halves
(`rho2 = 2ρ`: 1, 2 or 6), because `ρ = 0.5` is a value of the specification. -/
def alpha2 (rho2 ports : Nat) : Nat := if ports = 1 then rho2 else 2 * rho2

/-- `m' = ⌊n α⌋ + k' + ⌊k̄ ρ / N_sc^RB⌋` for the resource block `n`, computed from `2α` and
`2ρ`. -/
def mPrime (n kp kBar rho2 ports : Nat) : Nat :=
  n * alpha2 rho2 ports / 2 + kp + kBar * rho2 / 24

/-- `k = n N_sc^RB + k̄ + k'`. -/
def subcarrier (n kBar kp : Nat) : Nat := n * 12 + kBar + kp

/-- Ports of one resource number `3000 + p'`. `p'` for `N_tot ≤ 32` is `p̃`; for aggregated
resources `method1` and `method2` as in the text. `N` ports per resource, `K` resources. -/
def portMethod1 (n k q pt : Nat) : Nat :=
  if pt < n / 2 then pt + q * n / 2 else pt + (k + q - 1) * n / 2

def portMethod2 (n2 k q pt : Nat) : Nat :=
  n2 * (pt / (n2 / k)) + q * (n2 / k) + pt % (n2 / k)

/-- Method 1 with `N = 8`, `K = 4`: the 32 ports `(q, p̃)` map injectively onto `0..31`. -/
theorem method1_inj_8_4 :
    ((List.range 4).flatMap fun q => (List.range 8).map fun pt => portMethod1 8 4 q pt).Nodup := by
  decide

theorem method1_range_8_4 :
    ((List.range 4).flatMap fun q => (List.range 8).map fun pt => portMethod1 8 4 q pt).all
      (· < 32) = true := by decide

/-- Density 0.5 with one port: two resource blocks share one sequence index step. -/
example : (List.range 4).map (fun n => mPrime n 0 0 1 1) = [0, 0, 1, 1] := by decide

/-- Density 3 with one port, as for a tracking reference signal. -/
example : mPrime 2 1 4 6 1 = 8 := by decide

end FiveGLean.TS38211.CsiRsSeq
