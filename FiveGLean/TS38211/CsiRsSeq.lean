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
port numbering of aggregated resources. Tables 7.4.1.5.3-1 to -5 are not encoded here.
-/

namespace FiveGLean.TS38211.CsiRsSeq

open FiveGLean.TS38211

/-- `c_init = (2^10 (N_symb^slot n_s + l + 1)(2 n_ID + 1) + n_ID) mod 2^31`. -/
@[req "REQ-38211-7.4.1.5.2-005"]
def cinit (nSymbSlot ns l nId : Nat) : Nat :=
  (2 ^ 10 * (nSymbSlot * ns + l + 1) * (2 * nId + 1) + nId) % 2 ^ 31

theorem cinit_lt (a b c d : Nat) : cinit a b c d < 2 ^ 31 := Nat.mod_lt _ (by decide)

/-- `1 - 2 c` for a bit `c` (taken modulo 2). -/
def sgn (x : Nat) : Int := 1 - 2 * ((x % 2 : Nat) : Int)

theorem sgn_sq (x : Nat) : sgn x * sgn x = 1 := by
  unfold sgn
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-- `r(m)` times `√2`, as `(re, im)` with entries `±1`. -/
@[req "REQ-38211-7.4.1.5.2-001"]
def seqPair (c : List Nat) (m : Nat) : Int × Int :=
  (sgn (c.getD (2 * m) 0), sgn (c.getD (2 * m + 1) 0))

theorem seqPair_unit (c : List Nat) (m : Nat) :
    (seqPair c m).1 * (seqPair c m).1 = 1 ∧ (seqPair c m).2 * (seqPair c m).2 = 1 :=
  ⟨sgn_sq _, sgn_sq _⟩

/-- `α = ρ` for one port, `2ρ` otherwise. -/
def alpha (rho n : Nat) : Nat := if n = 1 then rho else 2 * rho

/-- `m' = ⌊n α⌋ + k' + ⌊k̄ ρ / N_sc^RB⌋`, with `ρ` an exact natural density
(`ρ = 1/2` is not covered here: use `rho2 = 2ρ` in the caller; the density 0.5 case needs the table). -/
def mPrime (nAlpha kp kBar rho : Nat) : Nat := nAlpha + kp + kBar * rho / 12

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

end FiveGLean.TS38211.CsiRsSeq
