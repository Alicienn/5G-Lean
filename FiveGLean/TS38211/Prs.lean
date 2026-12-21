/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.CsiRsSeq

/-!
# TS 38.211 downlink PRS sequence and mapping (clauses 7.4.1.7.2 and 7.4.1.7.3)

Transcribed from the converted text: the `c_init` equation, the allowed `(L_PRS, K_comb)`
combinations, the frequency offset table `k'` (Table 7.4.1.7.3-1) and the subcarrier
`k = m K_comb + ((k_offset + k') mod K_comb)`.
-/

namespace FiveGLean.TS38211.Prs

/-- `c_init` of the downlink PRS sequence (`nIdSeq ∈ 0..4095`). -/
@[req "REQ-38211-7.4.1.7.2-005"]
def cinit (nSymbSlot ns l nIdSeq : Nat) : Nat :=
  (2 ^ 22 * (nIdSeq / 1024) + 2 ^ 10 * (nSymbSlot * ns + l + 1) * (2 * (nIdSeq % 1024) + 1)
    + nIdSeq % 1024) % 2 ^ 31

theorem cinit_lt (a b c d : Nat) : cinit a b c d < 2 ^ 31 := Nat.mod_lt _ (by decide)

/-- Allowed `(L_PRS, K_comb)` combinations. -/
def validCombo (l k : Nat) : Bool :=
  [(1, 2), (2, 2), (4, 2), (6, 2), (12, 2), (1, 4), (4, 4), (12, 4), (1, 6), (6, 6), (12, 6),
    (1, 12), (12, 12)].contains (l, k)

/-- Table 7.4.1.7.3-1: `k'` as a function of the comb size and `l - l_start` (mod 12 row). -/
def kPrime (kcomb s : Nat) : Nat :=
  let row : List Nat :=
    match kcomb with
    | 2 => [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
    | 4 => [0, 2, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3]
    | 6 => [0, 3, 1, 4, 2, 5, 0, 3, 1, 4, 2, 5]
    | 12 => [0, 6, 3, 9, 1, 7, 4, 10, 2, 8, 5, 11]
    | _ => []
  row.getD s 0

/-- Subcarrier of the `m`-th PRS RE in symbol `s = l - l_start`. -/
@[req "REQ-38211-7.4.1.7.3-004"]
def subcarrier (kcomb koff m s : Nat) : Nat := m * kcomb + (koff + kPrime kcomb s) % kcomb

theorem subcarrier_mod (kcomb koff m s : Nat) :
    subcarrier kcomb koff m s % kcomb = (koff + kPrime kcomb s) % kcomb := by
  unfold subcarrier
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_mod _ _

/-- With `L_PRS = K_comb`, the 12-symbol rows are permutations: over `K_comb` symbols every
residue modulo `K_comb` is visited once (staggered comb covers all subcarriers). -/
theorem staggered_covers : ∀ k ∈ [2, 4, 6, 12], ∀ koff ∈ List.range k,
    ((List.range k).map fun s => (koff + kPrime k s) % k).foldl (fun m x => m ||| (1 <<< x)) 0
      = 2 ^ k - 1 := by decide

end FiveGLean.TS38211.Prs
