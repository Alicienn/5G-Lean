/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 PT-RS time and frequency positions for PDSCH (clause 7.4.1.2.2)

The time index procedure (steps 1 to 5) is transcribed from the converted text. The
subcarrier formula is lost in the conversion (AMB-3854): it is
`k = k_ref^RE + (i K_PT-RS + k_ref^RB) N_sc^RB` with `k_ref^RB = n_RNTI mod K_PT-RS` when
`N_RB mod K_PT-RS = 0` and `n_RNTI mod (N_RB mod K_PT-RS)` otherwise; it is written from
the specification and listed in `docs/FROM_MEMORY.md`.
-/

namespace FiveGLean.TS38211.Ptrs

/-- One run of steps 2 to 5. `len` is the PDSCH allocation length, `L` is `L_PT-RS`,
`dmrs` the DM-RS symbols relative to the allocation start. State: `i`, `lref`, results. -/
@[req "REQ-38211-7.4.1.2.2-008" "REQ-38211-7.4.1.2.2-012"]
def times (len L : Nat) (dmrs : List Nat) : List Nat :=
  let rec go : Nat → Nat → Nat → List Nat → List Nat
    | 0, _, _, acc => acc.reverse
    | fuel + 1, i, lref, acc =>
      let lo := if i = 0 then lref else lref + (i - 1) * L + 1
      let hi := lref + i * L
      let hits := dmrs.filter fun s => lo ≤ s ∧ s ≤ hi
      if hits ≠ [] then
        let lref' := hits.foldl max 0
        if lref' + L < len then go fuel 1 lref' acc else acc.reverse
      else if hi < len then
        let acc' := hi :: acc
        if lref + (i + 1) * L < len then go fuel (i + 1) lref acc' else acc'.reverse
      else acc.reverse
  go (len + 2) 0 0 []

/-- Without DM-RS inside the allocation, the PT-RS symbols are `L, 2L, ...`. -/
example : times 14 4 [] = [0, 4, 8, 12] := by decide
example : times 14 2 [0] = [2, 4, 6, 8, 10, 12] := by decide

/-- Every PT-RS symbol lies inside the allocation, and none is a DM-RS symbol, over all
allocations of up to 14 symbols, the three `L_PT-RS` values and a single front-loaded
DM-RS symbol. -/
theorem times_valid : ∀ len ∈ List.range 15, ∀ L ∈ [1, 2, 4], ∀ d ∈ List.range 14,
    (times len L [d]).all (fun t => t < len ∧ t ≠ d) = true := by decide

/-- `k_ref^RB` (`n_RNTI` selects the RB offset of the PT-RS comb). -/
@[req "REQ-38211-7.4.1.2.2-025" "REQ-38211-7.4.1.2.2-026" "REQ-38211-7.4.1.2.2-027"]
def kRefRb (nRnti nRb K : Nat) : Nat :=
  if nRb % K = 0 then nRnti % K else nRnti % (nRb % K)

theorem kRefRb_lt (nRnti nRb K : Nat) (hK : 0 < K) : kRefRb nRnti nRb K < K := by
  unfold kRefRb
  split
  · exact Nat.mod_lt _ hK
  · rename_i h
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (fun e => h (by simp [e])))) (Nat.mod_lt _ hK)

/-- Subcarrier of the `i`-th PT-RS in the scheduled RB numbering. -/
@[req "REQ-38211-7.4.1.2.2-020"]
def subcarrier (kRefRe i K kRb : Nat) : Nat := kRefRe + (i * K + kRb) * 12

end FiveGLean.TS38211.Ptrs
