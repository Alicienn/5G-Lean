/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Tactic.IntervalCases

/-!
# TS 36.211: UE-specific reference signals of the PDSCH (clause 6.10.3.2)

Positions of the reference symbols within a resource block, the sequence element and the cover
value of each. Cell-specific reference signals are at symbols 0, 1 and 4 of a slot with the normal
cyclic prefix and 0, 1 and 3 with the extended one.
-/

namespace FiveGLean.TS36211.UeRs

open FiveGLean.Spec

/-! ## Antenna port 5 -/

/-- Symbol of `l'` with the normal cyclic prefix: `l'` is `0, 1` in even slots and `2, 3` in odd
ones. -/
def symbol5 : Nat → Nat
  | 0 => 3
  | 1 => 6
  | 2 => 2
  | _ => 5

/-- Subcarrier in the resource block of the `j`-th reference symbol of port 5 in symbol `l`,
`j = 0, 1, 2`: `4 m' + v_shift` or `4 m' + (2 + v_shift) mod 4`, modulo 12, with
`v_shift = N_ID^cell mod 3`. -/
@[req "REQ-36211-6.10.3.2-001"]
def subcarrier5 (cell l j : Nat) : Nat :=
  (if l = 2 ∨ l = 3 then 4 * j + cell % 3 else 4 * j + (2 + cell % 3) % 4) % 12

/-- With the extended cyclic prefix: `l' = 0` in even slots and `1, 2` in odd ones. -/
def symbol5Ext (l' : Nat) : Nat := if l' = 1 then 1 else 4

/-- Subcarrier of the `j`-th reference symbol of port 5, `j = 0 .. 3`, with the extended cyclic
prefix. -/
def subcarrier5Ext (cell l j : Nat) : Nat :=
  if l = 4 then 3 * j + cell % 3 else 3 * j + (2 + cell % 3) % 3

/-- Sequence index with `N` assigned resource blocks, `perRb` reference symbols per resource
block and symbol (3 or 4): `m' = perRb n + j` counts the reference symbols of one symbol in
increasing order of the assigned resource blocks `n`. -/
@[req "REQ-36211-6.10.3.2-002"]
def index5 (perRb nPdsch l' n j : Nat) : Nat := perRb * l' * nPdsch + (perRb * n + j)

/-- Each reference symbol of a slot pair gets its own sequence element. -/
theorem index5_injective {perRb nPdsch l1 n1 j1 l2 n2 j2 : Nat} (hn1 : n1 < nPdsch)
    (hn2 : n2 < nPdsch) (hj1 : j1 < perRb) (hj2 : j2 < perRb)
    (h : index5 perRb nPdsch l1 n1 j1 = index5 perRb nPdsch l2 n2 j2) :
    l1 = l2 ∧ n1 = n2 ∧ j1 = j2 := by
  have lt : ∀ n j, n < nPdsch → j < perRb → perRb * n + j < perRb * nPdsch := by
    intro n j hn hj
    have := Nat.mul_le_mul_left perRb (show n + 1 ≤ nPdsch by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have shape : ∀ l n j, index5 perRb nPdsch l n j = (perRb * n + j) + (perRb * nPdsch) * l := by
    intro l n j
    unfold index5
    rw [Nat.mul_right_comm, Nat.add_comm]
  rw [shape, shape] at h
  have hpos : 0 < perRb * nPdsch := by
    have := lt n1 j1 hn1 hj1
    omega
  have e1 := congrArg (· % (perRb * nPdsch)) h
  have e2 := congrArg (· / (perRb * nPdsch)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt _ _ hn1 hj1),
    Nat.mod_eq_of_lt (lt _ _ hn2 hj2)] at e1
  simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (lt _ _ hn1 hj1),
    Nat.div_eq_of_lt (lt _ _ hn2 hj2), Nat.zero_add] at e2
  refine ⟨e2, ?_⟩
  have e3 := congrArg (· / perRb) e1
  have e4 := congrArg (· % perRb) e1
  have hp : 0 < perRb := by omega
  simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2,
    Nat.add_zero] at e3
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at e4
  exact ⟨e3, e4⟩

/-- Port 5 never meets the cell-specific reference signals with the normal cyclic prefix: it uses
other symbols. -/
theorem port5_not_crs_symbol : ∀ l' < 4, symbol5 l' ∉ [0, 1, 4] := by decide

/-- With the extended cyclic prefix port 5 shares symbol 1 with ports 2 and 3, on other
subcarriers: the cell-specific reference signals are on the subcarriers congruent to the cell
identity modulo 3. -/
theorem port5Ext_no_crs (cell j : Nat) :
    subcarrier5Ext cell (symbol5Ext 1) j % 3 ≠ cell % 3 := by
  simp only [symbol5Ext, ite_true, subcarrier5Ext, ite_false,
    OfNat.one_ne_ofNat]
  omega

/-! ## Antenna ports 7 to 14, normal cyclic prefix -/

/-- The two groups of ports that share their resource elements. -/
def groupA : List Nat := [7, 8, 11, 13]

def groupB : List Nat := [9, 10, 12, 14]

/-- `k'`: 1 for ports 7, 8, 11 and 13, 0 for ports 9, 10, 12 and 14. -/
def kPrime (p : Nat) : Nat := if p ∈ groupA then 1 else 0

/-- Subcarrier in the resource block of the `j`-th reference symbol, `j = 0, 1, 2`:
`5 j + k'`. -/
@[req "REQ-36211-6.10.3.2-003"]
def subcarrier (p j : Nat) : Nat := 5 * j + kPrime p

/-- The kind of subframe for the symbols of the reference signals: special subframe
configurations 3, 4, 8, 9 and 10, configurations 1, 2, 6 and 7, or not special. -/
inductive Kind
  | special34
  | special12
  | normal
  deriving DecidableEq, Repr

/-- The values of `l'` in a slot of the given parity. -/
def lPrimes (k : Kind) (ns : Nat) : List Nat :=
  if ns % 2 = 0 then (if k = .special12 then [0, 1, 2, 3] else [0, 1])
  else (if k = .special12 then [] else [2, 3])

/-- The symbol of `l'`. -/
def symbol (k : Kind) (l' : Nat) : Nat :=
  match k with
  | .special34 => l' % 2 + 2
  | .special12 => l' % 2 + 2 + 3 * (l' / 2)
  | .normal => l' % 2 + 5

/-- No reference symbol of ports 7 to 14 is on a symbol of the cell-specific reference
signals. -/
theorem symbol_no_crs (k : Kind) (ns : Nat) : ∀ l' ∈ lPrimes k ns, symbol k l' ∉ [0, 1, 4] := by
  intro l' hl
  have : l' < 4 := by
    unfold lPrimes at hl
    split at hl <;> split at hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      omega
  unfold lPrimes at hl
  interval_cases l' <;> cases k <;> simp_all [symbol]

/-- The two groups of ports never share a resource element. -/
theorem groups_disjoint (p q j j' : Nat) (hp : p ∈ groupA) (hq : q ∈ groupB) :
    subcarrier p j ≠ subcarrier q j' := by
  have hq' : q ∉ groupA := by
    simp only [groupA, groupB, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    omega
  simp only [subcarrier, kPrime, hp, hq', ite_true, ite_false]
  omega

/-- Elements of one group are not used by the reference signals of the other group, nor by the
PDSCH (see `TS36211.Pdsch.status_excluded`). -/
@[req "REQ-36211-6.10.3.2-004"]
def reservedBy (ports : List Nat) (j k : Nat) : Bool := ports.any fun p => subcarrier p j == k

theorem reserved_groups_disjoint (j j' k : Nat) (h : reservedBy groupA j k = true) :
    reservedBy groupB j' k = false := by
  simp only [reservedBy, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨p, hp, hk⟩ := h
  simp only [reservedBy, List.any_eq_false, beq_iff_eq]
  intro q hq
  exact fun h => groups_disjoint p q j j' hp hq (hk.trans h.symm)

/-- Table 6.10.3.2-1: the cover sequence `wbar_p` of port `p`. -/
def wBar : Nat → List Int
  | 7 => [1, 1, 1, 1]
  | 8 => [1, -1, 1, -1]
  | 9 => [1, 1, 1, 1]
  | 10 => [1, -1, 1, -1]
  | 11 => [1, 1, -1, -1]
  | 12 => [-1, -1, 1, 1]
  | 13 => [1, -1, -1, 1]
  | 14 => [-1, 1, 1, -1]
  | _ => []

/-- The cover value of port `p` at `l'` for the `j`-th symbol of resource block `n`: `wbar_p(l')`,
read backwards when `j + n` is odd. -/
def cover (p l' n j : Nat) : Int :=
  (wBar p).getD (if (j + n) % 2 = 0 then l' else 3 - l') 0

private def inner (a b : List Int) : Int := (List.zipWith (· * ·) a b).sum

/-- The covers of the ports that share resource elements are orthogonal, whether read forwards or
backwards. -/
theorem covers_orthogonal (rev : Bool) (g : List Nat) (hg : g = groupA ∨ g = groupB) :
    ∀ p ∈ g, ∀ q ∈ g,
      inner (if rev then (wBar p).reverse else wBar p)
        (if rev then (wBar q).reverse else wBar q) = if p = q then 4 else 0 := by
  rcases hg with rfl | rfl <;> cases rev <;> decide

/-- Table 6.10.3.2-2: the cover of length 2 of the extended cyclic prefix and of slot and subslot
PDSCH. -/
def wBarShort : Nat → List Int
  | 7 => [1, 1]
  | 8 => [-1, 1]
  | 9 => [1, 1]
  | 10 => [-1, 1]
  | _ => []

theorem shortCovers_orthogonal :
    inner (wBarShort 7) (wBarShort 8) = 0 ∧ inner (wBarShort 9) (wBarShort 10) = 0 := by
  decide

/-! ## Extended cyclic prefix -/

/-- Subcarrier of the `j`-th reference symbol, `j = 0 .. 3`, of ports 7 and 8: `3 j + 1` in even
slots and `3 j + 2` in odd ones. -/
def subcarrierExt (ns j : Nat) : Nat := 3 * j + (if ns % 2 = 0 then 1 else 2)

/-- Symbols 4 and 5, none of which has cell-specific reference signals. -/
def symbolExt (l' : Nat) : Nat := l' % 2 + 4

theorem symbolExt_no_crs (l' : Nat) : symbolExt l' ∉ [0, 1, 3] := by
  unfold symbolExt
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-! ## Slot-PDSCH -/

/-- Subcarriers of the reference symbols of a slot PDSCH in a normal subframe, for ports 7 and 8
(`groupA`) or 9 and 10, per cell-specific shift modulo 3. -/
def slotSubcarriers (portsA : Bool) (vShift : Nat) : List Nat :=
  match portsA, vShift % 3 with
  | true, 0 => [2, 7, 11]
  | true, 1 => [2, 6, 11]
  | true, _ => [1, 6, 10]
  | false, 0 => [1, 5, 10]
  | false, 1 => [0, 5, 9]
  | false, _ => [0, 4, 9]

/-- In a normal subframe the slot PDSCH reference signals avoid the subcarriers of the
cell-specific ones, whatever the shift: they can share symbol 4. -/
theorem slot_no_crs (portsA : Bool) (vShift : Nat) :
    ∀ k ∈ slotSubcarriers portsA vShift, k % 3 ≠ vShift % 3 := by
  have h : ∀ v < 3, ∀ a : Bool, ∀ k ∈ slotSubcarriers a v, k % 3 ≠ v := by decide
  intro k hk
  have e : slotSubcarriers portsA vShift = slotSubcarriers portsA (vShift % 3) := by
    simp only [slotSubcarriers, Nat.mod_mod]
  rw [e] at hk
  exact h _ (Nat.mod_lt _ (by decide)) portsA k hk

/-- The two port groups of a slot PDSCH use different subcarriers. -/
theorem slot_groups_disjoint (vShift : Nat) :
    ∀ k ∈ slotSubcarriers true vShift, k ∉ slotSubcarriers false vShift := by
  have h : ∀ v < 3, ∀ k ∈ slotSubcarriers true v, k ∉ slotSubcarriers false v := by decide
  have e : ∀ a, slotSubcarriers a vShift = slotSubcarriers a (vShift % 3) := by
    intro a
    simp only [slotSubcarriers, Nat.mod_mod]
  rw [e, e]
  exact h _ (Nat.mod_lt _ (by decide))

/-- The baseline pattern of a slot PDSCH, used in MBSFN subframes: symbols `l_0 + l'` with
`l_0 = 3` in even slots and 2 in odd ones. -/
def slotBaseSymbol (ns l' : Nat) : Nat := (if ns % 2 = 0 then 3 else 2) + l'

end FiveGLean.TS36211.UeRs
