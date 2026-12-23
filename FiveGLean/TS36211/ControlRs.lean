/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.UeRs
import FiveGLean.TS36211.Epdcch

/-!
# TS 36.211: demodulation reference signals of EPDCCH, MPDCCH and SPDCCH (clause 6.10.3A)

Positions, sequence indices and covers. The sequence initialisation is
`Scrambling.controlDmrsCinit`.
-/

namespace FiveGLean.TS36211.ControlRs

open FiveGLean.Spec

/-- One reference element: subcarrier and symbol in the slot `ns` of the resource block, the sign
of the cover and the index `m` of the sequence `r(m)`. -/
structure Re where
  k : Nat
  ns : Nat
  l : Nat
  sign : Int
  index : Nat
  deriving DecidableEq, Repr

/-! ## EPDCCH and MPDCCH, normal cyclic prefix -/

/-- The element of `(l', m')` of port `p` in resource block `n` of a slot of parity `ns`. -/
def normalRe (kind : UeRs.Kind) (nRbMax p n ns l' m' : Nat) : Re :=
  { k := UeRs.subcarrier (p - 100) m'
    ns := ns
    l := UeRs.symbol kind l'
    sign := UeRs.cover (p - 100) l' n m'
    index := 3 * l' * nRbMax + 3 * n + m' }

/-- The mapping with the normal cyclic prefix: `l'` of each slot, `m' = 0, 1, 2`. -/
@[req "REQ-36211-6.10.3A.2-001"]
def normalMapping (kind : UeRs.Kind) (nRbMax p n : Nat) : List Re :=
  [0, 1].flatMap fun ns => (UeRs.lPrimes kind ns).flatMap fun l' =>
    (List.range 3).map fun m' => normalRe kind nRbMax p n ns l' m'

/-- Tables 6.10.3A.2-1: the covers of ports 107 to 110 are those of ports 7 to 10. -/
theorem covers_107_110 : [107, 108, 109, 110].map (fun p => UeRs.wBar (p - 100)) =
    [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, 1, 1], [1, -1, 1, -1]] := by
  decide

/-- The sequence index stays within the `12 N_RB^max` values of `r`. -/
theorem normal_index_lt (kind : UeRs.Kind) (nRbMax p n ns l' m' : Nat) (hn : n < nRbMax)
    (hl : l' < 4) (hm : m' < 3) :
    (normalRe kind nRbMax p n ns l' m').index < 12 * nRbMax := by
  have : l' * nRbMax ≤ 3 * nRbMax := Nat.mul_le_mul_right _ (by omega)
  simp only [normalRe, Nat.mul_assoc]
  omega

/-- Different `(l', n, m')` use different values of the sequence. -/
theorem normal_index_injective (nRbMax l a n b m c : Nat) (hn : n < nRbMax) (hb : b < nRbMax)
    (hm : m < 3) (hc : c < 3) (h : 3 * l * nRbMax + 3 * n + m = 3 * a * nRbMax + 3 * b + c) :
    l = a ∧ n = b ∧ m = c := by
  have e : ∀ x y z : Nat, 3 * x * nRbMax + 3 * y + z = z + 3 * (y + x * nRbMax) := by
    intro x y z
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [e, e] at h
  have h1 : m = c := by omega
  have h2 : n + l * nRbMax = b + a * nRbMax := by omega
  have h3 := congrArg (· % nRbMax) h2
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hb] at h3
  subst h3
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h2), rfl, h1⟩

/-! ## EPDCCH and MPDCCH, extended cyclic prefix -/

/-- Table 6.10.3A.2-2: the covers of ports 107 and 108. -/
def wBarExtended : Nat → List Int
  | 107 => [1, 1]
  | 108 => [-1, 1]
  | _ => []

/-- The element of `(l', m')` of port `p` in resource block `n` of a slot of parity `ns`. -/
def extendedRe (nRbMax p n ns l' m' : Nat) : Re :=
  { k := UeRs.subcarrierExt ns m'
    ns := ns
    l := UeRs.symbolExt l'
    sign := (wBarExtended p).getD (if m' % 2 = 0 then l' % 2 else 1 - l' % 2) 0
    index := 4 * l' * nRbMax + 4 * n + m' }

/-- The mapping with the extended cyclic prefix: `l' = 0, 1` in the even slot and `2, 3` in the
odd one of a subframe that is not special, `m' = 0 .. 3`. -/
def extendedMapping (special : Bool) (nRbMax p n : Nat) : List Re :=
  (if special then [0] else [0, 1]).flatMap fun ns => [2 * ns, 2 * ns + 1].flatMap fun l' =>
    (List.range 4).map fun m' => extendedRe nRbMax p n ns l' m'

/-- The two ports have orthogonal covers over the two symbols, for every `m'`. -/
theorem extended_orthogonal : ∀ m' < 4,
    (extendedRe 6 107 0 0 0 m').sign * (extendedRe 6 108 0 0 0 m').sign +
      (extendedRe 6 107 0 0 1 m').sign * (extendedRe 6 108 0 0 1 m').sign = 0 := by
  decide

theorem extended_index_lt (nRbMax p n ns l' m' : Nat) (hn : n < nRbMax) (hl : l' < 4)
    (hm : m' < 4) : (extendedRe nRbMax p n ns l' m').index < 16 * nRbMax := by
  have : l' * nRbMax ≤ 3 * nRbMax := Nat.mul_le_mul_right _ (by omega)
  simp only [extendedRe, Nat.mul_assoc]
  omega

/-! ## Elements reserved for one port set -/

/-- The elements `(k, l)`, `l` over the subframe, of a port in a normal subframe. -/
def normalElements (p : Nat) : List (Nat × Nat) :=
  (normalMapping .normal 6 p 0).map fun r => (r.k, 7 * r.ns + r.l)

/-- The elements of the sets `{107, 108}` and `{109, 110}` are disjoint, so those of one set are
not used by reference signals of the other; and the EREGs never use them (they are among the
elements that are not numbered), so EPDCCH is not mapped there. -/
@[req "REQ-36211-6.10.3A.2-003"]
def reservedElements (set107 : Bool) : List (Nat × Nat) :=
  normalElements (if set107 then 107 else 109)

theorem reserved_disjoint : ∀ e ∈ reservedElements true, e ∉ reservedElements false := by
  decide +kernel

theorem reserved_not_numbered : ∀ p ∈ [107, 108, 109, 110], ∀ e ∈ normalElements p,
    Epdcch.dmrsNormal e.1 e.2 = true := by
  decide +kernel

/-! ## SPDCCH -/

/-- Subcarriers `k'` of the subslot-PDSCH pattern of ports 7 and 8 (`portsA`) or 9 and 10: the
baseline one (`none`) or the one shifted for a cell-specific shift. -/
def subslotSubcarriers (shift : Option Nat) (portsA : Bool) (n : Nat) : List Nat :=
  match shift with
  | none =>
    (List.range 2).map fun m' => 7 * m' + (if portsA then 1 else 0) + 2 * (n % 2)
  | some v =>
    match v % 3, portsA, n % 2 == 0 with
    | 0, true, true => [2, 8]
    | 0, true, false => [4, 11]
    | 0, false, true => [1, 7]
    | 0, false, false => [2, 10]
    | 1, true, true => [2, 8]
    | 1, true, false => [3, 11]
    | 1, false, true => [0, 6]
    | 1, false, false => [2, 9]
    | _, true, true => [1, 9]
    | _, true, false => [3, 10]
    | _, false, true => [0, 7]
    | _, false, false => [1, 9]

/-- The shifted patterns avoid the subcarriers of the cell-specific reference signals. -/
theorem subslot_shifted_no_crs : ∀ v < 3, ∀ a : Bool, ∀ n < 2,
    ∀ k ∈ subslotSubcarriers (some v) a n, k % 3 ≠ v := by
  decide

/-- The two port groups never share a subcarrier, with any pattern. -/
theorem subslot_groups_disjoint : ∀ s ∈ [none, some 0, some 1, some 2], ∀ n < 2,
    ∀ k ∈ subslotSubcarriers s true n, k ∉ subslotSubcarriers s false n := by
  decide

/-- Reference elements `(k, l)` of an SPDCCH on port 107: the pattern of port 7 of subslot-PDSCH.
A slot-SPDCCH uses `l = l'`, the baseline pattern in MBSFN subframes and the shifted one in normal
subframes; a subslot-SPDCCH starts at the symbol `l0` and shifts only when the baseline pattern
overlaps CRS or CSI-RS. -/
@[req "REQ-36211-6.10.3A.2-002"]
def spdcchElements (slotBased mbsfn overlap : Bool) (vShift l0 n : Nat) : List (Nat × Nat) :=
  let shift : Option Nat :=
    if slotBased then (if mbsfn then none else some vShift)
    else if overlap then some (if mbsfn then 0 else vShift) else none
  [0, 1].flatMap fun l' => (subslotSubcarriers shift true n).map fun k =>
    (k, if slotBased then l' else l0 + l')

/-- A slot-SPDCCH in a normal subframe never meets a cell-specific reference signal. -/
theorem spdcch_slot_no_crs (overlap : Bool) (vShift l0 n : Nat) :
    ∀ e ∈ spdcchElements true false overlap vShift l0 n, e.1 % 3 ≠ vShift % 3 := by
  intro e he
  simp only [spdcchElements, ite_true, Bool.false_eq_true, ite_false, List.mem_flatMap,
    List.mem_map] at he
  obtain ⟨_, _, k, hk, rfl⟩ := he
  have h : subslotSubcarriers (some vShift) true n =
      subslotSubcarriers (some (vShift % 3)) true (n % 2) := by
    simp only [subslotSubcarriers, Nat.mod_mod]
  rw [h] at hk
  exact subslot_shifted_no_crs _ (Nat.mod_lt _ (by decide)) true _ (Nat.mod_lt _ (by decide)) k hk

end FiveGLean.TS36211.ControlRs
