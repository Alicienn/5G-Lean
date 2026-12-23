/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Ofdm

/-!
# TS 36.211: resource-element groups and the PCFICH

A resource-element group (REG) is a group of 4 or 6 consecutive subcarriers of one physical
resource block in one OFDM symbol, of which exactly 4 carry the symbols of a quadruplet
(clause 6.2.4). The groups of 6 are those whose symbol also carries cell-specific reference
signals. For that purpose one antenna port is treated as two.
-/

namespace FiveGLean.TS36211.Regs

open FiveGLean.Spec

/-- Number of cell-specific reference signal ports assumed when mapping quadruplets: one port
is treated as two. -/
@[req "REQ-36211-6.2.4-001"]
def assumedPorts (ports : Nat) : Nat := if ports = 1 then 2 else ports

/-- Whether OFDM symbol `l < 4` of a slot carries cell-specific reference signals, with
`assumedPorts` ports: symbol 0, symbol 1 with four ports, and symbol 3 (the third from the end of
the slot) with the extended cyclic prefix. -/
def symbolHasCrs (cp : Ofdm.Cp) (ports l : Nat) : Bool :=
  l == 0 || (l == 1 && assumedPorts ports == 4) || (l == 3 && cp == .extended)

/-- The REGs of one physical resource block in symbol `l`, as `(first subcarrier, size)`. -/
def regsInPrb (cp : Ofdm.Cp) (ports l : Nat) : List (Nat × Nat) :=
  if symbolHasCrs cp ports l then [(0, 6), (6, 6)] else [(0, 4), (4, 4), (8, 4)]

/-- Subcarriers of a REG that carry symbols: those not reserved for reference signals, which are
the subcarriers congruent to the cell-specific shift modulo 3 in a symbol with reference
signals. -/
def usable (cp : Ofdm.Cp) (ports vShift l first size : Nat) : List Nat :=
  ((List.range size).map (first + ·)).filter fun k =>
    !(symbolHasCrs cp ports l && k % 3 == vShift % 3)

/-- The REGs of a physical resource block in a symbol cover its 12 subcarriers exactly once. -/
theorem regs_cover (cp : Ofdm.Cp) (ports l : Nat) :
    (regsInPrb cp ports l).flatMap (fun r => (List.range r.2).map (r.1 + ·)) =
      List.range 12 := by
  unfold regsInPrb
  split <;> decide

private theorem vShift_mod (vShift : Nat) : vShift % 3 = 0 ∨ vShift % 3 = 1 ∨ vShift % 3 = 2 := by
  omega

/-- Every REG has exactly four subcarriers for the four symbols of a quadruplet, whatever the
frequency shift of the reference signals. -/
theorem usable_length (cp : Ofdm.Cp) (ports vShift l : Nat) :
    ∀ r ∈ regsInPrb cp ports l, (usable cp ports vShift l r.1 r.2).length = 4 := by
  intro r hr
  unfold regsInPrb at hr
  unfold usable
  split at hr <;> rename_i h <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases vShift_mod vShift with hv | hv | hv <;> rcases hr with rfl | rfl <;>
      simp only [h, hv, Bool.true_and] <;> decide
  · simp only [Bool.not_eq_true] at h
    rcases hr with rfl | rfl | rfl <;> simp only [h, Bool.false_and] <;> rfl

/-- Maps a quadruplet onto a REG: in increasing order of the subcarrier index, on the usable
subcarriers. -/
def mapQuadruplet {α : Type} (cp : Ofdm.Cp) (ports vShift l first size : Nat) (z : List α) :
    List (Nat × α) :=
  (usable cp ports vShift l first size).zip z

/-- A quadruplet is mapped in full. -/
theorem mapQuadruplet_values {α : Type} (cp : Ofdm.Cp) (ports vShift l : Nat) (z : List α)
    (hz : z.length = 4) :
    ∀ r ∈ regsInPrb cp ports l,
      (mapQuadruplet cp ports vShift l r.1 r.2 z).map Prod.snd = z := by
  intro r hr
  unfold mapQuadruplet
  exact List.map_snd_zip (by rw [usable_length cp ports vShift l r hr, hz])

/-- The first subcarrier of PCFICH quadruplet `i` (clause 6.7.4), with `nRb` downlink resource
blocks and cell identity `nId`. -/
@[req "REQ-36211-6.7.4-001"]
def pcfichStart (nRb nId i : Nat) : Nat :=
  (6 * (nId % (2 * nRb)) + 6 * (i * nRb / 2)) % (12 * nRb)

/-- Each PCFICH quadruplet starts a group of 6 subcarriers, that is a REG of symbol 0. -/
theorem pcfichStart_dvd (nRb nId i : Nat) : 6 ∣ pcfichStart nRb nId i := by
  unfold pcfichStart
  refine (Nat.dvd_mod_iff ?_).mpr ?_
  · exact ⟨2 * nRb, by omega⟩
  · exact ⟨nId % (2 * nRb) + i * nRb / 2, by omega⟩

private theorem add_mod_cancel {a b c m : Nat} (ha : a < m) (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  have split : ∀ x, x < m → (a + x) % m = if a + x < m then a + x else a + x - m := by
    intro x hx
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [split b hb, split c hc] at h
  split at h <;> split at h <;> omega

/-- The four PCFICH quadruplets occupy four different REGs, for a bandwidth of at least two
resource blocks. -/
theorem pcfichStart_injective (nRb nId : Nat) (h : 2 ≤ nRb) {i j : Nat} (hi : i < 4) (hj : j < 4)
    (e : pcfichStart nRb nId i = pcfichStart nRb nId j) : i = j := by
  unfold pcfichStart at e
  have hm : 12 * nRb = 6 * (2 * nRb) := by omega
  rw [← Nat.mul_add, ← Nat.mul_add, hm, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at e
  have e' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) e
  have bound : ∀ x, x < 4 → x * nRb / 2 < 2 * nRb := by
    intro x hx
    have hx3 : x ≤ 3 := by omega
    have := Nat.mul_le_mul_right nRb hx3
    omega
  have key := add_mod_cancel (Nat.mod_lt _ (by omega : 0 < 2 * nRb)) (bound i hi)
    (bound j hj) e'
  have mono : ∀ x y : Nat, x < y → x * nRb / 2 < y * nRb / 2 := by
    intro x y hxy
    have hxy' : x + 1 ≤ y := hxy
    have := Nat.mul_le_mul_right nRb hxy'
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd key (Nat.ne_of_lt (mono i j hij))
  · exact hij
  · exact absurd key.symm (Nat.ne_of_lt (mono j i hij))

end FiveGLean.TS36211.Regs
