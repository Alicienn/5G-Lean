/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Frame
import FiveGLean.TS36211.Ofdm
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring

/-!
# TS 36.211: the physical hybrid ARQ indicator channel

Number of PHICH groups (clause 6.9), spreading with the orthogonal sequences (clause 6.9.1) and
alignment to resource-element groups with the four-port precoding (clause 6.9.2). Symbols are
Gaussian integers; the common factors `1/sqrt 2` are left out.
-/

namespace FiveGLean.TS36211.Phich

open FiveGLean.Spec

/-- A complex symbol with integer parts. -/
abbrev Sym := GaussianInt

/-- The imaginary unit. -/
def j : Sym := ⟨0, 1⟩

/-! ## Number of groups -/

/-- `N_g` in sixths: 1/6, 1/2, 1 and 2 are `1, 3, 6, 12`. -/
def allowedNg (sixths : Nat) : Bool := [1, 3, 6, 12].contains sixths

/-- Number of PHICH groups for frame structure types 1 and 3: `ceil(N_g N_RB / 8)`, doubled with
the extended cyclic prefix. -/
def groups (cp : Ofdm.Cp) (ngSixths nRb : Nat) : Nat :=
  (match cp with | .normal => 1 | .extended => 2) * ((ngSixths * nRb + 47) / 48)

/-- The rounding in `groups` is the ceiling: the smallest number of groups holding `N_g N_RB / 8`
of them. -/
theorem groups_is_ceil (ngSixths nRb : Nat) :
    ngSixths * nRb ≤ 48 * groups .normal ngSixths nRb ∧
      48 * groups .normal ngSixths nRb < ngSixths * nRb + 48 := by
  simp only [groups]
  omega

/-- Table 6.9-1: the factor `m_i` for frame structure type 2, per configuration and subframe. -/
def miTable : List (List Nat) :=
  [[2, 1, 0, 0, 0, 2, 1, 0, 0, 0], [0, 1, 0, 0, 1, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [1, 1, 0, 0, 0, 1, 1, 0, 0, 1]]

/-- Number of PHICH groups in subframe `i` of frame structure type 2. -/
@[req "REQ-36211-6.9-001"]
def groupsType2 (cp : Ofdm.Cp) (ngSixths nRb cfg i : Nat) : Nat :=
  ((miTable[cfg]?).bind (·[i]?)).getD 0 * groups cp ngSixths nRb

/-- PHICH resources only exist in subframes that are not uplink (Table 4.2-2 against Table
6.9-1). -/
theorem mi_not_uplink :
    ∀ cfg < 7, ∀ i < 10, ((miTable[cfg]?).bind (·[i]?)).getD 0 ≠ 0 →
      Frame.udDir cfg i ≠ some .up := by
  decide

/-! ## Spreading -/

/-- Spreading factor `N_SF`. -/
def spreadingFactor : Ofdm.Cp → Nat
  | .normal => 4
  | .extended => 2

/-- Table 6.9.1-2: the orthogonal sequences, 8 with the normal cyclic prefix and 4 with the
extended one. -/
def sequences : Ofdm.Cp → List (List Sym)
  | .normal =>
    [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1], [j, j, j, j], [j, -j, j, -j],
     [j, j, -j, -j], [j, -j, -j, j]]
  | .extended => [[1, 1], [1, -1], [j, j], [j, -j]]

/-- The sum of `a(i) conj(b(i))`. -/
def inner (a b : List Sym) : Sym := (List.zipWith (fun x y => x * star y) a b).sum

/-- The sequences of a cyclic prefix type are orthogonal in the real part of their inner product:
this separates the PHICHs of a group, which carry a real (BPSK) value on a common axis. -/
theorem sequences_orthogonal (cp : Ofdm.Cp) :
    ∀ a < (sequences cp).length, ∀ b < (sequences cp).length,
      (inner ((sequences cp)[a]!) ((sequences cp)[b]!)).re =
        if a = b then (spreadingFactor cp : Int) else 0 := by
  cases cp <;> decide +kernel

theorem sequences_length (cp : Ofdm.Cp) :
    ∀ w ∈ sequences cp, w.length = spreadingFactor cp := by
  cases cp <;> decide +kernel

/-- Spreading and scrambling:
`d(i) = w(i mod N_SF) (1 - 2 c(i)) z(floor(i / N_SF))`. -/
@[req "REQ-36211-6.9.1-002"]
def spread (w : List Sym) (c : List Nat) (z : List Sym) : List Sym :=
  (List.range (w.length * z.length)).map fun i =>
    w[i % w.length]! * (1 - 2 * (c[i]?.getD 0 : Int)) * z[i / w.length]!

theorem spread_length (w : List Sym) (c : List Nat) (z : List Sym) :
    (spread w c z).length = w.length * z.length := by
  simp [spread]

/-! ## Alignment to resource-element groups -/

/-- Alignment for the extended cyclic prefix: each pair of symbols is followed or preceded by two
zeros depending on the parity of the group number. -/
def alignExtended (group : Nat) : List Sym → List Sym
  | a :: b :: rest =>
    (if group % 2 = 0 then [a, b, 0, 0] else [0, 0, a, b]) ++ alignExtended group rest
  | d => d

/-- Alignment with the resource-element group size: nothing changes with the normal cyclic
prefix. -/
@[req "REQ-36211-6.9.2-001"]
def align (cp : Ofdm.Cp) (group : Nat) (d : List Sym) : List Sym :=
  match cp with
  | .normal => d
  | .extended => alignExtended group d

theorem align_extended_length (group n : Nat) (d : List Sym) (h : d.length = 2 * n) :
    (align .extended group d).length = 4 * n := by
  simp only [align]
  induction n generalizing d with
  | zero =>
    have : d = [] := List.length_eq_zero_iff.mp h
    subst this
    rfl
  | succ n ih =>
    match d, h with
    | a :: b :: rest, h =>
      have hr : rest.length = 2 * n := by
        simp at h
        omega
      simp only [alignExtended, List.length_append, ih rest hr]
      split <;> simp <;> omega

/-- Two groups that share a mapping unit (an even group and the next one) do not collide: at every
position at most one of the two aligned blocks is non-zero. -/
theorem align_disjoint (m n : Nat) (hm : m % 2 = 0) (x y : List Sym) (hx : x.length = 2 * n)
    (hy : y.length = 2 * n) :
    ∀ k : Nat,
      (align .extended m x)[k]?.getD 0 = 0 ∨ (align .extended (m + 1) y)[k]?.getD 0 = 0 := by
  simp only [align]
  induction n generalizing x y with
  | zero =>
    have : x = [] := List.length_eq_zero_iff.mp hx
    subst this
    intro k
    exact Or.inl (by simp [alignExtended])
  | succ n ih =>
    match x, y, hx, hy with
    | a :: b :: xs, c :: d :: ys, hx, hy =>
      have hxs : xs.length = 2 * n := by
        simp at hx
        omega
      have hys : ys.length = 2 * n := by
        simp at hy
        omega
      have hm1 : (m + 1) % 2 ≠ 0 := by omega
      intro k
      simp only [alignExtended, hm, hm1, ite_true, ite_false]
      match k with
      | 0 => exact Or.inr rfl
      | 1 => exact Or.inr rfl
      | 2 => exact Or.inl rfl
      | 3 => exact Or.inl rfl
      | k + 4 => exact ih xs ys hxs hys k

/-! ## Precoding on four antenna ports -/

/-- The number that decides the port pair of a group: the group number, or its half with the
extended cyclic prefix, where two groups share a mapping unit. -/
def pairKey : Ofdm.Cp → Nat → Nat
  | .normal, group => group
  | .extended, group => group / 2

/-- The pair of antenna ports of quadruplet `i = 0, 1, 2` of a PHICH group. -/
@[req "REQ-36211-6.9.2-002"]
def portPair (cp : Ofdm.Cp) (group i : Nat) : Nat × Nat :=
  if (i + pairKey cp group) % 2 = 0 then (0, 2) else (1, 3)

/-- Over the three quadruplets of a group both pairs of ports are used. -/
theorem portPair_both (cp : Ofdm.Cp) (group : Nat) :
    portPair cp group 0 ≠ portPair cp group 1 ∧ portPair cp group 0 = portPair cp group 2 := by
  unfold portPair
  generalize pairKey cp group = g
  rcases Nat.mod_two_eq_zero_or_one g with h | h
  · have h1 : (1 + g) % 2 = 1 := by omega
    have h2 : (2 + g) % 2 = 0 := by omega
    simp [h, h1, h2]
  · have h1 : (1 + g) % 2 = 0 := by omega
    have h2 : (2 + g) % 2 = 1 := by omega
    simp [h, h1, h2]

/-- The signals on the two ports of the pair for the four resource elements of a quadruplet:
a space-frequency block code on each pair of layer symbols. -/
def precode (x0 x1 x2 x3 : Sym) : List (Sym × Sym) :=
  [(x0, -star x1), (x1, star x0), (x2, -star x3), (x3, star x2)]

/-- The signals on the two ports are orthogonal over each pair of resource elements. -/
theorem precode_orthogonal (a b : Sym) : a * star (-star b) + b * star (star a) = 0 := by
  rw [star_neg, star_star, star_star]
  ring

end FiveGLean.TS36211.Phich
