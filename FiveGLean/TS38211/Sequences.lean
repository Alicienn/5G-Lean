/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.Ring
import FiveGLean.TS38211.Modulation
import FiveGLean.TS38211.LowPaprTables

/-!
# TS 38.211 clause 5.2: sequence generation

* 5.2.1: the length-31 Gold sequence `c(n)` (`N_C = 1600`).
* 5.2.2: low-PAPR sequences of type 1: cyclic shift of a base sequence; Zadoff-Chu
  base sequences for `M_ZC ≥ 36`, the closed form of `M_ZC = 30` and the tables of
  `M_ZC ∈ {6, 12, 18, 24}`.
* 5.2.3: low-PAPR sequences of type 2.

Complex unit values are kept exact as a rational multiple of `π`: `Ph num den`
stands for `e^{jπ·num/den}`. The equations are not in the converted text
(AMB-3850, AMB-3851).
-/

namespace FiveGLean.TS38211.Sequences

/-! ## Gold sequence (5.2.1) -/

/-- `N_C = 1600`. -/
def goldNc : Nat := 1600

/-- Linear recurrence `x(n + 31) = (Σ_{t ∈ taps} x(n + t)) mod 2`, `len` outputs. -/
def lfsr (init : Array Nat) (taps : List Nat) (len : Nat) : Array Nat := Id.run do
  let mut a := init
  for n in [0:len] do
    a := a.push ((taps.map fun t => a[n + t]!).foldl (· + ·) 0 % 2)
  return a

/-- First m-sequence: `x₁(0) = 1`, `x₁(n) = 0` for `n = 1 .. 30`,
`x₁(n + 31) = (x₁(n + 3) + x₁(n)) mod 2`. -/
@[req "REQ-38211-5.2.1-001" "REQ-38211-5.2.1-002" "REQ-38211-5.2.1-003"]
def x1 (len : Nat) : Array Nat :=
  lfsr (Array.ofFn (n := 31) fun i => if i.val = 0 then 1 else 0) [3, 0] len

/-- Second m-sequence initialised by `c_init = Σ x₂(i) 2^i`,
`x₂(n + 31) = (x₂(n + 3) + x₂(n + 2) + x₂(n + 1) + x₂(n)) mod 2`. -/
@[req "REQ-38211-5.2.1-002" "REQ-38211-5.2.1-004"]
def x2 (cInit len : Nat) : Array Nat :=
  lfsr (Array.ofFn (n := 31) fun i => (cInit / 2 ^ i.val) % 2) [3, 2, 1, 0] len

/-- `c(n) = (x₁(n + N_C) + x₂(n + N_C)) mod 2` for `n = 0 .. len - 1`. -/
@[req "REQ-38211-5.2.1-001" "REQ-38211-5.2.1-002"]
def gold (cInit len : Nat) : List Nat :=
  let a := x1 (goldNc + len)
  let b := x2 cInit (goldNc + len)
  (List.range len).map fun n => (a[n + goldNc]! + b[n + goldNc]!) % 2

theorem gold_length (cInit len : Nat) : (gold cInit len).length = len := by
  simp [gold]

theorem gold_binary (cInit len : Nat) : ∀ b ∈ gold cInit len, b < 2 := by
  intro b hb
  simp [gold] at hb
  obtain ⟨n, _, rfl⟩ := hb
  omega

/-! ## Phases and primes -/

/-- `Ph num den` is the unit complex number `e^{jπ·num/den}`. -/
structure Ph where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

/-- Equality of unit values (phases equal modulo `2π`). -/
def Ph.eqv (a b : Ph) : Bool :=
  (a.num * b.den - b.num * a.den) % (2 * (a.den : Int) * b.den) == 0

/-- Product of two unit values. -/
def Ph.mul (a b : Ph) : Ph := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

/-- Primality by trial division. -/
def isPrime (n : Nat) : Bool := 2 ≤ n && (List.range (n - 2)).all fun i => n % (i + 2) != 0

/-- Largest prime `≤ n` (for `n ≥ 2`; searches downwards). -/
def lastPrimeLE : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => if isPrime (n + 2) then n + 2 else lastPrimeLE (n + 1)

theorem lastPrimeLE_prime : ∀ n, 2 ≤ n → isPrime (lastPrimeLE n) = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    match n, h with
    | 2, _ => decide
    | n + 3, _ =>
      show isPrime (if isPrime (n + 3) then n + 3 else lastPrimeLE (n + 2)) = true
      split
      · assumption
      · exact ih (n + 2) (by omega) (by omega)

theorem lastPrimeLE_le : ∀ n, lastPrimeLE n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      show (if isPrime (n + 2) then n + 2 else lastPrimeLE (n + 1)) ≤ n + 2
      split
      · exact Nat.le_refl _
      · have := ih (n + 1) (by omega); omega

/-- `N_ZC`: the largest prime number smaller than `M_ZC`. -/
@[req "REQ-38211-5.2.2.1-003"]
def nZc (m : Nat) : Nat := lastPrimeLE (m - 1)

theorem nZc_lt (m : Nat) (h : 3 ≤ m) : nZc m < m := by
  have := lastPrimeLE_le (m - 1); unfold nZc; omega

theorem nZc_prime (m : Nat) (h : 3 ≤ m) : isPrime (nZc m) = true :=
  lastPrimeLE_prime (m - 1) (by omega)

/-! ## Low-PAPR type 1 (5.2.2) -/

/-- Number of base sequences in a group: `v ∈ {0, 1}` for `M_ZC ≥ 72`, otherwise `v = 0`. -/
@[req "REQ-38211-5.2.2-004"]
def maxV (m : Nat) : Nat := if 72 ≤ m then 1 else 0

/-- Root index `q = ⌊q̄ + 1/2⌋ + v · (-1)^{⌊2q̄⌋}` with `q̄ = N_ZC (u + 1) / 31`. -/
@[req "REQ-38211-5.2.2.1-001" "REQ-38211-5.2.2.1-002"]
def zcRoot (m u v : Nat) : Int :=
  let n := nZc m
  let a := n * (u + 1)
  let qLow : Int := ((2 * a + 31) / 62 : Nat)
  let parity := (2 * a / 31) % 2
  qLow + (if parity = 0 then (v : Int) else -(v : Int))

/-- Zadoff-Chu term `x_q(m) = e^{-jπ q m (m + 1) / N_ZC}`. -/
def zcTerm (q : Int) (nz : Nat) (m : Nat) : Ph := ⟨-(q * m * (m + 1)), nz⟩

/-- Base sequence of length `M_ZC ≥ 36`: `r̄(n) = x_q(n mod N_ZC)`. -/
@[req "REQ-38211-5.2.2.1-001" "REQ-38211-5.2.2.1-002" "REQ-38211-5.2.2.1-003"]
def zcBase (m u v n : Nat) : Ph := zcTerm (zcRoot m u v) (nZc m) (n % nZc m)

/-- Zadoff-Chu terms repeat with period `N_ZC` when `N_ZC` is odd. -/
theorem zcTerm_periodic (q : Int) (nz : Nat) (hodd : nz % 2 = 1) (m : Nat) :
    (zcTerm q nz (m + nz)).eqv (zcTerm q nz m) = true := by
  unfold zcTerm Ph.eqv
  simp only [beq_iff_eq]
  obtain ⟨k, hk⟩ : ∃ k : Nat, 2 * m + 1 + nz = 2 * k := ⟨(2 * m + 1 + nz) / 2, by omega⟩
  have hkz : (2 * (m : Int) + 1 + nz) = 2 * k := by exact_mod_cast hk
  have key : -(q * ((m + nz : Nat) : Int) * (((m + nz : Nat) : Int) + 1)) * nz
      - -(q * (m : Int) * ((m : Int) + 1)) * nz
      = (2 * (nz : Int) * nz) * (-(q * k)) := by
    push_cast
    have e : ((m : Int) + nz) * ((m : Int) + nz + 1) - m * (m + 1) = nz * (2 * k) := by
      rw [← hkz]; ring
    calc _ = -(q * nz) * (((m : Int) + nz) * ((m : Int) + nz + 1) - m * (m + 1)) := by ring
      _ = _ := by rw [e]; ring
  rw [key]
  exact Int.mul_emod_right _ _

/-- Type 1 base sequence value `r̄_{u,v}(n)` for any length: tables for
`M_ZC ∈ {6, 12, 18, 24}` (`e^{jφ(n)π/4}`), the closed form
`e^{-jπ (u + 1)(n + 1)(n + 2) / 31}` for `M_ZC = 30`, Zadoff-Chu otherwise. -/
@[req "REQ-38211-5.2.2.2-001" "REQ-38211-5.2.2.2-002" "REQ-38211-5.2.2.2-003" "REQ-38211-5.2.2-005"]
def type1Base (m u v n : Nat) : Option Ph :=
  let tbl : Option (List (List Int)) :=
    if m = 6 then some LowPaprTables.type1M6
    else if m = 12 then some LowPaprTables.type1M12
    else if m = 18 then some LowPaprTables.type1M18
    else if m = 24 then some LowPaprTables.type1M24
    else none
  match tbl with
  | some t => (t[u]?).bind fun row => (row[n]?).map fun φ => ⟨φ, 4⟩
  | none =>
    if m = 30 then (if u < 30 ∧ n < 30 then some ⟨-((u + 1 : Int) * (n + 1) * (n + 2)), 31⟩ else none)
    else if 36 ≤ m then (if u < 30 ∧ v ≤ maxV m ∧ n < m then some (zcBase m u v n) else none)
    else none

/-- `r^{(α,δ)}(n) = e^{jαn} r̄(n)` with `α = 2π·aNum/aDen` (so `αn` has phase
`2 aNum n / aDen` in units of `π`). -/
@[req "REQ-38211-5.2.2-001" "REQ-38211-5.2.2-002" "REQ-38211-5.2.2-003"]
def type1 (m u v : Nat) (aNum : Int) (aDen n : Nat) : Option Ph :=
  (type1Base m u v n).map fun b => b.mul ⟨2 * aNum * n, aDen⟩

/-- A zero cyclic shift leaves the base sequence unchanged (as a unit value). -/
theorem type1_zero_shift (m u v n : Nat) (b : Ph) (h : type1Base m u v n = some b) :
    ∃ c, type1 m u v 0 1 n = some c ∧ c.eqv b = true := by
  refine ⟨b.mul ⟨2 * 0 * n, 1⟩, by simp [type1, h], ?_⟩
  simp [Ph.mul, Ph.eqv]

/-! ## Low-PAPR type 2 (5.2.3) -/

/-- Value of a type 2 sequence: a unit phase (`M_ZC = 6`) or a π/2-BPSK point. -/
inductive Val2
  | phase (p : Ph)
  | pt (p : Modulation.Pt)
  deriving DecidableEq, Repr

/-- Type 2 sequence (`c_init` is the Gold initialisation of clause 5.2.3.1,
supplied by the caller): `M_ZC = 6` uses `e^{jφ(n)π/8}`, 12/18/24 use π/2-BPSK of
the tabulated bits, `M_ZC ≥ 30` uses π/2-BPSK of the Gold sequence. -/
@[req "REQ-38211-5.2.3-004" "REQ-38211-5.2.3.1-001" "REQ-38211-5.2.3.2-001" "REQ-38211-5.2.3.2-003"]
def type2 (m u n cInit : Nat) : Option Val2 :=
  let bits (t : List (List Int)) : Option Val2 :=
    (t[u]?).bind fun row => (row[n]?).map fun b => .pt (Modulation.piHalfBpsk n b.toNat)
  if m = 6 then (LowPaprTables.type2M6[u]?).bind fun row => (row[n]?).map fun φ => .phase ⟨φ, 8⟩
  else if m = 12 then bits LowPaprTables.type2M12
  else if m = 18 then bits LowPaprTables.type2M18
  else if m = 24 then bits LowPaprTables.type2M24
  else if 30 ≤ m then
    if n < m then ((gold cInit m)[n]?).map fun b => .pt (Modulation.piHalfBpsk n b) else none
  else none

/-! ## Tests -/

#guard (gold 0 48) = [0,0,0,0,0,0,1,0,0,0,0,1,1,0,1,0,0,0,0,1,0,0,1,0,0,1,1,1,1,0,1,0,0,0,1,0,0,1,0,1,1,0,0,1,0,1,0,1]
#guard (gold 1 48) = [0,0,0,0,0,0,1,0,1,0,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0,1,1,1,0,1,0,0,0,0,1,0,1,0,1,1,1,0,0,1,1,0,1,0]
#guard (gold 0x12345 48) = [1,1,0,1,0,1,1,0,0,1,0,1,0,1,1,1,0,1,1,1,1,0,1,0,0,1,1,1,1,0,1,1,0,0,1,1,1,0,1,0,1,0,0,0,0,1,1,1]
#guard (gold 2147483647 48) = [1,1,1,1,1,1,0,1,0,0,0,0,1,0,1,1,1,1,1,1,0,0,1,1,1,0,0,0,1,1,1,0,0,0,1,0,1,1,1,0,0,1,1,0,0,0,0,0]
#guard nZc 36 = 31
#guard nZc 72 = 71
#guard nZc 144 = 139
#guard zcRoot 36 0 0 = 1
#guard maxV 36 = 0
#guard maxV 72 = 1
#guard (type1Base 6 0 0 0) = some ⟨-3, 4⟩
#guard (type1Base 30 0 0 0) = some ⟨-2, 31⟩
#guard (type1 36 5 0 0 1 0).isSome
#guard (type2 6 0 0 0).isSome
#guard (type2 12 0 0 0).isSome
#guard (type1Base 7 0 0 0).isNone
#guard (List.range 24).all fun k =>
  ((List.range 30).all fun u => ((List.range 36).all fun n =>
    (type1Base (36 + k * 12) u 0 n).isSome))
/-- Every Zadoff-Chu length of the specification has an odd prime `N_ZC`. -/
theorem zc_lengths_odd_prime : ((List.range 40).all fun k =>
    isPrime (nZc (36 + 12 * k)) && nZc (36 + 12 * k) % 2 == 1) = true := by decide +kernel

end FiveGLean.TS38211.Sequences
