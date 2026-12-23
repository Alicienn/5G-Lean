/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.Ring
import FiveGLean.Core.Spec

/-!
# TS 36.211 clauses 5.3.3A and 6.3.4: precoding codebooks

The four-antenna downlink codebook of Table 6.3.4.2.3-2 is the Householder family
`W_n = I - 2 u_n u_nᴴ / (u_nᴴ u_n)`. Every entry of every `u_n` is a power of `ζ = e^{jπ/4}`,
so the matrices are computed exactly in `ℤ[ζ]` and their unitarity is checked. The tables were
read from the rendered document.
-/

namespace FiveGLean.TS36211.Precoding

/-! ## The ring `ℤ[ζ₈]` -/

/-- `a + bζ + cζ² + dζ³` with `ζ⁴ = -1`. -/
structure Z8 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Z8

instance : Add Z8 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Sub Z8 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul Z8 := ⟨fun x y =>
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩⟩
instance : Zero Z8 := ⟨⟨0, 0, 0, 0⟩⟩

/-- Integer embedding. -/
def ofInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩

/-- `ζ^k`. -/
def zeta (k : Nat) : Z8 :=
  match k % 8 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, 0⟩
  | 6 => ⟨0, 0, -1, 0⟩
  | _ => ⟨0, 0, 0, -1⟩

/-- Complex conjugation: `ζ ↦ ζ⁷`. -/
def conj (x : Z8) : Z8 := ⟨x.a, -x.d, -x.c, -x.b⟩

/-- Sum of a list. -/
def sum (l : List Z8) : Z8 := l.foldl (· + ·) 0

end Z8

/-! ## The four-antenna codebook (Table 6.3.4.2.3-2) -/

/-- `u_n` for `n = 0 .. 15`, as exponents of `ζ`: `1 = ζ⁰`, `j = ζ²`, `-1 = ζ⁴`,
`-j = ζ⁶`, `(1-j)/√2 = ζ⁷`. -/
def uExps : List (List Nat) :=
  [[0, 4, 4, 4], [0, 6, 0, 2], [0, 0, 4, 0], [0, 2, 0, 6],
   [0, 5, 6, 7], [0, 7, 2, 5], [0, 1, 6, 3], [0, 3, 2, 1],
   [0, 4, 0, 0], [0, 6, 4, 6], [0, 0, 0, 4], [0, 2, 4, 2],
   [0, 4, 4, 0], [0, 4, 0, 4], [0, 0, 4, 4], [0, 0, 0, 0]]

/-- `2 W_n`: entry `(r, c)` is `2 δ_rc - ζ^{e_r - e_c}` (since `u_nᴴ u_n = 4`). -/
def twiceW (e : List Nat) : List (List Z8) :=
  (List.range 4).map fun r => (List.range 4).map fun c =>
    Z8.ofInt (if r = c then 2 else 0) - Z8.zeta ((e[r]?).getD 0 + 8 - (e[c]?).getD 0)

/-- Entry `(r, c)` of the Gram matrix `(2W)ᴴ (2W)`. -/
def gram (w : List (List Z8)) (r c : Nat) : Z8 :=
  Z8.sum (w.map fun row => Z8.conj ((row[r]?).getD 0) * (row[c]?).getD 0)

/-- Every codebook matrix is unitary: `(2 W_n)ᴴ (2 W_n) = 4 I`. -/
theorem codebook4_unitary :
    ∀ e ∈ uExps, ∀ r < 4, ∀ c < 4,
      gram (twiceW e) r c = Z8.ofInt (if r = c then 4 else 0) := by decide +kernel

/-- There are 16 codebook indices and the first component of each `u_n` is 1. -/
theorem uExps_shape : uExps.length = 16 ∧ ∀ e ∈ uExps, e.length = 4 ∧ e.head? = some 0 := by
  decide

/-- The columns selected for `ν = 1, 2, 3, 4` layers (1-based, as in the table); the
normalisation is `1/√ν` (`1/2` for four layers). -/
def columns (n ν : Nat) : Option (List Nat) := do
  let row ← ([
    [[1], [1, 4], [1, 2, 4], [1, 2, 3, 4]], [[1], [1, 2], [1, 2, 3], [1, 2, 3, 4]],
    [[1], [1, 2], [1, 2, 3], [3, 2, 1, 4]], [[1], [1, 2], [1, 2, 3], [3, 2, 1, 4]],
    [[1], [1, 4], [1, 2, 4], [1, 2, 3, 4]], [[1], [1, 4], [1, 2, 4], [1, 2, 3, 4]],
    [[1], [1, 3], [1, 3, 4], [1, 3, 2, 4]], [[1], [1, 3], [1, 3, 4], [1, 3, 2, 4]],
    [[1], [1, 2], [1, 2, 4], [1, 2, 3, 4]], [[1], [1, 4], [1, 3, 4], [1, 2, 3, 4]],
    [[1], [1, 3], [1, 2, 3], [1, 3, 2, 4]], [[1], [1, 3], [1, 3, 4], [1, 3, 2, 4]],
    [[1], [1, 2], [1, 2, 3], [1, 2, 3, 4]], [[1], [1, 3], [1, 2, 3], [1, 3, 2, 4]],
    [[1], [1, 3], [1, 2, 3], [3, 2, 1, 4]], [[1], [1, 2], [1, 2, 3], [1, 2, 3, 4]]] :
      List (List (List Nat)))[n]?
  match ν with
  | 0 => none
  | k + 1 => row[k]?

/-- Each selection has exactly `ν` distinct columns among 1..4, so `W_n^{s}/√ν` has
orthonormal columns by `codebook4_unitary`. -/
theorem columns_wellformed :
    ∀ n < 16, ∀ ν < 5, 0 < ν → (columns n ν).any (fun s =>
      s.length == ν && s.eraseDups.length == ν && s.all fun x => decide (1 ≤ x ∧ x ≤ 4)) = true := by
  decide

/-- Four-port closed-loop precoder selection from Table 6.3.4.2.3-2. -/
@[req "REQ-36211-6.3.4.2.1-001" "REQ-36211-6.3.4.2.1-002" "REQ-36211-6.3.4.2.3-002"
  "REQ-36211-6.3.4.2.3-003"]
def precoder4 (n ν : Nat) : Option (List (List Z8) × List Nat) := do
  let e ← uExps[n]?
  let s ← columns n ν
  some (twiceW e, s)

/-! ## The two-antenna codebooks -/

/-- A codebook matrix as rows of entries `ζ^k` (`none` = 0), before normalisation. -/
abbrev Mat := List (List (Option Nat))

/-- Downlink Table 6.3.4.2.3-1. -/
def dlCodebook2 (index ν : Nat) : Option Mat :=
  match ν, index with
  | 1, 0 => some [[some 0], [some 0]]
  | 1, 1 => some [[some 0], [some 4]]
  | 1, 2 => some [[some 0], [some 2]]
  | 1, 3 => some [[some 0], [some 6]]
  | 2, 0 => some [[some 0, none], [none, some 0]]
  | 2, 1 => some [[some 0, some 0], [some 0, some 4]]
  | 2, 2 => some [[some 0, some 0], [some 2, some 6]]
  | _, _ => none

/-- Uplink Table 5.3.3A.2-1 (ports 20 and 21): indices 0..5 for one layer, 0 for two. -/
def ulCodebook2 (index ν : Nat) : Option Mat :=
  match ν, index with
  | 1, 0 => some [[some 0], [some 0]]
  | 1, 1 => some [[some 0], [some 4]]
  | 1, 2 => some [[some 0], [some 2]]
  | 1, 3 => some [[some 0], [some 6]]
  | 1, 4 => some [[some 0], [none]]
  | 1, 5 => some [[none], [some 0]]
  | 2, 0 => some [[some 0, none], [none, some 0]]
  | _, _ => none

/-- Entry as an element of `ℤ[ζ]`. -/
def entry (x : Option Nat) : Z8 := match x with | some k => Z8.zeta k | none => 0

/-- Inner product of columns `i` and `j`. -/
def columnDot (m : Mat) (i j : Nat) : Z8 :=
  Z8.sum (m.map fun row => Z8.conj (entry ((row[i]?).getD none)) * entry ((row[j]?).getD none))

/-- In every two-layer matrix of both codebooks the two columns are orthogonal. -/
theorem two_layer_columns_orthogonal :
    (∀ n < 4, ∀ m ∈ dlCodebook2 n 2, columnDot m 0 1 = 0) ∧
    (∀ n < 6, ∀ m ∈ ulCodebook2 n 2, columnDot m 0 1 = 0) := by decide

/-- Two-port closed-loop precoder. For two layers, index 0 is not used in closed-loop mode. -/
@[req "REQ-36211-6.3.4.2.3-001"]
def precoder2 (closedLoop : Bool) (index ν : Nat) : Option Mat :=
  if closedLoop && ν == 2 && index == 0 then none else dlCodebook2 index ν

theorem precoder2_closed_loop_two_layers : precoder2 true 0 2 = none := rfl

/-- Large-delay CDD: for two ports `W(i)` is always index 0 of the two-port codebook; for four
ports the UE may assume the precoder indices 12, 13, 14, 15 are cycled, a new one every `ν`
vectors. -/
@[req "REQ-36211-6.3.4.2.2-001" "REQ-36211-6.3.4.2.2-002" "REQ-36211-6.3.4.2.2-003"]
def largeDelayIndex (fourPorts : Bool) (ν i : Nat) : Nat :=
  if fourPorts then 12 + i / ν % 4 else 0

theorem largeDelayIndex_cycle (ν i : Nat) (hν : 0 < ν) :
    largeDelayIndex true ν (i + 4 * ν) = largeDelayIndex true ν i := by
  have : (i + 4 * ν) / ν = i / ν + 4 := Nat.add_mul_div_right i 4 hν
  simp [largeDelayIndex, this]

theorem largeDelayIndex_range (ν i : Nat) :
    12 ≤ largeDelayIndex true ν i ∧ largeDelayIndex true ν i ≤ 15 := by
  simp only [largeDelayIndex, ite_true]; omega

/-- Single antenna port: `z(i) = y(i)` (uplink) and `y^(p)(i) = x(i)` (downlink). -/
@[req "REQ-36211-10.1.3.5-001" "REQ-36211-9.3.5-001" "REQ-36211-9.4.5-001"
  "REQ-36211-9.5.5-001"]
def singlePortPrecode {α : Type} (x : List α) : List α := x

/-- The sidelink broadcast channel is precoded for a single antenna port. -/
@[req "REQ-36211-9.6.5-001"]
def psbchPrecode {α : Type} (x : List α) : List α := singlePortPrecode x

end FiveGLean.TS36211.Precoding
