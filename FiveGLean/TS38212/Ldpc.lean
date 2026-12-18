/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Segmentation
import FiveGLean.TS38212.Tables

/-!
# TS 38.212 clause 5.3.2: LDPC coding

The parity-check matrix `H` is obtained from the base graph entries of
Tables 5.3.2-2 and 5.3.2-3 (`Tables.bg1Entries`, `Tables.bg2Entries`) by
replacing every entry `(i, j, V)` by the circulant permutation matrix `I(P)`,
`P = V mod Z_c`, which shifts the identity matrix to the right `P` times.
Applied to a block `x` of `Z_c` bits this gives `(I(P) x)_k = x_{(k+P) mod Z_c}`.

The encoder is normative only through the equation `H [c; w] = 0` of step 3.
`ldpcEncode` solves it by the block structure that both base graphs share:
the first four parity block columns form a double-diagonal core and every
further parity block column carries one identity entry.
-/

namespace FiveGLean.TS38212

open Tables

/-- Number of block rows of the base graph. -/
def bgRows : BaseGraph → Nat
  | .bg1 => 46
  | .bg2 => 42

/-- Number of block columns of the base graph. -/
def bgCols : BaseGraph → Nat
  | .bg1 => 68
  | .bg2 => 52

/-- Base graph entries `(i, j, V_{i,j})` of Tables 5.3.2-2/3 for the set `iLS`. -/
def bgEntries (bg : BaseGraph) (iLS : Nat) : Array (Nat × Nat × Nat) :=
  let raw : Array (Nat × Nat × Array Nat) := match bg with | .bg1 => bg1Entries | .bg2 => bg2Entries
  raw.map fun (i, j, v) => (i, j, v.getD iLS 0)

/-- `y = I(P) x` on a block of length `Z`: `y_k = x_{(k+P) mod Z}`. -/
def rotBlock (x : Array Bool) (P : Nat) : Array Bool :=
  let Z := x.size
  Array.ofFn (n := Z) fun k => x.getD ((k.val + P) % Z) false

/-- `y = I(P)⁻¹ x`: `y_k = x_{(k - P) mod Z}`. -/
def unrotBlock (x : Array Bool) (P : Nat) : Array Bool :=
  let Z := x.size
  Array.ofFn (n := Z) fun k => x.getD ((k.val + Z - P % Z) % Z) false

def xorBlock (a b : Array Bool) : Array Bool :=
  Array.ofFn (n := a.size) fun k => xor (a.getD k.val false) (b.getD k.val false)

/-- Block `j` (of width `Z`) of the flat vector `v`. -/
def blockOf (v : Array Bool) (Z j : Nat) : Array Bool := v.extract (j * Z) ((j + 1) * Z)

/-- `H`-row syndrome contribution of the block columns selected by `sel`:
`⊕ I(V mod Z) v_j` over the entries of block row `i`. -/
def rowSum (es : Array (Nat × Nat × Nat)) (v : Array Bool) (Z i : Nat) (sel : Nat → Bool) :
    Array Bool :=
  es.foldl (init := Array.replicate Z false) fun acc (r, j, V) =>
    if r = i ∧ sel j then xorBlock acc (rotBlock (blockOf v Z j) (V % Z)) else acc

/-- Lifted systematic part: `K = kSys · Z_c`. The input is `c₀ … c_{K-1}` with
`<NULL>` replaced by `0` (step 2 of clause 5.3.2); the output is the full
codeword `[c; w]` of `bgCols · Z_c` bits. -/
def ldpcSolve (bg : BaseGraph) (Zc : Nat) (c : Array Bool) : Array Bool :=
  match liftingSetIndex Zc with
  | none => c
  | some iLS =>
    let es := bgEntries bg iLS
    let kb := kSys bg
    let R := bgRows bg
    let Z := Zc
    -- syndromes of the systematic columns for the four core rows
    let lam : Nat → Array Bool := fun i => rowSum es c Z i (· < kb)
    let sumLam := (List.range 4).foldl (fun acc i => xorBlock acc (lam i)) (Array.replicate Z false)
    -- shift appearing an odd number of times in column `kb` of the core rows
    let shifts := es.toList.filterMap fun (i, j, V) => if i < 4 ∧ j = kb then some (V % Z) else none
    let s := (shifts.find? fun x => (shifts.filter (· == x)).length % 2 == 1).getD 0
    let p0 := unrotBlock sumLam s
    -- forward substitution on rows 0, 1, 2 (new parity block has identity coefficient)
    let core := (List.range 3).foldl (init := [p0]) fun ps r =>
      let acc := es.foldl (init := lam r) fun acc (i, j, V) =>
        if i = r ∧ kb ≤ j ∧ j ≤ kb + r then
          xorBlock acc (rotBlock (ps.getD (j - kb) (Array.replicate Z false)) (V % Z))
        else acc
      ps ++ [acc]
    let base := c ++ (core.foldl (· ++ ·) #[])
    -- extension rows 4 … R-1: parity block `kb + i` equals the syndrome of row `i`
    (List.range (R - 4)).foldl (init := base) fun v t =>
      v ++ rowSum es v Z (t + 4) (· < kb + 4)

/-- Clause 5.3.2: encode one code block `c` (with `<NULL>` filler) of
`K = kSys · Z_c` bits into `d` of `N = (bgCols - 2) Z_c` bits; filler positions
stay `<NULL>`. -/
def ldpcEncode (bg : BaseGraph) (Zc : Nat) (c : NBits) : NBits :=
  let cb := (c.map fun b => b.getD false).toArray
  let x := ldpcSolve bg Zc cb
  let N := (bgCols bg - 2) * Zc
  (List.range N).map fun k =>
    let idx := k + 2 * Zc
    if idx < c.length then
      match c.getD idx none with
      | none => none
      | some _ => some (x.getD idx false)
    else some (x.getD idx false)

/-- All parity checks `H [c; w] = 0` hold for the flat vector `x` of
`bgCols · Z_c` bits. -/
def ldpcChecks (bg : BaseGraph) (Zc : Nat) (x : Array Bool) : Bool :=
  match liftingSetIndex Zc with
  | none => false
  | some iLS =>
    let es := bgEntries bg iLS
    (List.range (bgRows bg)).all fun i =>
      (rowSum es x Zc i (fun _ => true)).all (· == false)

end FiveGLean.TS38212
