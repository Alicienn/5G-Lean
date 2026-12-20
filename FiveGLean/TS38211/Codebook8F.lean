/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Codebook8Sub

/-!
# TS 38.211 eight-port codebook2 and codebook3 intermediate precoders (Tables 6.3.1.5-29 to -36, -39 to -46)

Each table lists TPMI ranges, each range being a block matrix whose cells are either an
all-zero block `0_{m x n}` or a submatrix `W̄_{k, idx(i)}` of `Codebook8Sub` selected by an
index expression of the TPMI `i`. The overall scale is `1/sqrt outer`. A cell index
expression is `((i - off) % m) / d` (no wrap when `m = 0`). TPMIs given as explicit
matrices in the specification (single all-ones rows and similar) are stored as plain codewords
with their own scale. The block layout is parsed from the converted specification. The explicit
matrices written with nested `matrix` blocks in the conversion (Tables 29, 39, 40) are decoded
by hand from the nesting.

For every TPMI the theorems below check that the cells fit together to a matrix with eight rows
and one column per layer, that every submatrix index is in range, and that every column of the
block matrix is supported on a single block, so that its columns are orthogonal because the
columns of each submatrix are (`Codebook8Sub.orthogonal`).
-/

namespace FiveGLean.TS38211.Codebook8F

open Codebook Codebook8Sub

private def p1 : Cx := (1, 0)
private def z0 : Cx := (0, 0)

/-- Index expression `((i - off) % m) / d` (`m = 0` means no wrap). -/
structure Ix where
  off : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

def Ix.eval (x : Ix) (i : Nat) : Nat :=
  (if x.m = 0 then i - x.off else (i - x.off) % x.m) / x.d

/-- A cell of a block matrix. -/
inductive Cell
  | zero (r c : Nat)
  | sub (k : Nat) (x : Ix)
  deriving DecidableEq, Repr

/-- A TPMI range `lo..hi` with its block layout and scale `1/sqrt outer`. -/
structure Row where
  lo : Nat
  hi : Nat
  outer : Nat
  grid : List (List Cell)
  deriving DecidableEq, Repr

/-- The submatrix table `W̄_k` of codebook2 (`cb = 2`) or codebook3 (`cb = 3`). -/
def subTable (cb k : Nat) : List Cw :=
  if cb = 2 then (if k = 1 then tbl25 else if k = 2 then tbl26 else if k = 3 then tbl27 else tbl28)
  else (if k = 1 then tbl37 else tbl38)

/-- Dimensions of a cell at TPMI `i`, if its submatrix index is in range. -/
def Cell.dims (cb i : Nat) : Cell → Option (Nat × Nat)
  | .zero r c => some (r, c)
  | .sub k x => ((subTable cb k)[x.eval i]?).map fun w => (w.m.length, (w.m.headD []).length)

/-- Whether a cell holds a submatrix. -/
def Cell.isSub : Cell → Bool
  | .sub _ _ => true
  | .zero _ _ => false

/-- The grid of `row` at TPMI `i` fits an `h x w` matrix: consistent heights per grid row and
widths per grid column, every submatrix index in range, at most one submatrix per grid row and
exactly one per grid column. -/
def gridOk (cb : Nat) (h w : Nat) (g : List (List Cell)) (i : Nat) : Bool :=
  let dims := g.map fun r => r.map (Cell.dims cb i)
  let ncols := (g.headD []).length
  dims.all (·.all (·.isSome)) &&
  g.all (·.length == ncols) &&
  -- heights: all cells of a grid row agree
  (dims.all fun r => match r.headD none with
     | some d0 => r.all (fun c => match c with | some d => d.1 == d0.1 | none => false)
     | none => false) &&
  -- widths: all cells of a grid column agree
  ((List.range ncols).all fun j =>
     match (dims.headD []).getD j none with
     | some d0 => dims.all (fun r => match r.getD j none with | some d => d.2 == d0.2 | none => false)
     | none => false) &&
  -- total height and width
  (dims.map fun r => match r.headD none with | some d => d.1 | none => 0).foldl (· + ·) 0 == h &&
  ((List.range ncols).map fun j => match (dims.headD []).getD j none with | some d => d.2 | none => 0).foldl (· + ·) 0 == w &&
  -- one submatrix per grid column, at most one per grid row
  ((List.range ncols).all fun j => (g.filter fun r => (r.getD j (.zero 0 0)).isSub).length == 1) &&
  g.all fun r => (r.filter Cell.isSub).length ≤ 1

/-- All TPMIs of a row satisfy `gridOk`. -/
def rowOk (cb h w : Nat) (r : Row) : Bool :=
  (List.range (r.hi + 1 - r.lo)).all fun k => gridOk cb h w r.grid (r.lo + k)

/-- Ranges are contiguous from `start`; returns the next free TPMI. -/
def contiguous : Nat → List Row → Option Nat
  | s, [] => some s
  | s, r :: rs => if r.lo == s && s ≤ r.hi then contiguous (r.hi + 1) rs else none

/-- A table is consistent: contiguous ranges, then the explicit codewords, all well shaped. -/
def tableOk (cb h w : Nat) (rows : List Row) (extra : List Cw) : Bool :=
  match contiguous 0 rows with
  | none => false
  | some n => rows.all (rowOk cb h w) && (extra.map (·.tpmi)) == (List.range extra.length).map (n + ·) &&
      shapeOk h w extra && extra.all (fun e => colsOrthogonal e.m)

/-- Number of TPMIs of a table. -/
def count (rows : List Row) (extra : List Cw) : Nat :=
  (rows.map fun r => r.hi + 1 - r.lo).foldl (· + ·) 0 + extra.length

open Cell

/-- Table 6.3.1.5-29: `W'` for `codebook2`, single-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2618"]
def rows29 : List Row := [
  ⟨0, 15, 2, [[.sub 1 ⟨0, 0, 1⟩], [.zero 4 1]]⟩,
  ⟨16, 31, 2, [[.zero 4 1], [.sub 1 ⟨16, 0, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-29. -/
def extra29 : List Cw := [⟨32, 8, [[p1], [p1], [p1], [p1], [p1], [p1], [p1], [p1]]⟩]

/-- Table 6.3.1.5-30: `W'` for `codebook2`, two-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2644"]
def rows30 : List Row := [
  ⟨0, 7, 2, [[.sub 2 ⟨0, 0, 1⟩], [.zero 4 2]]⟩,
  ⟨8, 15, 2, [[.zero 4 2], [.sub 2 ⟨8, 0, 1⟩]]⟩,
  ⟨16, 271, 2, [[.sub 1 ⟨16, 0, 16⟩, .zero 4 1], [.zero 4 1, .sub 1 ⟨0, 16, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-30. -/
def extra30 : List Cw := []

/-- Table 6.3.1.5-31: `W'` for `codebook2`, three-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2664"]
def rows31 : List Row := [
  ⟨0, 3, 2, [[.sub 3 ⟨0, 0, 1⟩], [.zero 4 3]]⟩,
  ⟨4, 7, 2, [[.zero 4 3], [.sub 3 ⟨4, 0, 1⟩]]⟩,
  ⟨8, 135, 2, [[.sub 1 ⟨8, 0, 8⟩, .zero 4 2], [.zero 4 1, .sub 2 ⟨0, 8, 1⟩]]⟩,
  ⟨136, 263, 2, [[.sub 2 ⟨136, 0, 16⟩, .zero 4 1], [.zero 4 2, .sub 1 ⟨136, 16, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-31. -/
def extra31 : List Cw := []

/-- Table 6.3.1.5-32: `W'` for `codebook2`, four-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2690"]
def rows32 : List Row := [
  ⟨0, 1, 2, [[.sub 4 ⟨0, 0, 1⟩], [.zero 4 4]]⟩,
  ⟨2, 3, 2, [[.zero 4 4], [.sub 4 ⟨2, 0, 1⟩]]⟩,
  ⟨4, 67, 2, [[.sub 2 ⟨4, 0, 8⟩, .zero 4 2], [.zero 4 2, .sub 2 ⟨4, 8, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-32. -/
def extra32 : List Cw := []

/-- Table 6.3.1.5-33: `W'` for `codebook2`, five-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2710"]
def rows33 : List Row := [
  ⟨0, 31, 2, [[.sub 2 ⟨0, 0, 4⟩, .zero 4 3], [.zero 4 2, .sub 3 ⟨0, 4, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-33. -/
def extra33 : List Cw := []

/-- Table 6.3.1.5-34: `W'` for `codebook2`, six-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2718"]
def rows34 : List Row := [
  ⟨0, 15, 2, [[.sub 3 ⟨0, 0, 4⟩, .zero 4 3], [.zero 4 3, .sub 3 ⟨0, 4, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-34. -/
def extra34 : List Cw := []

/-- Table 6.3.1.5-35: `W'` for `codebook2`, seven-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2726"]
def rows35 : List Row := [
  ⟨0, 7, 2, [[.sub 3 ⟨0, 0, 2⟩, .zero 4 4], [.zero 4 3, .sub 4 ⟨0, 2, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-35. -/
def extra35 : List Cw := []

/-- Table 6.3.1.5-36: `W'` for `codebook2`, eight-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2734"]
def rows36 : List Row := [
  ⟨0, 3, 2, [[.sub 4 ⟨0, 0, 2⟩, .zero 4 4], [.zero 4 4, .sub 4 ⟨0, 2, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-36. -/
def extra36 : List Cw := []

/-- Table 6.3.1.5-39: `W'` for `codebook3`, single-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2768"]
def rows39 : List Row := [
  ⟨0, 3, 4, [[.sub 1 ⟨0, 0, 1⟩], [.zero 2 1], [.zero 2 1], [.zero 2 1]]⟩,
  ⟨4, 7, 4, [[.zero 2 1], [.sub 1 ⟨4, 0, 1⟩], [.zero 2 1], [.zero 2 1]]⟩,
  ⟨8, 11, 4, [[.zero 2 1], [.zero 2 1], [.sub 1 ⟨8, 0, 1⟩], [.zero 2 1]]⟩,
  ⟨12, 15, 4, [[.zero 2 1], [.zero 2 1], [.zero 2 1], [.sub 1 ⟨12, 0, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-39. -/
def extra39 : List Cw := [⟨16, 8, [[p1], [p1], [p1], [p1], [p1], [p1], [p1], [p1]]⟩]

/-- Table 6.3.1.5-40: `W'` for `codebook3`, two-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2814"]
def rows40 : List Row := [
  ⟨0, 1, 4, [[.sub 2 ⟨0, 0, 1⟩], [.zero 2 2], [.zero 2 2], [.zero 2 2]]⟩,
  ⟨2, 3, 4, [[.zero 2 2], [.sub 2 ⟨2, 0, 1⟩], [.zero 2 2], [.zero 2 2]]⟩,
  ⟨4, 5, 4, [[.zero 2 2], [.zero 2 2], [.sub 2 ⟨4, 0, 1⟩], [.zero 2 2]]⟩,
  ⟨6, 7, 4, [[.zero 2 2], [.zero 2 2], [.zero 2 2], [.sub 2 ⟨6, 0, 1⟩]]⟩,
  ⟨8, 23, 4, [[.sub 1 ⟨8, 0, 4⟩, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 4, 1⟩], [.zero 2 1, .zero 2 1], [.zero 2 1, .zero 2 1]]⟩,
  ⟨24, 39, 4, [[.sub 1 ⟨24, 0, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 4, 1⟩], [.zero 2 1, .zero 2 1]]⟩,
  ⟨40, 55, 4, [[.sub 1 ⟨40, 0, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1], [.zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨56, 71, 4, [[.zero 2 1, .zero 2 1], [.sub 1 ⟨56, 0, 4⟩, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 4, 1⟩], [.zero 2 1, .zero 2 1]]⟩,
  ⟨72, 87, 4, [[.zero 2 1, .zero 2 1], [.sub 1 ⟨72, 0, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨88, 103, 4, [[.zero 2 1, .zero 2 1], [.zero 2 1, .zero 2 1], [.sub 1 ⟨88, 0, 4⟩, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-40. -/
def extra40 : List Cw := [⟨104, 8, [[p1, z0], [p1, z0], [p1, z0], [p1, z0], [z0, p1], [z0, p1], [z0, p1], [z0, p1]]⟩]

/-- Table 6.3.1.5-41: `W'` for `codebook3`, three-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2917"]
def rows41 : List Row := [
  ⟨0, 7, 4, [[.sub 2 ⟨0, 0, 4⟩, .zero 2 1], [.zero 2 2, .sub 1 ⟨0, 4, 1⟩], [.zero 2 2, .zero 2 1], [.zero 2 2, .zero 2 1]]⟩,
  ⟨8, 15, 4, [[.sub 2 ⟨8, 0, 4⟩, .zero 2 1], [.zero 2 2, .zero 2 1], [.zero 2 2, .sub 1 ⟨0, 4, 1⟩], [.zero 2 2, .zero 2 1]]⟩,
  ⟨16, 23, 4, [[.sub 2 ⟨16, 0, 4⟩, .zero 2 1], [.zero 2 2, .zero 2 1], [.zero 2 2, .zero 2 1], [.zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨24, 31, 4, [[.zero 2 2, .zero 2 1], [.sub 2 ⟨24, 0, 4⟩, .zero 2 1], [.zero 2 2, .sub 1 ⟨0, 4, 1⟩], [.zero 2 2, .zero 2 1]]⟩,
  ⟨32, 39, 4, [[.zero 2 2, .zero 2 1], [.sub 2 ⟨32, 0, 4⟩, .zero 2 1], [.zero 2 2, .zero 2 1], [.zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨40, 47, 4, [[.zero 2 2, .zero 2 1], [.zero 2 2, .zero 2 1], [.sub 2 ⟨40, 0, 4⟩, .zero 2 1], [.zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨48, 111, 4, [[.sub 1 ⟨48, 0, 16⟩, .zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 16, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1, .sub 1 ⟨0, 4, 1⟩], [.zero 2 1, .zero 2 1, .zero 2 1]]⟩,
  ⟨112, 175, 4, [[.sub 1 ⟨112, 0, 16⟩, .zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 16, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1, .zero 2 1], [.zero 2 1, .zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨176, 239, 4, [[.sub 1 ⟨176, 0, 16⟩, .zero 2 1, .zero 2 1], [.zero 2 1, .zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 16, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨240, 303, 4, [[.zero 2 1, .zero 2 1, .zero 2 1], [.sub 1 ⟨240, 0, 16⟩, .zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 16, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-41. -/
def extra41 : List Cw := [⟨304, 8, [[p1, z0, z0], [p1, z0, z0], [p1, z0, z0], [p1, z0, z0], [z0, p1, z0], [z0, p1, z0], [z0, z0, p1], [z0, z0, p1]]⟩]

/-- Table 6.3.1.5-42: `W'` for `codebook3`, four-layer transmission. -/
@[req "REQ-38211-6.3.1.5-3003"]
def rows42 : List Row := [
  ⟨0, 255, 4, [[.sub 1 ⟨0, 0, 64⟩, .zero 2 1, .zero 2 1, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 64, 16⟩, .zero 2 1, .zero 2 1], [.zero 2 1, .zero 2 1, .sub 1 ⟨0, 16, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1, .zero 2 1, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨256, 259, 4, [[.sub 2 ⟨256, 0, 2⟩, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 2, 1⟩], [.zero 2 2, .zero 2 2], [.zero 2 2, .zero 2 2]]⟩,
  ⟨260, 263, 4, [[.sub 2 ⟨260, 0, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 2, 1⟩], [.zero 2 2, .zero 2 2]]⟩,
  ⟨264, 267, 4, [[.sub 2 ⟨264, 0, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 2], [.zero 2 2, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 2, 1⟩]]⟩,
  ⟨268, 271, 4, [[.zero 2 2, .zero 2 2], [.sub 2 ⟨268, 0, 2⟩, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 2, 1⟩], [.zero 2 2, .zero 2 2]]⟩,
  ⟨272, 275, 4, [[.zero 2 2, .zero 2 2], [.sub 2 ⟨272, 0, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 2, 1⟩]]⟩,
  ⟨276, 279, 4, [[.zero 2 2, .zero 2 2], [.zero 2 2, .zero 2 2], [.sub 2 ⟨276, 0, 2⟩, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 2, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-42. -/
def extra42 : List Cw := []

/-- Table 6.3.1.5-43: `W'` for `codebook3`, five-layer transmission. -/
@[req "REQ-38211-6.3.1.5-3061"]
def rows43 : List Row := [
  ⟨0, 15, 4, [[.sub 2 ⟨0, 0, 8⟩, .zero 2 2, .zero 2 1], [.zero 2 2, .zero 2 2, .zero 2 1], [.zero 2 2, .sub 2 ⟨0, 8, 4⟩, .zero 2 1], [.zero 2 2, .zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨16, 31, 4, [[.zero 2 2, .zero 2 2, .zero 2 1], [.sub 2 ⟨16, 0, 8⟩, .zero 2 2, .zero 2 1], [.zero 2 2, .sub 2 ⟨0, 8, 4⟩, .zero 2 1], [.zero 2 2, .zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩,
  ⟨32, 159, 4, [[.sub 1 ⟨32, 0, 32⟩, .zero 2 1, .zero 2 2, .zero 2 1], [.zero 2 1, .sub 1 ⟨0, 32, 8⟩, .zero 2 2, .zero 2 1], [.zero 2 1, .zero 2 1, .sub 2 ⟨0, 8, 4⟩, .zero 2 1], [.zero 2 1, .zero 2 1, .zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-43. -/
def extra43 : List Cw := []

/-- Table 6.3.1.5-44: `W'` for `codebook3`, six-layer transmission. -/
@[req "REQ-38211-6.3.1.5-3087"]
def rows44 : List Row := [
  ⟨0, 7, 4, [[.sub 2 ⟨0, 0, 4⟩, .zero 2 2, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 4, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 2, .sub 2 ⟨0, 2, 1⟩], [.zero 2 2, .zero 2 2, .zero 2 2]]⟩,
  ⟨8, 15, 4, [[.sub 2 ⟨8, 0, 4⟩, .zero 2 2, .zero 2 2], [.zero 2 2, .zero 2 2, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 4, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 2, .sub 2 ⟨0, 2, 1⟩]]⟩,
  ⟨16, 79, 4, [[.sub 2 ⟨16, 0, 32⟩, .zero 2 1, .zero 2 2, .zero 2 1], [.zero 2 2, .sub 1 ⟨16, 32, 8⟩, .zero 2 2, .zero 2 1], [.zero 2 2, .zero 2 1, .sub 2 ⟨0, 8, 4⟩, .zero 2 1], [.zero 2 2, .zero 2 1, .zero 2 2, .sub 1 ⟨0, 4, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-44. -/
def extra44 : List Cw := []

/-- Table 6.3.1.5-45: `W'` for `codebook3`, seven-layer transmission. -/
@[req "REQ-38211-6.3.1.5-3113"]
def rows45 : List Row := [
  ⟨0, 31, 4, [[.sub 2 ⟨0, 0, 16⟩, .zero 2 1, .zero 2 2, .zero 2 2], [.zero 2 2, .sub 1 ⟨0, 16, 4⟩, .zero 2 2, .zero 2 2], [.zero 2 2, .zero 2 1, .sub 2 ⟨0, 4, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 1, .zero 2 2, .sub 2 ⟨0, 2, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-45. -/
def extra45 : List Cw := []

/-- Table 6.3.1.5-46: `W'` for `codebook3`, eight-layer transmission. -/
@[req "REQ-38211-6.3.1.5-3123"]
def rows46 : List Row := [
  ⟨0, 15, 4, [[.sub 2 ⟨0, 0, 8⟩, .zero 2 2, .zero 2 2, .zero 2 2], [.zero 2 2, .sub 2 ⟨0, 8, 4⟩, .zero 2 2, .zero 2 2], [.zero 2 2, .zero 2 2, .sub 2 ⟨0, 4, 2⟩, .zero 2 2], [.zero 2 2, .zero 2 2, .zero 2 2, .sub 2 ⟨0, 2, 1⟩]]⟩]

/-- Explicit codewords of Table 6.3.1.5-46. -/
def extra46 : List Cw := []

theorem all_tables_ok :
    tableOk 2 8 1 rows29 extra29 = true ∧
    tableOk 2 8 2 rows30 extra30 = true ∧
    tableOk 2 8 3 rows31 extra31 = true ∧
    tableOk 2 8 4 rows32 extra32 = true ∧
    tableOk 2 8 5 rows33 extra33 = true ∧
    tableOk 2 8 6 rows34 extra34 = true ∧
    tableOk 2 8 7 rows35 extra35 = true ∧
    tableOk 2 8 8 rows36 extra36 = true ∧
    tableOk 3 8 1 rows39 extra39 = true ∧
    tableOk 3 8 2 rows40 extra40 = true ∧
    tableOk 3 8 3 rows41 extra41 = true ∧
    tableOk 3 8 4 rows42 extra42 = true ∧
    tableOk 3 8 5 rows43 extra43 = true ∧
    tableOk 3 8 6 rows44 extra44 = true ∧
    tableOk 3 8 7 rows45 extra45 = true ∧
    tableOk 3 8 8 rows46 extra46 = true := by
  decide +kernel

theorem counts : [count rows29 extra29, count rows30 extra30, count rows31 extra31, count rows32 extra32, count rows33 extra33, count rows34 extra34, count rows35 extra35, count rows36 extra36, count rows39 extra39, count rows40 extra40, count rows41 extra41, count rows42 extra42, count rows43 extra43, count rows44 extra44, count rows45 extra45, count rows46 extra46] =
    [33, 272, 264, 68, 32, 16, 8, 4, 17, 105, 305, 280, 160, 80, 32, 16] := by decide +kernel

end FiveGLean.TS38211.Codebook8F
