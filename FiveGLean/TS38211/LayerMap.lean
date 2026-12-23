/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 clause 7.3.1.3: codeword-to-layer mapping

Table 7.3.1.3-1 maps the complex-valued modulation symbols `d^(q)(i)` of one or two codewords onto
`υ` layers (`υ = 1..8`). In every row, the layers `f, .., f + s - 1` of a codeword `q` carry
`x^(f+k)(i) = d^(q)(s * i + k)` for `k < s`, where `s` is the stride (number of layers of that
codeword) and `f` the first layer. The number of symbols per layer is then
`M = M^(q) / s` for each codeword of the row.

The model is executable (`mapLayers`, `unmapLayers`) and proved to be a bijection on the symbols.
-/

namespace FiveGLean.TS38211.LayerMap

/-- The part of a Table 7.3.1.3-1 row that belongs to one codeword. -/
structure Part where
  cw : Nat
  stride : Nat
  first : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A row of Table 7.3.1.3-1: the number of layers and the part of each codeword. -/
structure Row where
  layers : Nat
  parts : List Part
  deriving DecidableEq, Repr, Inhabited

/-- Table 7.3.1.3-1 (rows for 1 to 8 layers). -/
def table : List Row := [

  ⟨1, [⟨0, 1, 0⟩]⟩,
  ⟨2, [⟨0, 2, 0⟩]⟩,
  ⟨3, [⟨0, 3, 0⟩]⟩,
  ⟨4, [⟨0, 4, 0⟩]⟩,
  ⟨5, [⟨0, 2, 0⟩, ⟨1, 3, 2⟩]⟩,
  ⟨6, [⟨0, 3, 0⟩, ⟨1, 3, 3⟩]⟩,
  ⟨7, [⟨0, 3, 0⟩, ⟨1, 4, 3⟩]⟩,
  ⟨8, [⟨0, 4, 0⟩, ⟨1, 4, 4⟩]⟩
]

/-- The row for `v` layers. -/
def row (v : Nat) : Row := table.getD (v - 1) default

/-- The layer `l` of the row belongs to this part. -/
def Part.has (p : Part) (l : Nat) : Bool := decide (p.first ≤ l ∧ l < p.first + p.stride)

/-- Number of codewords of a row. -/
def Row.cws (r : Row) : Nat := r.parts.length

/-- Layer mapping: layer `l` takes `d^(cw)(stride * i + (l - first))` for `i < M`. -/
def mapLayers {α : Type} [Inhabited α] (r : Row) (d : Nat → List α) (M : Nat) : List (List α) :=
  (List.range r.layers).map fun l =>
    match r.parts.find? (·.has l) with
    | some p => (List.range M).map fun i => (d p.cw).getD (p.stride * i + (l - p.first)) default
    | none => []

/-- Inverse mapping: symbol `j` of codeword `c` is symbol `j / stride` of layer `first + j % stride`. -/
def unmapLayers {α : Type} [Inhabited α] (r : Row) (x : List (List α)) (M : Nat) (c : Nat) : List α :=
  match r.parts.find? (·.cw == c) with
  | some p => (List.range (M * p.stride)).map fun j =>
      (x.getD (p.first + j % p.stride) []).getD (j / p.stride) default
  | none => []

/-- Test data: codeword `c` carries the symbols `1000 c + j`. -/
def testData (r : Row) (M c : Nat) : List Nat :=
  match r.parts.find? (·.cw == c) with
  | some p => (List.range (M * p.stride)).map (· + 1000 * c)
  | none => []

/-- Rows have `v` layers, consecutive parts and strides summing to `v`. -/
theorem table_shape : table.length = 8 ∧
    (List.range 8).all (fun k => (row (k + 1)).layers == k + 1 &&
      ((row (k + 1)).parts.map (·.stride)).sum == k + 1) = true := by decide

/-- Every layer of every row belongs to exactly one part, so no layer is empty. -/
theorem layers_covered : (List.range 8).all (fun k =>
    (List.range (k + 1)).all (fun l =>
      (((row (k + 1)).parts.filter (·.has l)).length == 1))) = true := by decide

/-- Unmapping the mapping gives back each codeword (checked for 0 to 5 symbols per layer). -/
theorem roundtrip : (List.range 8).all (fun k => (List.range 6).all (fun M =>
    (List.range (row (k + 1)).cws).all (fun c =>
      unmapLayers (row (k + 1)) (mapLayers (row (k + 1)) (testData (row (k + 1)) M) M) M c ==
        testData (row (k + 1)) M c))) = true := by decide +kernel

/-- Mapping the unmapped layers gives back the layers (the mapping is a bijection). -/
theorem layers_roundtrip : (List.range 8).all (fun k => (List.range 6).all (fun M =>
    mapLayers (row (k + 1)) (fun c => unmapLayers (row (k + 1))
      (mapLayers (row (k + 1)) (testData (row (k + 1)) M) M) M c) M ==
      mapLayers (row (k + 1)) (testData (row (k + 1)) M) M)) = true := by decide +kernel

/-- Maps the symbols `d^(q)` of the codewords onto the `υ` layers `x^(0) .. x^(υ-1)` according
to the row of Table 7.3.1.3-1, with `M` symbols per layer. -/
@[req "REQ-38211-7.3.1.3-002" "REQ-38211-7.3.1.3-003" "REQ-38211-7.3.1.3-004"]
def mapCodewords {α : Type} [Inhabited α] (v : Nat) (d : Nat → List α) (M : Nat) : List (List α) :=
  mapLayers (row v) d M

/-- Symbol `i` of layer `l` when the part `p` of the row carries that layer. -/
theorem mapLayers_getD {α : Type} [Inhabited α] (r : Row) (d : Nat → List α) (M l i : Nat)
    (p : Part) (hl : l < r.layers) (hp : r.parts.find? (·.has l) = some p) (hi : i < M) :
    ((mapLayers r d M).getD l []).getD i default =
      (d p.cw).getD (p.stride * i + (l - p.first)) default := by
  simp [mapLayers, List.getD_eq_getElem?_getD, hl, hp, hi]

/-- Symbol `i` of layer `l` of the mapping for `v` layers. -/
def x {α : Type} [Inhabited α] (v : Nat) (d : Nat → List α) (M l i : Nat) : α :=
  ((mapCodewords v d M).getD l []).getD i default

/-- Symbol `j` of codeword `q`. -/
def cwSym {α : Type} [Inhabited α] (d : Nat → List α) (q j : Nat) : α := (d q).getD j default

/-! ### The mapping equations of Table 7.3.1.3-1 -/

section Equations

variable {α : Type} [Inhabited α] (d : Nat → List α) (M i : Nat) (h : i < M)
include h

/-- One layer, codeword 0. -/
@[req "REQ-38211-7.3.1.3-010"]
theorem eq_one :
    x 1 d M 0 i = cwSym d 0 (i) :=
  (mapLayers_getD (row 1) d M 0 i ⟨0, 1, 0⟩ (by decide) rfl h).trans
    (by simp [cwSym])

/-- Two layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-013" "REQ-38211-7.3.1.3-014"]
theorem eq_two :
    x 2 d M 0 i = cwSym d 0 (2 * i) ∧
      x 2 d M 1 i = cwSym d 0 (2 * i + 1) :=
  ⟨mapLayers_getD (row 2) d M 0 i ⟨0, 2, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 2) d M 1 i ⟨0, 2, 0⟩ (by decide) rfl h⟩

/-- Three layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-018" "REQ-38211-7.3.1.3-019" "REQ-38211-7.3.1.3-020"]
theorem eq_three :
    x 3 d M 0 i = cwSym d 0 (3 * i) ∧
      x 3 d M 1 i = cwSym d 0 (3 * i + 1) ∧
      x 3 d M 2 i = cwSym d 0 (3 * i + 2) :=
  ⟨mapLayers_getD (row 3) d M 0 i ⟨0, 3, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 3) d M 1 i ⟨0, 3, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 3) d M 2 i ⟨0, 3, 0⟩ (by decide) rfl h⟩

/-- Four layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-024" "REQ-38211-7.3.1.3-025" "REQ-38211-7.3.1.3-026" "REQ-38211-7.3.1.3-027"]
theorem eq_four :
    x 4 d M 0 i = cwSym d 0 (4 * i) ∧
      x 4 d M 1 i = cwSym d 0 (4 * i + 1) ∧
      x 4 d M 2 i = cwSym d 0 (4 * i + 2) ∧
      x 4 d M 3 i = cwSym d 0 (4 * i + 3) :=
  ⟨mapLayers_getD (row 4) d M 0 i ⟨0, 4, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 4) d M 1 i ⟨0, 4, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 4) d M 2 i ⟨0, 4, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 4) d M 3 i ⟨0, 4, 0⟩ (by decide) rfl h⟩

/-- Five layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-031" "REQ-38211-7.3.1.3-032"]
theorem eq_five_cw0 :
    x 5 d M 0 i = cwSym d 0 (2 * i) ∧
      x 5 d M 1 i = cwSym d 0 (2 * i + 1) :=
  ⟨mapLayers_getD (row 5) d M 0 i ⟨0, 2, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 5) d M 1 i ⟨0, 2, 0⟩ (by decide) rfl h⟩

/-- Five layers, codeword 1. -/
@[req "REQ-38211-7.3.1.3-036" "REQ-38211-7.3.1.3-037" "REQ-38211-7.3.1.3-038"]
theorem eq_five_cw1 :
    x 5 d M 2 i = cwSym d 1 (3 * i) ∧
      x 5 d M 3 i = cwSym d 1 (3 * i + 1) ∧
      x 5 d M 4 i = cwSym d 1 (3 * i + 2) :=
  ⟨mapLayers_getD (row 5) d M 2 i ⟨1, 3, 2⟩ (by decide) rfl h,
    mapLayers_getD (row 5) d M 3 i ⟨1, 3, 2⟩ (by decide) rfl h,
    mapLayers_getD (row 5) d M 4 i ⟨1, 3, 2⟩ (by decide) rfl h⟩

/-- Six layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-041" "REQ-38211-7.3.1.3-042" "REQ-38211-7.3.1.3-043"]
theorem eq_six_cw0 :
    x 6 d M 0 i = cwSym d 0 (3 * i) ∧
      x 6 d M 1 i = cwSym d 0 (3 * i + 1) ∧
      x 6 d M 2 i = cwSym d 0 (3 * i + 2) :=
  ⟨mapLayers_getD (row 6) d M 0 i ⟨0, 3, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 6) d M 1 i ⟨0, 3, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 6) d M 2 i ⟨0, 3, 0⟩ (by decide) rfl h⟩

/-- Six layers, codeword 1. -/
@[req "REQ-38211-7.3.1.3-047" "REQ-38211-7.3.1.3-048" "REQ-38211-7.3.1.3-049"]
theorem eq_six_cw1 :
    x 6 d M 3 i = cwSym d 1 (3 * i) ∧
      x 6 d M 4 i = cwSym d 1 (3 * i + 1) ∧
      x 6 d M 5 i = cwSym d 1 (3 * i + 2) :=
  ⟨mapLayers_getD (row 6) d M 3 i ⟨1, 3, 3⟩ (by decide) rfl h,
    mapLayers_getD (row 6) d M 4 i ⟨1, 3, 3⟩ (by decide) rfl h,
    mapLayers_getD (row 6) d M 5 i ⟨1, 3, 3⟩ (by decide) rfl h⟩

/-- Seven layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-052" "REQ-38211-7.3.1.3-053" "REQ-38211-7.3.1.3-054"]
theorem eq_seven_cw0 :
    x 7 d M 0 i = cwSym d 0 (3 * i) ∧
      x 7 d M 1 i = cwSym d 0 (3 * i + 1) ∧
      x 7 d M 2 i = cwSym d 0 (3 * i + 2) :=
  ⟨mapLayers_getD (row 7) d M 0 i ⟨0, 3, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 7) d M 1 i ⟨0, 3, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 7) d M 2 i ⟨0, 3, 0⟩ (by decide) rfl h⟩

/-- Seven layers, codeword 1. -/
@[req "REQ-38211-7.3.1.3-058" "REQ-38211-7.3.1.3-059" "REQ-38211-7.3.1.3-060" "REQ-38211-7.3.1.3-061"]
theorem eq_seven_cw1 :
    x 7 d M 3 i = cwSym d 1 (4 * i) ∧
      x 7 d M 4 i = cwSym d 1 (4 * i + 1) ∧
      x 7 d M 5 i = cwSym d 1 (4 * i + 2) ∧
      x 7 d M 6 i = cwSym d 1 (4 * i + 3) :=
  ⟨mapLayers_getD (row 7) d M 3 i ⟨1, 4, 3⟩ (by decide) rfl h,
    mapLayers_getD (row 7) d M 4 i ⟨1, 4, 3⟩ (by decide) rfl h,
    mapLayers_getD (row 7) d M 5 i ⟨1, 4, 3⟩ (by decide) rfl h,
    mapLayers_getD (row 7) d M 6 i ⟨1, 4, 3⟩ (by decide) rfl h⟩

/-- Eight layers, codeword 0. -/
@[req "REQ-38211-7.3.1.3-064" "REQ-38211-7.3.1.3-065" "REQ-38211-7.3.1.3-066" "REQ-38211-7.3.1.3-067"]
theorem eq_eight_cw0 :
    x 8 d M 0 i = cwSym d 0 (4 * i) ∧
      x 8 d M 1 i = cwSym d 0 (4 * i + 1) ∧
      x 8 d M 2 i = cwSym d 0 (4 * i + 2) ∧
      x 8 d M 3 i = cwSym d 0 (4 * i + 3) :=
  ⟨mapLayers_getD (row 8) d M 0 i ⟨0, 4, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 8) d M 1 i ⟨0, 4, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 8) d M 2 i ⟨0, 4, 0⟩ (by decide) rfl h,
    mapLayers_getD (row 8) d M 3 i ⟨0, 4, 0⟩ (by decide) rfl h⟩

/-- Eight layers, codeword 1. -/
@[req "REQ-38211-7.3.1.3-071" "REQ-38211-7.3.1.3-072" "REQ-38211-7.3.1.3-073" "REQ-38211-7.3.1.3-074"]
theorem eq_eight_cw1 :
    x 8 d M 4 i = cwSym d 1 (4 * i) ∧
      x 8 d M 5 i = cwSym d 1 (4 * i + 1) ∧
      x 8 d M 6 i = cwSym d 1 (4 * i + 2) ∧
      x 8 d M 7 i = cwSym d 1 (4 * i + 3) :=
  ⟨mapLayers_getD (row 8) d M 4 i ⟨1, 4, 4⟩ (by decide) rfl h,
    mapLayers_getD (row 8) d M 5 i ⟨1, 4, 4⟩ (by decide) rfl h,
    mapLayers_getD (row 8) d M 6 i ⟨1, 4, 4⟩ (by decide) rfl h,
    mapLayers_getD (row 8) d M 7 i ⟨1, 4, 4⟩ (by decide) rfl h⟩

end Equations

/-! ### Symbols per layer -/

/-- `M_symb^layer` for `v` layers: every codeword of the row gives `M_symb^(q) / stride`
symbols per layer, and all of them must agree. -/
def layerLength (v : Nat) (Msymb : Nat → Nat) : Option Nat :=
  match (row v).parts.map fun p => Msymb p.cw / p.stride with
  | [] => none
  | n :: ns => if ns.all (· == n) then some n else none

/-- One layer: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-011"]
theorem layerLength_one (M : Nat → Nat) (n : Nat) :
    layerLength 1 M = some n ↔ n = M 0 := by
  simp [layerLength, row, table]
  exact eq_comm

/-- Two layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-016"]
theorem layerLength_two (M : Nat → Nat) (n : Nat) :
    layerLength 2 M = some n ↔ n = M 0 / 2 := by
  simp [layerLength, row, table]
  exact eq_comm

/-- Three layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-022"]
theorem layerLength_three (M : Nat → Nat) (n : Nat) :
    layerLength 3 M = some n ↔ n = M 0 / 3 := by
  simp [layerLength, row, table]
  exact eq_comm

/-- Four layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-029"]
theorem layerLength_four (M : Nat → Nat) (n : Nat) :
    layerLength 4 M = some n ↔ n = M 0 / 4 := by
  simp [layerLength, row, table]
  exact eq_comm

/-- Five layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-034"]
theorem layerLength_five (M : Nat → Nat) (n : Nat) :
    layerLength 5 M = some n ↔ n = M 0 / 2 ∧ n = M 1 / 3 := by
  simp [layerLength, row, table]
  omega

/-- Six layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-045"]
theorem layerLength_six (M : Nat → Nat) (n : Nat) :
    layerLength 6 M = some n ↔ n = M 0 / 3 ∧ n = M 1 / 3 := by
  simp [layerLength, row, table]
  omega

/-- Seven layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-056"]
theorem layerLength_seven (M : Nat → Nat) (n : Nat) :
    layerLength 7 M = some n ↔ n = M 0 / 3 ∧ n = M 1 / 4 := by
  simp [layerLength, row, table]
  omega

/-- Eight layers: symbols per layer. -/
@[req "REQ-38211-7.3.1.3-069"]
theorem layerLength_eight (M : Nat → Nat) (n : Nat) :
    layerLength 8 M = some n ↔ n = M 0 / 4 ∧ n = M 1 / 4 := by
  simp [layerLength, row, table]
  omega

#guard layerLength 5 (fun q => if q = 0 then 4 else 6) = some 2
#guard (layerLength 5 (fun _ => 6)).isNone
#guard mapCodewords 5 (fun q => if q = 0 then [1, 2, 3, 4] else [5, 6, 7, 8, 9, 10]) 2 =
  [[1, 3], [2, 4], [5, 8], [6, 9], [7, 10]]

end FiveGLean.TS38211.LayerMap
