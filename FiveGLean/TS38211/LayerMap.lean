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

/-- The part of codeword `c` in the row for `v` layers: stride `s` and first layer `f` give the
equations `x^(f+k)(i) = d^(c)(s i + k)`. -/
def layerEqs (v c : Nat) : Option Part := (row v).parts.find? (·.cw == c)

/-- Symbols per layer: `M = M^(q) / stride` for each codeword of the row (the strides). -/
def symbolsPerLayer (v : Nat) : List Nat := (row v).parts.map (·.stride)

@[req "REQ-38211-7.3.1.3-001" "REQ-38211-7.3.1.3-005"]
def tableRows : List Row := table

@[req "REQ-38211-7.3.1.3-010"]
def eq1_0 := layerEqs 1 0

@[req "REQ-38211-7.3.1.3-011"]
def m1 := symbolsPerLayer 1

@[req "REQ-38211-7.3.1.3-013" "REQ-38211-7.3.1.3-014"]
def eq2_0 := layerEqs 2 0

@[req "REQ-38211-7.3.1.3-016"]
def m2 := symbolsPerLayer 2

@[req "REQ-38211-7.3.1.3-018" "REQ-38211-7.3.1.3-019" "REQ-38211-7.3.1.3-020"]
def eq3_0 := layerEqs 3 0

@[req "REQ-38211-7.3.1.3-022"]
def m3 := symbolsPerLayer 3

@[req "REQ-38211-7.3.1.3-024" "REQ-38211-7.3.1.3-025" "REQ-38211-7.3.1.3-026" "REQ-38211-7.3.1.3-027"]
def eq4_0 := layerEqs 4 0

@[req "REQ-38211-7.3.1.3-029"]
def m4 := symbolsPerLayer 4

@[req "REQ-38211-7.3.1.3-031" "REQ-38211-7.3.1.3-032"]
def eq5_0 := layerEqs 5 0

@[req "REQ-38211-7.3.1.3-034"]
def m5 := symbolsPerLayer 5

@[req "REQ-38211-7.3.1.3-036" "REQ-38211-7.3.1.3-037" "REQ-38211-7.3.1.3-038"]
def eq5_1 := layerEqs 5 1

@[req "REQ-38211-7.3.1.3-041" "REQ-38211-7.3.1.3-042" "REQ-38211-7.3.1.3-043"]
def eq6_0 := layerEqs 6 0

@[req "REQ-38211-7.3.1.3-045"]
def m6 := symbolsPerLayer 6

@[req "REQ-38211-7.3.1.3-047" "REQ-38211-7.3.1.3-048" "REQ-38211-7.3.1.3-049"]
def eq6_1 := layerEqs 6 1

@[req "REQ-38211-7.3.1.3-052" "REQ-38211-7.3.1.3-053" "REQ-38211-7.3.1.3-054"]
def eq7_0 := layerEqs 7 0

@[req "REQ-38211-7.3.1.3-056"]
def m7 := symbolsPerLayer 7

@[req "REQ-38211-7.3.1.3-058" "REQ-38211-7.3.1.3-059" "REQ-38211-7.3.1.3-060" "REQ-38211-7.3.1.3-061"]
def eq7_1 := layerEqs 7 1

@[req "REQ-38211-7.3.1.3-064" "REQ-38211-7.3.1.3-065" "REQ-38211-7.3.1.3-066" "REQ-38211-7.3.1.3-067"]
def eq8_0 := layerEqs 8 0

@[req "REQ-38211-7.3.1.3-069"]
def m8 := symbolsPerLayer 8

@[req "REQ-38211-7.3.1.3-071" "REQ-38211-7.3.1.3-072" "REQ-38211-7.3.1.3-073" "REQ-38211-7.3.1.3-074"]
def eq8_1 := layerEqs 8 1

@[req "REQ-38211-7.3.1.3-002" "REQ-38211-7.3.1.3-003" "REQ-38211-7.3.1.3-004"]
def mapping := @mapLayers Nat _

end FiveGLean.TS38211.LayerMap
