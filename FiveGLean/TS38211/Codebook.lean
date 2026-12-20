/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 uplink precoder codebooks for two and four antenna ports (Tables 6.3.1.5-1 to 6.3.1.5-7)

Each codeword is stored as an integer matrix over the Gaussian integers (`Int × Int` is
`re + j im`) together with the squared reciprocal `s2` of its scale factor, so that
`W = M / sqrt s2` (`1/2` is `s2 = 4`, `1/sqrt 2` is `s2 = 2`, `1/(2 sqrt 2)` is `s2 = 8`,
`1/(2 sqrt 3)` is `s2 = 12`, `1/4` is `s2 = 16`). Tables 2 to 7 are parsed from the converted
specification; Table 1 lost four of its six codewords in the conversion (AMB-3856) and
TPMI 2 to 5 are written from knowledge (docs/FROM_MEMORY.md).
-/

namespace FiveGLean.TS38211.Codebook

/-- A complex entry `re + j im` with integer parts. -/
abbrev Cx := Int × Int

/-- One codeword: TPMI index, squared reciprocal scale and the matrix by rows. -/
structure Cw where
  tpmi : Nat
  s2 : Nat
  m : List (List Cx)
  deriving DecidableEq, Repr

private def p1 : Cx := (1, 0)
private def m1 : Cx := (-1, 0)
private def pj : Cx := (0, 1)
private def mj : Cx := (0, -1)
private def z0 : Cx := (0, 0)

/-- Table 6.3.1.5-1 (single-layer, two antenna ports). TPMI 0 and 1 are from the converted text, 2 to 5 from knowledge. -/
@[req "REQ-38211-6.3.1.5-031"]
def tbl1 : List Cw := [
  ⟨0, 2, [[p1], [z0]]⟩,
  ⟨1, 2, [[z0], [p1]]⟩,
  ⟨2, 2, [[p1], [p1]]⟩,
  ⟨3, 2, [[p1], [m1]]⟩,
  ⟨4, 2, [[p1], [pj]]⟩,
  ⟨5, 2, [[p1], [mj]]⟩]

/-- Table 6.3.1.5-2 (single-layer, four antenna ports, transform precoding enabled). -/
@[req "REQ-38211-6.3.1.5-039"]
def tbl2 : List Cw := [
  ⟨0, 4, [[p1], [z0], [z0], [z0]]⟩,
  ⟨1, 4, [[z0], [p1], [z0], [z0]]⟩,
  ⟨2, 4, [[z0], [z0], [p1], [z0]]⟩,
  ⟨3, 4, [[z0], [z0], [z0], [p1]]⟩,
  ⟨4, 4, [[p1], [z0], [p1], [z0]]⟩,
  ⟨5, 4, [[p1], [z0], [m1], [z0]]⟩,
  ⟨6, 4, [[p1], [z0], [pj], [z0]]⟩,
  ⟨7, 4, [[p1], [z0], [mj], [z0]]⟩,
  ⟨8, 4, [[z0], [p1], [z0], [p1]]⟩,
  ⟨9, 4, [[z0], [p1], [z0], [m1]]⟩,
  ⟨10, 4, [[z0], [p1], [z0], [pj]]⟩,
  ⟨11, 4, [[z0], [p1], [z0], [mj]]⟩,
  ⟨12, 4, [[p1], [p1], [p1], [m1]]⟩,
  ⟨13, 4, [[p1], [p1], [pj], [pj]]⟩,
  ⟨14, 4, [[p1], [p1], [m1], [p1]]⟩,
  ⟨15, 4, [[p1], [p1], [mj], [mj]]⟩,
  ⟨16, 4, [[p1], [pj], [p1], [pj]]⟩,
  ⟨17, 4, [[p1], [pj], [pj], [p1]]⟩,
  ⟨18, 4, [[p1], [pj], [m1], [mj]]⟩,
  ⟨19, 4, [[p1], [pj], [mj], [m1]]⟩,
  ⟨20, 4, [[p1], [m1], [p1], [p1]]⟩,
  ⟨21, 4, [[p1], [m1], [pj], [mj]]⟩,
  ⟨22, 4, [[p1], [m1], [m1], [m1]]⟩,
  ⟨23, 4, [[p1], [m1], [mj], [pj]]⟩,
  ⟨24, 4, [[p1], [mj], [p1], [mj]]⟩,
  ⟨25, 4, [[p1], [mj], [pj], [m1]]⟩,
  ⟨26, 4, [[p1], [mj], [m1], [pj]]⟩,
  ⟨27, 4, [[p1], [mj], [mj], [p1]]⟩]

/-- Table 6.3.1.5-3 (single-layer, four antenna ports, transform precoding disabled). -/
@[req "REQ-38211-6.3.1.5-127"]
def tbl3 : List Cw := [
  ⟨0, 4, [[p1], [z0], [z0], [z0]]⟩,
  ⟨1, 4, [[z0], [p1], [z0], [z0]]⟩,
  ⟨2, 4, [[z0], [z0], [p1], [z0]]⟩,
  ⟨3, 4, [[z0], [z0], [z0], [p1]]⟩,
  ⟨4, 4, [[p1], [z0], [p1], [z0]]⟩,
  ⟨5, 4, [[p1], [z0], [m1], [z0]]⟩,
  ⟨6, 4, [[p1], [z0], [pj], [z0]]⟩,
  ⟨7, 4, [[p1], [z0], [mj], [z0]]⟩,
  ⟨8, 4, [[z0], [p1], [z0], [p1]]⟩,
  ⟨9, 4, [[z0], [p1], [z0], [m1]]⟩,
  ⟨10, 4, [[z0], [p1], [z0], [pj]]⟩,
  ⟨11, 4, [[z0], [p1], [z0], [mj]]⟩,
  ⟨12, 4, [[p1], [p1], [p1], [p1]]⟩,
  ⟨13, 4, [[p1], [p1], [pj], [pj]]⟩,
  ⟨14, 4, [[p1], [p1], [m1], [m1]]⟩,
  ⟨15, 4, [[p1], [p1], [mj], [mj]]⟩,
  ⟨16, 4, [[p1], [pj], [p1], [pj]]⟩,
  ⟨17, 4, [[p1], [pj], [pj], [m1]]⟩,
  ⟨18, 4, [[p1], [pj], [m1], [mj]]⟩,
  ⟨19, 4, [[p1], [pj], [mj], [p1]]⟩,
  ⟨20, 4, [[p1], [m1], [p1], [m1]]⟩,
  ⟨21, 4, [[p1], [m1], [pj], [mj]]⟩,
  ⟨22, 4, [[p1], [m1], [m1], [p1]]⟩,
  ⟨23, 4, [[p1], [m1], [mj], [pj]]⟩,
  ⟨24, 4, [[p1], [mj], [p1], [mj]]⟩,
  ⟨25, 4, [[p1], [mj], [pj], [p1]]⟩,
  ⟨26, 4, [[p1], [mj], [m1], [pj]]⟩,
  ⟨27, 4, [[p1], [mj], [mj], [m1]]⟩]

/-- Table 6.3.1.5-4 (two-layer, two antenna ports, transform precoding disabled). -/
@[req "REQ-38211-6.3.1.5-215"]
def tbl4 : List Cw := [
  ⟨0, 2, [[p1, z0], [z0, p1]]⟩,
  ⟨1, 4, [[p1, p1], [p1, m1]]⟩,
  ⟨2, 4, [[p1, p1], [pj, mj]]⟩]

/-- Table 6.3.1.5-5 (two-layer, four antenna ports, transform precoding disabled). -/
@[req "REQ-38211-6.3.1.5-226"]
def tbl5 : List Cw := [
  ⟨0, 4, [[p1, z0], [z0, p1], [z0, z0], [z0, z0]]⟩,
  ⟨1, 4, [[p1, z0], [z0, z0], [z0, p1], [z0, z0]]⟩,
  ⟨2, 4, [[p1, z0], [z0, z0], [z0, z0], [z0, p1]]⟩,
  ⟨3, 4, [[z0, z0], [p1, z0], [z0, p1], [z0, z0]]⟩,
  ⟨4, 4, [[z0, z0], [p1, z0], [z0, z0], [z0, p1]]⟩,
  ⟨5, 4, [[z0, z0], [z0, z0], [p1, z0], [z0, p1]]⟩,
  ⟨6, 4, [[p1, z0], [z0, p1], [p1, z0], [z0, mj]]⟩,
  ⟨7, 4, [[p1, z0], [z0, p1], [p1, z0], [z0, pj]]⟩,
  ⟨8, 4, [[p1, z0], [z0, p1], [mj, z0], [z0, p1]]⟩,
  ⟨9, 4, [[p1, z0], [z0, p1], [mj, z0], [z0, m1]]⟩,
  ⟨10, 4, [[p1, z0], [z0, p1], [m1, z0], [z0, mj]]⟩,
  ⟨11, 4, [[p1, z0], [z0, p1], [m1, z0], [z0, pj]]⟩,
  ⟨12, 4, [[p1, z0], [z0, p1], [pj, z0], [z0, p1]]⟩,
  ⟨13, 4, [[p1, z0], [z0, p1], [pj, z0], [z0, m1]]⟩,
  ⟨14, 8, [[p1, p1], [p1, p1], [p1, m1], [p1, m1]]⟩,
  ⟨15, 8, [[p1, p1], [p1, p1], [pj, mj], [pj, mj]]⟩,
  ⟨16, 8, [[p1, p1], [pj, pj], [p1, m1], [pj, mj]]⟩,
  ⟨17, 8, [[p1, p1], [pj, pj], [pj, mj], [m1, p1]]⟩,
  ⟨18, 8, [[p1, p1], [m1, m1], [p1, m1], [m1, p1]]⟩,
  ⟨19, 8, [[p1, p1], [m1, m1], [pj, mj], [mj, pj]]⟩,
  ⟨20, 8, [[p1, p1], [mj, mj], [p1, m1], [mj, pj]]⟩,
  ⟨21, 8, [[p1, p1], [mj, mj], [pj, mj], [p1, m1]]⟩]

/-- Table 6.3.1.5-6 (three-layer, four antenna ports, transform precoding disabled). -/
@[req "REQ-38211-6.3.1.5-294"]
def tbl6 : List Cw := [
  ⟨0, 4, [[p1, z0, z0], [z0, p1, z0], [z0, z0, p1], [z0, z0, z0]]⟩,
  ⟨1, 4, [[p1, z0, z0], [z0, p1, z0], [p1, z0, z0], [z0, z0, p1]]⟩,
  ⟨2, 4, [[p1, z0, z0], [z0, p1, z0], [m1, z0, z0], [z0, z0, p1]]⟩,
  ⟨3, 12, [[p1, p1, p1], [p1, m1, p1], [p1, p1, m1], [p1, m1, m1]]⟩,
  ⟨4, 12, [[p1, p1, p1], [p1, m1, p1], [pj, pj, mj], [pj, mj, mj]]⟩,
  ⟨5, 12, [[p1, p1, p1], [m1, p1, m1], [p1, p1, m1], [m1, p1, p1]]⟩,
  ⟨6, 12, [[p1, p1, p1], [m1, p1, m1], [pj, pj, mj], [mj, pj, pj]]⟩]

/-- Table 6.3.1.5-7 (four-layer, four antenna ports, transform precoding disabled). -/
@[req "REQ-38211-6.3.1.5-316"]
def tbl7 : List Cw := [
  ⟨0, 4, [[p1, z0, z0, z0], [z0, p1, z0, z0], [z0, z0, p1, z0], [z0, z0, z0, p1]]⟩,
  ⟨1, 8, [[p1, p1, z0, z0], [z0, z0, p1, p1], [p1, m1, z0, z0], [z0, z0, p1, m1]]⟩,
  ⟨2, 8, [[p1, p1, z0, z0], [z0, z0, p1, p1], [pj, mj, z0, z0], [z0, z0, pj, mj]]⟩,
  ⟨3, 16, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, m1, m1], [p1, m1, m1, p1]]⟩,
  ⟨4, 16, [[p1, p1, p1, p1], [p1, m1, p1, m1], [pj, pj, mj, mj], [pj, mj, mj, pj]]⟩]

/-- Codeword lookup for `layers` layers on `ports` antenna ports. -/
def table (ports layers : Nat) (tp : Bool) : Option (List Cw) :=
  match ports, layers, tp with
  | 2, 1, _ => some tbl1
  | 4, 1, true => some tbl2
  | 4, 1, false => some tbl3
  | 2, 2, false => some tbl4
  | 4, 2, false => some tbl5
  | 4, 3, false => some tbl6
  | 4, 4, false => some tbl7
  | _, _, _ => none

/-- Column `c` of a codeword matrix. -/
def col (M : List (List Cx)) (c : Nat) : List Cx := M.map fun r => r.getD c (0, 0)

/-- Hermitian inner product `a^H b` of two columns, as `(re, im)`. -/
def inner (a b : List Cx) : Int × Int :=
  (a.zip b).foldl (fun (acc : Int × Int) (p : Cx × Cx) =>
    (acc.1 + p.1.1 * p.2.1 + p.1.2 * p.2.2, acc.2 + p.1.1 * p.2.2 - p.1.2 * p.2.1)) (0, 0)

/-- Distinct columns of a codeword are orthogonal. -/
def colsOrthogonal (M : List (List Cx)) : Bool :=
  let n := (M.headD []).length
  (List.range n).all fun a => (List.range n).all fun b =>
    a == b || inner (col M a) (col M b) == (0, 0)

/-- Every codeword of a table has exactly `layers` columns and `ports` rows. -/
def shapeOk (ports layers : Nat) (t : List Cw) : Bool :=
  t.all fun w => w.m.length == ports && w.m.all (·.length == layers)

/-- TPMI indices are consecutive from 0. -/
def indicesOk (t : List Cw) : Bool := (t.map (·.tpmi)) == List.range t.length

theorem sizes : [tbl1.length, tbl2.length, tbl3.length, tbl4.length, tbl5.length, tbl6.length,
    tbl7.length] = [6, 28, 28, 3, 22, 7, 5] := by decide

theorem shapes :
    shapeOk 2 1 tbl1 = true ∧ shapeOk 4 1 tbl2 = true ∧ shapeOk 4 1 tbl3 = true ∧
    shapeOk 2 2 tbl4 = true ∧ shapeOk 4 2 tbl5 = true ∧ shapeOk 4 3 tbl6 = true ∧
    shapeOk 4 4 tbl7 = true := by decide

theorem indices :
    [tbl1, tbl2, tbl3, tbl4, tbl5, tbl6, tbl7].all indicesOk = true := by decide

/-- All codewords have mutually orthogonal columns. -/
theorem orthogonal :
    [tbl1, tbl2, tbl3, tbl4, tbl5, tbl6, tbl7].all (fun t => t.all fun w => colsOrthogonal w.m) = true := by
  decide

/-- Single-layer codewords with `tpmi < 4` of Table 6.3.1.5-3 select a single antenna
port (exactly one non-zero row). -/
theorem tbl3_first_four_single_port :
    (tbl3.take 4).all (fun w => (w.m.filter fun r => r != [z0]).length == 1) = true := by decide

end FiveGLean.TS38211.Codebook
