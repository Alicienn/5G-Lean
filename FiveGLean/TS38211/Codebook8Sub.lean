/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Codebook

/-!
# TS 38.211 eight-port codebook submatrices (Tables 6.3.1.5-25 to 6.3.1.5-28, 6.3.1.5-37, 6.3.1.5-38)

The building blocks `W̄_{m,i}` of the intermediate precoding matrices of `codebook2` (Tables 25
to 28) and `codebook3` (Tables 37 and 38). Representation as in `Codebook`. Tables 25 to 28 and
37 are parsed from the converted specification; Table 38 is read from a damaged cell layout
(columns of each matrix are written as separate `matrix` blocks) and transcribed by hand.
-/

namespace FiveGLean.TS38211.Codebook8Sub

open Codebook

private def p1 : Cx := (1, 0)
private def m1 : Cx := (-1, 0)
private def pj : Cx := (0, 1)
private def mj : Cx := (0, -1)
private def z0 : Cx := (0, 0)

/-- Table 6.3.1.5-25: W̄_{1,i} for codebook2 (4 x 1). -/
@[req "REQ-38211-6.3.1.5-2470"]
def tbl25 : List Cw := [
  ⟨0, 4, [[p1], [p1], [p1], [p1]]⟩,
  ⟨1, 4, [[p1], [p1], [pj], [pj]]⟩,
  ⟨2, 4, [[p1], [p1], [m1], [m1]]⟩,
  ⟨3, 4, [[p1], [p1], [mj], [mj]]⟩,
  ⟨4, 4, [[p1], [pj], [p1], [pj]]⟩,
  ⟨5, 4, [[p1], [pj], [pj], [m1]]⟩,
  ⟨6, 4, [[p1], [pj], [m1], [mj]]⟩,
  ⟨7, 4, [[p1], [pj], [mj], [p1]]⟩,
  ⟨8, 4, [[p1], [m1], [p1], [m1]]⟩,
  ⟨9, 4, [[p1], [m1], [pj], [mj]]⟩,
  ⟨10, 4, [[p1], [m1], [m1], [p1]]⟩,
  ⟨11, 4, [[p1], [m1], [mj], [pj]]⟩,
  ⟨12, 4, [[p1], [mj], [p1], [mj]]⟩,
  ⟨13, 4, [[p1], [mj], [pj], [p1]]⟩,
  ⟨14, 4, [[p1], [mj], [m1], [pj]]⟩,
  ⟨15, 4, [[p1], [mj], [mj], [m1]]⟩]

/-- Table 6.3.1.5-26: W̄_{2,i} for codebook2 (4 x 2). -/
@[req "REQ-38211-6.3.1.5-2541"]
def tbl26 : List Cw := [
  ⟨0, 8, [[p1, p1], [p1, p1], [p1, m1], [p1, m1]]⟩,
  ⟨1, 8, [[p1, p1], [p1, p1], [pj, mj], [pj, mj]]⟩,
  ⟨2, 8, [[p1, p1], [pj, pj], [p1, m1], [pj, mj]]⟩,
  ⟨3, 8, [[p1, p1], [pj, pj], [pj, mj], [m1, p1]]⟩,
  ⟨4, 8, [[p1, p1], [m1, m1], [p1, m1], [m1, p1]]⟩,
  ⟨5, 8, [[p1, p1], [m1, m1], [pj, mj], [mj, pj]]⟩,
  ⟨6, 8, [[p1, p1], [mj, mj], [p1, m1], [mj, pj]]⟩,
  ⟨7, 8, [[p1, p1], [mj, mj], [pj, mj], [p1, m1]]⟩]

/-- Table 6.3.1.5-27: W̄_{3,i} for codebook2 (4 x 3). -/
@[req "REQ-38211-6.3.1.5-2582"]
def tbl27 : List Cw := [
  ⟨0, 12, [[p1, p1, p1], [p1, m1, p1], [p1, p1, m1], [p1, m1, m1]]⟩,
  ⟨1, 12, [[p1, p1, p1], [p1, m1, p1], [pj, pj, mj], [pj, mj, mj]]⟩,
  ⟨2, 12, [[p1, p1, p1], [m1, p1, m1], [p1, p1, m1], [m1, p1, p1]]⟩,
  ⟨3, 12, [[p1, p1, p1], [m1, p1, m1], [pj, pj, mj], [mj, pj, pj]]⟩]

/-- Table 6.3.1.5-28: W̄_{4,i} for codebook2 (4 x 4). -/
@[req "REQ-38211-6.3.1.5-2605"]
def tbl28 : List Cw := [
  ⟨0, 16, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, m1, m1], [p1, m1, m1, p1]]⟩,
  ⟨1, 16, [[p1, p1, p1, p1], [p1, m1, p1, m1], [pj, pj, mj, mj], [pj, mj, mj, pj]]⟩]

/-- Table 6.3.1.5-37: W̄_{1,i} for codebook3 (2 x 1). -/
@[req "REQ-38211-6.3.1.5-2742"]
def tbl37 : List Cw := [
  ⟨0, 2, [[p1], [p1]]⟩,
  ⟨1, 2, [[p1], [m1]]⟩,
  ⟨2, 2, [[p1], [pj]]⟩,
  ⟨3, 2, [[p1], [mj]]⟩]

/-- Table 6.3.1.5-38: W̄_{2,i} for codebook3 (2 x 2). -/
@[req "REQ-38211-6.3.1.5-2756"]
def tbl38 : List Cw := [
  ⟨0, 4, [[p1, p1], [p1, m1]]⟩,
  ⟨1, 4, [[p1, p1], [pj, mj]]⟩]

theorem sizes : [tbl25.length, tbl26.length, tbl27.length, tbl28.length, tbl37.length, tbl38.length]
    = [16, 8, 4, 2, 4, 2] := by decide

theorem shapes : shapeOk 4 1 tbl25 = true ∧ shapeOk 4 2 tbl26 = true ∧ shapeOk 4 3 tbl27 = true ∧
    shapeOk 4 4 tbl28 = true ∧ shapeOk 2 1 tbl37 = true ∧ shapeOk 2 2 tbl38 = true := by decide

theorem indices : [tbl25, tbl26, tbl27, tbl28, tbl37, tbl38].all indicesOk = true := by decide

theorem orthogonal : [tbl25, tbl26, tbl27, tbl28, tbl37, tbl38].all
    (fun t => t.all fun w => colsOrthogonal w.m) = true := by decide

end FiveGLean.TS38211.Codebook8Sub
