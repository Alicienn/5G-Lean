/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Codebook

/-!
# TS 38.211 uplink precoder codebooks for three antenna ports (Tables 6.3.1.5-48 to 6.3.1.5-50)

Used when `fourPortSRS-3Tx` is configured. Same representation as `Codebook`: `W = M / sqrt s2`
with `s2 = 3` for the scale `1/sqrt 3`. Parsed from the converted specification.
-/

namespace FiveGLean.TS38211.Codebook3

open Codebook

private def p1 : Cx := (1, 0)
private def z0 : Cx := (0, 0)

/-- Table 6.3.1.5-48 (single-layer, three antenna ports). -/
@[req "REQ-38211-6.3.1.5-3174"]
def tbl48 : List Cw := [
  ⟨0, 3, [[p1], [z0], [z0]]⟩,
  ⟨1, 3, [[z0], [p1], [z0]]⟩,
  ⟨2, 3, [[z0], [z0], [p1]]⟩]

/-- Table 6.3.1.5-49 (two-layer, three antenna ports). -/
@[req "REQ-38211-6.3.1.5-3183"]
def tbl49 : List Cw := [
  ⟨0, 3, [[p1, z0], [z0, p1], [z0, z0]]⟩,
  ⟨1, 3, [[p1, z0], [z0, z0], [z0, p1]]⟩,
  ⟨2, 3, [[z0, z0], [p1, z0], [z0, p1]]⟩]

/-- Table 6.3.1.5-50 (three-layer, three antenna ports). -/
@[req "REQ-38211-6.3.1.5-3193"]
def tbl50 : List Cw := [
  ⟨0, 3, [[p1, z0, z0], [z0, p1, z0], [z0, z0, p1]]⟩]

theorem sizes : [tbl48.length, tbl49.length, tbl50.length] = [3, 3, 1] := by decide

theorem shapes : shapeOk 3 1 tbl48 = true ∧ shapeOk 3 2 tbl49 = true ∧ shapeOk 3 3 tbl50 = true := by
  decide

theorem indices : [tbl48, tbl49, tbl50].all indicesOk = true := by decide

theorem orthogonal :
    [tbl48, tbl49, tbl50].all (fun t => t.all fun w => colsOrthogonal w.m) = true := by decide

/-- The three-layer codeword is the identity. -/
theorem three_layer_identity :
    (tbl50.map (·.m)) = [[[p1, z0, z0], [z0, p1, z0], [z0, z0, p1]]] := by decide

end FiveGLean.TS38211.Codebook3
