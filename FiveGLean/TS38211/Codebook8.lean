/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38211.Codebook

/-!
# TS 38.211 uplink precoder codebooks for eight antenna ports, codebook1 (Tables 6.3.1.5-8 to 6.3.1.5-24)

Table 8 gives the port mapping function `f(i)` and Tables 9 to 24 the intermediate precoding
matrices `W'` for `codebook1 = ng1n4n1` (Tables 9 to 16) and `codebook1 = ng1n2n2` (Tables 17
to 24), for one to eight layers. `W` is obtained by `W_{f(i)} = W'_i` (the rows are permuted).
Representation as in `Codebook`: `W' = M / sqrt s2` with integer Gaussian entries. Parsed from the
converted specification.
-/

namespace FiveGLean.TS38211.Codebook8

open Codebook

private def p1 : Cx := (1, 0)
private def m1 : Cx := (-1, 0)
private def pj : Cx := (0, 1)
private def mj : Cx := (0, -1)
private def z0 : Cx := (0, 0)

/-- Table 6.3.1.5-8, `f(i)` for `codebook1` and `codebook4`. -/
@[req "REQ-38211-6.3.1.5-334"]
def fIdentity : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Table 6.3.1.5-8, `f(i)` for `codebook2`. -/
def fCodebook2 : List Nat := [0, 1, 4, 5, 2, 3, 6, 7]

/-- Table 6.3.1.5-8, `f(i)` for `codebook3`. -/
def fCodebook3 : List Nat := [0, 4, 1, 5, 2, 6, 3, 7]

/-- Each `f` is a permutation of the eight ports. -/
theorem f_perm : [fIdentity, fCodebook2, fCodebook3].all
    (fun f => (List.range 8).all fun p => f.contains p) = true := by decide

/-- Table 6.3.1.5-9: `W'` for `codebook1 = ng1n4n1`, single-layer transmission. -/
@[req "REQ-38211-6.3.1.5-349"]
def tbl9 : List Cw := [
  ⟨0, 8, [[p1], [p1], [p1], [p1], [p1], [p1], [p1], [p1]]⟩,
  ⟨1, 8, [[p1], [p1], [p1], [p1], [pj], [pj], [pj], [pj]]⟩,
  ⟨2, 8, [[p1], [p1], [p1], [p1], [m1], [m1], [m1], [m1]]⟩,
  ⟨3, 8, [[p1], [p1], [p1], [p1], [mj], [mj], [mj], [mj]]⟩,
  ⟨4, 8, [[p1], [pj], [m1], [mj], [p1], [pj], [m1], [mj]]⟩,
  ⟨5, 8, [[p1], [pj], [m1], [mj], [pj], [m1], [mj], [p1]]⟩,
  ⟨6, 8, [[p1], [pj], [m1], [mj], [m1], [mj], [p1], [pj]]⟩,
  ⟨7, 8, [[p1], [pj], [m1], [mj], [mj], [p1], [pj], [m1]]⟩,
  ⟨8, 8, [[p1], [m1], [p1], [m1], [p1], [m1], [p1], [m1]]⟩,
  ⟨9, 8, [[p1], [m1], [p1], [m1], [pj], [mj], [pj], [mj]]⟩,
  ⟨10, 8, [[p1], [m1], [p1], [m1], [m1], [p1], [m1], [p1]]⟩,
  ⟨11, 8, [[p1], [m1], [p1], [m1], [mj], [pj], [mj], [pj]]⟩,
  ⟨12, 8, [[p1], [mj], [m1], [pj], [p1], [mj], [m1], [pj]]⟩,
  ⟨13, 8, [[p1], [mj], [m1], [pj], [pj], [p1], [mj], [m1]]⟩,
  ⟨14, 8, [[p1], [mj], [m1], [pj], [m1], [pj], [p1], [mj]]⟩,
  ⟨15, 8, [[p1], [mj], [m1], [pj], [mj], [m1], [pj], [p1]]⟩]

/-- Table 6.3.1.5-10: `W'` for `codebook1 = ng1n4n1`, two-layer transmission. -/
@[req "REQ-38211-6.3.1.5-464"]
def tbl10 : List Cw := [
  ⟨0, 16, [[p1, p1], [p1, p1], [p1, p1], [p1, p1], [p1, m1], [p1, m1], [p1, m1], [p1, m1]]⟩,
  ⟨1, 16, [[p1, p1], [p1, p1], [p1, p1], [p1, p1], [pj, mj], [pj, mj], [pj, mj], [pj, mj]]⟩,
  ⟨2, 16, [[p1, p1], [p1, pj], [p1, m1], [p1, mj], [p1, m1], [p1, mj], [p1, p1], [p1, pj]]⟩,
  ⟨3, 16, [[p1, p1], [p1, pj], [p1, m1], [p1, mj], [pj, mj], [pj, p1], [pj, pj], [pj, m1]]⟩,
  ⟨4, 16, [[p1, p1], [p1, m1], [p1, p1], [p1, m1], [p1, m1], [p1, p1], [p1, m1], [p1, p1]]⟩,
  ⟨5, 16, [[p1, p1], [p1, m1], [p1, p1], [p1, m1], [pj, mj], [pj, pj], [pj, mj], [pj, pj]]⟩,
  ⟨6, 16, [[p1, p1], [p1, mj], [p1, m1], [p1, pj], [p1, m1], [p1, pj], [p1, p1], [p1, mj]]⟩,
  ⟨7, 16, [[p1, p1], [p1, mj], [p1, m1], [p1, pj], [pj, mj], [pj, m1], [pj, pj], [pj, p1]]⟩,
  ⟨8, 16, [[p1, p1], [pj, pj], [m1, m1], [mj, mj], [p1, m1], [pj, mj], [m1, p1], [mj, pj]]⟩,
  ⟨9, 16, [[p1, p1], [pj, pj], [m1, m1], [mj, mj], [pj, mj], [m1, p1], [mj, pj], [p1, m1]]⟩,
  ⟨10, 16, [[p1, p1], [pj, m1], [m1, p1], [mj, m1], [p1, m1], [pj, p1], [m1, m1], [mj, p1]]⟩,
  ⟨11, 16, [[p1, p1], [pj, m1], [m1, p1], [mj, m1], [pj, mj], [m1, pj], [mj, mj], [p1, pj]]⟩,
  ⟨12, 16, [[p1, p1], [pj, mj], [m1, m1], [mj, pj], [p1, m1], [pj, pj], [m1, p1], [mj, mj]]⟩,
  ⟨13, 16, [[p1, p1], [pj, mj], [m1, m1], [mj, pj], [pj, mj], [m1, m1], [mj, pj], [p1, p1]]⟩,
  ⟨14, 16, [[p1, p1], [pj, p1], [m1, p1], [mj, p1], [p1, m1], [pj, m1], [m1, m1], [mj, m1]]⟩,
  ⟨15, 16, [[p1, p1], [pj, p1], [m1, p1], [mj, p1], [pj, mj], [m1, mj], [mj, mj], [p1, mj]]⟩,
  ⟨16, 16, [[p1, p1], [m1, m1], [p1, p1], [m1, m1], [p1, m1], [m1, p1], [p1, m1], [m1, p1]]⟩,
  ⟨17, 16, [[p1, p1], [m1, m1], [p1, p1], [m1, m1], [pj, mj], [mj, pj], [pj, mj], [mj, pj]]⟩,
  ⟨18, 16, [[p1, p1], [m1, mj], [p1, m1], [m1, pj], [p1, m1], [m1, pj], [p1, p1], [m1, mj]]⟩,
  ⟨19, 16, [[p1, p1], [m1, mj], [p1, m1], [m1, pj], [pj, mj], [mj, m1], [pj, pj], [mj, p1]]⟩,
  ⟨20, 16, [[p1, p1], [m1, p1], [p1, p1], [m1, p1], [p1, m1], [m1, m1], [p1, m1], [m1, m1]]⟩,
  ⟨21, 16, [[p1, p1], [m1, p1], [p1, p1], [m1, p1], [pj, mj], [mj, mj], [pj, mj], [mj, mj]]⟩,
  ⟨22, 16, [[p1, p1], [m1, pj], [p1, m1], [m1, mj], [p1, m1], [m1, mj], [p1, p1], [m1, pj]]⟩,
  ⟨23, 16, [[p1, p1], [m1, pj], [p1, m1], [m1, mj], [pj, mj], [mj, p1], [pj, pj], [mj, m1]]⟩,
  ⟨24, 16, [[p1, p1], [mj, mj], [m1, m1], [pj, pj], [p1, m1], [mj, pj], [m1, p1], [pj, mj]]⟩,
  ⟨25, 16, [[p1, p1], [mj, mj], [m1, m1], [pj, pj], [pj, mj], [p1, m1], [mj, pj], [m1, p1]]⟩,
  ⟨26, 16, [[p1, p1], [mj, p1], [m1, p1], [pj, p1], [p1, m1], [mj, m1], [m1, m1], [pj, m1]]⟩,
  ⟨27, 16, [[p1, p1], [mj, p1], [m1, p1], [pj, p1], [pj, mj], [p1, mj], [mj, mj], [m1, mj]]⟩,
  ⟨28, 16, [[p1, p1], [mj, pj], [m1, m1], [pj, mj], [p1, m1], [mj, mj], [m1, p1], [pj, pj]]⟩,
  ⟨29, 16, [[p1, p1], [mj, pj], [m1, m1], [pj, mj], [pj, mj], [p1, p1], [mj, pj], [m1, m1]]⟩,
  ⟨30, 16, [[p1, p1], [mj, m1], [m1, p1], [pj, m1], [p1, m1], [mj, p1], [m1, m1], [pj, p1]]⟩,
  ⟨31, 16, [[p1, p1], [mj, m1], [m1, p1], [pj, m1], [pj, mj], [p1, pj], [mj, mj], [m1, pj]]⟩]

/-- Table 6.3.1.5-11: `W'` for `codebook1 = ng1n4n1`, three-layer transmission. -/
@[req "REQ-38211-6.3.1.5-735"]
def tbl11 : List Cw := [
  ⟨0, 24, [[p1, p1, p1], [p1, pj, p1], [p1, m1, p1], [p1, mj, p1], [p1, p1, m1], [p1, pj, m1], [p1, m1, m1], [p1, mj, m1]]⟩,
  ⟨1, 24, [[p1, p1, p1], [p1, pj, p1], [p1, m1, p1], [p1, mj, p1], [pj, pj, mj], [pj, m1, mj], [pj, mj, mj], [pj, p1, mj]]⟩,
  ⟨2, 24, [[p1, p1, p1], [p1, m1, p1], [p1, p1, p1], [p1, m1, p1], [p1, p1, m1], [p1, m1, m1], [p1, p1, m1], [p1, m1, m1]]⟩,
  ⟨3, 24, [[p1, p1, p1], [p1, m1, p1], [p1, p1, p1], [p1, m1, p1], [pj, pj, mj], [pj, mj, mj], [pj, pj, mj], [pj, mj, mj]]⟩,
  ⟨4, 24, [[p1, p1, p1], [p1, mj, p1], [p1, m1, p1], [p1, pj, p1], [p1, p1, m1], [p1, mj, m1], [p1, m1, m1], [p1, pj, m1]]⟩,
  ⟨5, 24, [[p1, p1, p1], [p1, mj, p1], [p1, m1, p1], [p1, pj, p1], [pj, pj, mj], [pj, p1, mj], [pj, mj, mj], [pj, m1, mj]]⟩,
  ⟨6, 24, [[p1, p1, p1], [pj, m1, pj], [m1, p1, m1], [mj, m1, mj], [p1, p1, m1], [pj, m1, mj], [m1, p1, p1], [mj, m1, pj]]⟩,
  ⟨7, 24, [[p1, p1, p1], [pj, m1, pj], [m1, p1, m1], [mj, m1, mj], [pj, pj, mj], [m1, mj, p1], [mj, pj, pj], [p1, mj, m1]]⟩,
  ⟨8, 24, [[p1, p1, p1], [pj, mj, pj], [m1, m1, m1], [mj, pj, mj], [p1, p1, m1], [pj, mj, mj], [m1, m1, p1], [mj, pj, pj]]⟩,
  ⟨9, 24, [[p1, p1, p1], [pj, mj, pj], [m1, m1, m1], [mj, pj, mj], [pj, pj, mj], [m1, p1, p1], [mj, mj, pj], [p1, m1, m1]]⟩,
  ⟨10, 24, [[p1, p1, p1], [pj, p1, pj], [m1, p1, m1], [mj, p1, mj], [p1, p1, m1], [pj, p1, mj], [m1, p1, p1], [mj, p1, pj]]⟩,
  ⟨11, 24, [[p1, p1, p1], [pj, p1, pj], [m1, p1, m1], [mj, p1, mj], [pj, pj, mj], [m1, pj, p1], [mj, pj, pj], [p1, pj, m1]]⟩,
  ⟨12, 24, [[p1, p1, p1], [m1, mj, m1], [p1, m1, p1], [m1, pj, m1], [p1, p1, m1], [m1, mj, p1], [p1, m1, m1], [m1, pj, p1]]⟩,
  ⟨13, 24, [[p1, p1, p1], [m1, mj, m1], [p1, m1, p1], [m1, pj, m1], [pj, pj, mj], [mj, p1, pj], [pj, mj, mj], [mj, m1, pj]]⟩,
  ⟨14, 24, [[p1, p1, p1], [m1, p1, m1], [p1, p1, p1], [m1, p1, m1], [p1, p1, m1], [m1, p1, p1], [p1, p1, m1], [m1, p1, p1]]⟩,
  ⟨15, 24, [[p1, p1, p1], [m1, p1, m1], [p1, p1, p1], [m1, p1, m1], [pj, pj, mj], [mj, pj, pj], [pj, pj, mj], [mj, pj, pj]]⟩,
  ⟨16, 24, [[p1, p1, p1], [m1, pj, m1], [p1, m1, p1], [m1, mj, m1], [p1, p1, m1], [m1, pj, p1], [p1, m1, m1], [m1, mj, p1]]⟩,
  ⟨17, 24, [[p1, p1, p1], [m1, pj, m1], [p1, m1, p1], [m1, mj, m1], [pj, pj, mj], [mj, m1, pj], [pj, mj, mj], [mj, p1, pj]]⟩,
  ⟨18, 24, [[p1, p1, p1], [mj, p1, mj], [m1, p1, m1], [pj, p1, pj], [p1, p1, m1], [mj, p1, pj], [m1, p1, p1], [pj, p1, mj]]⟩,
  ⟨19, 24, [[p1, p1, p1], [mj, p1, mj], [m1, p1, m1], [pj, p1, pj], [pj, pj, mj], [p1, pj, m1], [mj, pj, pj], [m1, pj, p1]]⟩,
  ⟨20, 24, [[p1, p1, p1], [mj, pj, mj], [m1, m1, m1], [pj, mj, pj], [p1, p1, m1], [mj, pj, pj], [m1, m1, p1], [pj, mj, mj]]⟩,
  ⟨21, 24, [[p1, p1, p1], [mj, pj, mj], [m1, m1, m1], [pj, mj, pj], [pj, pj, mj], [p1, m1, m1], [mj, mj, pj], [m1, p1, p1]]⟩,
  ⟨22, 24, [[p1, p1, p1], [mj, m1, mj], [m1, p1, m1], [pj, m1, pj], [p1, p1, m1], [mj, m1, pj], [m1, p1, p1], [pj, m1, mj]]⟩,
  ⟨23, 24, [[p1, p1, p1], [mj, m1, mj], [m1, p1, m1], [pj, m1, pj], [pj, pj, mj], [p1, mj, m1], [mj, pj, pj], [m1, mj, p1]]⟩]

/-- Table 6.3.1.5-12: `W'` for `codebook1 = ng1n4n1`, four-layer transmission. -/
@[req "REQ-38211-6.3.1.5-950"]
def tbl12 : List Cw := [
  ⟨0, 32, [[p1, p1, p1, p1], [p1, pj, p1, pj], [p1, m1, p1, m1], [p1, mj, p1, mj], [p1, p1, m1, m1], [p1, pj, m1, mj], [p1, m1, m1, p1], [p1, mj, m1, pj]]⟩,
  ⟨1, 32, [[p1, p1, p1, p1], [p1, pj, p1, pj], [p1, m1, p1, m1], [p1, mj, p1, mj], [pj, pj, mj, mj], [pj, m1, mj, p1], [pj, mj, mj, pj], [pj, p1, mj, m1]]⟩,
  ⟨2, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, m1, m1], [p1, m1, m1, p1], [p1, p1, m1, m1], [p1, m1, m1, p1]]⟩,
  ⟨3, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, p1, p1], [p1, m1, p1, m1], [pj, pj, mj, mj], [pj, mj, mj, pj], [pj, pj, mj, mj], [pj, mj, mj, pj]]⟩,
  ⟨4, 32, [[p1, p1, p1, p1], [p1, mj, p1, mj], [p1, m1, p1, m1], [p1, pj, p1, pj], [p1, p1, m1, m1], [p1, mj, m1, pj], [p1, m1, m1, p1], [p1, pj, m1, mj]]⟩,
  ⟨5, 32, [[p1, p1, p1, p1], [p1, mj, p1, mj], [p1, m1, p1, m1], [p1, pj, p1, pj], [pj, pj, mj, mj], [pj, p1, mj, m1], [pj, mj, mj, pj], [pj, m1, mj, p1]]⟩,
  ⟨6, 32, [[p1, p1, p1, p1], [pj, m1, pj, m1], [m1, p1, m1, p1], [mj, m1, mj, m1], [p1, p1, m1, m1], [pj, m1, mj, p1], [m1, p1, p1, m1], [mj, m1, pj, p1]]⟩,
  ⟨7, 32, [[p1, p1, p1, p1], [pj, m1, pj, m1], [m1, p1, m1, p1], [mj, m1, mj, m1], [pj, pj, mj, mj], [m1, mj, p1, pj], [mj, pj, pj, mj], [p1, mj, m1, pj]]⟩,
  ⟨8, 32, [[p1, p1, p1, p1], [pj, mj, pj, mj], [m1, m1, m1, m1], [mj, pj, mj, pj], [p1, p1, m1, m1], [pj, mj, mj, pj], [m1, m1, p1, p1], [mj, pj, pj, mj]]⟩,
  ⟨9, 32, [[p1, p1, p1, p1], [pj, mj, pj, mj], [m1, m1, m1, m1], [mj, pj, mj, pj], [pj, pj, mj, mj], [m1, p1, p1, m1], [mj, mj, pj, pj], [p1, m1, m1, p1]]⟩,
  ⟨10, 32, [[p1, p1, p1, p1], [pj, p1, pj, p1], [m1, p1, m1, p1], [mj, p1, mj, p1], [p1, p1, m1, m1], [pj, p1, mj, m1], [m1, p1, p1, m1], [mj, p1, pj, m1]]⟩,
  ⟨11, 32, [[p1, p1, p1, p1], [pj, p1, pj, p1], [m1, p1, m1, p1], [mj, p1, mj, p1], [pj, pj, mj, mj], [m1, pj, p1, mj], [mj, pj, pj, mj], [p1, pj, m1, mj]]⟩,
  ⟨12, 32, [[p1, p1, p1, p1], [m1, mj, m1, mj], [p1, m1, p1, m1], [m1, pj, m1, pj], [p1, p1, m1, m1], [m1, mj, p1, pj], [p1, m1, m1, p1], [m1, pj, p1, mj]]⟩,
  ⟨13, 32, [[p1, p1, p1, p1], [m1, mj, m1, mj], [p1, m1, p1, m1], [m1, pj, m1, pj], [pj, pj, mj, mj], [mj, p1, pj, m1], [pj, mj, mj, pj], [mj, m1, pj, p1]]⟩,
  ⟨14, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [p1, p1, p1, p1], [m1, p1, m1, p1], [p1, p1, m1, m1], [m1, p1, p1, m1], [p1, p1, m1, m1], [m1, p1, p1, m1]]⟩,
  ⟨15, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [p1, p1, p1, p1], [m1, p1, m1, p1], [pj, pj, mj, mj], [mj, pj, pj, mj], [pj, pj, mj, mj], [mj, pj, pj, mj]]⟩,
  ⟨16, 32, [[p1, p1, p1, p1], [m1, pj, m1, pj], [p1, m1, p1, m1], [m1, mj, m1, mj], [p1, p1, m1, m1], [m1, pj, p1, mj], [p1, m1, m1, p1], [m1, mj, p1, pj]]⟩,
  ⟨17, 32, [[p1, p1, p1, p1], [m1, pj, m1, pj], [p1, m1, p1, m1], [m1, mj, m1, mj], [pj, pj, mj, mj], [mj, m1, pj, p1], [pj, mj, mj, pj], [mj, p1, pj, m1]]⟩,
  ⟨18, 32, [[p1, p1, p1, p1], [mj, p1, mj, p1], [m1, p1, m1, p1], [pj, p1, pj, p1], [p1, p1, m1, m1], [mj, p1, pj, m1], [m1, p1, p1, m1], [pj, p1, mj, m1]]⟩,
  ⟨19, 32, [[p1, p1, p1, p1], [mj, p1, mj, p1], [m1, p1, m1, p1], [pj, p1, pj, p1], [pj, pj, mj, mj], [p1, pj, m1, mj], [mj, pj, pj, mj], [m1, pj, p1, mj]]⟩,
  ⟨20, 32, [[p1, p1, p1, p1], [mj, pj, mj, pj], [m1, m1, m1, m1], [pj, mj, pj, mj], [p1, p1, m1, m1], [mj, pj, pj, mj], [m1, m1, p1, p1], [pj, mj, mj, pj]]⟩,
  ⟨21, 32, [[p1, p1, p1, p1], [mj, pj, mj, pj], [m1, m1, m1, m1], [pj, mj, pj, mj], [pj, pj, mj, mj], [p1, m1, m1, p1], [mj, mj, pj, pj], [m1, p1, p1, m1]]⟩,
  ⟨22, 32, [[p1, p1, p1, p1], [mj, m1, mj, m1], [m1, p1, m1, p1], [pj, m1, pj, m1], [p1, p1, m1, m1], [mj, m1, pj, p1], [m1, p1, p1, m1], [pj, m1, mj, p1]]⟩,
  ⟨23, 32, [[p1, p1, p1, p1], [mj, m1, mj, m1], [m1, p1, m1, p1], [pj, m1, pj, m1], [pj, pj, mj, mj], [p1, mj, m1, pj], [mj, pj, pj, mj], [m1, mj, p1, pj]]⟩]

/-- Table 6.3.1.5-13: `W'` for `codebook1 = ng1n4n1`, five-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1165"]
def tbl13 : List Cw := [
  ⟨0, 40, [[p1, p1, p1, p1, p1], [p1, p1, pj, pj, m1], [p1, p1, m1, m1, p1], [p1, p1, mj, mj, m1], [p1, m1, p1, m1, p1], [p1, m1, pj, mj, m1], [p1, m1, m1, p1, p1], [p1, m1, mj, pj, m1]]⟩,
  ⟨1, 40, [[p1, p1, p1, p1, p1], [p1, p1, pj, pj, m1], [p1, p1, m1, m1, p1], [p1, p1, mj, mj, m1], [pj, mj, p1, m1, p1], [pj, mj, pj, mj, m1], [pj, mj, m1, p1, p1], [pj, mj, mj, pj, m1]]⟩,
  ⟨2, 40, [[p1, p1, p1, p1, p1], [pj, pj, m1, m1, mj], [m1, m1, p1, p1, m1], [mj, mj, m1, m1, pj], [p1, m1, p1, m1, p1], [pj, mj, m1, p1, mj], [m1, p1, p1, m1, m1], [mj, pj, m1, p1, pj]]⟩,
  ⟨3, 40, [[p1, p1, p1, p1, p1], [pj, pj, m1, m1, mj], [m1, m1, p1, p1, m1], [mj, mj, m1, m1, pj], [pj, mj, p1, m1, p1], [m1, p1, m1, p1, mj], [mj, pj, p1, m1, m1], [p1, m1, m1, p1, pj]]⟩,
  ⟨4, 40, [[p1, p1, p1, p1, p1], [m1, m1, mj, mj, p1], [p1, p1, m1, m1, p1], [m1, m1, pj, pj, p1], [p1, m1, p1, m1, p1], [m1, p1, mj, pj, p1], [p1, m1, m1, p1, p1], [m1, p1, pj, mj, p1]]⟩,
  ⟨5, 40, [[p1, p1, p1, p1, p1], [m1, m1, mj, mj, p1], [p1, p1, m1, m1, p1], [m1, m1, pj, pj, p1], [pj, mj, p1, m1, p1], [mj, pj, mj, pj, p1], [pj, mj, m1, p1, p1], [mj, pj, pj, mj, p1]]⟩,
  ⟨6, 40, [[p1, p1, p1, p1, p1], [mj, mj, p1, p1, pj], [m1, m1, p1, p1, m1], [pj, pj, p1, p1, mj], [p1, m1, p1, m1, p1], [mj, pj, p1, m1, pj], [m1, p1, p1, m1, m1], [pj, mj, p1, m1, mj]]⟩,
  ⟨7, 40, [[p1, p1, p1, p1, p1], [mj, mj, p1, p1, pj], [m1, m1, p1, p1, m1], [pj, pj, p1, p1, mj], [pj, mj, p1, m1, p1], [p1, m1, p1, m1, pj], [mj, pj, p1, m1, m1], [m1, p1, p1, m1, mj]]⟩]

/-- Table 6.3.1.5-14: `W'` for `codebook1 = ng1n4n1`, six-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1240"]
def tbl14 : List Cw := [
  ⟨0, 48, [[p1, p1, p1, p1, p1, p1], [p1, p1, pj, pj, m1, m1], [p1, p1, m1, m1, p1, p1], [p1, p1, mj, mj, m1, m1], [p1, m1, p1, m1, p1, m1], [p1, m1, pj, mj, m1, p1], [p1, m1, m1, p1, p1, m1], [p1, m1, mj, pj, m1, p1]]⟩,
  ⟨1, 48, [[p1, p1, p1, p1, p1, p1], [p1, p1, pj, pj, m1, m1], [p1, p1, m1, m1, p1, p1], [p1, p1, mj, mj, m1, m1], [pj, mj, pj, mj, p1, m1], [pj, mj, m1, p1, m1, p1], [pj, mj, mj, pj, p1, m1], [pj, mj, p1, m1, m1, p1]]⟩,
  ⟨2, 48, [[p1, p1, p1, p1, p1, p1], [pj, pj, m1, m1, mj, mj], [m1, m1, p1, p1, m1, m1], [mj, mj, m1, m1, pj, pj], [p1, m1, p1, m1, p1, m1], [pj, mj, m1, p1, mj, pj], [m1, p1, p1, m1, m1, p1], [mj, pj, m1, p1, pj, mj]]⟩,
  ⟨3, 48, [[p1, p1, p1, p1, p1, p1], [pj, pj, m1, m1, mj, mj], [m1, m1, p1, p1, m1, m1], [mj, mj, m1, m1, pj, pj], [pj, mj, pj, mj, p1, m1], [m1, p1, mj, pj, mj, pj], [mj, pj, pj, mj, m1, p1], [p1, m1, mj, pj, pj, mj]]⟩,
  ⟨4, 48, [[p1, p1, p1, p1, p1, p1], [m1, m1, mj, mj, p1, p1], [p1, p1, m1, m1, p1, p1], [m1, m1, pj, pj, p1, p1], [p1, m1, p1, m1, p1, m1], [m1, p1, mj, pj, p1, m1], [p1, m1, m1, p1, p1, m1], [m1, p1, pj, mj, p1, m1]]⟩,
  ⟨5, 48, [[p1, p1, p1, p1, p1, p1], [m1, m1, mj, mj, p1, p1], [p1, p1, m1, m1, p1, p1], [m1, m1, pj, pj, p1, p1], [pj, mj, pj, mj, p1, m1], [mj, pj, p1, m1, p1, m1], [pj, mj, mj, pj, p1, m1], [mj, pj, m1, p1, p1, m1]]⟩,
  ⟨6, 48, [[p1, p1, p1, p1, p1, p1], [mj, mj, p1, p1, pj, pj], [m1, m1, p1, p1, m1, m1], [pj, pj, p1, p1, mj, mj], [p1, m1, p1, m1, p1, m1], [mj, pj, p1, m1, pj, mj], [m1, p1, p1, m1, m1, p1], [pj, mj, p1, m1, mj, pj]]⟩,
  ⟨7, 48, [[p1, p1, p1, p1, p1, p1], [mj, mj, p1, p1, pj, pj], [m1, m1, p1, p1, m1, m1], [pj, pj, p1, p1, mj, mj], [pj, mj, pj, mj, p1, m1], [p1, m1, pj, mj, pj, mj], [mj, pj, pj, mj, m1, p1], [m1, p1, pj, mj, mj, pj]]⟩]

/-- Table 6.3.1.5-15: `W'` for `codebook1 = ng1n4n1`, seven-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1315"]
def tbl15 : List Cw := [
  ⟨0, 56, [[p1, p1, p1, p1, p1, p1, p1], [p1, p1, pj, m1, m1, mj, mj], [p1, p1, m1, p1, p1, m1, m1], [p1, p1, mj, m1, m1, pj, pj], [p1, m1, p1, p1, m1, p1, m1], [p1, m1, pj, m1, p1, mj, pj], [p1, m1, m1, p1, m1, m1, p1], [p1, m1, mj, m1, p1, pj, mj]]⟩,
  ⟨1, 56, [[p1, p1, p1, p1, p1, p1, p1], [p1, p1, pj, m1, m1, mj, mj], [p1, p1, m1, p1, p1, m1, m1], [p1, p1, mj, m1, m1, pj, pj], [pj, mj, pj, p1, m1, p1, m1], [pj, mj, m1, m1, p1, mj, pj], [pj, mj, mj, p1, m1, m1, p1], [pj, mj, p1, m1, p1, pj, mj]]⟩,
  ⟨2, 56, [[p1, p1, p1, p1, p1, p1, p1], [pj, pj, m1, mj, mj, p1, p1], [m1, m1, p1, m1, m1, p1, p1], [mj, mj, m1, pj, pj, p1, p1], [p1, m1, p1, p1, m1, p1, m1], [pj, mj, m1, mj, pj, p1, m1], [m1, p1, p1, m1, p1, p1, m1], [mj, pj, m1, pj, mj, p1, m1]]⟩,
  ⟨3, 56, [[p1, p1, p1, p1, p1, p1, p1], [pj, pj, m1, mj, mj, p1, p1], [m1, m1, p1, m1, m1, p1, p1], [mj, mj, m1, pj, pj, p1, p1], [pj, mj, pj, p1, m1, p1, m1], [m1, p1, mj, mj, pj, p1, m1], [mj, pj, pj, m1, p1, p1, m1], [p1, m1, mj, pj, mj, p1, m1]]⟩]

/-- Table 6.3.1.5-16: `W'` for `codebook1 = ng1n4n1`, eight-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1354"]
def tbl16 : List Cw := [
  ⟨0, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [p1, p1, pj, pj, m1, m1, mj, mj], [p1, p1, m1, m1, p1, p1, m1, m1], [p1, p1, mj, mj, m1, m1, pj, pj], [p1, m1, p1, m1, p1, m1, p1, m1], [p1, m1, pj, mj, m1, p1, mj, pj], [p1, m1, m1, p1, p1, m1, m1, p1], [p1, m1, mj, pj, m1, p1, pj, mj]]⟩,
  ⟨1, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [p1, p1, pj, pj, m1, m1, mj, mj], [p1, p1, m1, m1, p1, p1, m1, m1], [p1, p1, mj, mj, m1, m1, pj, pj], [pj, mj, pj, mj, p1, m1, p1, m1], [pj, mj, m1, p1, m1, p1, mj, pj], [pj, mj, mj, pj, p1, m1, m1, p1], [pj, mj, p1, m1, m1, p1, pj, mj]]⟩,
  ⟨2, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [pj, pj, m1, m1, mj, mj, p1, p1], [m1, m1, p1, p1, m1, m1, p1, p1], [mj, mj, m1, m1, pj, pj, p1, p1], [p1, m1, p1, m1, p1, m1, p1, m1], [pj, mj, m1, p1, mj, pj, p1, m1], [m1, p1, p1, m1, m1, p1, p1, m1], [mj, pj, m1, p1, pj, mj, p1, m1]]⟩,
  ⟨3, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [pj, pj, m1, m1, mj, mj, p1, p1], [m1, m1, p1, p1, m1, m1, p1, p1], [mj, mj, m1, m1, pj, pj, p1, p1], [pj, mj, pj, mj, p1, m1, p1, m1], [m1, p1, mj, pj, mj, pj, p1, m1], [mj, pj, pj, mj, m1, p1, p1, m1], [p1, m1, mj, pj, pj, mj, p1, m1]]⟩]

/-- Table 6.3.1.5-17: `W'` for `codebook1 = ng1n2n2`, single-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1393"]
def tbl17 : List Cw := [
  ⟨0, 8, [[p1], [p1], [p1], [p1], [p1], [p1], [p1], [p1]]⟩,
  ⟨1, 8, [[p1], [p1], [p1], [p1], [pj], [pj], [pj], [pj]]⟩,
  ⟨2, 8, [[p1], [p1], [p1], [p1], [m1], [m1], [m1], [m1]]⟩,
  ⟨3, 8, [[p1], [p1], [p1], [p1], [mj], [mj], [mj], [mj]]⟩,
  ⟨4, 8, [[p1], [m1], [p1], [m1], [p1], [m1], [p1], [m1]]⟩,
  ⟨5, 8, [[p1], [m1], [p1], [m1], [pj], [mj], [pj], [mj]]⟩,
  ⟨6, 8, [[p1], [m1], [p1], [m1], [m1], [p1], [m1], [p1]]⟩,
  ⟨7, 8, [[p1], [m1], [p1], [m1], [mj], [pj], [mj], [pj]]⟩,
  ⟨8, 8, [[p1], [p1], [m1], [m1], [p1], [p1], [m1], [m1]]⟩,
  ⟨9, 8, [[p1], [p1], [m1], [m1], [pj], [pj], [mj], [mj]]⟩,
  ⟨10, 8, [[p1], [p1], [m1], [m1], [m1], [m1], [p1], [p1]]⟩,
  ⟨11, 8, [[p1], [p1], [m1], [m1], [mj], [mj], [pj], [pj]]⟩,
  ⟨12, 8, [[p1], [m1], [m1], [p1], [p1], [m1], [m1], [p1]]⟩,
  ⟨13, 8, [[p1], [m1], [m1], [p1], [pj], [mj], [mj], [pj]]⟩,
  ⟨14, 8, [[p1], [m1], [m1], [p1], [m1], [p1], [p1], [m1]]⟩,
  ⟨15, 8, [[p1], [m1], [m1], [p1], [mj], [pj], [pj], [mj]]⟩]

/-- Table 6.3.1.5-18: `W'` for `codebook1 = ng1n2n2`, two-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1501"]
def tbl18 : List Cw := [
  ⟨0, 16, [[p1, p1], [p1, p1], [p1, p1], [p1, p1], [p1, m1], [p1, m1], [p1, m1], [p1, m1]]⟩,
  ⟨1, 16, [[p1, p1], [p1, p1], [p1, p1], [p1, p1], [pj, mj], [pj, mj], [pj, mj], [pj, mj]]⟩,
  ⟨2, 16, [[p1, p1], [p1, p1], [p1, m1], [p1, m1], [p1, m1], [p1, m1], [p1, p1], [p1, p1]]⟩,
  ⟨3, 16, [[p1, p1], [p1, p1], [p1, m1], [p1, m1], [pj, mj], [pj, mj], [pj, pj], [pj, pj]]⟩,
  ⟨4, 16, [[p1, p1], [p1, m1], [p1, p1], [p1, m1], [p1, m1], [p1, p1], [p1, m1], [p1, p1]]⟩,
  ⟨5, 16, [[p1, p1], [p1, m1], [p1, p1], [p1, m1], [pj, mj], [pj, pj], [pj, mj], [pj, pj]]⟩,
  ⟨6, 16, [[p1, p1], [p1, m1], [p1, m1], [p1, p1], [p1, m1], [p1, p1], [p1, p1], [p1, m1]]⟩,
  ⟨7, 16, [[p1, p1], [p1, m1], [p1, m1], [p1, p1], [pj, mj], [pj, pj], [pj, pj], [pj, mj]]⟩,
  ⟨8, 16, [[p1, p1], [m1, m1], [p1, p1], [m1, m1], [p1, m1], [m1, p1], [p1, m1], [m1, p1]]⟩,
  ⟨9, 16, [[p1, p1], [m1, m1], [p1, p1], [m1, m1], [pj, mj], [mj, pj], [pj, mj], [mj, pj]]⟩,
  ⟨10, 16, [[p1, p1], [m1, m1], [p1, m1], [m1, p1], [p1, m1], [m1, p1], [p1, p1], [m1, m1]]⟩,
  ⟨11, 16, [[p1, p1], [m1, m1], [p1, m1], [m1, p1], [pj, mj], [mj, pj], [pj, pj], [mj, mj]]⟩,
  ⟨12, 16, [[p1, p1], [m1, p1], [p1, p1], [m1, p1], [p1, m1], [m1, m1], [p1, m1], [m1, m1]]⟩,
  ⟨13, 16, [[p1, p1], [m1, p1], [p1, p1], [m1, p1], [pj, mj], [mj, mj], [pj, mj], [mj, mj]]⟩,
  ⟨14, 16, [[p1, p1], [m1, p1], [p1, m1], [m1, m1], [p1, m1], [m1, m1], [p1, p1], [m1, p1]]⟩,
  ⟨15, 16, [[p1, p1], [m1, p1], [p1, m1], [m1, m1], [pj, mj], [mj, mj], [pj, pj], [mj, pj]]⟩,
  ⟨16, 16, [[p1, p1], [p1, p1], [m1, m1], [m1, m1], [p1, m1], [p1, m1], [m1, p1], [m1, p1]]⟩,
  ⟨17, 16, [[p1, p1], [p1, p1], [m1, m1], [m1, m1], [pj, mj], [pj, mj], [mj, pj], [mj, pj]]⟩,
  ⟨18, 16, [[p1, p1], [p1, p1], [m1, p1], [m1, p1], [p1, m1], [p1, m1], [m1, m1], [m1, m1]]⟩,
  ⟨19, 16, [[p1, p1], [p1, p1], [m1, p1], [m1, p1], [pj, mj], [pj, mj], [mj, mj], [mj, mj]]⟩,
  ⟨20, 16, [[p1, p1], [p1, m1], [m1, m1], [m1, p1], [p1, m1], [p1, p1], [m1, p1], [m1, m1]]⟩,
  ⟨21, 16, [[p1, p1], [p1, m1], [m1, m1], [m1, p1], [pj, mj], [pj, pj], [mj, pj], [mj, mj]]⟩,
  ⟨22, 16, [[p1, p1], [p1, m1], [m1, p1], [m1, m1], [p1, m1], [p1, p1], [m1, m1], [m1, p1]]⟩,
  ⟨23, 16, [[p1, p1], [p1, m1], [m1, p1], [m1, m1], [pj, mj], [pj, pj], [mj, mj], [mj, pj]]⟩,
  ⟨24, 16, [[p1, p1], [m1, m1], [m1, m1], [p1, p1], [p1, m1], [m1, p1], [m1, p1], [p1, m1]]⟩,
  ⟨25, 16, [[p1, p1], [m1, m1], [m1, m1], [p1, p1], [pj, mj], [mj, pj], [mj, pj], [pj, mj]]⟩,
  ⟨26, 16, [[p1, p1], [m1, m1], [m1, p1], [p1, m1], [p1, m1], [m1, p1], [m1, m1], [p1, p1]]⟩,
  ⟨27, 16, [[p1, p1], [m1, m1], [m1, p1], [p1, m1], [pj, mj], [mj, pj], [mj, mj], [pj, pj]]⟩,
  ⟨28, 16, [[p1, p1], [m1, p1], [m1, m1], [p1, m1], [p1, m1], [m1, m1], [m1, p1], [p1, p1]]⟩,
  ⟨29, 16, [[p1, p1], [m1, p1], [m1, m1], [p1, m1], [pj, mj], [mj, mj], [mj, pj], [pj, pj]]⟩,
  ⟨30, 16, [[p1, p1], [m1, p1], [m1, p1], [p1, p1], [p1, m1], [m1, m1], [m1, m1], [p1, m1]]⟩,
  ⟨31, 16, [[p1, p1], [m1, p1], [m1, p1], [p1, p1], [pj, mj], [mj, mj], [mj, mj], [pj, mj]]⟩]

/-- Table 6.3.1.5-19: `W'` for `codebook1 = ng1n2n2`, three-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1756"]
def tbl19 : List Cw := [
  ⟨0, 24, [[p1, p1, p1], [p1, p1, p1], [p1, m1, p1], [p1, m1, p1], [p1, p1, m1], [p1, p1, m1], [p1, m1, m1], [p1, m1, m1]]⟩,
  ⟨1, 24, [[p1, p1, p1], [p1, p1, p1], [p1, m1, p1], [p1, m1, p1], [pj, pj, mj], [pj, pj, mj], [pj, mj, mj], [pj, mj, mj]]⟩,
  ⟨2, 24, [[p1, p1, p1], [p1, m1, p1], [p1, p1, p1], [p1, m1, p1], [p1, p1, m1], [p1, m1, m1], [p1, p1, m1], [p1, m1, m1]]⟩,
  ⟨3, 24, [[p1, p1, p1], [p1, m1, p1], [p1, p1, p1], [p1, m1, p1], [pj, pj, mj], [pj, mj, mj], [pj, pj, mj], [pj, mj, mj]]⟩,
  ⟨4, 24, [[p1, p1, p1], [p1, m1, p1], [p1, m1, p1], [p1, p1, p1], [p1, p1, m1], [p1, m1, m1], [p1, m1, m1], [p1, p1, m1]]⟩,
  ⟨5, 24, [[p1, p1, p1], [p1, m1, p1], [p1, m1, p1], [p1, p1, p1], [pj, pj, mj], [pj, mj, mj], [pj, mj, mj], [pj, pj, mj]]⟩,
  ⟨6, 24, [[p1, p1, p1], [m1, m1, m1], [p1, m1, p1], [m1, p1, m1], [p1, p1, m1], [m1, m1, p1], [p1, m1, m1], [m1, p1, p1]]⟩,
  ⟨7, 24, [[p1, p1, p1], [m1, m1, m1], [p1, m1, p1], [m1, p1, m1], [pj, pj, mj], [mj, mj, pj], [pj, mj, mj], [mj, pj, pj]]⟩,
  ⟨8, 24, [[p1, p1, p1], [m1, p1, m1], [p1, p1, p1], [m1, p1, m1], [p1, p1, m1], [m1, p1, p1], [p1, p1, m1], [m1, p1, p1]]⟩,
  ⟨9, 24, [[p1, p1, p1], [m1, p1, m1], [p1, p1, p1], [m1, p1, m1], [pj, pj, mj], [mj, pj, pj], [pj, pj, mj], [mj, pj, pj]]⟩,
  ⟨10, 24, [[p1, p1, p1], [m1, p1, m1], [p1, m1, p1], [m1, m1, m1], [p1, p1, m1], [m1, p1, p1], [p1, m1, m1], [m1, m1, p1]]⟩,
  ⟨11, 24, [[p1, p1, p1], [m1, p1, m1], [p1, m1, p1], [m1, m1, m1], [pj, pj, mj], [mj, pj, pj], [pj, mj, mj], [mj, mj, pj]]⟩,
  ⟨12, 24, [[p1, p1, p1], [p1, p1, p1], [m1, p1, m1], [m1, p1, m1], [p1, p1, m1], [p1, p1, m1], [m1, p1, p1], [m1, p1, p1]]⟩,
  ⟨13, 24, [[p1, p1, p1], [p1, p1, p1], [m1, p1, m1], [m1, p1, m1], [pj, pj, mj], [pj, pj, mj], [mj, pj, pj], [mj, pj, pj]]⟩,
  ⟨14, 24, [[p1, p1, p1], [p1, m1, p1], [m1, m1, m1], [m1, p1, m1], [p1, p1, m1], [p1, m1, m1], [m1, m1, p1], [m1, p1, p1]]⟩,
  ⟨15, 24, [[p1, p1, p1], [p1, m1, p1], [m1, m1, m1], [m1, p1, m1], [pj, pj, mj], [pj, mj, mj], [mj, mj, pj], [mj, pj, pj]]⟩,
  ⟨16, 24, [[p1, p1, p1], [p1, m1, p1], [m1, p1, m1], [m1, m1, m1], [p1, p1, m1], [p1, m1, m1], [m1, p1, p1], [m1, m1, p1]]⟩,
  ⟨17, 24, [[p1, p1, p1], [p1, m1, p1], [m1, p1, m1], [m1, m1, m1], [pj, pj, mj], [pj, mj, mj], [mj, pj, pj], [mj, mj, pj]]⟩,
  ⟨18, 24, [[p1, p1, p1], [m1, m1, m1], [m1, p1, m1], [p1, m1, p1], [p1, p1, m1], [m1, m1, p1], [m1, p1, p1], [p1, m1, m1]]⟩,
  ⟨19, 24, [[p1, p1, p1], [m1, m1, m1], [m1, p1, m1], [p1, m1, p1], [pj, pj, mj], [mj, mj, pj], [mj, pj, pj], [pj, mj, mj]]⟩,
  ⟨20, 24, [[p1, p1, p1], [m1, p1, m1], [m1, m1, m1], [p1, m1, p1], [p1, p1, m1], [m1, p1, p1], [m1, m1, p1], [p1, m1, m1]]⟩,
  ⟨21, 24, [[p1, p1, p1], [m1, p1, m1], [m1, m1, m1], [p1, m1, p1], [pj, pj, mj], [mj, pj, pj], [mj, mj, pj], [pj, mj, mj]]⟩,
  ⟨22, 24, [[p1, p1, p1], [m1, p1, m1], [m1, p1, m1], [p1, p1, p1], [p1, p1, m1], [m1, p1, p1], [m1, p1, p1], [p1, p1, m1]]⟩,
  ⟨23, 24, [[p1, p1, p1], [m1, p1, m1], [m1, p1, m1], [p1, p1, p1], [pj, pj, mj], [mj, pj, pj], [mj, pj, pj], [pj, pj, mj]]⟩]

/-- Table 6.3.1.5-20: `W'` for `codebook1 = ng1n2n2`, four-layer transmission. -/
@[req "REQ-38211-6.3.1.5-1963"]
def tbl20 : List Cw := [
  ⟨0, 32, [[p1, p1, p1, p1], [p1, p1, p1, p1], [p1, m1, p1, m1], [p1, m1, p1, m1], [p1, p1, m1, m1], [p1, p1, m1, m1], [p1, m1, m1, p1], [p1, m1, m1, p1]]⟩,
  ⟨1, 32, [[p1, p1, p1, p1], [p1, p1, p1, p1], [p1, m1, p1, m1], [p1, m1, p1, m1], [pj, pj, mj, mj], [pj, pj, mj, mj], [pj, mj, mj, pj], [pj, mj, mj, pj]]⟩,
  ⟨2, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, m1, m1], [p1, m1, m1, p1], [p1, p1, m1, m1], [p1, m1, m1, p1]]⟩,
  ⟨3, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, p1, p1, p1], [p1, m1, p1, m1], [pj, pj, mj, mj], [pj, mj, mj, pj], [pj, pj, mj, mj], [pj, mj, mj, pj]]⟩,
  ⟨4, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, m1, p1, m1], [p1, p1, p1, p1], [p1, p1, m1, m1], [p1, m1, m1, p1], [p1, m1, m1, p1], [p1, p1, m1, m1]]⟩,
  ⟨5, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [p1, m1, p1, m1], [p1, p1, p1, p1], [pj, pj, mj, mj], [pj, mj, mj, pj], [pj, mj, mj, pj], [pj, pj, mj, mj]]⟩,
  ⟨6, 32, [[p1, p1, p1, p1], [m1, m1, m1, m1], [p1, m1, p1, m1], [m1, p1, m1, p1], [p1, p1, m1, m1], [m1, m1, p1, p1], [p1, m1, m1, p1], [m1, p1, p1, m1]]⟩,
  ⟨7, 32, [[p1, p1, p1, p1], [m1, m1, m1, m1], [p1, m1, p1, m1], [m1, p1, m1, p1], [pj, pj, mj, mj], [mj, mj, pj, pj], [pj, mj, mj, pj], [mj, pj, pj, mj]]⟩,
  ⟨8, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [p1, p1, p1, p1], [m1, p1, m1, p1], [p1, p1, m1, m1], [m1, p1, p1, m1], [p1, p1, m1, m1], [m1, p1, p1, m1]]⟩,
  ⟨9, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [p1, p1, p1, p1], [m1, p1, m1, p1], [pj, pj, mj, mj], [mj, pj, pj, mj], [pj, pj, mj, mj], [mj, pj, pj, mj]]⟩,
  ⟨10, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [p1, m1, p1, m1], [m1, m1, m1, m1], [p1, p1, m1, m1], [m1, p1, p1, m1], [p1, m1, m1, p1], [m1, m1, p1, p1]]⟩,
  ⟨11, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [p1, m1, p1, m1], [m1, m1, m1, m1], [pj, pj, mj, mj], [mj, pj, pj, mj], [pj, mj, mj, pj], [mj, mj, pj, pj]]⟩,
  ⟨12, 32, [[p1, p1, p1, p1], [p1, p1, p1, p1], [m1, p1, m1, p1], [m1, p1, m1, p1], [p1, p1, m1, m1], [p1, p1, m1, m1], [m1, p1, p1, m1], [m1, p1, p1, m1]]⟩,
  ⟨13, 32, [[p1, p1, p1, p1], [p1, p1, p1, p1], [m1, p1, m1, p1], [m1, p1, m1, p1], [pj, pj, mj, mj], [pj, pj, mj, mj], [mj, pj, pj, mj], [mj, pj, pj, mj]]⟩,
  ⟨14, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [m1, m1, m1, m1], [m1, p1, m1, p1], [p1, p1, m1, m1], [p1, m1, m1, p1], [m1, m1, p1, p1], [m1, p1, p1, m1]]⟩,
  ⟨15, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [m1, m1, m1, m1], [m1, p1, m1, p1], [pj, pj, mj, mj], [pj, mj, mj, pj], [mj, mj, pj, pj], [mj, pj, pj, mj]]⟩,
  ⟨16, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [m1, p1, m1, p1], [m1, m1, m1, m1], [p1, p1, m1, m1], [p1, m1, m1, p1], [m1, p1, p1, m1], [m1, m1, p1, p1]]⟩,
  ⟨17, 32, [[p1, p1, p1, p1], [p1, m1, p1, m1], [m1, p1, m1, p1], [m1, m1, m1, m1], [pj, pj, mj, mj], [pj, mj, mj, pj], [mj, pj, pj, mj], [mj, mj, pj, pj]]⟩,
  ⟨18, 32, [[p1, p1, p1, p1], [m1, m1, m1, m1], [m1, p1, m1, p1], [p1, m1, p1, m1], [p1, p1, m1, m1], [m1, m1, p1, p1], [m1, p1, p1, m1], [p1, m1, m1, p1]]⟩,
  ⟨19, 32, [[p1, p1, p1, p1], [m1, m1, m1, m1], [m1, p1, m1, p1], [p1, m1, p1, m1], [pj, pj, mj, mj], [mj, mj, pj, pj], [mj, pj, pj, mj], [pj, mj, mj, pj]]⟩,
  ⟨20, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [m1, m1, m1, m1], [p1, m1, p1, m1], [p1, p1, m1, m1], [m1, p1, p1, m1], [m1, m1, p1, p1], [p1, m1, m1, p1]]⟩,
  ⟨21, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [m1, m1, m1, m1], [p1, m1, p1, m1], [pj, pj, mj, mj], [mj, pj, pj, mj], [mj, mj, pj, pj], [pj, mj, mj, pj]]⟩,
  ⟨22, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [m1, p1, m1, p1], [p1, p1, p1, p1], [p1, p1, m1, m1], [m1, p1, p1, m1], [m1, p1, p1, m1], [p1, p1, m1, m1]]⟩,
  ⟨23, 32, [[p1, p1, p1, p1], [m1, p1, m1, p1], [m1, p1, m1, p1], [p1, p1, p1, p1], [pj, pj, mj, mj], [mj, pj, pj, mj], [mj, pj, pj, mj], [pj, pj, mj, mj]]⟩]

/-- Table 6.3.1.5-21: `W'` for `codebook1 = ng1n2n2`, five-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2170"]
def tbl21 : List Cw := [
  ⟨0, 40, [[p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1], [p1, p1, m1, m1, m1], [p1, p1, m1, m1, p1], [p1, m1, p1, m1, p1], [p1, m1, p1, m1, m1], [p1, m1, m1, p1, m1], [p1, m1, m1, p1, p1]]⟩,
  ⟨1, 40, [[p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1], [p1, p1, m1, m1, m1], [p1, p1, m1, m1, p1], [pj, mj, p1, m1, p1], [pj, mj, p1, m1, m1], [pj, mj, m1, p1, m1], [pj, mj, m1, p1, p1]]⟩,
  ⟨2, 40, [[p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1], [p1, p1, m1, m1, m1], [m1, m1, p1, p1, m1], [p1, m1, p1, m1, p1], [m1, p1, m1, p1, p1], [p1, m1, m1, p1, m1], [m1, p1, p1, m1, m1]]⟩,
  ⟨3, 40, [[p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1], [p1, p1, m1, m1, m1], [m1, m1, p1, p1, m1], [pj, mj, p1, m1, p1], [mj, pj, m1, p1, p1], [pj, mj, m1, p1, m1], [mj, pj, p1, m1, m1]]⟩,
  ⟨4, 40, [[p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1], [m1, m1, p1, p1, p1], [m1, m1, p1, p1, m1], [p1, m1, p1, m1, p1], [p1, m1, p1, m1, m1], [m1, p1, p1, m1, p1], [m1, p1, p1, m1, m1]]⟩,
  ⟨5, 40, [[p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1], [m1, m1, p1, p1, p1], [m1, m1, p1, p1, m1], [pj, mj, p1, m1, p1], [pj, mj, p1, m1, m1], [mj, pj, p1, m1, p1], [mj, pj, p1, m1, m1]]⟩,
  ⟨6, 40, [[p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1], [m1, m1, p1, p1, p1], [p1, p1, m1, m1, p1], [p1, m1, p1, m1, p1], [m1, p1, m1, p1, p1], [m1, p1, p1, m1, p1], [p1, m1, m1, p1, p1]]⟩,
  ⟨7, 40, [[p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1], [m1, m1, p1, p1, p1], [p1, p1, m1, m1, p1], [pj, mj, p1, m1, p1], [mj, pj, m1, p1, p1], [mj, pj, p1, m1, p1], [pj, mj, m1, p1, p1]]⟩]

/-- Table 6.3.1.5-22: `W'` for `codebook1 = ng1n2n2`, six-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2245"]
def tbl22 : List Cw := [
  ⟨0, 48, [[p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1], [p1, p1, m1, m1, m1, m1], [p1, p1, m1, m1, p1, p1], [p1, m1, p1, m1, p1, m1], [p1, m1, p1, m1, m1, p1], [p1, m1, m1, p1, m1, p1], [p1, m1, m1, p1, p1, m1]]⟩,
  ⟨1, 48, [[p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1], [p1, p1, m1, m1, m1, m1], [p1, p1, m1, m1, p1, p1], [pj, mj, pj, mj, p1, m1], [pj, mj, pj, mj, m1, p1], [pj, mj, mj, pj, m1, p1], [pj, mj, mj, pj, p1, m1]]⟩,
  ⟨2, 48, [[p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1], [p1, p1, m1, m1, m1, m1], [m1, m1, p1, p1, m1, m1], [p1, m1, p1, m1, p1, m1], [m1, p1, m1, p1, p1, m1], [p1, m1, m1, p1, m1, p1], [m1, p1, p1, m1, m1, p1]]⟩,
  ⟨3, 48, [[p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1], [p1, p1, m1, m1, m1, m1], [m1, m1, p1, p1, m1, m1], [pj, mj, pj, mj, p1, m1], [mj, pj, mj, pj, p1, m1], [pj, mj, mj, pj, m1, p1], [mj, pj, pj, mj, m1, p1]]⟩,
  ⟨4, 48, [[p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1], [m1, m1, p1, p1, p1, p1], [m1, m1, p1, p1, m1, m1], [p1, m1, p1, m1, p1, m1], [p1, m1, p1, m1, m1, p1], [m1, p1, p1, m1, p1, m1], [m1, p1, p1, m1, m1, p1]]⟩,
  ⟨5, 48, [[p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1], [m1, m1, p1, p1, p1, p1], [m1, m1, p1, p1, m1, m1], [pj, mj, pj, mj, p1, m1], [pj, mj, pj, mj, m1, p1], [mj, pj, pj, mj, p1, m1], [mj, pj, pj, mj, m1, p1]]⟩,
  ⟨6, 48, [[p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1], [m1, m1, p1, p1, p1, p1], [p1, p1, m1, m1, p1, p1], [p1, m1, p1, m1, p1, m1], [m1, p1, m1, p1, p1, m1], [m1, p1, p1, m1, p1, m1], [p1, m1, m1, p1, p1, m1]]⟩,
  ⟨7, 48, [[p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1], [m1, m1, p1, p1, p1, p1], [p1, p1, m1, m1, p1, p1], [pj, mj, pj, mj, p1, m1], [mj, pj, mj, pj, p1, m1], [mj, pj, pj, mj, p1, m1], [pj, mj, mj, pj, p1, m1]]⟩]

/-- Table 6.3.1.5-23: `W'` for `codebook1 = ng1n2n2`, seven-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2320"]
def tbl23 : List Cw := [
  ⟨0, 56, [[p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, m1, m1, m1, m1], [p1, p1, m1, p1, p1, m1, m1], [p1, p1, m1, m1, m1, p1, p1], [p1, m1, p1, p1, m1, p1, m1], [p1, m1, p1, m1, p1, m1, p1], [p1, m1, m1, p1, m1, m1, p1], [p1, m1, m1, m1, p1, p1, m1]]⟩,
  ⟨1, 56, [[p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, m1, m1, m1, m1], [p1, p1, m1, p1, p1, m1, m1], [p1, p1, m1, m1, m1, p1, p1], [pj, mj, pj, p1, m1, p1, m1], [pj, mj, pj, m1, p1, m1, p1], [pj, mj, mj, p1, m1, m1, p1], [pj, mj, mj, m1, p1, p1, m1]]⟩,
  ⟨2, 56, [[p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, p1, p1, p1, p1], [p1, p1, m1, p1, p1, m1, m1], [m1, m1, p1, p1, p1, m1, m1], [p1, m1, p1, p1, m1, p1, m1], [m1, p1, m1, p1, m1, p1, m1], [p1, m1, m1, p1, m1, m1, p1], [m1, p1, p1, p1, m1, m1, p1]]⟩,
  ⟨3, 56, [[p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, p1, p1, p1, p1], [p1, p1, m1, p1, p1, m1, m1], [m1, m1, p1, p1, p1, m1, m1], [pj, mj, pj, p1, m1, p1, m1], [mj, pj, mj, p1, m1, p1, m1], [pj, mj, mj, p1, m1, m1, p1], [mj, pj, pj, p1, m1, m1, p1]]⟩,
  ⟨4, 56, [[p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, m1, m1, m1, m1], [m1, m1, p1, m1, m1, p1, p1], [m1, m1, p1, p1, p1, m1, m1], [p1, m1, p1, p1, m1, p1, m1], [p1, m1, p1, m1, p1, m1, p1], [m1, p1, p1, m1, p1, p1, m1], [m1, p1, p1, p1, m1, m1, p1]]⟩,
  ⟨5, 56, [[p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, m1, m1, m1, m1], [m1, m1, p1, m1, m1, p1, p1], [m1, m1, p1, p1, p1, m1, m1], [pj, mj, pj, p1, m1, p1, m1], [pj, mj, pj, m1, p1, m1, p1], [mj, pj, pj, m1, p1, p1, m1], [mj, pj, pj, p1, m1, m1, p1]]⟩,
  ⟨6, 56, [[p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, p1, p1, p1, p1], [m1, m1, p1, m1, m1, p1, p1], [p1, p1, m1, m1, m1, p1, p1], [p1, m1, p1, p1, m1, p1, m1], [m1, p1, m1, p1, m1, p1, m1], [m1, p1, p1, m1, p1, p1, m1], [p1, m1, m1, m1, p1, p1, m1]]⟩,
  ⟨7, 56, [[p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, p1, p1, p1, p1], [m1, m1, p1, m1, m1, p1, p1], [p1, p1, m1, m1, m1, p1, p1], [pj, mj, pj, p1, m1, p1, m1], [mj, pj, mj, p1, m1, p1, m1], [mj, pj, pj, m1, p1, p1, m1], [pj, mj, mj, m1, p1, p1, m1]]⟩]

/-- Table 6.3.1.5-24: `W'` for `codebook1 = ng1n2n2`, eight-layer transmission. -/
@[req "REQ-38211-6.3.1.5-2395"]
def tbl24 : List Cw := [
  ⟨0, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1, m1, m1], [p1, p1, m1, m1, p1, p1, m1, m1], [p1, p1, m1, m1, m1, m1, p1, p1], [p1, m1, p1, m1, p1, m1, p1, m1], [p1, m1, p1, m1, m1, p1, m1, p1], [p1, m1, m1, p1, p1, m1, m1, p1], [p1, m1, m1, p1, m1, p1, p1, m1]]⟩,
  ⟨1, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1, m1, m1], [p1, p1, m1, m1, p1, p1, m1, m1], [p1, p1, m1, m1, m1, m1, p1, p1], [pj, mj, pj, mj, p1, m1, p1, m1], [pj, mj, pj, mj, m1, p1, m1, p1], [pj, mj, mj, pj, p1, m1, m1, p1], [pj, mj, mj, pj, m1, p1, p1, m1]]⟩,
  ⟨2, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1, p1, p1], [p1, p1, m1, m1, p1, p1, m1, m1], [m1, m1, p1, p1, p1, p1, m1, m1], [p1, m1, p1, m1, p1, m1, p1, m1], [m1, p1, m1, p1, p1, m1, p1, m1], [p1, m1, m1, p1, p1, m1, m1, p1], [m1, p1, p1, m1, p1, m1, m1, p1]]⟩,
  ⟨3, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1, p1, p1], [p1, p1, m1, m1, p1, p1, m1, m1], [m1, m1, p1, p1, p1, p1, m1, m1], [pj, mj, pj, mj, p1, m1, p1, m1], [mj, pj, mj, pj, p1, m1, p1, m1], [pj, mj, mj, pj, p1, m1, m1, p1], [mj, pj, pj, mj, p1, m1, m1, p1]]⟩,
  ⟨4, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1, m1, m1], [m1, m1, p1, p1, m1, m1, p1, p1], [m1, m1, p1, p1, p1, p1, m1, m1], [p1, m1, p1, m1, p1, m1, p1, m1], [p1, m1, p1, m1, m1, p1, m1, p1], [m1, p1, p1, m1, m1, p1, p1, m1], [m1, p1, p1, m1, p1, m1, m1, p1]]⟩,
  ⟨5, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [p1, p1, p1, p1, m1, m1, m1, m1], [m1, m1, p1, p1, m1, m1, p1, p1], [m1, m1, p1, p1, p1, p1, m1, m1], [pj, mj, pj, mj, p1, m1, p1, m1], [pj, mj, pj, mj, m1, p1, m1, p1], [mj, pj, pj, mj, m1, p1, p1, m1], [mj, pj, pj, mj, p1, m1, m1, p1]]⟩,
  ⟨6, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1, p1, p1], [m1, m1, p1, p1, m1, m1, p1, p1], [p1, p1, m1, m1, m1, m1, p1, p1], [p1, m1, p1, m1, p1, m1, p1, m1], [m1, p1, m1, p1, p1, m1, p1, m1], [m1, p1, p1, m1, m1, p1, p1, m1], [p1, m1, m1, p1, m1, p1, p1, m1]]⟩,
  ⟨7, 64, [[p1, p1, p1, p1, p1, p1, p1, p1], [m1, m1, m1, m1, p1, p1, p1, p1], [m1, m1, p1, p1, m1, m1, p1, p1], [p1, p1, m1, m1, m1, m1, p1, p1], [pj, mj, pj, mj, p1, m1, p1, m1], [mj, pj, mj, pj, p1, m1, p1, m1], [mj, pj, pj, mj, m1, p1, p1, m1], [pj, mj, mj, pj, m1, p1, p1, m1]]⟩]

/-- All sixteen tables. -/
def all : List (List Cw) := [tbl9, tbl10, tbl11, tbl12, tbl13, tbl14, tbl15, tbl16, tbl17, tbl18, tbl19, tbl20, tbl21, tbl22, tbl23, tbl24]

theorem sizes : all.map List.length = [16, 32, 24, 24, 8, 8, 4, 4, 16, 32, 24, 24, 8, 8, 8, 8] := by decide

theorem indices : all.all indicesOk = true := by decide

/-- Layers are the number of columns: tables 9 to 16 and 17 to 24 run from one to eight layers. -/
theorem shapes : (all.zip ([1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat)).all
    (fun p => shapeOk 8 p.2 p.1) = true := by decide +kernel

/-- All codewords have mutually orthogonal columns. -/
theorem orthogonal : all.all (fun t => t.all fun w => colsOrthogonal w.m) = true := by
  decide +kernel

end FiveGLean.TS38211.Codebook8
