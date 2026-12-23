/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Ldpc

/-!
# TS 38.212 clauses 5.4.2 and 5.5: LDPC rate matching and code block concatenation

Bit selection reads a circular buffer of `N_cb` bits from the starting position
`k₀(rv_id)` and skips `<NULL>` filler bits; bit interleaving is a row/column
interleaver of depth `Q_m`; code block concatenation appends the rate matched
code blocks.
-/

namespace FiveGLean.TS38212

/-- Table 5.4.2.1-2: starting position `k₀` of redundancy version `rv`. -/
def ldpcK0 (bg : BaseGraph) (Zc Ncb rv : Nat) : Nat :=
  match bg, rv with
  | _, 0 => 0
  | .bg1, 1 => 17 * Ncb / (66 * Zc) * Zc
  | .bg1, 2 => 33 * Ncb / (66 * Zc) * Zc
  | .bg1, 3 => 56 * Ncb / (66 * Zc) * Zc
  | .bg2, 1 => 13 * Ncb / (50 * Zc) * Zc
  | .bg2, 2 => 25 * Ncb / (50 * Zc) * Zc
  | .bg2, 3 => 43 * Ncb / (50 * Zc) * Zc
  | _, _ => 0

/-- `N_cb`: `N` without limited buffer rate matching, `min (N, N_ref)` with it,
where `N_ref = ⌊TBS_LBRM / (C · R_LBRM)⌋` and `R_LBRM = 2/3` (clause 5.4.2.1). -/
def ldpcNcb (N : Nat) (lbrm : Option (Nat × Nat)) : Nat :=
  match lbrm with
  | none => N
  | some (tbsLbrm, C) => min N (3 * tbsLbrm / (2 * C))

/-- Clause 5.4.2.1: bit selection. `d` is the encoder output (with `<NULL>`
filler); `Ncb` the circular buffer length. -/
def ldpcBitSelect (k0 Ncb E : Nat) (d : NBits) : Bits :=
  let buf := d.take Ncb
  let n := buf.length
  if n = 0 then [] else
  -- walk the circular buffer from `k0`, dropping `<NULL>`, until `E` bits are collected
  let rec go (fuel j : Nat) (acc : List Bool) (cnt : Nat) : List Bool :=
    match fuel with
    | 0 => acc.reverse
    | fuel + 1 =>
      if cnt ≥ E then acc.reverse else
      match buf.getD ((k0 + j) % n) none with
      | some b => go fuel (j + 1) (b :: acc) (cnt + 1)
      | none => go fuel (j + 1) acc cnt
  -- if the buffer holds a bit that is not `<NULL>`, every `n` steps collect at least one
  go (E * n + n) 0 [] 0

/-- Clause 5.4.2.2: `f_{i + j Q_m} = e_{i E/Q_m + j}`. -/
def ldpcBitInterleave (Qm : Nat) (e : Bits) : Bits :=
  let E := e.length
  if Qm = 0 then e else
  (List.range (E / Qm)).flatMap fun j =>
    (List.range Qm).map fun i => e.getD (i * (E / Qm) + j) false

/-- Clause 5.4.2: LDPC rate matching of one code block. -/
def ldpcRateMatch (bg : BaseGraph) (Zc : Nat) (Ncb rv E Qm : Nat) (d : NBits) : Bits :=
  ldpcBitInterleave Qm (ldpcBitSelect (ldpcK0 bg Zc Ncb rv) Ncb E d)

/-- The rate matching output lengths `E_r` of clause 5.4.2.1 for a transport block
mapped on `NL` layers with modulation order `Qm`, `G` coded bits, `C` code
blocks, of which `scheduled r` are scheduled (CBGTI); `C'` is their number. -/
def ldpcEr (NL Qm G C : Nat) (scheduled : Nat → Bool) : List Nat :=
  let C' := ((List.range C).filter scheduled).length
  let unit := NL * Qm
  let rec go (r j : Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if r ≥ C then [] else
      if !scheduled r then 0 :: go (r + 1) j fuel
      else
        let E := if j + 1 + (G / unit) % C' ≤ C' then unit * (G / (unit * C'))
                 else unit * ((G + unit * C' - 1) / (unit * C'))
        E :: go (r + 1) (j + 1) fuel
  go 0 0 (C + 1)

/-- Clause 5.5: code block concatenation. -/
def concatBlocks (fs : List Bits) : Bits := fs.flatten

end FiveGLean.TS38212
