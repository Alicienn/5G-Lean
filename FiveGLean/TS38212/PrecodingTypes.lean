/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.212 clause 7.3.1.1.2: precoding information tables, types and reading

The "Precoding information and number of layers" tables map a value of the DCI field to a
number of layers and a TPMI. The printed tables abbreviate runs with `…` rows. The rows are
kept as printed (`PrecodingTables.lean`, generated) and `runs` below reads a column into
runs of consecutive values with consecutive TPMIs; it fails when an abbreviated run is not
consistent (different numbers of layers, or unequal steps of value and TPMI).
-/

namespace FiveGLean.TS38212

/-- The index cell of a printed row. -/
inductive PIdx
  | blank
  | dots
  | val (lo hi : Nat)
  deriving DecidableEq, Repr

/-- The content cell of a printed row. -/
inductive PCell
  | blank
  | dots
  | pmi (layers tpmi : Nat)
  | reserved
  deriving DecidableEq, Repr

/-- A precoding table: its antenna ports, transform precoding, codebook (0 for the 2, 3 and 4
port codebooks, otherwise the 8 port `CodebookTypeUL`), and printed rows, one entry per column. -/
structure PmiTable where
  ports : Nat
  transformPrecoding : Bool
  codebook : Nat
  rows : List (List (PIdx × PCell))
  deriving DecidableEq, Repr

/-- Values `lo..hi` select the TPMIs `tpmi..` in order, with `layers` layers. -/
structure PmiRun where
  lo : Nat
  hi : Nat
  layers : Nat
  tpmi : Nat
  deriving DecidableEq, Repr

/-- The last TPMI of a run. -/
def PmiRun.last (r : PmiRun) : Nat := r.tpmi + (r.hi - r.lo)

/-- One field reading: runs and reserved ranges. A column of a "second precoding
information" table holds one block per number of layers. -/
structure PmiBlock where
  runs : List PmiRun
  reserved : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- State of the column reader. -/
structure ReadState where
  done : List PmiBlock := []
  runs : List PmiRun := []
  reserved : List (Nat × Nat) := []
  /-- Largest value read in the current block. -/
  top : Option Nat := none
  /-- A `…` row is pending. -/
  gap : Bool := false

/-- Close the current block. -/
def ReadState.close (s : ReadState) : ReadState :=
  if s.top.isNone then s
  else { done := s.done ++ [⟨s.runs.reverse, s.reserved.reverse⟩] }

/-- Read one printed cell pair. -/
def readCell (s : ReadState) : PIdx × PCell → Option ReadState
  | (.dots, _) => some { s with gap := true }
  | (.val lo hi, c) =>
    -- a value not above the previous one starts a new block
    let s := if s.top.any (lo ≤ ·) then s.close else s
    match c with
    | .reserved =>
      if s.gap then none else some { s with reserved := (lo, hi) :: s.reserved, top := some hi }
    | .pmi l k =>
      if lo ≠ hi then none else
      match s.runs with
      | r :: rs =>
        let follows := r.layers == l && decide (r.last < k) && decide (r.hi < lo) &&
          lo - r.hi == k - r.last
        if follows && (s.gap || lo == r.hi + 1) then
          some { s with runs := { r with hi := lo } :: rs, top := some hi, gap := false }
        else if s.gap then none
        else some { s with runs := ⟨lo, lo, l, k⟩ :: r :: rs, top := some hi }
      | [] => if s.gap then none else some { s with runs := [⟨lo, lo, l, k⟩], top := some hi }
    | _ => none
  | (.blank, _) => some s

/-- The blocks of column `c` of a table, `none` if an abbreviated run is inconsistent. -/
def PmiTable.blocks (t : PmiTable) (c : Nat) : Option (List PmiBlock) :=
  ((t.rows.map fun r => r.getD c (.blank, .blank)).foldlM readCell {}).map fun s => s.close.done

/-- Number of columns. -/
def PmiTable.columns (t : PmiTable) : Nat := (t.rows.map List.length).foldl max 0

/-- The precoder selected by value `v` in a block, as `(layers, tpmi)`. -/
def PmiBlock.lookup (b : PmiBlock) (v : Nat) : Option (Nat × Nat) :=
  (b.runs.find? fun r => r.lo ≤ v && v ≤ r.hi).map fun r => (r.layers, r.tpmi + (v - r.lo))

end FiveGLean.TS38212
