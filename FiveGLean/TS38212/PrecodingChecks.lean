/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.PrecodingTables
import FiveGLean.TS38211.Codebook
import FiveGLean.TS38211.Codebook3
import FiveGLean.TS38211.Codebook8
import FiveGLean.TS38211.Codebook8F

/-!
# TS 38.212 precoding information tables against the TS 38.211 codebooks
-/

namespace FiveGLean.TS38212

open FiveGLean.TS38211

/-- TPMI counts of `codebook2`, one to eight layers (tables 6.3.1.5-29 to -36). -/
def counts2 : List Nat := [Codebook8F.count Codebook8F.rows29 Codebook8F.extra29, Codebook8F.count Codebook8F.rows30 Codebook8F.extra30, Codebook8F.count Codebook8F.rows31 Codebook8F.extra31, Codebook8F.count Codebook8F.rows32 Codebook8F.extra32, Codebook8F.count Codebook8F.rows33 Codebook8F.extra33, Codebook8F.count Codebook8F.rows34 Codebook8F.extra34, Codebook8F.count Codebook8F.rows35 Codebook8F.extra35, Codebook8F.count Codebook8F.rows36 Codebook8F.extra36]

/-- TPMI counts of `codebook3`, one to eight layers (tables 6.3.1.5-39 to -46). -/
def counts3 : List Nat := [Codebook8F.count Codebook8F.rows39 Codebook8F.extra39, Codebook8F.count Codebook8F.rows40 Codebook8F.extra40, Codebook8F.count Codebook8F.rows41 Codebook8F.extra41, Codebook8F.count Codebook8F.rows42 Codebook8F.extra42, Codebook8F.count Codebook8F.rows43 Codebook8F.extra43, Codebook8F.count Codebook8F.rows44 Codebook8F.extra44, Codebook8F.count Codebook8F.rows45 Codebook8F.extra45, Codebook8F.count Codebook8F.rows46 Codebook8F.extra46]

/-- Number of TPMIs of `layers` layers in the TS 38.211 clause 6.3.1.5 codebook used by a table,
`none` when the codebook is not modelled (`codebook4`). -/
def tpmiCount (t : PmiTable) (layers : Nat) : Option Nat :=
  match t.codebook with
  | 0 =>
    if t.ports = 3 then
      ([Codebook3.tbl48, Codebook3.tbl49, Codebook3.tbl50][layers - 1]?).map List.length
    else (Codebook.table t.ports layers t.transformPrecoding).map List.length
  | 1 =>
    -- the larger of the `ng1n4n1` (tables 9 to 16) and `ng1n2n2` (tables 17 to 24) counts
    (Codebook8.all[layers - 1]?).bind fun a => (Codebook8.all[layers + 7]?).map fun b =>
      max a.length b.length
  | 2 => counts2[layers - 1]?
  | 3 => counts3[layers - 1]?
  | _ => none

/-- The values of a block (runs and reserved ranges) are exactly `0 .. 2^b - 1`. -/
def PmiBlock.tiles (b : PmiBlock) : Bool :=
  -- insertion sort by first value (structural recursion, so the kernel can evaluate it)
  let parts := ((b.runs.map fun r => (r.lo, r.hi)) ++ b.reserved).foldr
    (fun p acc => acc.takeWhile (·.1 ≤ p.1) ++ p :: acc.dropWhile (·.1 ≤ p.1)) []
  match parts.foldlM (fun s p => if p.1 = s ∧ p.1 ≤ p.2 then some (p.2 + 1) else none) 0 with
  | some size => (List.range 12).any fun k => size == 2 ^ k
  | none => false

/-- No precoder is selected by two runs. -/
def distinctRuns : List PmiRun → Bool
  | [] => true
  | r :: rs => (rs.all fun q => q.layers != r.layers || q.last < r.tpmi || r.last < q.tpmi) &&
      distinctRuns rs

/-- Every selected precoder exists in the TS 38.211 codebook. -/
def inCodebook (t : PmiTable) (r : PmiRun) : Bool :=
  match tpmiCount t r.layers with
  | some n => r.last < n
  | none => true

/-- Every column reads consistently. -/
def PmiTable.readable (t : PmiTable) : Bool :=
  (List.range t.columns).all fun c => (t.blocks c).isSome

/-- Every column fills its field. -/
def PmiTable.filled (t : PmiTable) : Bool :=
  (List.range t.columns).all fun c => ((t.blocks c).getD []).all PmiBlock.tiles

/-- Every column selects distinct precoders of the codebook. -/
def PmiTable.sound (t : PmiTable) : Bool :=
  (List.range t.columns).all fun c =>
    let runs := ((t.blocks c).getD []).flatMap (·.runs)
    distinctRuns runs && runs.all (inCodebook t)

/-- `narrow` selects, for every value it defines, the precoder that `wide` selects. -/
def PmiBlock.within (narrow wide : PmiBlock) : Bool :=
  narrow.runs.all fun r => (List.range (r.hi + 1 - r.lo)).all fun k =>
    wide.lookup (r.lo + k) == some (r.layers, r.tpmi + k)

/-- The columns of a table with several `codebookSubset` columns are nested: each narrower
subset selects the same precoders for the values it has. -/
def PmiTable.nested (t : PmiTable) : Bool :=
  (List.range (t.columns - 1)).all fun c =>
    let wide := (t.blocks c).getD []
    let narrow := (t.blocks (c + 1)).getD []
    wide.length == narrow.length && (narrow.zip wide).all fun p => p.1.within p.2

/-- The precoders (number of layers and TPMI) selected by column `c`. -/
def PmiTable.precoders (t : PmiTable) (c : Nat) : List (Nat × Nat) :=
  (((t.blocks c).getD []).flatMap (·.runs)).flatMap fun r =>
    (List.range (r.hi + 1 - r.lo)).map fun k => (r.layers, r.tpmi + k)

/-- Each narrower `codebookSubset` column selects precoders of the wider one only. -/
def PmiTable.subsets (t : PmiTable) : Bool :=
  (List.range (t.columns - 1)).all fun c =>
    (t.precoders (c + 1)).all (t.precoders c).contains

/-- The tables with a column that does not fill its field (AMB-3892 to AMB-3895). -/
def pmiDefective : List PmiTable := [pmi5I, pmi5J, pmi5L, pmi5S]

theorem pmi_readable : pmiTables.all PmiTable.readable = true := by decide +kernel

theorem pmi_sound : pmiTables.all PmiTable.sound = true := by decide +kernel

/-- Every column of every other table fills a whole number of bits with runs and reserved
values, without gap or overlap. -/
theorem pmi_filled :
    pmiTables.all (fun t => pmiDefective.contains t || t.filled) = true := by decide +kernel

/-- Each table of the list above has a column that does not fill its field. -/
theorem pmi_defects : pmiDefective.all (fun t => !t.filled) = true := by decide +kernel

/-- Table 7.3.1.1.2-5I, `maxRank = 5`: values 668 to 697 are neither defined nor reserved. -/
theorem pmi5I_defect : ((pmi5I.blocks 0).getD []).map (fun b =>
    ((List.range 32).all fun k => (b.lookup (636 + k)).isSome, b.lookup 668, b.reserved)) =
    [(true, none, [(698, 1023)])] := by decide +kernel

/-- In the nested `codebookSubset` tables, narrower columns agree with wider ones value by
value. -/
theorem pmi_nested :
    [pmi2, pmi2A, pmi2B, pmi2C, pmi3, pmi3A, pmi4, pmi4B, pmi5].all PmiTable.nested = true := by
  decide +kernel

/-- In every `codebookSubset` table, a narrower subset selects only precoders of the wider one. -/
theorem pmi_subsets :
    (pmiTables.filter (·.codebook == 0)).all PmiTable.subsets = true := by decide +kernel

/-- The widest four port column offers every precoder of the TS 38.211 codebooks. -/
theorem pmi2_complete :
    [1, 2, 3, 4].all (fun l => (List.range ((tpmiCount pmi2 l).getD 0)).all fun k =>
      (pmi2.precoders 0).contains (l, k)) = true := by decide +kernel

/-- The widest two port column offers every precoder of the TS 38.211 codebooks. -/
theorem pmi4_complete :
    [1, 2].all (fun l => (List.range ((tpmiCount pmi4 l).getD 0)).all fun k =>
      (pmi4.precoders 0).contains (l, k)) = true := by decide +kernel

end FiveGLean.TS38212
