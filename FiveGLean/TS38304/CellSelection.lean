/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.304 clause 5.2.3: cell selection

Clause 5.2.3.2: the cell selection criterion S (`Srxlev > 0` and `Squal > 0`),
with all the terms of the formulae.

Units: all levels and offsets are integers in dB (dBm for absolute levels such
as `Qrxlevmeas`, `Qrxlevmin`, `PEMAX`, `PPowerClass`). The inputs are the actual
values; the encoding of signalled values (TS 38.331) is outside the model. All
values of one computation must use the same unit (for example whole dB, or
tenths of dB if a caller needs finer steps).

The values of the signalled parameters (which SIB they come from, and the
SUL or normal UL selection) are parameters of the model, not modelled.
-/

namespace FiveGLean.TS38304

open FiveGLean.Spec

/-- Frequency range of the cell. -/
inductive FreqRange where
  | fr1
  | fr2
  deriving Repr, DecidableEq

/-- Inputs of the `Pcompensation` computation. `pemax2` is `none` when no
`additionalPmax` is given in the `NR-NS-PmaxList` (or the UE does not support
it); `iabMt` is true for an IAB-MT. -/
structure PcompInput where
  fr : FreqRange
  iabMt : Bool := false
  /-- `PEMAX1` (dBm). -/
  pemax1 : Int
  /-- `PEMAX2` (dBm), used when the UE supports `additionalPmax` and it is
  present in the `NR-NS-PmaxList`. -/
  pemax2 : Option Int := none
  /-- `PPowerClass` (dBm). -/
  pPowerClass : Int
  deriving Repr

/-- `Pcompensation` (dB): for FR1,
`max(PEMAX1 - PPowerClass, 0) - (min(PEMAX2, PPowerClass) - min(PEMAX1, PPowerClass))`
when `additionalPmax` applies, `max(PEMAX1 - PPowerClass, 0)` otherwise;
`0` for FR2 and for an IAB-MT. -/
@[req "REQ-38304-5.2.3.2-001"]
def pcompensation (i : PcompInput) : Int :=
  if i.iabMt then 0 else
  match i.fr with
  | .fr2 => 0
  | .fr1 =>
    match i.pemax2 with
    | some p2 =>
      max (i.pemax1 - i.pPowerClass) 0 - (min p2 i.pPowerClass - min i.pemax1 i.pPowerClass)
    | none => max (i.pemax1 - i.pPowerClass) 0

/-- Parameters of the cell selection criterion for one cell. -/
structure SParams where
  /-- `Qrxlevmin` (dBm), already including the cell specific offset
  `Qrxlevminoffsetcell` where signalled. -/
  qrxlevmin : Int
  /-- `Qqualmin` (dB), already including `Qqualminoffsetcell` where signalled. -/
  qqualmin : Int
  /-- `Qrxlevminoffset` (dB), applied only for a periodic search for a higher
  priority PLMN while camped normally in a VPLMN (otherwise 0). -/
  qrxlevminoffset : Int := 0
  /-- `Qqualminoffset` (dB), applied under the same condition (otherwise 0). -/
  qqualminoffset : Int := 0
  /-- `Qoffsettemp` (dB). -/
  qoffsettemp : Int := 0
  /-- `Pcompensation` (dB). -/
  pcompensation : Int := 0
  deriving Repr

/-- `Srxlev = Qrxlevmeas - (Qrxlevmin + Qrxlevminoffset) - Pcompensation - Qoffsettemp`
(dB). -/
def srxlev (qrxlevmeas : Int) (p : SParams) : Int :=
  qrxlevmeas - (p.qrxlevmin + p.qrxlevminoffset) - p.pcompensation - p.qoffsettemp

/-- `Squal = Qqualmeas - (Qqualmin + Qqualminoffset) - Qoffsettemp` (dB). -/
def squal (qqualmeas : Int) (p : SParams) : Int :=
  qqualmeas - (p.qqualmin + p.qqualminoffset) - p.qoffsettemp

/-- The cell selection criterion S: `Srxlev > 0 AND Squal > 0`. -/
def criterionS (qrxlevmeas qqualmeas : Int) (p : SParams) : Bool :=
  decide (srxlev qrxlevmeas p > 0) && decide (squal qqualmeas p > 0)

/-- The `Qrxlevminoffset` and `Qqualminoffset` signalled values apply only when
the cell is evaluated as a result of a periodic search for a higher priority
PLMN while camped normally in a VPLMN: otherwise they are zero. -/
@[req "REQ-38304-5.2.3.2-001"]
def effectiveOffsets (periodicHigherPrioritySearch : Bool) (p : SParams) : SParams :=
  if periodicHigherPrioritySearch then p
  else { p with qrxlevminoffset := 0, qqualminoffset := 0 }

/-! ## Theorems -/

theorem criterionS_iff (a b : Int) (p : SParams) :
    criterionS a b p = true ↔ srxlev a p > 0 ∧ squal b p > 0 := by
  simp [criterionS]

/-- A higher measured RSRP never turns S from fulfilled to unfulfilled. -/
theorem criterionS_mono_rsrp (a a' b : Int) (p : SParams) (h : a ≤ a')
    (hs : criterionS a b p = true) : criterionS a' b p = true := by
  rw [criterionS_iff] at *
  unfold srxlev at *
  omega

/-- A higher measured RSRQ never turns S from fulfilled to unfulfilled. -/
theorem criterionS_mono_rsrq (a b b' : Int) (p : SParams) (h : b ≤ b')
    (hs : criterionS a b p = true) : criterionS a b' p = true := by
  rw [criterionS_iff] at *
  unfold squal at *
  omega

/-- A larger `Qoffsettemp` never turns S from unfulfilled to fulfilled. -/
theorem criterionS_anti_qoffsettemp (a b : Int) (p : SParams) (q : Int)
    (h : p.qoffsettemp ≤ q) (hs : criterionS a b { p with qoffsettemp := q } = true) :
    criterionS a b p = true := by
  rw [criterionS_iff] at *
  unfold srxlev squal at *
  simp at hs
  omega

/-- `Pcompensation` is zero in FR2 and for an IAB-MT. -/
theorem pcompensation_fr2 (i : PcompInput) (h : i.fr = .fr2) : pcompensation i = 0 := by
  unfold pcompensation; split <;> simp [h]

theorem pcompensation_iab (i : PcompInput) (h : i.iabMt = true) : pcompensation i = 0 := by
  simp [pcompensation, h]

/-- In FR1 without `additionalPmax`, `Pcompensation` is not negative. -/
theorem pcompensation_fr1_nonneg (i : PcompInput) (h : i.fr = .fr1)
    (h2 : i.pemax2 = none) : 0 ≤ pcompensation i := by
  unfold pcompensation
  split <;> simp [h, h2] <;> omega

/-! ## Examples (N4) -/

-- Srxlev = -100 - (-110 + 0) - 0 - 0 = 10; Squal = -10 - (-18 + 0) - 0 = 8.
def exS : SParams := { qrxlevmin := -110, qqualmin := -18 }
#guard srxlev (-100) exS = 10
#guard squal (-10) exS = 8
#guard criterionS (-100) (-10) exS = true
-- Srxlev = -110 - (-110) = 0 is not > 0: S is not fulfilled.
#guard srxlev (-110) exS = 0
#guard criterionS (-110) (-10) exS = false
-- Squal = -18 - (-18) = 0 is not > 0.
#guard criterionS (-100) (-18) exS = false
-- With Qoffsettemp = 5: Srxlev = -100 + 110 - 5 = 5, Squal = -10 + 18 - 5 = 3.
#guard srxlev (-100) { exS with qoffsettemp := 5 } = 5
#guard squal (-10) { exS with qoffsettemp := 5 } = 3
-- With Qrxlevminoffset = 4 (VPLMN search): Srxlev = -100 + 110 - 4 = 6.
#guard srxlev (-100) { exS with qrxlevminoffset := 4 } = 6
-- Qqualminoffset = 9 makes Squal = -10 + 18 - 9 = -1: S fails.
#guard criterionS (-100) (-10) { exS with qqualminoffset := 9 } = false
-- The offsets are zero outside the periodic higher priority PLMN search.
#guard (effectiveOffsets false { exS with qrxlevminoffset := 4, qqualminoffset := 9 }).qrxlevminoffset = 0
#guard criterionS (-100) (-10)
  (effectiveOffsets false { exS with qrxlevminoffset := 4, qqualminoffset := 9 }) = true
#guard criterionS (-100) (-10)
  (effectiveOffsets true { exS with qrxlevminoffset := 4, qqualminoffset := 9 }) = false
-- Pcompensation, FR1, power class 23 dBm.
-- PEMAX1 = 26: max(26 - 23, 0) = 3.
#guard pcompensation { fr := .fr1, pemax1 := 26, pPowerClass := 23 } = 3
-- PEMAX1 = 20: max(20 - 23, 0) = 0.
#guard pcompensation { fr := .fr1, pemax1 := 20, pPowerClass := 23 } = 0
-- additionalPmax: PEMAX1 = 26, PEMAX2 = 21, class 23:
-- 3 - (min(21, 23) - min(26, 23)) = 3 - (21 - 23) = 5.
#guard pcompensation { fr := .fr1, pemax1 := 26, pemax2 := some 21, pPowerClass := 23 } = 5
-- PEMAX2 = 30 > class: 3 - (23 - 23) = 3.
#guard pcompensation { fr := .fr1, pemax1 := 26, pemax2 := some 30, pPowerClass := 23 } = 3
-- FR2 and IAB-MT: 0.
#guard pcompensation { fr := .fr2, pemax1 := 40, pPowerClass := 23 } = 0
#guard pcompensation { fr := .fr1, iabMt := true, pemax1 := 40, pPowerClass := 23 } = 0
-- Srxlev with Pcompensation = 3: -100 + 110 - 3 = 7.
#guard srxlev (-100) { exS with pcompensation := 3 } = 7

/-! ## 5.2.3.1 Cell selection procedures -/

/-- A cell detected on an RF channel during a cell selection scan, with its
measured RSRP and RSRQ (dB) and the S parameters broadcast by the cell. -/
structure ScanCell where
  id : Nat
  channel : Nat
  qrxlevmeas : Int
  qqualmeas : Int
  params : SParams

/-- The search on one RF channel (clause 5.2.3.1 a) 2): the UE "need only
search for the strongest cell" and, with shared spectrum channel access, "may"
search the next strongest ones. Which cells the UE examines on a channel, and
in which order, is therefore an implementation choice: the scan result is
given as a list of channels, each with the cells the UE examined, in the
order it examined them. -/
abbrev Scan := List (Nat × List ScanCell)

/-- Initial cell selection (clause 5.2.3.1 a)): scan the RF channels and select
the first suitable cell found. Suitability (clause 4.5: S criterion, PLMN,
barring, ...) is a parameter `suitable`, conjoined with criterion S. -/
@[req "REQ-38304-5.2.3.1-001" "REQ-38304-5.2.3.1-002" "REQ-38304-5.2.3.1-003"]
def initialCellSelection (suitable : ScanCell → Bool) (scan : Scan) : Option ScanCell :=
  (scan.flatMap (·.2)).find? (fun c => criterionS c.qrxlevmeas c.qqualmeas c.params && suitable c)

/-- Cell selection by leveraging stored information (clause 5.2.3.1 b)): look
for a suitable cell among the stored frequencies (`stored`); if none is found,
start the initial cell selection (`full`). -/
@[req "REQ-38304-5.2.3.1-004" "REQ-38304-5.2.3.1-005"]
def storedCellSelection (suitable : ScanCell → Bool) (stored full : Scan) : Option ScanCell :=
  match initialCellSelection suitable stored with
  | some c => some c
  | none => initialCellSelection suitable full

/-- A selected cell fulfils criterion S and is suitable, and was found by the
scan. -/
theorem initialCellSelection_sound (suitable : ScanCell → Bool) (scan : Scan) (c : ScanCell)
    (h : initialCellSelection suitable scan = some c) :
    criterionS c.qrxlevmeas c.qqualmeas c.params = true ∧ suitable c = true ∧
      c ∈ scan.flatMap (·.2) := by
  unfold initialCellSelection at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true] at h1
  exact ⟨h1.1, h1.2, h2⟩

/-- No suitable cell is missed: if the scan contains a suitable cell fulfilling
S, initial cell selection selects one. -/
theorem initialCellSelection_complete (suitable : ScanCell → Bool) (scan : Scan) (c : ScanCell)
    (hc : c ∈ scan.flatMap (·.2)) (hs : criterionS c.qrxlevmeas c.qqualmeas c.params = true)
    (hu : suitable c = true) : (initialCellSelection suitable scan).isSome := by
  unfold initialCellSelection
  rw [List.find?_isSome]
  exact ⟨c, hc, by simp [hs, hu]⟩

theorem storedCellSelection_sound (suitable : ScanCell → Bool) (stored full : Scan)
    (c : ScanCell) (h : storedCellSelection suitable stored full = some c) :
    criterionS c.qrxlevmeas c.qqualmeas c.params = true ∧ suitable c = true := by
  unfold storedCellSelection at h
  split at h
  · next c' hc' =>
    cases h; exact (initialCellSelection_sound _ _ _ hc').imp id (fun h => h.1)
  · exact (initialCellSelection_sound _ _ _ h).imp id (fun h => h.1)

section CellSelectionExamples
-- Channel 1: cell 10 with RSRP -115 dBm < Qrxlevmin -110: Srxlev < 0, not
-- selected. Channel 2: cell 20 fulfils S but is not suitable (e.g. barred);
-- cell 21 fulfils S and is suitable: selected.
private def p₀ : SParams := { qrxlevmin := -110, qqualmin := -18 }
private def scan₀ : Scan :=
  [(1, [⟨10, 1, -115, -10, p₀⟩]), (2, [⟨20, 2, -90, -10, p₀⟩, ⟨21, 2, -95, -12, p₀⟩])]
private def suit₀ (c : ScanCell) : Bool := c.id != 20
#guard (initialCellSelection suit₀ scan₀).map (·.id) == some 21
-- Stored information gives only channel 1: nothing suitable there, so the
-- initial cell selection is started and finds cell 21.
#guard (storedCellSelection suit₀ [scan₀.head!] scan₀).map (·.id) == some 21
-- Stored information gives channel 2 directly.
#guard (storedCellSelection suit₀ [scan₀[1]!] []).map (·.id) == some 21
-- Nothing suitable anywhere.
#guard (initialCellSelection (fun _ => false) scan₀).isNone
end CellSelectionExamples

end FiveGLean.TS38304
