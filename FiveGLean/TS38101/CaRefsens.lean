/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.RxBlocking

/-!
# TS 38.101-1 clause 7.3A: reference sensitivity for carrier aggregation

Throughput requirements of intra and inter band carrier aggregation, the carrier
placement of the tests, the relaxation `ΔR_IB,c` per band combination, the look-up
tables that derive the sensitivity exception (MSD) of a higher power class from
the power class 3 value, and the lower MSD capability.

Levels and relaxations are in tenths of dB.
-/

namespace FiveGLean.TS38101

/-! ## General and throughput (clauses 7.3A.1, 7.3A.2) -/

/-- Every downlink component carrier reaches 95 % of its maximum throughput; each
element is the measured and the maximum throughput. -/
@[req "REQ-38101-1-7.3A.1-001" "REQ-38101-1-7.3A.2.1-001" "REQ-38101-1-7.3A.2.2-001"
  "REQ-38101-1-7.3A.2.3-001"]
def caThroughputMet (carriers : List (Nat × Nat)) : Bool :=
  carriers.all fun c => throughputMet c.1 c.2

/-- The two uplink carriers case of intra-band non-contiguous CA. -/
@[req "REQ-38101-1-7.3A.2.2-004"]
def caTwoUplinkThroughputMet (carriers : List (Nat × Nat)) : Bool := caThroughputMet carriers

/-- With 4 or 8 receive ports, a positive MSD is increased by the absolute value
of `ΔR_IB,4R` or `ΔR_IB,8R` (a negative number of tenths of dB). -/
@[req "REQ-38101-1-7.3A.1-002"]
def msdWithPorts (delta : Int) (msd : Int) : Int := if 0 < msd then msd - delta else msd

theorem msdWithPorts_ge (delta msd : Int) (h : delta ≤ 0) : msd ≤ msdWithPorts delta msd := by
  unfold msdWithPorts
  split <;> omega

/-! ## Carrier placement and signalling (clauses 7.3A.2.1, 7.3A.2.2) -/

/-- Distance (kHz) of a frequency from the uplink band `[lo, hi]`, zero inside. -/
def distanceToUplink (lo hi f : Nat) : Nat := (lo - f) + (f - hi)

/-- Intra-band contiguous CA with one uplink: the PCC is closer to the uplink
band than every SCC, and the uplink allocation fits Table 7.3.2-3. -/
@[req "REQ-38101-1-7.3A.2.1-002"]
def contiguousPlacementOk (lo hi pcc : Nat) (sccs : List Nat) (ulRbs tableMax : Nat) : Bool :=
  sccs.all (fun s => decide (distanceToUplink lo hi pcc < distanceToUplink lo hi s)) &&
    decide (ulRbs ≤ tableMax)

/-- Intra-band non-contiguous CA with one uplink: the SCC is closer to the uplink
band than the PCC. -/
@[req "REQ-38101-1-7.3A.2.2-002"]
def nonContiguousPlacementOk (lo hi pcc : Nat) (sccs : List Nat) : Bool :=
  sccs.all fun s => decide (distanceToUplink lo hi s < distanceToUplink lo hi pcc)

/-- The two placement rules are opposite: no pair satisfies both. -/
theorem placements_exclusive (lo hi pcc s ulRbs tableMax : Nat) :
    ¬ (contiguousPlacementOk lo hi pcc [s] ulRbs tableMax = true ∧
      nonContiguousPlacementOk lo hi pcc [s] = true) := by
  simp [contiguousPlacementOk, nonContiguousPlacementOk]
  omega

/-- Network signalling value of the CA tests: that of Table 7.3.2-4 for its bands,
`NS_01` otherwise. -/
@[req "REQ-38101-1-7.3A.2.1-003" "REQ-38101-1-7.3A.2.1-004" "REQ-38101-1-7.3A.2.2-003"]
def caSignallingValue (band : Nat) : String := refsensSignallingValue band

/-- With two uplink carriers the value is `NS_01`. -/
@[req "REQ-38101-1-7.3A.2.2-005"]
def caTwoUplinkSignallingValue : String := "NS_01"

/-! ## Low band switching (clause 7.3A.2.5) -/

/-- The switching gap (µs) is at least the switching period indicated by the UE. -/
@[req "REQ-38101-1-7.3A.2.5-002"]
def switchingGapOk (gapUs switchingPeriodUs : Nat) : Bool := decide (switchingPeriodUs ≤ gapUs)

/-- The reference sensitivity of switching CA is met in the downlink slots before
and after the gap, with the FDD reference sensitivity of Table 7.3.2-1a on the
PCell and that of Table 7.3.2-1b on the SDL SCell. -/
@[req "REQ-38101-1-7.3A.2.5-001" "REQ-38101-1-7.3A.2.5-003"]
def switchingCaMet (gapUs periodUs : Nat) (beforeAfter : List (Nat × Nat)) : Bool :=
  switchingGapOk gapUs periodUs && caThroughputMet beforeAfter

/-! ## Band combinations (clause 7.3A.3.2) -/

/-- The reference sensitivity of a band in a CA combination is raised by
`ΔR_IB,c`. -/
@[req "REQ-38101-1-7.3A.3.2-001"]
def caRefsensInCombination (refsens : Db) (deltaRib : Nat) : Db :=
  refsensInCombination refsens deltaRib

/-- `ΔR_IB,c` of a band in several combinations: the average truncated to one
decimal up to 1 GHz, the maximum if the band has a harmonic relation with a high
band downlink, and the maximum above 1 GHz. -/
@[req "REQ-38101-1-7.3A.3.2-002" "REQ-38101-1-7.3A.3.2-003" "REQ-38101-1-7.3A.3.2-004"]
def caDeltaRibBand (atMost1GHz harmonic : Bool) (values : List Nat) : Nat :=
  deltaRibBand atMost1GHz harmonic values

/-! ## MSD look-up tables for higher power classes (clauses 7.3A.2.1.1.2, 7.3A.2.3) -/

/-- Rows of a look-up table: the lower bound of the PC3 MSD range and one
increment per `MSDmax` column, in tenths of dB. -/
structure MsdTable where
  columns : List Nat
  rows : List (Nat × List Nat)
  deriving Repr

/-- Tables 7.3A.2.1.1.2-1 and 7.3A.2.3.1.1-1 (they are identical). -/
def msdTableSingle : MsdTable :=
  ⟨[3, 6, 9], [(1, [7, 11, 25]), (10, [16, 27, 51]), (30, [20, 38, 65]), (50, [23, 45, 73]),
    (70, [25, 50, 79]), (90, [30, 60, 90])]⟩

/-- Table 7.3A.2.3.2.1-1, for intermodulation of two uplink carriers. -/
def msdTableImd : MsdTable :=
  ⟨[6, 9, 12, 15, 18, 24, 30],
    [(1, [12, 24, 39, 58, 79, 132, 188]), (5, [17, 35, 54, 75, 100, 156, 214]),
    (10, [28, 48, 71, 96, 124, 180, 241]), (20, [35, 57, 82, 109, 137, 195, 255]),
    (30, [39, 63, 89, 117, 145, 205, 265]), (40, [43, 68, 94, 124, 152, 212, 272]),
    (50, [45, 71, 99, 128, 158, 217, 277]), (60, [48, 76, 104, 133, 162, 223, 282]),
    (70, [50, 78, 107, 136, 166, 225, 285]), (80, [52, 81, 110, 140, 169, 228, 288]),
    (90, [60, 90, 120, 150, 180, 240, 300])]⟩

/-- `ΔMSD` of a PC3 MSD (tenths) in the column `msdMax` (dB): `none` below 0.1 dB
or for a column the table does not have. -/
def MsdTable.increment (t : MsdTable) (msdMax pc3 : Nat) : Option Nat := do
  let row ← (t.rows.filter fun r => r.1 ≤ pc3).getLast?
  let i ← t.columns.findIdx? (· == msdMax)
  row.2[i]?

/-- A row is below the next one column by column. -/
def rowLe (a b : List Nat) : Bool := (a.zip b).all fun p => decide (p.1 ≤ p.2)

/-- Every row is below the following one. -/
def rowsIncreasing : List (Nat × List Nat) → Bool
  | a :: b :: rest => rowLe a.2 b.2 && rowsIncreasing (b :: rest)
  | _ => true

/-- The increments never decrease when the PC3 MSD grows. -/
theorem msd_tables_increasing :
    rowsIncreasing msdTableSingle.rows = true ∧ rowsIncreasing msdTableImd.rows = true := by
  decide

/-- Within a row, a larger `MSDmax` gives a larger increment. -/
theorem msd_tables_columns_increasing :
    (msdTableSingle.rows ++ msdTableImd.rows).all
      (fun r => r.2.Pairwise (· < ·)) = true := by
  decide

/-- No increment exceeds the `MSDmax` of its column, and from a PC3 MSD of 9 dB
the increment is exactly `MSDmax`. -/
theorem msd_increment_le_max :
    [msdTableSingle, msdTableImd].all (fun t =>
      t.rows.all (fun r => (r.2.zip t.columns).all fun p => decide (p.1 ≤ 10 * p.2)) &&
        t.rows.getLast?.map (·.2) == some (t.columns.map (10 * ·))) = true := by
  decide

/-- The sensitivity exception of the higher power class. -/
def pcxMsd (t : MsdTable) (msdMax pc3 : Nat) : Option Nat :=
  (t.increment msdMax pc3).map (pc3 + ·)

theorem pcxMsd_ge (t : MsdTable) (msdMax pc3 m : Nat) (h : pcxMsd t msdMax pc3 = some m) :
    pc3 ≤ m := by
  unfold pcxMsd at h
  cases hi : t.increment msdMax pc3 with
  | none => simp [hi] at h
  | some d =>
    simp [hi] at h
    omega

/-- The power configurations of a higher power class MSD. -/
inductive PcxConfig where
  | pc21Tx | pc22Tx | pc152Tx
  deriving DecidableEq, Repr, Inhabited

/-- Tables 7.3A.2.1.1.2-2 and 7.3A.2.3.1.1-2: the `MSDmax` of a source of
interference (harmonic, harmonic mixing, cross band isolation, and one carrier
intra-band CA). -/
def msdMaxSingle : PcxConfig → Nat
  | .pc21Tx => 3
  | .pc22Tx => 6
  | .pc152Tx => 9

/-- Table 7.3A.2.3.2.1-2: `MSDmax` of intermodulation order 2 to 5 with one
carrier in each uplink band, for PC2 (`pc15 = false`) or PC1.5. -/
def msdMaxImd (pc15 : Bool) (order : Nat) : Option Nat :=
  let base := if order = 2 then some 6 else if order = 3 then some 9
    else if order = 4 then some 12 else if order = 5 then some 15 else none
  if pc15 then base.map (2 * ·) else base

/-- Table 7.3A.2.3.1.2-1: intermodulation of two carriers in one uplink band; odd
orders 3 and 5 use the single carrier table, the other orders the intermodulation
table. -/
def msdMaxTwoCc (pc15 : Bool) (order : Nat) : Option (MsdTable × Nat) :=
  if order = 3 ∨ order = 5 then some (msdTableSingle, if pc15 then 6 else 3)
  else if 4 ≤ order then some (msdTableImd, if pc15 then 15 else 9)
  else none

/-- For one carrier in each uplink band, PC1.5 doubles the PC2 column. -/
theorem msdMaxImd_pc15 (order n : Nat) (h : msdMaxImd false order = some n) :
    msdMaxImd true order = some (2 * n) := by
  unfold msdMaxImd at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  simp [h]

/-- Facts about one sensitivity exception case. -/
structure MsdCase where
  /-- A PC3 exception is specified in the clause's tables. -/
  pc3Specified : Bool
  /-- The higher power class exception is specified directly. -/
  higherSpecified : Bool
  /-- The higher power class is declared in the listed tables. -/
  declared : Bool
  /-- The aggressor uplink band and configuration are those of the PC3 case. -/
  sameAggressor : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Intra-band CA with one uplink carrier: the look-up tables apply when only the
PC3 exception is specified and the power class is declared. -/
@[req "REQ-38101-1-7.3A.2.1.1.2-001" "REQ-38101-1-7.3A.2.1.1.2-002"
  "REQ-38101-1-7.3A.2.1.1.2-003"]
def intraBandLookupApplies (c : MsdCase) : Bool :=
  c.pc3Specified && !c.higherSpecified && c.declared

/-- Harmonic, harmonic mixing and cross band isolation: the aggressor band has to
be that of the PC3 case. -/
@[req "REQ-38101-1-7.3A.2.3.1.1-001" "REQ-38101-1-7.3A.2.3.1.1-002"
  "REQ-38101-1-7.3A.2.3.1.1-003" "REQ-38101-1-7.3A.2.3.1.1-004"]
def singleInterferenceLookupApplies (c : MsdCase) : Bool :=
  intraBandLookupApplies c && c.sameAggressor

/-- Intermodulation of two carriers in one TDD uplink band. -/
@[req "REQ-38101-1-7.3A.2.3.1.2-001" "REQ-38101-1-7.3A.2.3.1.2-002"
  "REQ-38101-1-7.3A.2.3.1.2-003" "REQ-38101-1-7.3A.2.3.1.2-004"]
def twoCcLookupApplies (tddIntraBandUlCa : Bool) (c : MsdCase) : Bool :=
  tddIntraBandUlCa && singleInterferenceLookupApplies c

/-- The same requirement restricted to the aggressor band of the PC3 case. -/
@[req "REQ-38101-1-7.3A.2.3.1.2-005" "REQ-38101-1-7.3A.2.3.2.1-004"]
def lookupSameAggressor (c : MsdCase) : Bool := c.sameAggressor

/-- Two uplink bands with one carrier each. -/
@[req "REQ-38101-1-7.3A.2.3.2.1-001" "REQ-38101-1-7.3A.2.3.2.1-002"
  "REQ-38101-1-7.3A.2.3.2.1-003"]
def twoBandLookupApplies (c : MsdCase) : Bool := singleInterferenceLookupApplies c

/-- Triple beat: two contiguous carriers in one TDD band and one in the other. -/
@[req "REQ-38101-1-7.3A.2.3.2.2-001" "REQ-38101-1-7.3A.2.3.2.2-002"
  "REQ-38101-1-7.3A.2.3.2.2-003" "REQ-38101-1-7.3A.2.3.2.2-004"]
def tripleBeatLookupApplies (tddContiguous otherOneCc : Bool) (c : MsdCase) : Bool :=
  tddContiguous && otherOneCc && singleInterferenceLookupApplies c

/-- Triple beat needs the same declaration and aggressor as the other cases. -/
@[req "REQ-38101-1-7.3A.2.3.2.2-005" "REQ-38101-1-7.3A.2.3.2.2-006"]
def tripleBeatPowerOk (c : MsdCase) : Bool := c.declared && c.sameAggressor

theorem tripleBeat_power (x y : Bool) (c : MsdCase) (h : tripleBeatLookupApplies x y c = true) :
    tripleBeatPowerOk c = true := by
  simp [tripleBeatLookupApplies, singleInterferenceLookupApplies, intraBandLookupApplies] at h
  simp [tripleBeatPowerOk, h]

/-- A directly specified higher power class exception excludes every look-up. -/
theorem no_lookup_if_specified (c : MsdCase) (h : c.higherSpecified = true) (a b : Bool) :
    intraBandLookupApplies c = false ∧ singleInterferenceLookupApplies c = false ∧
      twoCcLookupApplies a c = false ∧ tripleBeatLookupApplies a b c = false := by
  simp [intraBandLookupApplies, singleInterferenceLookupApplies, twoCcLookupApplies,
    tripleBeatLookupApplies, h]

/-! ## Lower MSD capability (clause 7.3A.7) -/

/-- Table 7.3A.7-1: the largest actual MSD (tenths of dB) of the classes I to
VIII. -/
def lowerMsdThresholds : List Nat := [0, 30, 60, 90, 120, 150, 180, 220]

/-- The largest actual MSD that allows a report for a specified minimum
requirement `spec`: the threshold below the range that holds `spec`, or the last
threshold beyond class VIII. `none` when no report is allowed. -/
@[req "REQ-38101-1-7.3A.7-002" "REQ-38101-1-7.3A.7-003" "REQ-38101-1-7.3A.7-004"]
def lowerMsdBound (spec : Nat) : Option Nat :=
  if 220 < spec then some 220 else (lowerMsdThresholds.filter (· < spec)).getLast?

/-- The UE reports the capability only if its actual MSD is within the bound. -/
@[req "REQ-38101-1-7.3A.7-005"]
def lowerMsdReportable (spec actual : Nat) : Bool :=
  match lowerMsdBound spec with
  | some b => decide (actual ≤ b)
  | none => false

/-- A bound is always strictly below the specified requirement: a UE with the
capability is strictly better than the minimum. -/
theorem lowerMsdBound_lt (spec b : Nat) (h : lowerMsdBound spec = some b) : b < spec := by
  unfold lowerMsdBound at h
  split at h
  · cases h; omega
  · have hm := List.mem_of_getLast? h
    simpa using (List.mem_filter.mp hm).2

theorem lowerMsdReportable_better (spec actual : Nat) (h : lowerMsdReportable spec actual = true) :
    actual < spec := by
  unfold lowerMsdReportable at h
  split at h
  · next b hb => exact Nat.lt_of_le_of_lt (of_decide_eq_true h) (lowerMsdBound_lt spec b hb)
  · simp at h

/-- A requirement of at most 0 dB leaves nothing to report. -/
theorem lowerMsdBound_zero : lowerMsdBound 0 = none := by decide

/-- The power classes a report covers: those requested by the network, or the
highest supported one. -/
@[req "REQ-38101-1-7.3A.7-001"]
def reportedPowerClasses (requested : List Nat) (highest : Nat) : List Nat :=
  if requested.isEmpty then [highest] else requested

/-- With the MSD type "ALL" the condition is met for each specified MSD type;
each element is the specified requirement and the actual MSD. -/
@[req "REQ-38101-1-7.3A.7-006"]
def lowerMsdAllReportable (types : List (Nat × Nat)) : Bool :=
  types.all fun t => lowerMsdReportable t.1 t.2

end FiveGLean.TS38101
