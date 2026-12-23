/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.1: configuration limits and processing limits of PDCCH monitoring

Search space sets and CORESETs, DCI size budget, and the number of PDCCH whose scheduled
PDSCH or PUSCH are still pending.
-/

namespace FiveGLean.TS38213.PdcchLimits

/-! ### Which common search space sets are monitored -/

/-- A common search space set is monitored only if its search space parameter is
provided. -/
@[req "REQ-38213-10.1-023" "REQ-38213-10.1-027" "REQ-38213-10.1-029" "REQ-38213-10.1-031"]
def monitorsCss {α : Type} (provided : Option α) : Bool := provided.isSome

/-- Type2A (paging early indication) likewise. -/
@[req "REQ-38213-10.1-033"]
def monitorsPei {α : Type} (peiSearchSpace : Option α) : Bool := peiSearchSpace.isSome

/-- With `searchSpaceID` 0 the monitoring occasions come from clause 13 and the SS/PBCH
block; with a nonzero value from the search space set with that index. -/
@[req "REQ-38213-10.1-040"]
def occasionsFromClause13 (searchSpaceId : Nat) : Bool := searchSpaceId == 0

/-- A UE with a C-RNTI and only a Type1 set monitors formats 0_0 and 1_0 there. -/
@[req "REQ-38213-10.1-030"]
def cRntiInType1 (hasType3 hasType1A hasUss hasCRnti hasType1 : Bool) : Bool :=
  !hasType3 && !hasType1A && !hasUss && hasCRnti && hasType1

/-- At most one DCI format per slot is processed for the common RNTIs. -/
@[req "REQ-38213-10.1-053"]
def onePerSlot (rntiCounts : List Nat) : Bool := rntiCounts.all (· ≤ 1)

/-! ### CORESETs -/

/-- A CORESET configuration of a DL BWP: index and `coresetPoolIndex`. -/
structure Coreset where
  id : Nat
  pool : Nat
  deriving DecidableEq, Repr

def twoPools (l : List Coreset) : Bool := l.any (·.pool == 1) && l.any (·.pool == 0)

/-- At most 3 CORESETs with indexes below 12, or 5 with indexes below 16 with two
`coresetPoolIndex` values. -/
@[req "REQ-38213-10.1-060" "REQ-38213-10.1-061"]
def coresetsOk (l : List Coreset) : Bool :=
  decide (l.length ≤ if twoPools l then 5 else 3) &&
    l.all (fun c => decide (c.id < if twoPools l then 16 else 12)) &&
    decide (l.map (·.id)).Nodup

theorem coresetsOk_le_five (l : List Coreset) (h : coresetsOk l = true) : l.length ≤ 5 := by
  simp only [coresetsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1
  split at this <;> omega

/-- With `precoderGranularity` `allContiguousRBs`, at most four contiguous sets of RBs and no
overlap with rate matched LTE CRS (unless supported) or an SS/PBCH block. -/
@[req "REQ-38213-10.1-074" "REQ-38213-10.1-076" "REQ-38213-10.1-077"]
def wideBandOk (rbSets : Nat) (overlapsCrs crsSupported overlapsSsb : Bool) : Bool :=
  decide (rbSets ≤ 4) && (!overlapsCrs || crsSupported) && !overlapsSsb

/-- The RBs of a CORESET lie in the union of the RB sets of the BWP. -/
@[req "REQ-38213-10.1-082"]
def coresetInRbSets (coreset : List Nat) (rbSets : List (List Nat)) : Bool :=
  coreset.all (rbSets.flatten.contains ·)

/-- A CORESET of an MBS common frequency resource is counted in the resource instead of
the BWP (size, first PRB). -/
@[req "REQ-38213-10.1-083"]
def referenceBand (cfr : Option (Nat × Nat)) (bwp : Nat × Nat) : Nat × Nat := cfr.getD bwp

/-! ### Search space sets -/

/-- A search space set: index, CORESET, periodicity, offset, duration (slots). -/
structure SearchSpace where
  id : Nat
  coreset : Nat
  period : Nat
  offset : Nat
  duration : Nat
  deriving DecidableEq, Repr

/-- At most 10 sets with indexes 1 to 39, each with `offset < period` and
`duration < period`. -/
@[req "REQ-38213-10.1-130" "REQ-38213-10.1-131" "REQ-38213-10.1-135"]
def searchSpacesOk (l : List SearchSpace) : Bool :=
  decide (l.length ≤ 10) && decide (l.map (·.id)).Nodup &&
    l.all fun s => decide (0 < s.id ∧ s.id < 40 ∧ s.offset < s.period ∧ s.duration < s.period)

/-- Two monitoring occasions of a CORESET start at the same symbol or at least a CORESET
duration apart. -/
@[req "REQ-38213-10.1-166"]
def occasionsOk (duration : Nat) (starts : List Nat) : Bool :=
  starts.all fun a => starts.all fun b => a == b || decide (a + duration ≤ b ∨ b + duration ≤ a)

theorem occasionsOk_separated (d a b : Nat) (starts : List Nat) (h : occasionsOk d starts = true)
    (ha : a ∈ starts) (hb : b ∈ starts) (hab : a < b) : a + d ≤ b := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h a ha) b hb
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  omega

/-- A PDCCH candidate stays in one slot: the CORESET ends within the 14 symbols. -/
@[req "REQ-38213-10.1-165"]
def inOneSlot (firstSymbol duration : Nat) : Bool := decide (firstSymbol + duration ≤ 14)

/-- Cross carrier scheduling: the CIF is monitored when configured; no monitoring on a
secondary cell scheduled from another cell; at most one scheduling cell per cell of a set;
at least the own cell. -/
@[req "REQ-38213-10.1-177" "REQ-38213-10.1-178"]
def schedulingOk (cell : Nat) (schedulingCells : List Nat) (selfScheduled : Bool) : Bool :=
  decide (schedulingCells.length ≤ 1) && (!selfScheduled || schedulingCells.all (· == cell))

/-! ### DCI size budget -/

/-- At most 4 sizes of DCI formats per cell, of which at most 3 with C-RNTI. -/
@[req "REQ-38213-10.1-219"]
def sizeBudgetOk (formats : List (Nat × Bool)) : Bool :=
  decide ((formats.map (·.1)).eraseDups.length ≤ 4) &&
    decide (((formats.filter (·.2)).map (·.1)).eraseDups.length ≤ 3)

/-- Sizes of multi cell formats 0_3 and 1_3 are counted on the scheduling cell when it is in
the set and only it has search space sets for them, else on the cell of the set that has
them. -/
@[req "REQ-38213-10.1-222" "REQ-38213-10.1-223"]
def sizeCountingCell (scheduling : Nat) (schedulingInSet onlyOnScheduling : Bool)
    (withSets : Nat) : Nat :=
  if schedulingInSet && onlyOnScheduling then scheduling else withSets

/-! ### Outstanding scheduled PDSCH and PUSCH -/

/-- At most 16 PDCCHs for DCI formats of a scheduled cell may have pending PDSCH or PUSCH
at any time. -/
def perCellOk (pending : Nat) : Bool := decide (pending ≤ 16)

/-- With the carrier aggregation capability `N_cap` cells, at most `16 N_cap` PDCCHs for
PDSCH receptions, and as many for PUSCH transmissions, over the cells. -/
@[req "REQ-38213-10.1-385" "REQ-38213-10.1-386" "REQ-38213-10.1-391" "REQ-38213-10.1-392"]
def overCellsOk (nCap pdsch pusch : Nat) : Bool :=
  decide (pdsch ≤ 16 * nCap) && decide (pusch ≤ 16 * nCap)

/-- The `r17` limit: at most `16 N` pending PDCCHs for PDSCH and as many for PUSCH. -/
@[req "REQ-38213-10.1-407" "REQ-38213-10.1-408"]
theorem overCellsOk_iff (nCap pdsch pusch : Nat) :
    overCellsOk nCap pdsch pusch = true ↔ pdsch ≤ 16 * nCap ∧ pusch ≤ 16 * nCap := by
  simp [overCellsOk]

/-- The same limit applies with `r16` capability, separately for `r15` and `r16` cells when
both kinds are configured. -/
@[req "REQ-38213-10.1-397" "REQ-38213-10.1-399"]
def mixedOk (cap15 cap16 pdsch15 pusch15 pdsch16 pusch16 : Nat) : Bool :=
  overCellsOk cap15 pdsch15 pusch15 && overCellsOk cap16 pdsch16 pusch16

/-- And for `r17` capability. -/
@[req "REQ-38213-10.1-402" "REQ-38213-10.1-403"]
def r17Ok (nCap pdsch pusch : Nat) : Bool := overCellsOk nCap pdsch pusch

/-- A cell group within its limit stays within it when fewer transmissions are pending. -/
theorem overCellsOk_mono (n a b a' b' : Nat) (ha : a' ≤ a) (hb : b' ≤ b)
    (h : overCellsOk n a b = true) : overCellsOk n a' b' = true := by
  simp only [overCellsOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-! ### Blind decoding factor -/

/-- `gamma` is `R` unless the UE reports a capability and is indicated `gamma = 1`; with
`r16` monitoring on some cell it is 1. -/
@[req "REQ-38213-10.1-277" "REQ-38213-10.1-278" "REQ-38213-10.1-314" "REQ-38213-10.1-319"]
def bdFactor (reports : Bool) (indicated : Option Nat) (r : Nat) (hasR16 : Bool) : Nat :=
  if hasR16 then 1 else if reports then indicated.getD r else r

/-- Candidates and CCEs are counted separately for each scheduled cell. -/
@[req "REQ-38213-10.1-324"]
def perScheduledCell (counts : List (Nat × Nat)) (cell : Nat) : Nat :=
  ((counts.filter (·.1 == cell)).map (·.2)).sum

/-- The number on a secondary cell (and, per span, on the primary cell) stays within what
the UE can monitor there. -/
@[req "REQ-38213-10.1-305"]
def cellWithin (configured capability : Nat) : Bool := decide (configured ≤ capability)

/-- A USS set without allocated candidates is not monitored. -/
@[req "REQ-38213-10.1-327"]
def monitorsUss (allocated : Nat) : Bool := decide (0 < allocated)

end FiveGLean.TS38213.PdcchLimits
