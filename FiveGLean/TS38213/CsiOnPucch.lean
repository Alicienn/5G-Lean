/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchMux

/-!
# TS 38.213 clause 9.2.5.2: HARQ-ACK, SR and CSI in a PUCCH

Capacities (`M_RB * N_sc,ctrl * N_symb-UCI * Q_m * r`) are given in bits. The number of CRC bits
is a function of the payload, so a report set is described by the predicate `fits`.
-/

namespace FiveGLean.TS38213.CsiPucch

/-! ### Resources of CSI reports -/

/-- A single CSI report uses `pucch-CSI-ResourceList`, several reports the
`multi-CSI-PUCCH-ResourceList` if provided. -/
@[req "REQ-38213-9.2.5.2-001" "REQ-38213-9.2.5.2-002"]
def resourceList (nReports : Nat) (multiProvided : Bool) : Nat :=
  if 1 < nReports ∧ multiProvided then 1 else 0

/-- With two `PUCCH-Config` the lists refer to resources of the first one. -/
@[req "REQ-38213-9.2.5.2-003"]
def resourceConfig (_nConfigs : Nat) : Nat := 0

/-- With one PUCCH resource set for HARQ-ACK, `simultaneousHARQ-ACK-CSI` is not expected. -/
@[req "REQ-38213-9.2.5.2-004"]
def simultaneousAllowed (nSets : Nat) (simultaneous : Bool) : Bool :=
  decide (1 < nSets) || !simultaneous

/-- With format 2 only wideband CSI is sent. -/
@[req "REQ-38213-9.2.5.2-006"]
def widebandOnly (format : Nat) : Bool := format == 2

/-- A Part 1 report is a wideband report or the first part of a wideband and sub-band one; a
Part 2 report is the sub-report of a sub-configuration if the report has sub-configurations. -/
structure Report where
  priority : Nat
  part1 : Nat
  part2 : Nat
  /-- an LTM report (`ltm-CSI-ReportConfig`) -/
  ltm : Bool := false
  deriving Repr, DecidableEq

/-- `O_UCI`: HARQ-ACK, SR, Part 1 and Part 2 CSI bits and CRC bits. -/
@[req "REQ-38213-9.2.5.2-007" "REQ-38213-9.2.5.2-008" "REQ-38213-9.2.5.2-009"
  "REQ-38213-9.2.5.2-012"]
def uciBits (ack sr : Nat) (reports : List Report) (crc : Nat) : Nat :=
  ack + sr + (reports.map (·.part1)).sum + (reports.map (·.part2)).sum + crc

/-- The HARQ-ACK and SR bit counts: `O_ACK` is the codebook size, `O_SR` is 0 without an SR
occasion, else as in clause 9.2.5.1. -/
@[req "REQ-38213-9.2.5.2-010" "REQ-38213-9.2.5.2-011"]
def srBits (occasion : Bool) (bitsOfClause : Nat) : Nat := if occasion then bitsOfClause else 0

/-! ### Quantities of the capacity -/

/-- `N_sc,ctrl`: for format 2, 8 subcarriers (12 minus the 4 DM-RS ones), for format 3, 12, both
over the OCC length when one is provided; for format 4, 12 over the OCC length. -/
@[req "REQ-38213-9.2.5.2-017"]
def nscCtrl (format occ : Nat) : Nat :=
  if format = 2 then (if occ = 0 then 8 else 8 / occ)
  else if format = 4 then 12 / occ
  else if occ = 0 then 12 else 12 / occ

/-- `N_symb-UCI`: the PUCCH symbols, without the DM-RS symbols for formats 3 and 4. -/
@[req "REQ-38213-9.2.5.2-018" "REQ-38213-9.2.5.2-019"]
def nSymbUci (format nrofSymbols nDmrs : Nat) : Nat :=
  if format = 2 then nrofSymbols else nrofSymbols - nDmrs

/-- `Q_m`: 1 for π/2-BPSK, 2 for QPSK, the only modulation of format 2. -/
@[req "REQ-38213-9.2.5.2-020" "REQ-38213-9.2.5.2-021"]
def qm (format : Nat) (pi2bpsk : Bool) : Nat :=
  if format ≠ 2 ∧ pi2bpsk then 1 else 2

/-- The number of PRBs of the capacity: `nrofPRBs`, or 1 when not provided. -/
@[req "REQ-38213-9.2.5.2-016"]
def mRb (nrofPrbs : Option Nat) : Nat := nrofPrbs.getD 1

/-! ### Selection of reports -/

/-- The number of reports sent: the largest `n` whose first `n` reports fit. -/
@[req "REQ-38213-9.2.5.2-031" "REQ-38213-9.2.5.2-033" "REQ-38213-9.2.5.2-044"]
def reported (total : Nat) (fits : Nat → Bool) : Nat :=
  ((List.range (total + 1)).reverse.find? fits).getD 0

theorem reported_le (total : Nat) (fits : Nat → Bool) : reported total fits ≤ total := by
  unfold reported
  cases h : (List.range (total + 1)).reverse.find? fits with
  | none => simp
  | some n =>
    have := List.mem_of_find?_eq_some h
    simp at this ⊢
    omega

theorem reported_fits (total : Nat) (fits : Nat → Bool) (h0 : fits 0 = true) :
    fits (reported total fits) = true := by
  unfold reported
  cases h : (List.range (total + 1)).reverse.find? fits with
  | some n => simpa using List.find?_some h
  | none =>
    have := List.find?_eq_none.1 h 0 (by simp)
    exact absurd h0 this

/-- The reports in the order of selection: descending priority when both
`csi-ReportConfigToAddModList` and `ltm-CSI-ReportConfigToAddModList` are configured (an LTM
report has priority over every other one, TS 38.214 clause 5.2.5), otherwise ascending priority
value. A smaller priority value is a higher priority. -/
@[req "REQ-38213-9.2.5.2-026"]
def selectionOrder (bothLists : Bool) (reports : List Report) : List Report :=
  reports.mergeSort fun a b =>
    if bothLists && a.ltm != b.ltm then a.ltm else decide (a.priority ≤ b.priority)

/-- The resource used for CSI without a PDCCH: the first of the resources (ordered by capacity)
that holds the bits, else the last one, with report selection. -/
@[req "REQ-38213-9.2.5.2-022" "REQ-38213-9.2.5.2-023" "REQ-38213-9.2.5.2-024"
  "REQ-38213-9.2.5.2-025"]
def pickResource (capacities : List Nat) (o : Nat) : Nat :=
  match capacities.findIdx? (o ≤ ·) with
  | some i => i
  | none => capacities.length - 1

theorem pickResource_lt (capacities : List Nat) (o : Nat) (h : capacities ≠ []) :
    pickResource capacities o < capacities.length := by
  have : 0 < capacities.length := List.length_pos_iff.2 h
  unfold pickResource
  split
  · rename_i i hi
    exact (List.findIdx?_eq_some_iff_getElem.1 hi).1
  · omega

/-- Without multiple CSI resources overlapping, `pucch-CSI-ResourceList` is used. -/
@[req "REQ-38213-9.2.5.2-027"]
def csiListUsed (overlapping multiProvided : Bool) : Bool := !(overlapping && multiProvided)

/-- With a PDCCH, the resource is that of the indicator of the last DCI format of the slot, from
the set of clause 9.2.1 for the UCI bits. -/
@[req "REQ-38213-9.2.5.2-028" "REQ-38213-9.2.5.2-029" "REQ-38213-9.2.5.2-030"]
def lastDciResource {R : Type} (inSlot : List R) : Option R := inSlot.getLast?

/-! ### Interlaced PUCCH -/

inductive Interlaces | first | both | likeResourceSet (prbs : Nat)
  deriving Repr, DecidableEq

/-- The interlaces that carry the bits: the first if it holds them, else both if provided and
large enough, else the rules of the resource set with that many PRBs. -/
@[req "REQ-38213-9.2.5.2-034" "REQ-38213-9.2.5.2-038" "REQ-38213-9.2.5.2-039"
  "REQ-38213-9.2.5.2-040"]
def interlaces (o cap0 : Nat) (cap1 : Option Nat) (prbs0 : Nat) (prbs1 : Option Nat) :
    Interlaces :=
  if o ≤ cap0 then .first
  else match cap1 with
    | some c => if o ≤ cap0 + c then .both else .likeResourceSet (prbs0 + prbs1.getD 0)
    | none => .likeResourceSet prbs0

/-! ### Sub-band CSI -/

inductive Selection
  | all
  | part2 (n : Nat)
  | part1Only (n : Nat)
  deriving Repr, DecidableEq

/-- With sub-band CSI: all bits if they fit; else all Part 1 and the first Part 2 reports that
fit; else no Part 2 and as many Part 1 reports as fit. -/
@[req "REQ-38213-9.2.5.2-045" "REQ-38213-9.2.5.2-047" "REQ-38213-9.2.5.2-049"
  "REQ-38213-9.2.5.2-050"]
def subband (total : Nat) (allFits : Bool) (part2Fits part1Fits : Nat → Bool) : Selection :=
  if allFits then .all
  else if reported total part2Fits ≠ 0 then .part2 (reported total part2Fits)
  else .part1Only (reported total part1Fits)

end FiveGLean.TS38213.CsiPucch
