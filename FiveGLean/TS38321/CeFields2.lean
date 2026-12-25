/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Bsr
import FiveGLean.TS38321.CeRules
import FiveGLean.TS38321.CeNetwork

/-!
# TS 38.321 clause 6.1.3: second pass on the field rules of MAC control elements

In plain words: a few sentences of clause 6.1.3 say what a field means or when an optional
part of a control element appears, without being a bit layout: the Buffer Size is measured after
the logical channel prioritization (and can then be zero); a UE without dynamic power sharing may
leave out the entries of the other MAC entity from a PHR; the octet with the candidate beam of a
BFR appears only for a Serving Cell whose beam failure was detected and evaluated; positioning
SRS control elements ignore some fields in RRC_INACTIVE; the Delay Status Report reports
remaining times, ordered by reporting threshold, and may leave out thresholds without data.
These rules are small functions of the facts they depend on; the optional choices are explicit
parameters, and the theorems show both choices.

Main theorems: `bufferAfterLcp_zero`, `phrOmit_keeps_own`, `bfrAcOctet_present_ci`,
`spPosSrsBwpId_ignored`, `dsrOrder_sorted`, `truncatedL1_min_fields`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-! ## Buffer Size after the logical channel prioritization (6.1.3.1, 6.1.3.33) -/

/-- The amount of data to report in a Buffer Size field: over all logical channels of the
logical channel group (of the destination for the SL-BSR), the data volume minus what the
logical channel prioritization put in the MAC PDU, so it may be zero. Each entry is the
(data volume, amount put in the PDU) of one channel of the group. -/
@[req "REQ-38321-6.1.3.1-001" "REQ-38321-6.1.3.33-001"]
def bufferAfterLcp (channels : List (Nat × Nat)) : Nat :=
  (channels.map fun c => c.1 - c.2).sum

/-- All the data of the group served by the prioritization: the field reports zero (index 0 of
table 6.1.3.1-2). -/
theorem bufferAfterLcp_zero (channels : List (Nat × Nat)) (h : ∀ c ∈ channels, c.1 ≤ c.2) :
    bufferAfterLcp channels = 0 ∧
      (bufferSizeChoice false (bufferAfterLcp channels)).2 = some 0 := by
  have h0 : bufferAfterLcp channels = 0 := by
    unfold bufferAfterLcp
    induction channels with
    | nil => rfl
    | cons c t ih =>
      have hc := h c List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, Nat.sub_eq_zero_of_le hc, Nat.zero_add]
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
  refine ⟨h0, ?_⟩
  rw [h0]
  set_option maxRecDepth 100000 in rfl

/-! ## PHR of a UE without dynamic power sharing (6.1.3.9, 6.1.3.51, 6.1.3.79, 6.1.3.82) -/

/-- A Serving Cell that has an entry in a multiple entry PHR. -/
structure PhrCell where
  cell : Nat
  /-- The cell belongs to the other MAC entity (dual connectivity). -/
  otherMac : Bool
  /-- The cell is the PCell of the other MAC entity. -/
  pcellOfOther : Bool := false
  deriving Repr, DecidableEq

/-- Without dynamic power sharing for the band combination, the UE may omit the octets (Power
Headroom and PCMAX,f,c, or PCMAX,f,c,k) of the Serving Cells of the other MAC entity, except for the
PCell of the other MAC entity. `doOmit` is the UE's choice; with dynamic power sharing nothing is
omitted. -/
@[req "REQ-38321-6.1.3.9-001" "REQ-38321-6.1.3.51-001" "REQ-38321-6.1.3.79-001" "REQ-38321-6.1.3.82-001"]
def phrOmit (dynamicPowerSharing doOmit : Bool) (cells : List PhrCell) : List PhrCell :=
  if !dynamicPowerSharing && doOmit then cells.filter (fun c => !c.otherMac || c.pcellOfOther) else cells

/-- Not omitting is always allowed ("may"). -/
theorem phrOmit_none (d : Bool) (cells : List PhrCell) : phrOmit d false cells = cells := by
  simp [phrOmit]

/-- With dynamic power sharing the UE never omits an entry. -/
theorem phrOmit_dynamic (doOmit : Bool) (cells : List PhrCell) : phrOmit true doOmit cells = cells := by
  simp [phrOmit]

/-- The entries of the UE's own MAC entity and the PCell of the other MAC entity are always kept. -/
theorem phrOmit_keeps_own (d doOmit : Bool) (cells : List PhrCell) (c : PhrCell) (hc : c ∈ cells)
    (h : c.otherMac = false ∨ c.pcellOfOther = true) : c ∈ phrOmit d doOmit cells := by
  unfold phrOmit
  split
  · exact List.mem_filter.mpr ⟨hc, by rcases h with h | h <;> simp [h]⟩
  · exact hc

/-- Omitting removes exactly the other-MAC-entity cells that are not its PCell. -/
theorem phrOmit_drops_other (cells : List PhrCell) (c : PhrCell) (_hc : c ∈ cells)
    (ho : c.otherMac = true) (hp : c.pcellOfOther = false) : c ∉ phrOmit false true cells := by
  simp [phrOmit, ho, hp]

/-! ## Candidate beam octet of a BFR (6.1.3.23, 6.1.3.43) -/

/-- The Ci bit of a BFR: beam failure is detected (for the SCell, or for at least one BFD-RS set when
the cell has two sets) and the evaluation of the candidate beams of TS 38.133 has been completed. -/
def bfrCi (detectedPerBfdSet : List Bool) (evaluationCompleted : Bool) : Bool :=
  detectedPerBfdSet.any id && evaluationCompleted

/-- The octet with the AC field of the cell may be present when Ci = 1 (`doInclude` is the UE's
choice) and is never present when Ci = 0. -/
def bfrAcOctet (ci doInclude : Bool) : Bool := ci && doInclude

/-- The Ci bit of a BFR and whether the octet(s) with the AC field are present: Ci is 1
exactly when beam failure is detected (for the SCell, or for at least one BFD-RS set) and
the candidate beam evaluation has been completed, and only then may the UE include the AC
octet(s) (`doInclude`). -/
@[req "REQ-38321-6.1.3.23-002" "REQ-38321-6.1.3.43-003"]
def bfrCiAndAcOctet (detectedPerBfdSet : List Bool) (evaluationCompleted doInclude : Bool) :
    Bool × Bool :=
  let ci := bfrCi detectedPerBfdSet evaluationCompleted
  (ci, bfrAcOctet ci doInclude)

/-- The SP field of a Truncated Enhanced BFR MAC CE for an SpCell configured with two BFD-RS sets,
and whether the octet(s) with the AC field of the SpCell are present. SP is 1 exactly when beam
failure is detected for at least one of the two sets and the evaluation of the candidate beams of
TS 38.133 has been completed, and 0 otherwise; only when SP is 1 may the AC octet(s) be included
(`doInclude`). -/
@[req "REQ-38321-6.1.3.43-002"]
def truncatedBfrSpTwoSets (set0Failed set1Failed evaluationCompleted doInclude : Bool) :
    Bool × Bool :=
  let sp := (set0Failed || set1Failed) && evaluationCompleted
  (sp, sp && doInclude)

theorem bfrAcOctet_present_ci (ci doInclude : Bool) (h : bfrAcOctet ci doInclude = true) : ci = true := by
  revert h; cases ci <;> simp [bfrAcOctet]

theorem bfrAcOctet_optional (doInclude : Bool) : bfrAcOctet true doInclude = doInclude := by
  simp [bfrAcOctet]

/-- Ci is 1 for a cell with two BFD-RS sets if the failure is detected for at least one of them. -/
theorem bfrCi_two_sets (a b : Bool) (h : a = true ∨ b = true) :
    bfrCi [a, b] true = true := by
  rcases h with h | h <;> simp [bfrCi, h]

theorem bfrCi_needs_evaluation (s : List Bool) : bfrCi s false = false := by simp [bfrCi]

/-! ## SP positioning SRS control elements (6.1.3.36, 6.1.3.83) -/

/-- The context of an SP Positioning SRS Activation/Deactivation control element. -/
structure SpPosSrsCtx where
  /-- The control element is used for the SP positioning SRS transmission in RRC_INACTIVE. -/
  inactive : Bool
  /-- The SP positioning SRS is configured outside the initial BWP. -/
  outsideInitialBwp : Bool := false
  /-- The SP positioning SRS is configured for Tx frequency hopping. -/
  txFrequencyHopping : Bool := false
  deriving Repr

/-- The Positioning SRS Resource Set's BWP ID is ignored by the UE (default: `ignore = true`) in
RRC_INACTIVE with an SP positioning SRS outside the initial BWP, or with Tx frequency hopping. The
field value otherwise (and when the UE chooses not to ignore it, `ignore = false`). -/
@[req "REQ-38321-6.1.3.36-001"]
def spPosSrsBwpId (ignore : Bool) (c : SpPosSrsCtx) (bwpId : Nat) : Option Nat :=
  if ignore && ((c.inactive && c.outsideInitialBwp) || c.txFrequencyHopping) then none else some bwpId

theorem spPosSrsBwpId_ignored (c : SpPosSrsCtx) (bwpId : Nat) (h : c.txFrequencyHopping = true) :
    spPosSrsBwpId true c bwpId = none := by
  simp [spPosSrsBwpId, h]

theorem spPosSrsBwpId_not_ignored (c : SpPosSrsCtx) (bwpId : Nat) :
    spPosSrsBwpId false c bwpId = some bwpId := by
  simp [spPosSrsBwpId]

/-- The type of resource used as a spatial relation (the field F0 of the Spatial Relation for
Resource ID, 2 bits). -/
inductive SpatialRelationType where
  | nzpCsiRs
  | ssb
  | srs
  | dlPrs
  deriving Repr, DecidableEq

def SpatialRelationType.ofF0 : Nat → Option SpatialRelationType
  | 0 => some .nzpCsiRs
  | 1 => some .ssb
  | 2 => some .srs
  | 3 => some .dlPrs
  | _ => none

/-- In RRC_INACTIVE the F0 field should not be set to 00 (an NZP CSI-RS is not a spatial relation
there); `strict = false` is the UE or network that sets it anyway. -/
@[req "REQ-38321-6.1.3.36-002"]
def f0Admissible (strict inactive : Bool) (f0 : Nat) : Bool := !(strict && inactive && f0 == 0)

theorem f0Admissible_inactive_nzp : f0Admissible true true 0 = false := rfl

theorem f0Admissible_not_inactive (f0 : Nat) : f0Admissible true false f0 = true := by
  simp [f0Admissible]

theorem f0Admissible_lenient (i : Bool) (f0 : Nat) : f0Admissible false i f0 = true := by
  simp [f0Admissible]

/-- The list of linked SRS resource sets of an Aggregated SP Positioning SRS control element. -/
inductive AggList where
  /-- `SRS-PosResourceSetAggBW-CombinationList`. -/
  | bwCombination
  /-- `SRS-PosRRC-InactiveAggBW-ConfigList`. -/
  | rrcInactive
  deriving Repr, DecidableEq

/-- Whether the octets with Resource Serving Cell ID and Resource BWP ID of the Spatial Relation
for Resource IDi are present, for an entry whose spatial relation is of type `ty` (the F field):
for `SRS-PosResourceSetAggBW-CombinationList` exactly when C is 1, except for a Spatial Relation
Resource IDi with DL-PRS or SSB, which never has them (AMB-9521); for
`SRS-PosRRC-InactiveAggBW-ConfigList` never. -/
def aggResourceOctetsPresent (l : AggList) (c : Nat) (ty : SpatialRelationType) : Bool :=
  match l with
  | .bwCombination => c == 1 && ty != .dlPrs && ty != .ssb
  | .rrcInactive => false

/-- The C field is a valid value: a bit for the combination list, and 0 for the RRC_INACTIVE list
(it shall be set to 0). -/
def aggCValid (l : AggList) (c : Nat) : Bool :=
  match l with
  | .bwCombination => decide (c ≤ 1)
  | .rrcInactive => c == 0

/-- Presence of the Resource Serving Cell ID and Resource BWP ID octets as a function of
the C field: `none` when C is not an allowed value (for
`SRS-PosRRC-InactiveAggBW-ConfigList` it is set to 0 and the octets are not present). -/
@[req "REQ-38321-6.1.3.83-003"]
def aggSpatialOctets (l : AggList) (c : Nat) (ty : SpatialRelationType) : Option Bool :=
  if aggCValid l c then some (aggResourceOctetsPresent l c ty) else none

theorem aggResourceOctets_inactive (c : Nat) (ty : SpatialRelationType)
    (h : aggCValid .rrcInactive c = true) :
    aggResourceOctetsPresent .rrcInactive c ty = false ∧ c = 0 := by
  simp only [aggCValid, beq_iff_eq] at h
  exact ⟨rfl, h⟩

theorem aggResourceOctets_iff (c : Nat) (ty : SpatialRelationType)
    (_h : aggCValid .bwCombination c = true) :
    aggResourceOctetsPresent .bwCombination c ty = true ↔
      (c = 1 ∧ ty ≠ .dlPrs ∧ ty ≠ .ssb) := by
  simp [aggResourceOctetsPresent, and_assoc]

/-- A DL-PRS or SSB spatial relation never has the octets, whatever C. -/
theorem aggResourceOctets_dlPrs_ssb (l : AggList) (c : Nat) :
    aggResourceOctetsPresent l c .dlPrs = false ∧ aggResourceOctetsPresent l c .ssb = false := by
  cases l <;> simp [aggResourceOctetsPresent]

/-! ## DU resource configuration of the IAB power adjustment control elements (6.1.3.63, 6.1.3.64) -/

/-- The resources on which the provided power adjustment applies. -/
inductive DuResourceConfig where
  /-- 00: FDM resources, where the simultaneous MT and DU signals are non-overlapping in
  frequency. -/
  | fdm
  /-- 01: non-FDM resources, where they may overlap in frequency for a given (MT CC, DU cell). -/
  | nonFdm
  /-- 10: both. -/
  | both
  deriving Repr, DecidableEq

/-- Decoding of the 2-bit DU resource configuration field (11 is reserved). -/
def DuResourceConfig.ofCode : Nat → Option DuResourceConfig
  | 0 => some .fdm
  | 1 => some .nonFdm
  | 2 => some .both
  | _ => none

def DuResourceConfig.code : DuResourceConfig → Nat
  | .fdm => 0 | .nonFdm => 1 | .both => 2

def DuResourceConfig.onFdm : DuResourceConfig → Bool
  | .fdm | .both => true
  | .nonFdm => false

def DuResourceConfig.onNonFdm : DuResourceConfig → Bool
  | .nonFdm | .both => true
  | .fdm => false

/-- Whether the power adjustment with DU resource configuration code `c` applies on a
resource: `fdm` resources, where the simultaneous MT and DU signals do not overlap in
frequency, or non-FDM ones, where they may (00 FDM, 01 non-FDM, 10 both; `none` for the
reserved code). -/
@[req "REQ-38321-6.1.3.63-001" "REQ-38321-6.1.3.64-001"]
def duAdjustmentApplies (c : Nat) (fdm : Bool) : Option Bool :=
  (DuResourceConfig.ofCode c).map fun cfg => if fdm then cfg.onFdm else cfg.onNonFdm

theorem DuResourceConfig.ofCode_code (c : DuResourceConfig) : ofCode c.code = some c := by
  cases c <;> rfl

/-! ## Delay Status Report (6.1.3.72) -/

/-- The Remaining Time field of the `j`-th reporting threshold (1-based) of an LCG: set to 0 if
only PDCP/RLC Control PDUs and PDCP/RLC SDUs to be retransmitted are associated with the first
reporting threshold (j = 1) of the LCG at the assembly of the MAC PDU, otherwise the measured
remaining time. The rule is for the first threshold only. -/
@[req "REQ-38321-6.1.3.72-001"]
def dsrRemainingTime (j : Nat) (onlyControlOrRetx : Bool) (measured : Nat) : Nat :=
  if j == 1 && onlyControlOrRetx then 0 else measured

theorem dsrRemainingTime_other_threshold (j : Nat) (h : j ≠ 1) (b : Bool) (m : Nat) :
    dsrRemainingTime j b m = m := by
  simp [dsrRemainingTime, h]

/-- The delay status of the reporting thresholds of an LCG, ordered consecutively in ascending order
of the thresholds (the default, `ascending = true`; `false` keeps the order given). Each entry is
(threshold, item). -/
@[req "REQ-38321-6.1.3.72-007"]
def dsrOrder (ascending : Bool) (entries : List (Nat × MultipleEntryDsrItem)) :
    List (Nat × MultipleEntryDsrItem) :=
  if ascending then entries.mergeSort (fun a b => decide (a.1 ≤ b.1)) else entries

theorem dsrOrder_sorted (entries : List (Nat × MultipleEntryDsrItem)) :
    ((dsrOrder true entries).map (·.1)).Pairwise (· ≤ ·) := by
  unfold dsrOrder
  simp only [↓reduceIte]
  have hp := List.pairwise_mergeSort (le := fun a b : Nat × MultipleEntryDsrItem => decide (a.1 ≤ b.1))
    (by intro a b c h1 h2; simp at *; omega) (by intro a b; simp; omega) entries
  exact (List.pairwise_map.mpr (hp.imp (by intro a b h; simpa using h)))

theorem dsrOrder_perm (entries : List (Nat × MultipleEntryDsrItem)) (a : Bool) :
    (dsrOrder a entries).Perm entries := by
  unfold dsrOrder; split
  · exact List.mergeSort_perm _ _
  · exact List.Perm.refl _

/-- The delay status of a reporting threshold may be left out if the total amount of UL data
associated with it is zero at the start of the MAC PDU assembly (`omitEmpty` is the UE's choice). -/
@[req "REQ-38321-6.1.3.72-008"]
def dsrReported (omitEmpty : Bool) (volume : Nat) : Bool := !(omitEmpty && volume == 0)

theorem dsrReported_data (o : Bool) (v : Nat) (h : 0 < v) : dsrReported o v = true := by
  simp [dsrReported, Nat.pos_iff_ne_zero.mp h]

theorem dsrReported_both_choices : dsrReported true 0 = false ∧ dsrReported false 0 = true := by decide

/-! ## Truncated event triggered L1 measurement report (6.1.3.84) -/

/-- The content of an event triggered L1 measurement report: the report ID, the triggered RSs with
their measured quantity (resource index, quantity) and the current RS of the serving cell. -/
structure L1ReportContent where
  reportId : Nat
  triggered : List (Nat × Int)
  current : Option (Nat × Int) := none
  deriving Repr, DecidableEq

/-- Truncation of a report to the room for `n` triggered RSs: at least the report ID, at least one
triggered RS with its quantity (even when `n = 0`) and, if the UE is configured to report the
current RS of the serving cell (`reportCurrentBeam`), that RS with its quantity. -/
@[req "REQ-38321-6.1.3.84-001"]
def truncateL1Report (reportCurrentBeam : Bool) (n : Nat) (full : L1ReportContent) : L1ReportContent :=
  { reportId := full.reportId,
    triggered := full.triggered.take (max n 1),
    current := if reportCurrentBeam then full.current else none }

theorem truncatedL1_min_fields (rc : Bool) (n : Nat) (full : L1ReportContent)
    (h : full.triggered ≠ []) :
    (truncateL1Report rc n full).triggered ≠ [] ∧
    (truncateL1Report rc n full).reportId = full.reportId ∧
    (rc = true → (truncateL1Report rc n full).current = full.current) := by
  refine ⟨?_, rfl, fun hr => by simp [truncateL1Report, hr]⟩
  cases ht : full.triggered with
  | nil => exact absurd ht h
  | cons a t =>
    simp only [truncateL1Report, ht]
    have : 0 < max n 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, max n 1 = k + 1 := ⟨max n 1 - 1, by omega⟩
    rw [hk]; simp

/-! ## Examples -/

#guard aggResourceOctetsPresent .bwCombination 1 .srs
#guard aggResourceOctetsPresent .bwCombination 1 .nzpCsiRs
#guard !aggResourceOctetsPresent .bwCombination 1 .ssb
#guard !aggResourceOctetsPresent .bwCombination 1 .dlPrs
#guard !aggResourceOctetsPresent .bwCombination 0 .srs
#guard !aggResourceOctetsPresent .rrcInactive 0 .srs
#guard dsrRemainingTime 1 true 17 == 0
#guard dsrRemainingTime 2 true 17 == 17
#guard dsrRemainingTime 1 false 17 == 17

/-- The Buffer Size field of an LCG with its `BT_i` bit, in a BSR of format `format`. This rule is
the one of the Refined Long BSR format: the refined table 6.1.3.1-3 when the LCG is configured
with `additionalBS-TableAllowed` and the amount is within its buffer sizes, table 6.1.3.1-2
otherwise. The rule says nothing about the other formats. -/
@[req "REQ-38321-6.1.3.1-002"]
def bsrBufferSizeField (format : BsrFormat) (additionalBsTableAllowed : Bool) (amount : Nat) :
    Option (Nat × Option Nat) :=
  if format = .refinedLong then some (bufferSizeChoice additionalBsTableAllowed amount) else none

end FiveGLean.TS38321
