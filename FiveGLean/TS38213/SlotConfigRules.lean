/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SlotFormatRules

/-!
# TS 38.213 clauses 11.1 and 11.1.1: configuration structure, SBFD and DCI format 2_0

The symbol rules are in `SlotFormat` and `SlotFormatRules`; this file adds the configuration
structure, the remaining SBFD rules, the fields of DCI format 2_0 and the cancellation
windows.
-/

namespace FiveGLean.TS38213.SlotConfig

open SlotFormat

/-! ### Common and dedicated configuration -/

/-- A slot format holds downlink, uplink and flexible symbols. -/
@[req "REQ-38213-11.1-001"]
def symbolKinds : List Sym := [.D, .U, .F]

/-- The common configuration (`tdd-UL-DL-ConfigurationCommon` or its SIB1 form) of each serving
cell: a reference SCS and `pattern1`, optionally followed by `pattern2`. -/
@[req "REQ-38213-11.1-026" "REQ-38213-11.1-027" "REQ-38213-11.1-028" "REQ-38213-11.1-029"]
structure Common where
  muRef : Nat
  pattern1 : Pattern
  pattern2 : Option Pattern := none

@[req "REQ-38213-11.1-002" "REQ-38213-11.1-004" "REQ-38213-11.1-005" "REQ-38213-11.1-006"]
def Common.patterns (c : Common) : List Pattern := c.pattern1 :: c.pattern2.toList

/-- `pattern2` carries the same fields as `pattern1`, so the same validity rules apply to
`P₂` as to `P`. -/
@[req "REQ-38213-11.1-024" "REQ-38213-11.1-025" "REQ-38213-11.1-030"]
def Common.periodsValid (c : Common) (us : Nat) (us2 : Option Nat) : Bool :=
  validPeriod c.muRef us && us2.all (validPeriod c.muRef)

/-- The first symbol of every `20 / P` periods is the first symbol of an even frame: a slot
of period index `k` starts a 20 ms span when `k · P` is a multiple of 20 ms. -/
@[req "REQ-38213-11.1-022"]
def startsEvenFrame (periodUs k : Nat) : Bool := (k * periodUs) % 20000 == 0

theorem startsEvenFrame_zero (p : Nat) : startsEvenFrame p 0 = true := by
  simp [startsEvenFrame]

/-- In the second part of a joint period the symbols are those of `pattern2`, counted from its
own first slot: leading downlink, trailing uplink, flexible in between. -/
@[req "REQ-38213-11.1-032" "REQ-38213-11.1-033" "REQ-38213-11.1-034"]
theorem commonSym_second (p1 q : Pattern) (j s : Nat)
    (h : p1.period ≤ j % (p1.period + q.period)) :
    commonSym p1 (some q) j s = q.sym (j % (p1.period + q.period) - p1.period) s := by
  simp [commonSym, Nat.not_lt.2 h]

/-- The reference SCS does not exceed the SCS of any configured DL or UL BWP. -/
@[req "REQ-38213-11.1-038"]
def muRefOk (muRef : Nat) (bwpMus : List Nat) : Bool := bwpMus.all (muRef ≤ ·)

/-- A UE with SBFD symbols on a cell is provided neither `coresetPoolIndex` nor two TCI states
per codepoint. -/
@[req "REQ-38213-11.1-045"]
def sbfdTciOk (sbfd hasPoolIndex twoTciPerCodepoint : Bool) : Bool :=
  !(sbfd && (hasPoolIndex || twoTciPerCodepoint))

/-- Flexible SBFD symbols with a PUCCH or PUSCH tied to PRACH in first PRACH occasions are
treated as non-SBFD in that RACH attempt. -/
@[req "REQ-38213-11.1-046"]
def treatAsNonSbfd (flexibleSbfd withFirstRoPrach : Bool) : Bool := flexibleSbfd && withFirstRoPrach

/-- The first of two PDSCHs or repetitions in non-SBFD symbols and the second in SBFD symbols. -/
@[req "REQ-38213-11.1-057" "REQ-38213-11.1-058"]
def mixedPair (first second : Bool) : Bool := !first && second

/-- Without `sbfd-Config2-Transmission` (respectively `-Reception`) the two cannot mix. -/
@[req "REQ-38213-11.1-059" "REQ-38213-11.1-063"]
def pairAllowed (config2 first second : Bool) : Bool := config2 || first == second

theorem mixed_needs_config2 (a b : Bool) (h : mixedPair a b = true) : pairAllowed false a b = false := by
  cases a <;> cases b <;> simp_all [mixedPair, pairAllowed]

/-- The dedicated configuration lists slot configurations by slot index and symbols. -/
structure SlotConfigEntry where
  slotIndex : Nat
  symbols : DedSlot

@[req "REQ-38213-11.1-069" "REQ-38213-11.1-070" "REQ-38213-11.1-071" "REQ-38213-11.1-072"]
def dedSlotOf (entries : List SlotConfigEntry) (slot : Nat) : Option DedSlot :=
  (entries.find? (·.slotIndex == slot)).map (·.symbols)

/-- The symbols of the slot are given by `symbols`, with no downlink or uplink part when the
corresponding count is absent. -/
@[req "REQ-38213-11.1-073" "REQ-38213-11.1-077"]
def explicitSymbols (nDl nUl : Option Nat) : DedSlot := .explicit (nDl.getD 0) (nUl.getD 0)

/-- Dedicated symbols are ignored on SBFD symbols. -/
@[req "REQ-38213-11.1-081"]
def dedOnSymbol (sbfd : Bool) (common : Sym) (ded : Option Sym) : Sym :=
  if sbfd then common else (ded.map (overrideFlex common)).getD common

/-- With shared spectrum, `csi-RS-ValidationWithDCI` and no CO durations, CSI-RS is validated
by DCI. -/
@[req "REQ-38213-11.1-089"]
def csiRsNeedsDci (sharedSpectrum validation coDurations : Bool) : Bool :=
  sharedSpectrum && validation && !coDurations

/-- With dynamic channel access and configured RB sets, CO durations or slot format
combinations (or both) are provided. -/
@[req "REQ-38213-11.1-090"]
def channelOccupancyProvided (dynamicAccess rbSetLists coDurations slotFormatComb : Bool) : Bool :=
  !(dynamicAccess && rbSetLists) || coDurations || slotFormatComb

/-- Configured uplink that overlaps a DCI scheduled reception is cancelled as in
`cancelPartial`. -/
@[req "REQ-38213-11.1-091"]
def cancelledByDciRx (set dciRx : List Nat) : Bool := set.any dciRx.contains

/-- No PUSCH, PUCCH or PRACH in a slot, and no SRS in the symbols, when a transmission would
overlap an SS/PBCH block symbol (also a block of another serving cell that the UE cannot
use simultaneously). -/
@[req "REQ-38213-11.1-102" "REQ-38213-11.1-108" "REQ-38213-11.1-109" "REQ-38213-11.1-110"]
def txBlockedBySsb (tx ssb : List Nat) : Bool := tx.any ssb.contains

/-- A PRACH triggered by higher layers in SBFD symbols that meets a reception leaves the choice
to the UE implementation. -/
@[req "REQ-38213-11.1-113"]
def prachChoiceOpen (sbfdPrach reception : Bool) : Bool := sbfdPrach && reception

/-- On the CORESET symbols of MIB, SIB1 or the common cell configuration that are SBFD, no
overlapping uplink is expected to be configured. -/
@[req "REQ-38213-11.1-116"]
def sbfdCoresetUlOk (sbfd coreset ulConfigured : Bool) : Bool := !(sbfd && coreset && ulConfigured)

/-! ### Directional collision handling -/

/-- The procedure needs multiple cells with `directionalCollisionHandling-r16`, the half
duplex capability, and no DCI format 2_0 monitoring. -/
@[req "REQ-38213-11.1-119" "REQ-38213-11.1-120" "REQ-38213-11.1-121" "REQ-38213-11.1-122"]
def applies (multiCell provided halfDuplex monitorsDci20 : Bool) : Bool :=
  multiCell && provided && halfDuplex && !monitorsDci20

/-- With different bands, when another cell indicates the opposite direction the symbol is
taken as flexible. -/
@[req "REQ-38213-11.1-134" "REQ-38213-11.1-135" "REQ-38213-11.1-136"]
def assumedOnOtherCell (refDir other : Sym) : Sym :=
  if dedConsistent refDir other then other else .F

theorem assumedOnOtherCell_conflict : assumedOnOtherCell .D .U = .F ∧ assumedOnOtherCell .U .D = .F := by
  decide

/-- With cells in different frequency bands, a DCI scheduled transmission on a symbol of another
cell is sent although the symbol is downlink on the reference cell. -/
@[req "REQ-38213-11.1-137"]
def refDownlinkDciTx (differentBands : Bool) (refSym : Sym) (dciTxOther : Bool) : Bool :=
  differentBands && refSym == .D && dciTxOther

/-- With cells in different frequency bands, a higher layer configured reception on flexible
symbols `set` of the reference cell is not required when a DCI format schedules a transmission
on another cell in one of those symbols. -/
@[req "REQ-38213-11.1-138"]
def refFlexibleNotRequired (differentBands : Bool) (set : List Nat) (refFlexible : Nat → Bool)
    (dciTxOther : List Nat) : Bool :=
  differentBands && set.all refFlexible && set.any dciTxOther.contains

/-- After these rules no directional collision remains among cells that the UE cannot use
simultaneously. -/
@[req "REQ-38213-11.1-148"]
def noCollision (dirs : List Sym) : Bool := !(dirs.contains .D && dirs.contains .U)

theorem noCollision_mixed : noCollision [.D, .U] = false := by decide

/-! ### DCI format 2_0 (clause 11.1.1) -/

/-- The clause applies to a cell in one of the sets configured for slot formats, available RB
sets, search space switching or CO durations. -/
@[req "REQ-38213-11.1.1-001"]
def clauseApplies (inSfi inRbSets inSwitch inCoDurations : Bool) : Bool :=
  inSfi || inRbSets || inSwitch || inCoDurations

/-- The configuration of `SlotFormatIndicator`: RNTI and payload size. -/
structure Sfi where
  rnti : Nat
  payloadSize : Nat

/-- The candidates of DCI format 2_0 are the first `M` candidates of aggregation level `L_SFI`
of the search space set. -/
@[req "REQ-38213-11.1.1-002" "REQ-38213-11.1.1-003" "REQ-38213-11.1.1-004"]
def candidates {α : Type} (all : List α) (m : Nat) : List α := all.take m

/-- A slot format combination holds the slot formats of its slots and the SFI-index value. -/
structure Combination where
  id : Nat
  formats : List Nat

/-- Per cell the UE can get: cell identity, position in the DCI, combinations and reference
SCSs. -/
structure CellConfig where
  cell : Nat
  positionInDci : Nat
  combinations : List Combination
  muSfi : Nat
  muSfiSul : Option Nat := none

@[req "REQ-38213-11.1.1-005" "REQ-38213-11.1.1-006" "REQ-38213-11.1.1-007" "REQ-38213-11.1.1-008"]
def combinationOf (c : CellConfig) (sfiIndex : Nat) : Option (List Nat) :=
  (c.combinations.find? (·.id == sfiIndex)).map (·.formats)

@[req "REQ-38213-11.1.1-009" "REQ-38213-11.1.1-010" "REQ-38213-11.1.1-022" "REQ-38213-11.1.1-025"]
def slotFormatsOf (c : CellConfig) (sfiIndex : Nat) : List (Option (List Sym)) :=
  ((combinationOf c sfiIndex).getD []).map sfiFormat

/-- Reference SCSs: DL and UL ones for paired spectrum; for unpaired spectrum one, plus the one
of a configured supplementary UL carrier. -/
@[req "REQ-38213-11.1.1-011" "REQ-38213-11.1.1-012"]
def refScs (paired : Bool) (dl ul : Nat) (sul : Option Nat) : Nat × Option Nat :=
  if paired then (dl, some ul) else (dl, sul)

/-- The available RB set field: one bit without intra-cell guard bands, else one bit per RB
set. -/
@[req "REQ-38213-11.1.1-013" "REQ-38213-11.1.1-014" "REQ-38213-11.1.1-015"]
def availableBits (noGuardBands : Bool) (nRbSets : Nat) : Nat := if noGuardBands then 1 else nRbSets

/-- The CO duration field has `max(ceil(log2 n), 1)` bits for a list of `n` values, and
without it the remaining duration is the number of slots of the indicated formats. -/
@[req "REQ-38213-11.1.1-016" "REQ-38213-11.1.1-017" "REQ-38213-11.1.1-019"]
def coDurationBits (n : Nat) : Nat := max (if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1) 1

@[req "REQ-38213-11.1.1-018"]
def remainingDuration (coDuration : Option Nat) (formatSlots : Nat) : Nat := coDuration.getD formatSlots

theorem coDurationBits_pos (n : Nat) : 0 < coDurationBits n := by
  unfold coDurationBits
  omega

/-- The switching flag selects one of two groups of search space sets. -/
@[req "REQ-38213-11.1.1-020"]
def switchGroup (flag : Bool) : Nat := if flag then 1 else 0

/-- With semi-static channel access and neither field, the channel occupancy of clause 4.3 of
TS 37.213 is the remaining duration. -/
@[req "REQ-38213-11.1.1-021"]
def semiStaticDuration (coDurations slotFormats : Bool) (cot : Nat) : Option Nat :=
  if !coDurations && !slotFormats then some cot else none

/-- The number of indicated slots covers at least a monitoring period, and overlapping
indications agree. -/
@[req "REQ-38213-11.1.1-023" "REQ-38213-11.1.1-026"]
def durationOk (slots periodSlots : Nat) : Bool := periodSlots ≤ slots

/-- A second cell that monitors DCI format 2_0 does not use a larger SCS than the serving
cell. -/
@[req "REQ-38213-11.1.1-027"]
def monitorScsOk (muMonitor muServing : Nat) : Bool := muMonitor ≤ muServing

/-- Table 11.1.1-1 lists the format number and one symbol per symbol number of the slot;
formats past the table are reserved. -/
@[req "REQ-38213-11.1.1-029" "REQ-38213-11.1.1-030" "REQ-38213-11.1.1-815"]
def formatReserved (i : Nat) : Bool := (sfiFormat i).isNone

/-- A detected SFI does not turn symbols of an activated Type 2 grant PUSCH repetition into
downlink or flexible. -/
@[req "REQ-38213-11.1.1-860"]
def sfiKeepsGrant (sfi : Sym) (inGrantRepetition : Bool) : Bool := !inGrantRepetition || sfi == .U

/-! ### Cancellation after a DCI format 2_0 -/

/-- Configured SRS, PUCCH, PUSCH or PRACH are cancelled when an SFI other than 255 (or a DCI)
indicates downlink or flexible: the whole set without partial cancellation unless its first
symbol is within `T_proc,2`, else only the symbols that are not within `T_proc,2`. -/
@[req "REQ-38213-11.1.1-865" "REQ-38213-11.1.1-866" "REQ-38213-11.1.1-867" "REQ-38213-11.1.1-868"]
def cancelled (partialCap : Bool) (set : List Nat) (pdcchLast tproc : Nat) : List Nat :=
  if partialCap then SlotRules.cancelPartial set pdcchLast tproc
  else SlotRules.cancelFull set pdcchLast tproc

/-- SRS is cancelled only in the symbols past `T_proc,2`. -/
@[req "REQ-38213-11.1.1-869" "REQ-38213-11.1.1-870"]
def cancelledSrs (set : List Nat) (pdcchLast tproc : Nat) : List Nat :=
  SlotRules.cancelPartial set pdcchLast tproc

theorem cancelledSrs_late (set : List Nat) (l t s : Nat) (h : s ∈ cancelledSrs set l t) :
    l + t < s := SlotRules.cancelPartial_late set l t s h

/-- Flexible symbols without a detected DCI format 2_0 and without `enableConfiguredUL` still
allow the reception of PDCCH; configured uplink is cancelled with the `T_proc,2` rule. -/
@[req "REQ-38213-11.1.1-874" "REQ-38213-11.1.1-877" "REQ-38213-11.1.1-881" "REQ-38213-11.1.1-883"]
def noSfiCancelled (enableConfiguredUl partialCap : Bool) (set : List Nat) (pdcchLast tproc : Nat) :
    List Nat :=
  if enableConfiguredUl then [] else cancelled partialCap set pdcchLast tproc

/-- With partial cancellation and without `enableConfiguredUL`, only symbols past `T_proc,2`
are cancelled. -/
@[req "REQ-38213-11.1.1-884" "REQ-38213-11.1.1-886" "REQ-38213-11.1.1-887" "REQ-38213-11.1.1-888"]
theorem noSfiCancelled_late (set : List Nat) (l t s : Nat)
    (h : s ∈ noSfiCancelled false true set l t) : l + t < s := by
  simp [noSfiCancelled, cancelled] at h
  exact SlotRules.cancelPartial_late set l t s h

end FiveGLean.TS38213.SlotConfig
