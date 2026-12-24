/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS37213.Fr22
import FiveGLean.TS37213.Uplink
import FiveGLean.TS38133.CellReselectionNtn
import FiveGLean.TS38214.Tci
import FiveGLean.TS38321.RaResources

/-!
# TS 38.331 clause 6.3.2: serving cell configuration fields

`ServingCellConfig`, `ServingCellConfigCommon` and
`ServingCellConfigCommonSIB`. Field descriptions hold two kinds of
requirements, modelled separately:

* what the network may configure: the decidable predicate
  `ServingCellDedicated.Valid`, usable to check a real configuration;
* what the UE does with a field or its absence: functions.
-/

namespace FiveGLean.TS38331.Field

open FiveGLean.Spec

/-! ## LTE CRS rate matching patterns -/

/-- The frequency range covered by an LTE CRS pattern, in resource blocks,
`first` included, `last` excluded. -/
structure CrsPattern where
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

def CrsPattern.overlaps (a b : CrsPattern) : Bool := a.first < b.last && b.first < a.last

/-- `a` lies fully on top of `b` in frequency. -/
def CrsPattern.covers (a b : CrsPattern) : Bool := a.first == b.first && a.last == b.last

def nonOverlapping : List CrsPattern → Bool
  | [] => true
  | p :: rest => rest.all (fun q => !p.overlaps q) && nonOverlapping rest

/-- The patterns of an accepted list are non-overlapping in frequency: no
resource block lies in two of them. -/
theorem no_shared_frequency (ps : List CrsPattern) (h : nonOverlapping ps = true) :
    ps.Pairwise fun a b =>
      ∀ f, ¬((a.first ≤ f ∧ f < a.last) ∧ b.first ≤ f ∧ f < b.last) := by
  induction ps with
  | nil => exact .nil
  | cons p rest ih =>
    simp only [nonOverlapping, Bool.and_eq_true] at h
    refine .cons (fun q hq f hf => ?_) (ih h.2)
    have hpq := List.all_eq_true.mp h.1 q hq
    have : p.overlaps q = true := by
      simp only [CrsPattern.overlaps, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp [this] at hpq

/-- The k-th pattern of the second list lies on the k-th of the first. -/
def pairwiseCovering : List CrsPattern → List CrsPattern → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, q :: qs => p.covers q && pairwiseCovering ps qs

/-- A list that covers a non-overlapping one pairwise does not overlap
either. -/
theorem nonOverlapping_of_covering (ps qs : List CrsPattern) (h : pairwiseCovering ps qs = true)
    (hl : ps.length = qs.length) : nonOverlapping ps = nonOverlapping qs := by
  have : ps = qs := by
    induction ps generalizing qs with
    | nil => cases qs <;> simp_all
    | cons p ps ih =>
      cases qs with
      | nil => simp at hl
      | cons q qs =>
        simp only [pairwiseCovering, Bool.and_eq_true] at h
        obtain ⟨hc, hr⟩ := h
        simp only [CrsPattern.covers, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        simp only at hc
        rw [ih qs hr (by simpa using hl), hc.1, hc.2]
  rw [this]

/-! ## Joint tables for multi-cell scheduling -/

/-- One joint table with the cells of the scheduled cell list, in order, each
with whether it has the feature of the table configured on some bandwidth
part. -/
structure JointTable where
  rows : List (List Nat)
  scheduled : List (Nat × Bool)
  deriving Repr

/-- The cells that a row of the table has an entry for, in order. -/
def JointTable.cells (t : JointTable) : List Nat := (t.scheduled.filter (·.2)).map (·.1)

/-- A row of a joint table of rate matching, SRS request, TCI or ZP CSI-RS
triggers has one entry per cell that the table indexes. -/
def JointTable.Valid (t : JointTable) : Bool := t.rows.all (·.length == t.cells.length)

/-- The entry of a row for a cell: entries follow the order of the cells. -/
def JointTable.entryFor (t : JointTable) (row : List Nat) (cell : Nat) : Option Nat :=
  row[t.cells.idxOf cell]?

/-- What the DCI indicates for a cell: the entry of the row, read on the
bandwidth part of that cell that the DCI indicates, in the values applicable to
that cell and bandwidth part. -/
def JointTable.meaning {α : Type} (t : JointTable) (row : List Nat) (cell bwp : Nat)
    (applicable : Nat → Nat → Nat → Option α) : Option α :=
  (t.entryFor row cell).bind (applicable cell bwp)

/-- A row of a valid table has one entry per indexed cell, the `i`-th entry is
for the `i`-th cell, and it is read on the indicated bandwidth part. -/
theorem JointTable.entry_per_cell {α : Type} (t : JointTable) (h : t.Valid = true)
    (hn : t.cells.Nodup) (row : List Nat) (hr : row ∈ t.rows) (i : Nat) (hi : i < t.cells.length)
    (bwp : Nat) (applicable : Nat → Nat → Nat → Option α) :
    row.length = t.cells.length ∧
      t.meaning row t.cells[i] bwp applicable
        = (row[i]?).bind (applicable t.cells[i] bwp) := by
  refine ⟨by simpa using List.all_eq_true.mp h row hr, ?_⟩
  simp [JointTable.meaning, JointTable.entryFor, hn.idxOf_getElem i hi]

/-- What a row of the joint SRS request table indicates for a cell. Unlike the
other joint tables, this one has one entry for every cell of the scheduled cell
list (`scheduledCellListDCI-1-3` for downlink, `scheduledCellListDCI-0-3` for
uplink), and the entry is read on the indicated bandwidth part of the cell.
`none` for a cell outside the list, or for a row of another length. -/
def srsRequestIndication {α : Type} (scheduledCells row : List Nat) (cell bwp : Nat)
    (applicable : Nat → Nat → Nat → Option α) : Option α :=
  if row.length = scheduledCells.length then
    (row[scheduledCells.idxOf cell]?).bind (applicable cell bwp)
  else none

#guard srsRequestIndication [5, 7, 9] [2, 0, 1] 9 3 (fun _ bwp i => some (bwp, i)) = some (3, 1)
#guard srsRequestIndication [5, 7, 9] [2, 1] 9 3 (fun _ bwp i => some (bwp, i)) = none
#guard srsRequestIndication [5, 7] [2, 1] 9 3 (fun _ bwp i => some (bwp, i)) = none

/-- What a row of the joint rate matching table indicates for a cell: the bitmap
at the position of the cell among the scheduled cells with a rate match pattern
group, applied on the indicated bandwidth part, the most significant bit for
`rateMatchPatternGroup1` and the least significant one for
`rateMatchPatternGroup2`. `none` for another cell, or for a row without one entry
per such cell. -/
def JointTable.rateMatchIndication (t : JointTable) (row : List Nat) (cell bwp : Nat) :
    Option (Nat × Bool × Bool) :=
  if row.length = t.cells.length then
    t.meaning row cell bwp fun _ part bitmap =>
      some (part, bitmap / 2 % 2 == 1, bitmap % 2 == 1)
  else none

#guard (JointTable.mk [] [(5, true), (7, false), (9, true)]).rateMatchIndication [2, 1] 9 3
  = some (3, false, true)

/-- The bandwidth parts that a row of a joint TDRA table has an index for: cell
by cell in the order of the list, by increasing BWP identity within a cell. -/
def tdraSlots (cells : List (Nat × List Nat)) : List (Nat × Nat) :=
  cells.flatMap fun (cell, bwps) => (bwps.mergeSort (· ≤ ·)).map (cell, ·)

/-- Each row of a joint TDRA table has as many indices as there are bandwidth
parts that the DCI can schedule over all listed cells. A recommendation: a row
of another length is still read. -/
def tdraRowsHaveRecommendedLength (rows : List (List Nat)) (cells : List (Nat × List Nat)) : Bool :=
  rows.all (·.length == (tdraSlots cells).length)

/-- The index of a row for a bandwidth part of a cell. -/
def tdraIndexFor (cells : List (Nat × List Nat)) (row : List Nat) (cell bwp : Nat) : Option Nat :=
  row[(tdraSlots cells).idxOf (cell, bwp)]?

/-- The DCI format whose TDRA table an index of a joint table points into. -/
inductive TdraTableDci where
  | dci01
  | dci03
  | dci11
  | dci13
  deriving Repr, DecidableEq

/-- DCI 0_3 and 1_3 indices point into the table of DCI 0_1 and 1_1 with
`TDRA-FieldIndexDCI-0-3-r18` and `-1-3-r18`, into their own with the `-r19`
fields. -/
def tdraTableOf (downlink r19 : Bool) : TdraTableDci :=
  match downlink, r19 with
  | false, false => .dci01
  | false, true => .dci03
  | true, false => .dci11
  | true, true => .dci13

/-- What a row of the joint TDRA table gives for a bandwidth part of a cell. -/
structure TdraRowReading where
  /-- The table the index is in and the index there; `none` if the row has no
  index at the position of that bandwidth part. -/
  entry : Option (TdraTableDci × Nat)
  /-- The recommendation: the row has one index per schedulable bandwidth part.
  A row without it is still read. -/
  asRecommended : Bool
  deriving Repr, DecidableEq

/-- The reading of a row of the joint TDRA field table of DCI format 0_3 or 1_3
(`downlink`) for bandwidth part `bwp` of cell `cell`. -/
@[req "REQ-38331-6.3.2-468" "REQ-38331-6.3.2-469"]
def tdraEntry (downlink r19 : Bool) (cells : List (Nat × List Nat)) (row : List Nat)
    (cell bwp : Nat) : TdraRowReading :=
  ⟨(tdraIndexFor cells row cell bwp).map (tdraTableOf downlink r19, ·),
    tdraRowsHaveRecommendedLength [row] cells⟩

#guard tdraEntry true false [(2, [1, 0]), (1, [3])] [4, 5, 6] 2 1 = ⟨some (.dci11, 5), true⟩
#guard tdraEntry false true [(2, [1, 0]), (1, [3])] [4, 5] 2 1 = ⟨some (.dci03, 5), false⟩

/-- Every row of a valid table has one entry per indexed cell. -/
theorem row_length (t : JointTable) (h : t.Valid = true) :
    ∀ row ∈ t.rows, row.length = t.cells.length := by
  intro row hr
  simpa using List.all_eq_true.mp h row hr

/-! ## The dedicated configuration -/

inductive CellRole where
  | spCell
  | sCell
  deriving Repr, DecidableEq

structure CommonInfo where
  uplinkConfigCommon : Bool
  supplementaryUplinkCommon : Bool
  deriving Repr, DecidableEq

structure ServingCellDedicated where
  role : CellRole
  crossCarrierScheduling : Bool := false
  crossCarrierSchedulingRelease : Bool := false
  uplinkConfig : Bool := false
  supplementaryUplink : Bool := false
  supplementaryUplinkRelease : Bool := false
  lteCrs1 : List CrsPattern := []
  /-- Patterns for the CORESETs of pool index 1. -/
  lteCrs2 : List CrsPattern := []
  lteCrs3 : List CrsPattern := []
  lteCrs4 : List CrsPattern := []
  sfnSchemePdcch : Option Nat := none
  sfnSchemePdsch : Option Nat := none
  dormantBwp : Option Nat := none
  defaultDownlinkBwp : Nat := 0
  withinActiveTime : Bool := false
  outsideActiveTime : Bool := false
  jointTables : List JointTable := []

@[req "REQ-38331-6.3.2-435"]
def crossCarrierValid (c : ServingCellDedicated) : Bool :=
  !(c.crossCarrierScheduling && c.crossCarrierSchedulingRelease)

@[req "REQ-38331-6.3.2-456" "REQ-38331-6.3.2-463"]
def uplinkValid (common : CommonInfo) (c : ServingCellDedicated) : Bool :=
  (!c.supplementaryUplink || common.supplementaryUplinkCommon)
    && (!c.uplinkConfig || common.uplinkConfigCommon)

@[req "REQ-38331-6.3.2-454" "REQ-38331-6.3.2-455"]
def sfnValid (c : ServingCellDedicated) : Bool :=
  match c.sfnSchemePdcch, c.sfnSchemePdsch with
  | some a, some b => a == b
  | _, _ => true

/-- What holds for a configured `dormantBWP-Id`. -/
structure DormantCheck where
  /-- The mandatory part: it differs from `defaultDownlinkBWP-Id`. -/
  allowed : Bool
  /-- The recommendation: at least one of `withinActiveTimeConfig` and
  `outsideActiveTimeConfig` is configured with it. A configuration without
  either is still accepted. -/
  asRecommended : Bool
  deriving Repr, DecidableEq

/-- The check of a `dormantBWP-Id`; without the field there is nothing to
check. -/
@[req "REQ-38331-6.3.2-464"]
def dormantCheck (c : ServingCellDedicated) : DormantCheck :=
  match c.dormantBwp with
  | some b => ⟨b != c.defaultDownlinkBwp, c.withinActiveTime || c.outsideActiveTime⟩
  | none => ⟨true, true⟩

/-- The patterns of `lte-CRS-PatternList1`, of `lte-CRS-PatternList3` and of
`lte-CRS-PatternList4` do not overlap in frequency, each list on its own. -/
@[req "REQ-38331-6.3.2-440" "REQ-38331-6.3.2-444" "REQ-38331-6.3.2-446"]
def lteCrsPatternListsNonOverlapping (c : ServingCellDedicated) : Bool :=
  nonOverlapping c.lteCrs1 && nonOverlapping c.lteCrs3 && nonOverlapping c.lteCrs4

/-- The k-th pattern of `lte-CRS-PatternList2` lies fully on the k-th of
`lte-CRS-PatternList1`, and likewise list 4 on list 3. -/
@[req "REQ-38331-6.3.2-442" "REQ-38331-6.3.2-447" "REQ-38331-6.3.2-448"]
def lteCrsPatternListsFullyOverlapping (c : ServingCellDedicated) : Bool :=
  pairwiseCovering c.lteCrs2 c.lteCrs1 && pairwiseCovering c.lteCrs4 c.lteCrs3

def crsValid (c : ServingCellDedicated) : Bool :=
  lteCrsPatternListsNonOverlapping c && lteCrsPatternListsFullyOverlapping c

/-- Everything the network must respect. -/
def ServingCellDedicated.Valid (common : CommonInfo) (c : ServingCellDedicated) : Bool :=
  crossCarrierValid c && uplinkValid common c && sfnValid c && (dormantCheck c).allowed && crsValid c
    && c.jointTables.all JointTable.Valid

/-- A valid configuration never adds and releases cross carrier scheduling at
once. -/
theorem valid_cross_carrier (common : CommonInfo) (c : ServingCellDedicated)
    (h : c.Valid common = true) :
    ¬(c.crossCarrierScheduling = true ∧ c.crossCarrierSchedulingRelease = true) := by
  simp only [ServingCellDedicated.Valid, Bool.and_eq_true] at h
  have := h.1.1.1.1.1
  simp [crossCarrierValid] at this
  rintro ⟨h1, h2⟩
  simp [h1, h2] at this

/-! ## What the UE does -/

structure Stored where
  crossCarrierScheduling : Bool := false
  uplinkConfig : Bool := false
  supplementaryUplink : Bool := false
  /-- `supplementaryUplinkConfig` of the common configuration. -/
  supplementaryUplinkCommon : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-434" "REQ-38331-6.3.2-457"]
def applyReleases (s : Stored) (c : ServingCellDedicated) : Stored :=
  { s with
    crossCarrierScheduling :=
      !c.crossCarrierSchedulingRelease && (s.crossCarrierScheduling || c.crossCarrierScheduling),
    uplinkConfig := s.uplinkConfig || c.uplinkConfig,
    supplementaryUplink :=
      !c.supplementaryUplinkRelease && (s.supplementaryUplink || c.supplementaryUplink) }

theorem released_is_gone (s : Stored) (c : ServingCellDedicated) :
    (c.crossCarrierSchedulingRelease = true → (applyReleases s c).crossCarrierScheduling = false) ∧
      (c.supplementaryUplinkRelease = true → (applyReleases s c).supplementaryUplink = false) := by
  constructor <;> intro h <;> simp [applyReleases, h]

/-- The energy detection threshold that the UE uses to share its channel
occupancy with the gNB is at most the configured one. -/
@[req "REQ-38331-6.3.2-432"]
def cotSharingThreshold (ueThreshold configuredMaximum : Int) : Int :=
  min ueThreshold configuredMaximum

/-- The channel access procedures of TS 37.213. -/
inductive AccessProcedure where
  /-- Clause 4.3, semi-static channel occupancy. -/
  | semiStatic
  /-- Clauses 4.1 and 4.2. -/
  | dynamic
  /-- Clause 4.4, FR2-2. -/
  | fr22
  deriving Repr, DecidableEq

/-- `channelAccessMode2` present: the FR2-2 procedure; absent: none. -/
@[req "REQ-38331-6.3.2-474"]
def fr22Access (channelAccessMode2 : Bool) : Option AccessProcedure :=
  if channelAccessMode2 then some .fr22 else none

/-- Whether the UE may transmit, as far as channel access goes: with
`channelAccessMode2`, only when the FR2-2 procedure of TS 37.213 clause 4.4 of
the access type `kind` allows it (Type 1: back-off from `nInit` over the sensing
slots `os`; Type 2: the last sensing slot is idle; Type 3: no sensing). Without the
field no channel access procedure is applied. The field may come from the dedicated
configuration, from `ServingCellConfigCommon` or from `ServingCellConfigCommonSIB` in SIB1. -/
@[req "REQ-38331-6.3.2-433" "REQ-38331-6.3.2-473" "REQ-38331-6.3.2-486"
  "REQ-38331-6.3.2-487"]
def fr22MayTransmit (channelAccessMode2 : Bool) (kind : TS37213.Fr22.Kind) (nInit : Nat)
    (os : List TS37213.Obs) (lastSlotIdle : Bool) : Bool :=
  !channelAccessMode2 ||
    match kind with
    | .t1 => TS37213.Fr22.run nInit os == .granted
    | .t2 => TS37213.Fr22.type2Ready lastSlotIdle
    | .t3 => !TS37213.Fr22.type3Senses

#guard !fr22MayTransmit true .t1 1 [] true
#guard fr22MayTransmit true .t3 1 [] false
#guard fr22MayTransmit false .t2 0 [] false
#guard !fr22MayTransmit true .t2 0 [] false

/-- The QCL assumption of a PDSCH with a short scheduling offset, according to
`enableDefaultTCI-StatePerCoresetPoolIndex`: the Release 16 default TCI state per
`coresetPoolIndex` of TS 38.214 applies when the field is present and
`PDCCH-Config` contains two values of the index. -/
@[req "REQ-38331-6.3.2-437"]
def defaultQclPerPoolField (present twoCoresetPools : Bool)
    (context : TS38214.PdschQclContext) : TS38214.PdschQcl :=
  TS38214.shortOffsetQcl { context with perPoolDefault := present && twoCoresetPools }

theorem defaultQclPerPoolField_applies (context : TS38214.PdschQclContext)
    (beam : context.ccsDefaultBeam = false) (unified : context.unified = false) :
    defaultQclPerPoolField true true context = .lowestCoresetSamePool := by
  simp [defaultQclPerPoolField, TS38214.shortOffsetQcl, beam, unified]

/-- The same according to `enableTwoDefaultTCI-States`: the two default TCI
states of TS 38.214 apply when the field is present and a TCI codepoint is mapped
to two states. -/
@[req "REQ-38331-6.3.2-438"]
def defaultQclTwoStatesField (present : Bool)
    (context : TS38214.PdschQclContext) : TS38214.PdschQcl :=
  TS38214.shortOffsetQcl { context with enableTwoDefault := present }

theorem defaultQclTwoStatesField_applies (context : TS38214.PdschQclContext)
    (beam : context.ccsDefaultBeam = false) (unified : context.unified = false)
    (perPool : context.perPoolDefault = false) (mapped : context.twoStateCodepoint = true) :
    defaultQclTwoStatesField true context = .twoStateCodepoint := by
  simp [defaultQclTwoStatesField, TS38214.shortOffsetQcl, beam, unified, perPool, mapped]

@[req "REQ-38331-6.3.2-450"]
def pathlossReferenceCell (linkedToSpCell : Bool) (spCell thisSCell : Nat) : Nat :=
  if linkedToSpCell then spCell else thisSCell

/-- A PDCCH candidate that overlaps LTE CRS is monitored when the field is
present. -/
@[req "REQ-38331-6.3.2-451"]
def monitorsCandidate (overlapsLteCrs fieldPresent : Bool) : Bool := !overlapsLteCrs || fieldPresent

/-- Two CRS pattern lists of TS 38.214 clause 5.1.4.2: one per CORESET pool
when split per pool and both are configured, otherwise both together. -/
def crsListPair (perPool dciFromPool1 : Bool) (first second : List CrsPattern) :
    List CrsPattern :=
  if perPool && !first.isEmpty && !second.isEmpty then
    (if dciFromPool1 then second else first)
  else first ++ second

/-- The LTE CRS patterns around which PDSCH is rate matched: lists 1 and 2,
lists 3 and 4, and `lte-CRS-ToMatchAround`. `perPool` says that there are two
CORESET pools and `crs-RateMatch-PerCORESETPoolIndex` is configured. -/
@[req "REQ-38331-6.3.2-439" "REQ-38331-6.3.2-441" "REQ-38331-6.3.2-443"
  "REQ-38331-6.3.2-445"]
def rateMatchedCrs (c : ServingCellDedicated) (toMatchAround : Option CrsPattern)
    (perPool dciFromPool1 : Bool) : List CrsPattern :=
  crsListPair perPool dciFromPool1 c.lteCrs1 c.lteCrs2
    ++ crsListPair perPool dciFromPool1 c.lteCrs3 c.lteCrs4 ++ toMatchAround.toList

@[req "REQ-38331-6.3.2-449" "REQ-38331-6.3.2-477"]
theorem match_around_pattern_rate_matched (c : ServingCellDedicated) (p : CrsPattern)
    (perPool pool1 : Bool) : p ∈ rateMatchedCrs c (some p) perPool pool1 := by
  simp [rateMatchedCrs]

/-- A resource element is left out of PDSCH when a pattern of the dedicated or
common `rateMatchPatternToAddModList` contains it. -/
@[req "REQ-38331-6.3.2-452" "REQ-38331-6.3.2-479"]
def rateMatchedAround (dedicated common : List (List Nat)) (resourceElement : Nat) : Bool :=
  (dedicated ++ common).any (·.contains resourceElement)

/-- Rate match patterns with the same identity in the dedicated or common
configuration and in SIB20 or on MCCH are identical. -/
def consistentRateMatch (own broadcast : List (Nat × Nat)) : Bool :=
  own.all fun p => broadcast.all fun q => p.1 != q.1 || p.2 == q.2

/-- The number of configured rate match patterns: a shared one counts once. -/
def rateMatchPatternCount (own broadcast : List (Nat × Nat)) : Nat :=
  ((own ++ broadcast).map (·.1)).eraseDups.length

/-- The total number of rate match patterns of the serving cell configuration
and SIB20 or MCCH, `none` if a shared identity has two different
configurations, which is not allowed. -/
@[req "REQ-38331-6.3.2-453" "REQ-38331-6.3.2-480"]
def totalRateMatchPatterns (own broadcast : List (Nat × Nat)) : Option Nat :=
  if consistentRateMatch own broadcast then some (rateMatchPatternCount own broadcast) else none

#guard totalRateMatchPatterns [(1, 7), (2, 8)] [(1, 7)] = some 2
#guard totalRateMatchPatterns [(1, 7)] [(1, 9)] = none

theorem same_id_same_pattern (own bc : List (Nat × Nat)) (h : consistentRateMatch own bc = true)
    (p q : Nat × Nat) (hp : p ∈ own) (hq : q ∈ bc) (hid : p.1 = q.1) : p.2 = q.2 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  simpa [hid] using this

/-! ### Transmission configuration indication states -/

inductive TciUse where
  /-- Activated states, used for PDCCH and PDSCH at once. -/
  | activated (states : List Nat)
  /-- Kept for a later SCG activation. -/
  | pending (states : List Nat)
  deriving Repr, DecidableEq

/-- What `tci-ActivatedConfig` of an SCell or of the PSCell (`spCell`; the field
is absent for the PCell) asks for. Present for an SCell, or for the PSCell of an
SCG being activated: its states are activated. Present for the PSCell of an SCG
indicated as deactivated: they are kept for a later activation. Absent for the
PSCell of an SCG being deactivated: the previously activated states are kept.
`none` in the other cases, which change nothing by these rules. -/
@[req "REQ-38331-6.3.2-458"]
def tciUse (role : CellRole) (scgActivating scgDeactivated : Bool)
    (received : Option (List Nat)) (previous : List Nat) : Option TciUse :=
  match received with
  | some states =>
    if role = .sCell ∨ scgActivating then some (.activated states)
    else if scgDeactivated then some (.pending states) else none
  | none =>
    if role = .spCell ∧ scgDeactivated then some (.pending previous) else none

#guard tciUse .spCell false false (some [1]) [2] = none
#guard tciUse .spCell false true none [2] = some (.pending [2])

/-- The TCI states to be activated upon a later SCG activation: those of
`tci-ActivatedConfig` when the activating message has it, else those kept since
the SCG was deactivated (`kept`, from `tciUse`). -/
def atActivation (received : Option (List Nat)) (kept : Option TciUse) : Option (List Nat) :=
  match received, kept with
  | some states, _ => some states
  | none, some (.pending states) => some states
  | none, _ => none

/-- The states received while the SCG is indicated as deactivated are those
activated upon a later activation without `tci-ActivatedConfig`. -/
@[req "REQ-38331-6.3.2-459"]
theorem later_activation_uses_received (states previous : List Nat) :
    atActivation none (tciUse .spCell false true (some states) previous) = some states :=
  rfl

/-- Without the field while the SCG is deactivated, the previously activated
states are those activated upon a later activation without the field. -/
@[req "REQ-38331-6.3.2-461"]
theorem later_activation_uses_previous (previous : List Nat) :
    atActivation none (tciUse .spCell false true none previous) = some previous :=
  rfl

/-- The reference signals that the PSCell of a deactivated SCG takes from TCI
states, for radio link monitoring or for beam failure detection: with
`bfd-and-RLM` and no reference signal configured for that purpose, the states
for PDCCH of `tci-ActivatedConfig`, or the previously activated ones when the
field is absent. `none` when this rule does not apply. -/
@[req "REQ-38331-6.3.2-460" "REQ-38331-6.3.2-462"]
def monitoringRs (scgDeactivated bfdAndRlm : Bool) (configured : List Nat)
    (providedPdcch : Option (List Nat)) (previousPdcch : List Nat) : Option (List Nat) :=
  if scgDeactivated && bfdAndRlm && configured.isEmpty then
    some (providedPdcch.getD previousPdcch)
  else none

/-! ## Common configuration -/

inductive AccessMode where
  | semiStatic
  | dynamic
  deriving Repr, DecidableEq

/-- What the UE must do before an uplink transmission. -/
inductive UlSensing where
  /-- Semi-static channel occupancy (TS 37.213 clause 4.3). -/
  | semiStatic (sensing : TS37213.Sensing)
  /-- Dynamic channel occupancy (TS 37.213 clauses 4.1 and 4.2). -/
  | dynamic (accessType : TS37213.UlType)
  deriving Repr, DecidableEq

/-- The channel access of an uplink transmission, by `channelAccessMode`.
`semiStatic`: the sensing of TS 37.213 clause 4.3, when the UE starts its own
occupancy (`initiating`) or transmits after a gap of `gapUs` in an occupancy of
`initiator`. `dynamic`: the uplink access type of clause 4.2.1 for this kind of
transmission and the type indicated, if any. -/
@[req "REQ-38331-6.3.2-471" "REQ-38331-6.3.2-472" "REQ-38331-6.3.2-484"
  "REQ-38331-6.3.2-485"]
def ulChannelAccess (mode : AccessMode) (initiating : Bool) (initiator : TS37213.Initiator)
    (gapUs : Nat) (kind : TS37213.UlKind) (indicated : Option TS37213.UlType) : UlSensing :=
  match mode with
  | .semiStatic => .semiStatic
      (if initiating then .immediately
        else match initiator with
          | .gNB => TS37213.gnbCotSensing true gapUs
          | .ue => TS37213.ueCotSensing false gapUs)
  | .dynamic => .dynamic (TS37213.ulAccessType kind indicated)

#guard ulChannelAccess .semiStatic false .gNB 30 .pucch none = .semiStatic .within25
#guard ulChannelAccess .dynamic false .gNB 30 .pucch (some .type2a) = .dynamic .type2a

/-- A common parameter of the dedicated configuration has the value that the
MIB, and SIB1 if the cell provides it, configure. A parameter that they do not
configure is free, so `controlResourceSetZero` and `searchSpaceZero` may be
configured when the MIB says they are absent. -/
@[req "REQ-38331-6.3.2-475"]
def commonAgreesWithBroadcast (common mib : List (String × Nat))
    (sib1 : Option (List (String × Nat))) : Bool :=
  common.all fun p => (mib ++ sib1.getD []).all fun q => q.1 != p.1 || q.2 == p.2

/-- The preamble set that the UE uses when a feature maps to several: the
selection of TS 38.321 clause 5.1.1d among the available sets, taking the
applicable features from the highest priority, a lower value being higher. -/
@[req "REQ-38331-6.3.2-476" "REQ-38331-6.2.2-053"]
def preambleSetByPriority (priority : TS38321.RaFeature → Nat)
    (applicable : List TS38321.RaFeature) (available : List TS38321.RaSet) :
    Option TS38321.RaSet :=
  TS38321.selectByPriority
    (applicable.mergeSort fun a b => decide (priority a ≤ priority b)) available

/-- Whether msg1 or msgA may be sent in FR2-2: without sensing only where TS
37.213 clause 4.4.5 exempts it, which `ra-ChannelAccess` rules out; else after
the Type 1 channel access procedure (back-off from `nInit` over the sensing
slots `os`) succeeded. -/
@[req "REQ-38331-6.3.2-478" "REQ-38331-6.3.2-489"]
def preambleMayBeSent (raChannelAccess regulationExempts : Bool) (nInit : Nat)
    (os : List TS37213.Obs) : Bool :=
  TS37213.Fr22.exempt regulationExempts (.msg1Ue raChannelAccess) ||
    TS37213.Fr22.run nInit os == .granted

#guard preambleMayBeSent false true 3 []
#guard !preambleMayBeSent true true 3 []

/-- With shared spectrum, the candidate SS/PBCH blocks of the discovery burst
transmission window that may be sent: candidate `i` stands for SS/PBCH block
index `i % q`, sent if that bit of `ssb-PositionsInBurst` is set. -/
@[req "REQ-38331-6.3.2-481" "REQ-38331-6.3.2-482"]
def candidateBlocks (positionsInBurst : List Bool) (q candidates : Nat) : List Nat :=
  (List.range candidates).filter fun i => positionsInBurst[i % q]? == some true

theorem candidate_bit_set (b : List Bool) (q n : Nat) :
    ∀ i ∈ candidateBlocks b q n, b[i % q]? = some true := by
  intro i hi
  simpa using (List.mem_filter.mp hi).2

/-- Without `supplementaryUplinkConfig` in the common configuration it is
released, with the dedicated `supplementaryUplink`. -/
@[req "REQ-38331-6.3.2-483"]
def onCommonSul (present : Bool) (s : Stored) : Stored :=
  if present then { s with supplementaryUplinkCommon := true }
  else { s with supplementaryUplinkCommon := false, supplementaryUplink := false }

theorem absent_common_releases (s : Stored) :
    (onCommonSul false s).supplementaryUplink = false ∧
      (onCommonSul false s).supplementaryUplinkCommon = false :=
  ⟨rfl, rfl⟩

/-- The enhanced cell reselection requirements for NTN NGSO that a UE applies
when the field is present, the UE supports them and it is in `RRC_IDLE` or
`RRC_INACTIVE`: the intra-frequency and inter-frequency periods of TS 38.133
clauses 4.2C.2.3 and 4.2C.2.4. `none` when this rule does not apply. -/
@[req "REQ-38331-6.3.2-488"]
def enhancedNtnReselection (present capable idleOrInactive : Bool)
    (d : TS38133.CellReselection.Drx) (smtcMs : Nat) :
    Option (TS38133.CellReselection.Periods × TS38133.CellReselection.Periods) :=
  if TS38133.CellReselectionNtn.usesEnhanced capable present && idleOrInactive then
    some (TS38133.CellReselectionNtn.intraEnhPeriods d smtcMs,
      TS38133.CellReselectionNtn.interEnhPeriods d smtcMs)
  else none

#guard enhancedNtnReselection false true true .ms640 20 = none
#guard enhancedNtnReselection true true true .ms640 20
  = some (⟨5120, 640, 1920⟩, ⟨6400, 640, 1920⟩)

/-! ## Examples -/

#guard nonOverlapping [⟨0, 10⟩, ⟨10, 20⟩]
#guard !nonOverlapping [⟨0, 10⟩, ⟨5, 20⟩]
#guard (ServingCellDedicated.Valid ⟨true, false⟩ { role := .spCell, uplinkConfig := true })
#guard !(ServingCellDedicated.Valid ⟨true, false⟩ { role := .spCell, supplementaryUplink := true })
#guard dormantCheck { role := .sCell, dormantBwp := some 2 } = ⟨true, false⟩
#guard candidateBlocks [false, true] 4 10 = [1, 5, 9]

end FiveGLean.TS38331.Field
