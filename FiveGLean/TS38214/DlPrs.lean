/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1.6.5: PRS reception procedure

DL PRS positioning frequency layers, resource sets and resources with their
configuration constraints and muting, the measurements and reports, the
processing window and priority rules, the processing duration of clause
5.1.6.5 and aggregation across frequency layers.
-/

namespace FiveGLean.TS38214

/-! ### Configuration -/

/-- A DL PRS resource. -/
structure DlPrsResource where
  /-- `nr-DL-PRS-ResourceID`, local to the set. -/
  id : Nat
  sequenceId : Nat
  combSize : Nat
  reOffset : Nat
  slotOffset : Nat
  symbolOffset : Nat
  numSymbols : Nat
  deriving DecidableEq, Repr

/-- A DL PRS resource set: one periodicity, slot offset and repetition configuration for all its
resources. -/
@[req "REQ-38214-5.1.6.5-028"]
structure DlPrsSet where
  /-- `nr-DL-PRS-ResourceSetID`. -/
  id : Nat
  pointA : Nat
  periodSlots : Nat
  periodOffset : Nat
  repetition : Nat
  timeGap : Option Nat
  bandwidthPrbs : Nat
  startPrb : Nat
  combSize : Nat
  resources : List DlPrsResource
  deriving DecidableEq, Repr

/-- A DL PRS positioning frequency layer. -/
structure DlPrsLayer where
  /-- Subcarrier spacing in kHz. -/
  scsKhz : Nat
  extendedCp : Bool
  pointA : Nat
  sets : List DlPrsSet
  deriving DecidableEq, Repr

/-- The supported spacings are those of TS 38.211 Table 4.2-1 without 240, 480 and
960 kHz. -/
@[req "REQ-38214-5.1.6.5-009" "REQ-38214-5.1.6.5-012"]
def prsScsOk (scsKhz : Nat) (extendedCp : Bool) : Bool :=
  [15, 30, 60, 120].contains scsKhz && (!extendedCp || scsKhz == 60)

/-- All sets of a layer share Point A, comb size, bandwidth and start PRB; all sets
and resources share the SCS and cyclic prefix of the layer. -/
@[req "REQ-38214-5.1.6.5-008" "REQ-38214-5.1.6.5-011" "REQ-38214-5.1.6.5-015"
  "REQ-38214-5.1.6.5-044"]
def prsLayerCommonOk (l : DlPrsLayer) : Bool :=
  prsScsOk l.scsKhz l.extendedCp && l.sets.all (fun s => s.pointA == l.pointA) &&
    l.sets.all fun s => l.sets.all fun t =>
      s.combSize == t.combSize && s.bandwidthPrbs == t.bandwidthPrbs && s.startPrb == t.startPrb

/-- In an accepted layer all resource sets have the same bandwidth and start PRB. -/
@[req "REQ-38214-5.1.6.5-047" "REQ-38214-5.1.6.5-050"]
theorem prsLayerCommonOk_sets (l : DlPrsLayer) (h : prsLayerCommonOk l = true) :
    ∀ s ∈ l.sets, ∀ t ∈ l.sets,
      s.bandwidthPrbs = t.bandwidthPrbs ∧ s.startPrb = t.startPrb := by
  intro s hs t ht
  simp only [prsLayerCommonOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨(h.2 s hs t ht).1.2, (h.2 s hs t ht).2⟩

/-- A layer is a collection of one or more sets, each with one or more resources. -/
@[req "REQ-38214-5.1.6.5-002" "REQ-38214-5.1.6.5-006" "REQ-38214-5.1.6.5-025"]
def prsLayerShapeOk (l : DlPrsLayer) : Bool :=
  !l.sets.isEmpty && l.sets.all fun s => !s.resources.isEmpty

/-- Bandwidth between 24 and 272 PRBs in steps of 4; start PRB 0 to 2176. -/
@[req "REQ-38214-5.1.6.5-046" "REQ-38214-5.1.6.5-049"]
def prsBandwidthOk (s : DlPrsSet) : Bool :=
  decide (24 ≤ s.bandwidthPrbs ∧ s.bandwidthPrbs ≤ 272) && s.bandwidthPrbs % 4 == 0 &&
    decide (s.startPrb ≤ 2176)

/-- `T_per ∈ 2^μ · {4, …, 10240}` slots, the same for all resources of a set. -/
@[req "REQ-38214-5.1.6.5-027"]
def prsPeriodOk (mu period : Nat) : Bool :=
  decide (mu ≤ 3) &&
    [4, 5, 8, 10, 16, 20, 32, 40, 64, 80, 160, 320, 640, 1280, 2560, 5120, 10240].any
      fun b => period == b * 2 ^ mu

/-- Repetition factor in `{1, 2, 4, 6, 8, 16, 32}`; a time gap only with repetition
above 1; the instance does not exceed the periodicity. -/
@[req "REQ-38214-5.1.6.5-030" "REQ-38214-5.1.6.5-031" "REQ-38214-5.1.6.5-033"
  "REQ-38214-5.1.6.5-035"]
def prsRepetitionOk (s : DlPrsSet) : Bool :=
  [1, 2, 4, 6, 8, 16, 32].contains s.repetition && (s.timeGap.isNone || decide (1 < s.repetition))

/-- The duration of one instance of a set does not exceed its periodicity. -/
@[req "REQ-38214-5.1.6.5-034"]
def prsDurationOk (instanceSlots periodSlots : Nat) : Bool := decide (instanceSlots ≤ periodSlots)

/-- Resource IDs are unique within a set, and `(dl-PRS-ID, set ID, resource ID)`
identifies a resource. -/
@[req "REQ-38214-5.1.6.5-054"]
def prsResourceIdsOk (s : DlPrsSet) : Bool := decide (s.resources.map (·.id)).Nodup

theorem prsResource_unique (s : DlPrsSet) (h : prsResourceIdsOk s = true)
    (a b : DlPrsResource) (ha : a ∈ s.resources) (hb : b ∈ s.resources) (hab : a.id = b.id) :
    a = b := by
  have h' : (s.resources.map (·.id)).Nodup := by simpa [prsResourceIdsOk] using h
  have key : ∀ l : List DlPrsResource, (l.map (·.id)).Nodup → ∀ x ∈ l, ∀ y ∈ l,
      x.id = y.id → x = y := by
    intro l
    induction l with
    | nil => intro _ x hx; exact absurd hx List.not_mem_nil
    | cons z t ih =>
      intro hn x hx y hy hxy
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (hxy ▸ List.mem_map_of_mem hy') hn.1
      · exact absurd (hxy ▸ List.mem_map_of_mem hx') hn.1
      · exact ih hn.2 x hx' y hy' hxy
  exact key s.resources h' a ha b hb hab

/-- The slot of a resource is the set offset plus the resource offset, in the period;
repetitions are `timeGap` slots apart. -/
@[req "REQ-38214-5.1.6.5-032" "REQ-38214-5.1.6.5-058"]
def prsResourceSlot (s : DlPrsSet) (r : DlPrsResource) (instance_ rep : Nat) : Nat :=
  instance_ * s.periodSlots + s.periodOffset + r.slotOffset + rep * (s.timeGap.getD 1)

/-- The symbols of a resource in its slot, from `dl-PRS-ResourceSymbolOffset`. -/
@[req "REQ-38214-5.1.6.5-051" "REQ-38214-5.1.6.5-059"]
def prsSymbols (r : DlPrsResource) : List Nat := List.range' r.symbolOffset r.numSymbols

theorem prsSymbols_length (r : DlPrsResource) : (prsSymbols r).length = r.numSymbols := by
  simp [prsSymbols]

/-- The RE offset of the first symbol; the others follow the comb rule of TS 38.211
clause 7.4.1.7.3. -/
@[req "REQ-38214-5.1.6.5-056" "REQ-38214-5.1.6.5-057"]
def prsReOffset (r : DlPrsResource) (relative : Nat → Nat) (symbol : Nat) : Nat :=
  (r.reOffset + relative symbol) % r.combSize

/-! ### Muting -/

/-- `dl-PRS-MutingOption1` mutes instances by groups of `repetitionFactor` instances,
and `dl-PRS-MutingOption2` mutes repetition indices; both combine with AND. -/
structure PrsMuting where
  option1 : Option (List Bool)
  bitRepetition : Nat
  option2 : Option (List Bool)
  deriving Repr

/-- Whether repetition `rep` of instance `n` is transmitted. -/
@[req "REQ-38214-5.1.6.5-036" "REQ-38214-5.1.6.5-037" "REQ-38214-5.1.6.5-040"]
def prsTransmitted (m : PrsMuting) (n rep : Nat) : Bool :=
  (match m.option1 with
    | none => true
    | some b => b.getD (n / m.bitRepetition % b.length) false) &&
    (match m.option2 with
    | none => true
    | some b => b.getD rep false)

theorem prsTransmitted_noMuting (k n r : Nat) : prsTransmitted ⟨none, k, none⟩ n r = true := rfl

/-- Lengths of the bitmaps: option 1 in `{2, 4, 6, 8, 16, 32}`, option 2 the
repetition factor. -/
@[req "REQ-38214-5.1.6.5-038"]
def prsMutingOk (m : PrsMuting) (repetition : Nat) : Bool :=
  (match m.option1 with
    | none => true
    | some b => [2, 4, 6, 8, 16, 32].contains b.length) &&
    (match m.option2 with
    | none => true
    | some b => b.length == repetition)

/-- With `dl-PRS-MutingOption2` the bitmap has one bit per repetition, and a repetition
is transmitted only if its bit is set. -/
@[req "REQ-38214-5.1.6.5-039"]
theorem prsTransmitted_option2 (m : PrsMuting) (n rep repetition : Nat) (b : List Bool)
    (h : m.option2 = some b) (hok : prsMutingOk m repetition = true) :
    b.length = repetition ∧ (prsTransmitted m n rep = true → b.getD rep false = true) := by
  refine ⟨?_, fun ht => ?_⟩
  · simp only [prsMutingOk, h, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.2
  · simp only [prsTransmitted, h, Bool.and_eq_true] at ht
    exact ht.2

/-- Periodicity times bit repetition times bitmap size is at most `2^μ · 10240`. -/
@[req "REQ-38214-5.1.6.5-029"]
def prsMutingPeriodOk (mu period bitRepetition bitmapSize : Nat) : Bool :=
  decide (period * bitRepetition * bitmapSize ≤ 2 ^ mu * 10240)

/-! ### Serving cell, QCL and reference -/

/-- A `dl-PRS-ID` with the identifiers of its TRP. -/
structure PrsId where
  dlPrsId : Nat
  physCellId : Option Nat
  cellGlobalId : Option Nat
  arfcn : Option Nat
  deriving DecidableEq, Repr

/-- The identifiers of a serving cell. -/
structure ServingCellIds where
  physCellId : Nat
  cellGlobalId : Nat
  arfcn : Nat
  deriving DecidableEq, Repr

/-- The DL PRS is assumed from a serving cell when an identity is provided and every
provided field matches; otherwise it is assumed not to be. -/
@[req "REQ-38214-5.1.6.5-019" "REQ-38214-5.1.6.5-020"]
def prsFromServingCell (p : PrsId) (c : ServingCellIds) : Bool :=
  (p.physCellId.isSome || p.cellGlobalId.isSome) &&
    p.physCellId.all (· == c.physCellId) && p.cellGlobalId.all (· == c.cellGlobalId) &&
    p.arfcn.all (· == c.arfcn)

theorem prsFromServingCell_noIds (p : PrsId) (c : ServingCellIds) (h1 : p.physCellId = none)
    (h2 : p.cellGlobalId = none) : prsFromServingCell p c = false := by
  simp [prsFromServingCell, h1, h2]

/-- Sharing a cell with an SS/PBCH block. If the PRS is from a serving cell, the block
must be the one defining that cell; otherwise the block is of a non-serving cell of the
same band with the PCI of `nr-PhysCellID`. -/
@[req "REQ-38214-5.1.6.5-021" "REQ-38214-5.1.6.5-022"]
def prsSameCellAsSsb (p : PrsId) (prsFromServing ssbDefinesThatCell ssbFromNonServing : Bool)
    (ssbPci : Nat) (sameBand : Bool) : Bool :=
  if prsFromServing then ssbDefinesThatCell
  else ssbFromNonServing && p.physCellId == some ssbPci && sameBand

/-- The QCL source of a DL PRS resource. -/
inductive PrsQclSource where
  /-- `typeD` with a DL PRS of the same `dl-PRS-ID`. -/
  | prsTypeD (dlPrsId setId resourceId : Nat)
  /-- `typeC`, `typeD` or `typeC-plus-typeD` with an SS/PBCH block of a serving or
  non-serving cell. -/
  | ssb (typeC typeD : Bool) (cell : Nat)
  deriving DecidableEq, Repr

/-- A configured source is admissible: a PRS source has the same `dl-PRS-ID`, and a
`typeD` PRS source gives its set and resource IDs. -/
@[req "REQ-38214-5.1.6.5-061" "REQ-38214-5.1.6.5-117"]
def prsQclOk (dlPrsId : Nat) : PrsQclSource → Bool
  | .prsTypeD i _ _ => i == dlPrsId
  | .ssb c d _ => c || d

/-- Constant EPRE is assumed for all REs of a resource. -/
@[req "REQ-38214-5.1.6.5-063"]
def constantEpreAssumed (epre : List Nat) : Bool := epre.all fun a => epre.all (· == a)

/-- A RSTD reference: `dl-PRS-ID`, set and possibly some resources. -/
structure PrsReference where
  dlPrsId : Nat
  setId : Nat
  resourceIds : List Nat
  deriving DecidableEq, Repr

/-- The reference the UE uses; the resources of a different one must belong to one
set. -/
def prsUsedReference (indicated chosen : PrsReference) : PrsReference :=
  if chosen.dlPrsId == indicated.dlPrsId then chosen else indicated

/-- A reference different from the indicated one is reported. -/
@[req "REQ-38214-5.1.6.5-069"]
def prsReportsReference (indicated used : PrsReference) : Bool := indicated != used

/-- The reference is always indicated when DL PRS reception is expected. -/
@[req "REQ-38214-5.1.6.5-066"]
def prsReferenceConfigOk (receptionExpected : Bool) (reference : Option PrsReference) : Bool :=
  !receptionExpected || reference.isSome

/-! ### SS/PBCH collisions -/

/-- The DL PRS of a cell is not mapped to the symbols of the SS/PBCH block of that
cell. -/
@[req "REQ-38214-5.1.6.5-083" "REQ-38214-5.1.6.5-084"]
def prsMappedSymbols (prs ssb : List Nat) : List Nat := prs.filter fun s => !ssb.contains s

theorem prsMappedSymbols_disjoint (prs ssb : List Nat) : ∀ s ∈ prsMappedSymbols prs ssb, s ∉ ssb := by
  intro s hs
  simp only [prsMappedSymbols, List.mem_filter] at hs
  simpa using hs.2

/-! ### Measurements and reports -/

/-- Measurement quantities of DL PRS positioning. -/
inductive PrsQuantity where
  | rstd
  | rsrp
  | rsrpp
  | rxTx
  deriving DecidableEq, Repr

/-- Maximum number of measurements per `dl-PRS-ID` (per pair for RSTD): 4 RSTD, 24
RSRP, 24 RSRPP, 4 UE Rx-Tx. -/
@[req "REQ-38214-5.1.6.5-088" "REQ-38214-5.1.6.5-091"]
def PrsQuantity.maxPerId : PrsQuantity → Nat
  | .rstd => 4
  | .rsrp => 24
  | .rsrpp => 24
  | .rxTx => 4

/-- At most 4 RSTD measurements per pair of `dl-PRS-ID`, each between a different pair
of resources or resource sets. -/
@[req "REQ-38214-5.1.6.5-085"]
def prsRstdReportOk (resourcePairs : List (Nat × Nat)) : Bool :=
  decide (resourcePairs.length ≤ 4) && decide resourcePairs.Nodup

/-- At most 4 UE Rx-Tx time difference measurements for one configured SRS resource or
resource set, each for one received DL PRS resource or resource set. -/
@[req "REQ-38214-5.1.6.5-105"]
def prsRxTxReportOk (receivedPrsPerMeasurement : List Nat) : Bool :=
  decide (receivedPrsPerMeasurement.length ≤ 4)

/-- A report respects the limit of its quantity. -/
def prsReportOk (q : PrsQuantity) (measurements : List Int) : Bool :=
  decide (measurements.length ≤ q.maxPerId)

/-- All RSTD measurements on a pair in a report (or in a measurement instance, with
`multiMeasInSameReport`) use one reference timing. -/
@[req "REQ-38214-5.1.6.5-086" "REQ-38214-5.1.6.5-087"]
def prsSingleReferenceTiming (multiMeas : Bool) (refs : List (Nat × Nat)) : Bool :=
  refs.all fun a => refs.all fun b => (multiMeas && a.1 != b.1) || a.2 == b.2

/-- The UE may say which RSRP or RSRPP measurements of a set used the same receive
filter when every reported beam index has at least 2 of them. -/
@[req "REQ-38214-5.1.6.5-089" "REQ-38214-5.1.6.5-093"]
def prsRxBeamIndexOk (indices : List Nat) : Bool :=
  indices.all fun i => decide (2 ≤ indices.count i)

/-- The RSRPP of the first path and up to 8 additional paths, each given as timing
(relative to the reference path), quality and RSRPP. -/
@[req "REQ-38214-5.1.6.5-107" "REQ-38214-5.1.6.5-108" "REQ-38214-5.1.6.5-109"]
def prsPathReport (reference firstPathRsrpp : Int) (paths : List (Int × Nat × Int)) :
    Int × List (Int × Nat × Int) :=
  (firstPathRsrpp, (paths.take 8).map fun p => (p.1 - reference, p.2))

theorem prsPathReport_length (r f : Int) (p : List (Int × Nat × Int)) :
    (prsPathReport r f p).2.length ≤ 8 := by
  simp [prsPathReport]; omega

/-- LoS/NLoS indicators: soft values in tenths or hard values. -/
@[req "REQ-38214-5.1.6.5-116"]
def losIndicatorOk (hard : Bool) (tenths : Nat) : Bool :=
  if hard then tenths == 0 || tenths == 10 else decide (tenths ≤ 10)

/-- Each RSRP, RSRPP or positioning measurement carries a time stamp: SFN and slot
of the reference. -/
structure PrsMeasurement where
  quantity : PrsQuantity
  value : Int
  dlPrsId : Nat
  sfn : Nat
  slot : Nat
  deriving Repr

/-- The uncertainty ranges of expected angles: azimuth within 0 to 60, zenith within
0 to 30 degrees. -/
@[req "REQ-38214-5.1.6.5-103" "REQ-38214-5.1.6.5-104"]
def prsAngleUncertaintyOk (zenith : Bool) (range : Nat) : Bool :=
  decide (range ≤ if zenith then 30 else 60)

/-! ### Timing error groups -/

/-- A TEG groups measurements whose timing error difference is within a margin. -/
@[req "REQ-38214-5.1.6.5-153" "REQ-38214-5.1.6.5-154"]
def tegOk (margin : Int) (errors : List Int) : Bool :=
  errors.all fun a => errors.all fun b => decide (a - b ≤ margin)

/-- Each measurement is `(TEG, dl-PRS-ID, DL PRS resource)`: the measurements of one UE TEG and one
`dl-PRS-ID` are at most 4, each with a different resource. -/
@[req "REQ-38214-5.1.6.5-156" "REQ-38214-5.1.6.5-163" "REQ-38214-5.1.6.5-166"
  "REQ-38214-5.1.6.5.3-006"]
def tegMeasurementsOk (measurements : List (Nat × Nat × Nat)) : Bool :=
  decide measurements.Nodup && measurements.all fun m =>
    decide (measurements.countP (fun n => n.1 == m.1 && n.2.1 == m.2.1) ≤ 4)

/-- A resource measured with different TEGs uses at most 8 of them. -/
@[req "REQ-38214-5.1.6.5-168"]
def tegPerResourceOk (tegIds : List Nat) : Bool := decide (tegIds.eraseDups.length ≤ 8)

/-- RSTD measurements of one resource use at most 8 Rx TEGs and one same reference;
each entry is (TEG, reference). -/
@[req "REQ-38214-5.1.6.5-159"]
def rstdTegsPerResourceOk (measurements : List (Nat × Nat)) : Bool :=
  decide ((measurements.map (·.1)).eraseDups.length ≤ 8) &&
    measurements.all fun a => measurements.all fun b => a.2 == b.2

/-- UE Rx-Tx measurements with one same UE Tx TEG use at most 8 UE RxTx TEGs. -/
@[req "REQ-38214-5.1.6.5-170"]
def rxTxTegsWithOneTxTegOk (rxTxTegIds : List Nat) : Bool :=
  decide (rxTxTegIds.eraseDups.length ≤ 8)

/-! ### Processing window -/

/-- Priority of DL PRS in the processing window. -/
inductive PrsPriority where
  | st1
  | st2
  | st3
  deriving DecidableEq, Repr

/-- Other downlink signals in a window, except SSB. -/
inductive PrsCompetitor where
  /-- PDCCH, or a PDSCH of DCI 1_1/1_2/1_3/4_2 with priority indicator 1. -/
  | highPriority
  | other
  deriving DecidableEq, Repr

/-- Whether the DL PRS has priority over a signal. -/
@[req "REQ-38214-5.1.6.5-122" "REQ-38214-5.1.6.5-123" "REQ-38214-5.1.6.5-124"]
def prsOutranks : PrsPriority → PrsCompetitor → Bool
  | .st1, _ => true
  | .st2, .highPriority => false
  | .st2, .other => true
  | .st3, _ => false

/-- The processing window types. -/
inductive PrsWindowType where
  | type1a
  | type1b
  | type2
  deriving DecidableEq, Repr

/-- What is not measured when the PRS wins: all DL signals (1A), those of the PRS band
(1B) or those of the impacted serving cells on the overlapped symbols (2). -/
@[req "REQ-38214-5.1.6.5-126" "REQ-38214-5.1.6.5-127" "REQ-38214-5.1.6.5-128"]
def prsSuppresses (w : PrsWindowType) (sameBand impactedCell overlapSymbols : Bool) : Bool :=
  match w with
  | .type1a => true
  | .type1b => sameBand
  | .type2 => impactedCell && overlapSymbols

/-- When the UE finds a higher priority signal at least `N_2` symbols before the window
(or the PRS symbol, for type 2), it receives it and drops the PRS; when later, it
may receive the PRS instead. -/
inductive PrsDrop where
  | dropWindow
  | dropSymbol
  | mayKeepPrs
  | keepPrs
  deriving DecidableEq, Repr

/-- The drop decision. `lead` is the number of symbols between the detection and the
window (type 1) or the PRS symbol (type 2). -/
@[req "REQ-38214-5.1.6.5-130" "REQ-38214-5.1.6.5-131" "REQ-38214-5.1.6.5-132"
  "REQ-38214-5.1.6.5-133"]
def prsDropDecision (w : PrsWindowType) (higherPriorityOther : Bool) (lead n2 : Nat) : PrsDrop :=
  if !higherPriorityOther then .keepPrs
  else if n2 ≤ lead then if w == .type2 then .dropSymbol else .dropWindow
  else .mayKeepPrs

/-- At most 4 activated windows, none overlapping in time. -/
@[req "REQ-38214-5.1.6.5-179"]
def prsWindowsOk (windows : List (Nat × Nat)) : Bool :=
  decide (windows.length ≤ 4) &&
    decide (windows.Pairwise fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)

/-- A DL PRS is measured without a gap when inside the active BWP with its numerology
and inside the processing window, and not too far in time from the serving cell. -/
@[req "REQ-38214-5.1.6.5-119" "REQ-38214-5.1.6.5-120"]
def prsMeasuredWithoutGap (inBwp sameNumerology inWindow : Bool) (rxDiff maxRxDiff : Nat) :
    Bool :=
  inBwp && sameNumerology && inWindow && decide (rxDiff ≤ maxRxDiff)

/-- With a measurement gap the PRS may be outside the BWP or use another numerology. -/
@[req "REQ-38214-5.1.6.5-078"]
def prsNeedsGap (inBwp sameNumerology : Bool) : Bool := !(inBwp && sameNumerology)

/-- The first slot after `n + 3 N_slot^subframe,μ` in which a gap or processing window
activation command applies. -/
@[req "REQ-38214-5.1.6.5-177" "REQ-38214-5.1.6.5-178"]
def prsActivationSlot (n mu : Nat) : Nat := n + 3 * 2 ^ mu + 1

/-- In RRC_INACTIVE and RRC_IDLE other DL signals come before PRS; inside the initial
BWP the PRS has its SCS and CP. -/
@[req "REQ-38214-5.1.6.5-176"]
def prsIdleConfigOk (insideInitialBwp : Bool) (scs bwpScs : Nat) (ecp bwpEcp : Bool) : Bool :=
  !insideInitialBwp || (scs == bwpScs && ecp == bwpEcp)

/-! ### Measurement priority within a frequency layer -/

/-- A candidate in the priority order of a layer. -/
structure PrsCandidate where
  /-- Indicated by `nr-DL-PRS-ReferenceInfo`. -/
  isReference : Bool
  /-- Linked for bandwidth aggregation. -/
  aggregated : Bool
  /-- Order in the assistance data. -/
  rank : Nat
  deriving DecidableEq, Repr

/-- The sort key: reference first, then linked before unlinked, then by rank. -/
def PrsCandidate.key (c : PrsCandidate) : Nat × Nat × Nat :=
  (if c.isReference then 0 else 1, if c.aggregated then 0 else 1, c.rank)

/-- `a` has priority over `b`. -/
@[req "REQ-38214-5.1.6.5-134" "REQ-38214-5.1.6.5-136" "REQ-38214-5.1.6.5-139"]
def prsBefore (a b : PrsCandidate) : Bool :=
  if a.key.1 ≠ b.key.1 then decide (a.key.1 < b.key.1)
  else if a.key.2.1 ≠ b.key.2.1 then decide (a.key.2.1 < b.key.2.1)
  else decide (a.key.2.2 ≤ b.key.2.2)

theorem prsBefore_total (a b : PrsCandidate) : (prsBefore a b || prsBefore b a) = true := by
  unfold prsBefore
  generalize a.key = x
  generalize b.key = y
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only [Bool.or_eq_true]
  by_cases h1 : x1 = y1
  · subst h1
    by_cases h2 : x2 = y2
    · subst h2
      simp only [ne_eq, not_true_eq_false, ite_false, decide_eq_true_eq]
      omega
    · have h2' : y2 ≠ x2 := Ne.symm h2
      simp only [ne_eq, not_true_eq_false, ite_false, h2, h2', not_false_eq_true, ite_true,
        decide_eq_true_eq]
      omega
  · have h1' : y1 ≠ x1 := Ne.symm h1
    simp only [ne_eq, h1, h1', not_false_eq_true, ite_true, decide_eq_true_eq]
    omega

/-- The candidates in priority order. -/
@[req "REQ-38214-5.1.6.5-135" "REQ-38214-5.1.6.5-137" "REQ-38214-5.1.6.5-140"]
def prsPriorityOrder (l : List PrsCandidate) : List PrsCandidate :=
  (l.mergeSort prsBefore).take 64

/-- At most 2 resource sets per `dl-PRS-ID`, in priority order. -/
@[req "REQ-38214-5.1.6.5-138"]
def prsSetPriorityOrder (l : List PrsCandidate) : List PrsCandidate :=
  (l.mergeSort prsBefore).take 2

theorem prsPriorityOrder_length (l : List PrsCandidate) : (prsPriorityOrder l).length ≤ 64 := by
  simp [prsPriorityOrder]; omega

/-! ### Processing duration -/

/-- Type 1 duration (symbol level buffering): the sum over slots of the smallest
interval of symbols covering the potential PRS symbols, in the unit of the slot
occupancies. -/
@[req "REQ-38214-5.1.6.5-149"]
def prsDurationType1 (slots : List (List Nat)) : Nat :=
  (slots.map fun s => match s.min?, s.max? with
    | some a, some b => b + 1 - a
    | _, _ => 0).sum

/-- Type 2 duration (slot level buffering): `|S| / 2^μ` milliseconds, given here in
slots of 15 kHz as a pair `(numerator, denominator)`. -/
@[req "REQ-38214-5.1.6.5-148" "REQ-38214-5.1.6.5-150"]
def prsDurationType2 (slotsWithPrs : List Nat) (mu : Nat) : Nat × Nat :=
  (slotsWithPrs.eraseDups.length, 2 ^ mu)

/-! ### Reduced capability, carrier phase and time windows -/

/-- In RRC_CONNECTED all hops are received in a single instance of a configured
measurement gap; nothing is stated for the other states. -/
@[req "REQ-38214-5.1.6.5.1-004"]
def redCapHoppingGapInstances (connected : Bool) : Option Nat :=
  if connected then some 1 else none

/-- One hop or several hops give one measurement; the report says which. -/
@[req "REQ-38214-5.1.6.5.1-002" "REQ-38214-5.1.6.5.1-003"]
def redCapMeasurementIsMultiHop (hopsUsed : Nat) : Bool := decide (1 < hopsUsed)

/-- DL RSCPD goes with RSTD and RSCP with UE Rx-Tx. -/
def phaseQuantityFor : PrsQuantity → Bool
  | .rstd | .rxTx => true
  | _ => false

/-- The RSCPD reference is that of RSTD, both come from one frequency layer, measured
within the gap, with one sample. -/
@[req "REQ-38214-5.1.6.5.2-002" "REQ-38214-5.1.6.5.2-004" "REQ-38214-5.1.6.5.2-005"
  "REQ-38214-5.1.6.5.2-006"]
def phaseMeasurementOk (refRstd refRscpd : PrsReference) (layers : List Nat) (inGap : Bool)
    (samples : Nat) : Bool :=
  refRstd == refRscpd && decide (layers.eraseDups.length ≤ 1) && inGap && samples == 1

/-- With `N_sample` of 2 or 4 for the main measurement, up to that many phase
measurements. -/
@[req "REQ-38214-5.1.6.5.2-007" "REQ-38214-5.1.6.5.2-008"]
def phaseCountOk (nSample : Nat) (phases : Nat) : Bool :=
  decide (phases ≤ if nSample == 2 || nSample == 4 then nSample else 1)

/-- Measurement time windows: the indicated sets are from one layer with the same
number per `dl-PRS-ID`. -/
@[req "REQ-38214-5.1.6.5-183"]
def prsTimeWindowOk (layersOfSets setsPerId : List Nat) : Bool :=
  decide (layersOfSets.eraseDups.length ≤ 1) && setsPerId.all fun n => setsPerId.all (· == n)

/-! ### Bandwidth aggregation -/

/-- The parameters that linked resource sets of different layers must share. -/
structure PrsLinkKey where
  qclInfo : Nat
  periodSlots : Nat
  periodOffset : Nat
  numSymbols : Nat
  timeGap : Option Nat
  repetition : Nat
  symbolOffset : Nat
  mutingRepetition : Nat
  scsKhz : Nat
  extendedCp : Bool
  combSize : Nat
  power : Int
  mutingPattern : Nat
  sfn0Offset : Nat
  deriving DecidableEq, Repr

/-- The sets of two or three layers are linked only when all these parameters agree and
the RE pattern of their resources is uniformly spaced across the layers;
otherwise the UE does not assume aggregation or phase continuity. -/
@[req "REQ-38214-5.1.6.5.3-002" "REQ-38214-5.1.6.5.3-003" "REQ-38214-5.1.6.5.3-009"]
def prsAggregationLinked (keys : List PrsLinkKey) (uniformRePattern : Bool) : Bool :=
  decide (2 ≤ keys.length ∧ keys.length ≤ 3) && (keys.all fun a => keys.all (· == a)) &&
    uniformRePattern

/-- Aggregated measurements: up to 4 per pair and per TEG, from 2 or 3 layers, with
RSRP and RSRPP over the aggregated resources. -/
@[req "REQ-38214-5.1.6.5.3-007"]
def prsAggregatedReportOk (measurements layers : Nat) : Bool :=
  decide (measurements ≤ 4) && decide (2 ≤ layers ∧ layers ≤ 3)

/-! ### Checks -/

#guard prsScsOk 30 false && !prsScsOk 240 false && !prsScsOk 30 true
#guard prsTransmitted ⟨some [true, false], 2, some [true, false]⟩ 0 0
#guard !prsTransmitted ⟨some [true, false], 2, some [true, false]⟩ 2 0
#guard !prsTransmitted ⟨some [true, false], 2, some [true, false]⟩ 0 1
#guard prsDurationType1 [[2, 3, 7], [], [0]] = 7
#guard prsDropDecision .type2 true 10 10 = .dropSymbol

end FiveGLean.TS38214
