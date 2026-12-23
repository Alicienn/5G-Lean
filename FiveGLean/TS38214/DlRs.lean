/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.DmrsPtrs
import FiveGLean.TS38214.Tci

/-!
# TS 38.214 clauses 5.1.6.1 to 5.1.6.4: downlink reference signal reception

CSI-RS (tracking, beam management and mobility), DM-RS for PDSCH, PT-RS and the
SRS-RSRP measurements for cross-link interference. Restrictions on network
configurations ("the UE is not expected to ...") are boolean validity predicates;
UE assumptions and measurement rules are functions.
-/

namespace FiveGLean.TS38214

/-! ### CSI-RS: general rules (clause 5.1.6.1) -/

/-- The purposes of CSI-RS. -/
@[req "REQ-38214-5.1.6.1-001"]
inductive CsiRsPurpose where
  | tracking
  | csiComputation
  | l1Rsrp
  | l1Sinr
  | mobility
  | fastScellActivation
  deriving DecidableEq, Repr

/-- Symbols and PRBs occupied by a signal or channel. -/
structure ReRegion where
  symbols : List Nat
  prbs : List Nat
  deriving DecidableEq, Repr

/-- The two regions share a symbol. -/
def ReRegion.sharesSymbol (a b : ReRegion) : Bool := a.symbols.any b.symbols.contains

/-- The two regions share a symbol and a PRB. -/
def ReRegion.overlaps (a b : ReRegion) : Bool := a.sharesSymbol b && a.prbs.any b.prbs.contains

/-- CSI-RS and a CORESET: with `repetition` `on` no shared symbol at all, otherwise
no shared PRB in a shared symbol. -/
@[req "REQ-38214-5.1.6.1-005"]
def csiRsCoresetOk (repetitionOn : Bool) (csiRs coreset : ReRegion) : Bool :=
  if repetitionOn then !csiRs.sharesSymbol coreset else !csiRs.overlaps coreset

/-- A CSI-RS sharing a symbol with the search space of a CORESET may assume the
`typeD` QCL of its PDCCH DM-RS, of the first TCI state when there are two; also
across intra-band CCs. -/
@[req "REQ-38214-5.1.6.1-003"]
def csiRsDefaultState (typeDApplicable : Bool) (coresetStates : List Nat) : Option Nat :=
  if typeDApplicable then coresetStates.head? else none

/-- No CSI-RS in the PRBs of SIB1 in its symbols. -/
@[req "REQ-38214-5.1.6.1-006"]
def csiRsSib1Ok (csiRs sib1 : ReRegion) : Bool := !csiRs.overlaps sib1

/-- Configuration that decides whether a CSI occasion outside DRX active time can
be used for a report. -/
structure CsiDrxContext where
  /-- DCI format 2_6 or WUS monitoring is configured. -/
  wakeUpMonitoring : Bool
  /-- The report is periodic. -/
  periodicReport : Bool
  /-- `ps-TransmitOtherPeriodicCSI` or `lpwus-TransmitOtherPeriodicCSI`. -/
  otherCsiWhenAsleep : Bool
  /-- `ps-TransmitPeriodicL1-RSRP` or `lpwus-TransmitPeriodicL1-RSRP`. -/
  l1RsrpWhenAsleep : Bool
  /-- The report quantity is an L1-RSRP one. -/
  l1RsrpQuantity : Bool
  /-- `drx-onDurationTimer` has not been started. -/
  onDurationNotStarted : Bool
  deriving Repr

/-- The most recent CSI occasion counts when it is in DRX active time or, for the
configured periodic reports of a sleeping UE, in the on-duration interval. -/
@[req "REQ-38214-5.1.6.1-008" "REQ-38214-5.1.6.1-009" "REQ-38214-5.1.6.1-010"]
def csiOccasionUsable (c : CsiDrxContext) (inActiveTime inOnDurationWindow : Bool) : Bool :=
  let relaxed := c.wakeUpMonitoring && c.periodicReport && c.onDurationNotStarted &&
    ((c.otherCsiWhenAsleep && !c.l1RsrpQuantity) || (c.l1RsrpWhenAsleep && c.l1RsrpQuantity))
  inActiveTime || (relaxed && inOnDurationWindow)

theorem csiOccasionUsable_active (c : CsiDrxContext) (w : Bool) :
    csiOccasionUsable c true w = true := rfl

/-- With cell DTX, CSI-RS of reports with `RI`, `cjtc-P` or `csi-PAI-r19` are not
expected in non-active periods, and the most recent occasion is in an active one. -/
@[req "REQ-38214-5.1.6.1-011" "REQ-38214-5.1.6.1-012"]
def cellDtxCsiRsUsable (cellDtxActivated periodicOrSemiPersistent reportsRiCjtcPOrCsiPai
    activePeriod : Bool) : Bool :=
  !(cellDtxActivated && periodicOrSemiPersistent && reportsRiCjtcPOrCsiPai) || activePeriod

/-! ### CSI-RS for tracking (clause 5.1.6.1.1) -/

/-- The shape of a TRS resource set, by the number of resources in each of its
consecutive slots. -/
@[req "REQ-38214-5.1.6.1.1-003" "REQ-38214-5.1.6.1.1-004" "REQ-38214-5.1.6.1.1-005"]
def trsShapeOk (fr2 noTwoConsecutiveDlSlots : Bool) (perSlot : List Nat) : Bool :=
  if perSlot == [2, 2] then true
  else if perSlot == [2] then fr2 || noTwoConsecutiveDlSlots
  else false

/-- The shape of a TRS occasion set for idle and inactive UEs. -/
@[req "REQ-38214-5.1.6.1.1-027" "REQ-38214-5.1.6.1.1-028" "REQ-38214-5.1.6.1.1-029"
  "REQ-38214-5.1.6.1.1-031"]
def idleTrsShapeOk (fr2 noTwoConsecutiveDlSlots : Bool) (nrofResources : Nat)
    (perSlot : List Nat) : Bool :=
  trsShapeOk fr2 noTwoConsecutiveDlSlots perSlot && nrofResources == perSlot.sum

/-- The pairs of CSI-RS symbols of a tracking slot: in FR1 and FR2, or only in
FR2. -/
@[req "REQ-38214-5.1.6.1.1-032" "REQ-38214-5.1.6.1.1-033" "REQ-38214-5.1.6.1.1-034"]
def trsSymbolPairs (fr2 : Bool) : List (Nat × Nat) :=
  [(4, 8), (5, 9), (6, 10)] ++
    if fr2 then [(0, 4), (1, 5), (2, 6), (3, 7), (7, 11), (8, 12), (9, 13)] else []

/-- A pair of symbols allowed for tracking. -/
@[req "REQ-38214-5.1.6.1.1-017" "REQ-38214-5.1.6.1.1-018" "REQ-38214-5.1.6.1.1-019"]
def trsSymbolsOk (fr2 : Bool) (l : Nat × Nat) : Bool := (trsSymbolPairs fr2).contains l

/-- The second symbol is 4 after the first, `firstOFDMSymbolInTimeDomain + 4`, so
the idle TRS symbols follow from the first one. -/
@[req "REQ-38214-5.1.6.1.1-035"]
theorem trsSymbols_spacing (fr2 : Bool) (l : Nat × Nat) (h : trsSymbolsOk fr2 l = true) :
    l.2 = l.1 + 4 := by
  have h' : ∀ p ∈ trsSymbolPairs fr2, p.2 = p.1 + 4 := by cases fr2 <;> decide
  exact h' l (List.mem_of_elem_eq_true h)

/-- Each tracking resource has one port and density 3. -/
@[req "REQ-38214-5.1.6.1.1-020" "REQ-38214-5.1.6.1.1-036"]
def trsResourceFormatOk (ports density : Nat) : Bool := ports == 1 && density == 3

/-- The bandwidth `X` of a tracking or fast activation CSI-RS. -/
structure TrsBandwidthContext where
  bwpSize : Nat
  /-- `N_grid = 52`, `N_BWP = 52`, `μ = 0` in paired spectrum. -/
  narrow52Paired : Bool
  /-- `trs-AddBW-Set1` or `addBW-Set1` indicated. -/
  set1 : Bool
  /-- `trs-AddBW-Set2` or `addBW-Set2` indicated. -/
  set2 : Bool
  sharedSpectrumFr1 : Bool
  deriving Repr

/-- The allowed bandwidths: `min(52, N_BWP)` or `N_BWP` (48 instead of 52 with shared
spectrum), or at least 28 or 32 RBs with the additional bandwidth capability. -/
@[req "REQ-38214-5.1.6.1.1-022"]
def trsBandwidthOk (c : TrsBandwidthContext) (x : Nat) : Bool :=
  if c.sharedSpectrumFr1 then x == min 48 c.bwpSize || x == c.bwpSize
  else if c.narrow52Paired && c.set1 then decide (28 ≤ x ∧ x ≤ 52)
  else if c.narrow52Paired && c.set2 then decide (32 ≤ x ∧ x ≤ 52)
  else x == min 52 c.bwpSize || x == c.bwpSize

/-- With a narrower `X < 52`, at most 4 DL PRBs are outside the CSI-RS. -/
def trsNarrowOk (c : TrsBandwidthContext) (x dlOutside : Nat) : Bool :=
  !(c.narrow52Paired && decide (x < 52)) || decide (dlOutside ≤ 4)

/-- The whole bandwidth restriction: an allowed `X`, and with `X < 52` on a 52-RB
carrier at most 4 DL PRBs outside it and the same RBs for every resource. -/
@[req "REQ-38214-5.1.6.1.1-021"]
def trsBandwidthAllowed (c : TrsBandwidthContext) (x dlOutside : Nat) (sameRbSet : Bool) :
    Bool :=
  trsBandwidthOk c x && trsNarrowOk c x dlOutside &&
    (!(c.narrow52Paired && decide (x < 52)) || sameRbSet)

/-- The periodicities `2^μ · {10, 20, 40, 80}` slots, without the shortest when the
bandwidth exceeds 52 RBs. -/
@[req "REQ-38214-5.1.6.1.1-023" "REQ-38214-5.1.6.1.1-024" "REQ-38214-5.1.6.1.1-042"
  "REQ-38214-5.1.6.1.1-044"]
def trsPeriodicityOk (mu period bandwidth : Nat) : Bool :=
  [10, 20, 40, 80].any (fun x => period == x * 2 ^ mu) &&
    !(period == 10 * 2 ^ mu && decide (52 < bandwidth))

/-- The idle mode sets follow the same bandwidth restriction on the periodicity. -/
@[req "REQ-38214-5.1.6.1.1-046"]
theorem trsPeriodicityOk_wide (mu bandwidth : Nat) (h : 52 < bandwidth) :
    trsPeriodicityOk mu (10 * 2 ^ mu) bandwidth = false := by
  simp [trsPeriodicityOk, h]

/-- The two CSI-RS resources of a set agree on the power control offsets. -/
@[req "REQ-38214-5.1.6.1.1-025" "REQ-38214-5.1.6.1.1-048"]
def trsPowerOk (offsets : List (Int × Int)) : Bool :=
  offsets.all fun a => offsets.all (· == a)

/-- One NZP-CSI-RS resource of a tracking set. -/
structure TrsResource where
  period : Nat
  bandwidth : Nat
  rbStart : Nat
  subcarrier : Nat
  deriving DecidableEq, Repr

/-- A periodic set: the same periodicity, bandwidth and subcarrier location; the
antenna port with the same index is the same in all resources. -/
@[req "REQ-38214-5.1.6.1.1-007"]
def periodicTrsSetOk (rs : List TrsResource) : Bool :=
  rs.all fun a => rs.all fun b =>
    a.period == b.period && a.bandwidth == b.bandwidth && a.subcarrier == b.subcarrier

/-- A periodic set with an aperiodic one: the same bandwidth and RB location, the
same number of resources overall and per slot. -/
@[req "REQ-38214-5.1.6.1.1-010"]
def aperiodicTrsPairOk (periodic aperiodic : List TrsResource) (perSlotP perSlotA : List Nat) :
    Bool :=
  periodicTrsSetOk periodic && periodic.length == aperiodic.length && perSlotP == perSlotA &&
    aperiodic.all fun a => periodic.any fun p => a.bandwidth == p.bandwidth && a.rbStart == p.rbStart

/-- With a periodic set in two slots, `aperiodicTriggeringOffset` gives the slot of
the first two resources; the other two follow in the next slot. -/
@[req "REQ-38214-5.1.6.1.1-011"]
def aperiodicTrsSlots (periodicFourInTwoSlots : Bool) (triggerSlot offset : Nat) : List Nat :=
  if periodicFourInTwoSlots then [triggerSlot + offset, triggerSlot + offset + 1]
  else [triggerSlot + offset]

/-- The beam switching offset: `beamSwitchTiming` plus `d · 2^μCSIRS / 2^μPDCCH` when
the PDCCH numerology is smaller, in CSI-RS symbols. -/
@[req "REQ-38214-5.1.6.1.1-009"]
def beamSwitchOffsetOk (offset beamSwitchTiming d muCsiRs muPdcch : Nat) : Bool :=
  decide (beamSwitchTiming + (if muPdcch < muCsiRs then d * 2 ^ (muCsiRs - muPdcch) else 0) ≤
    offset)

/-- The report quantities of a `CSI-ReportConfig` linked to a set with `trs-Info`. -/
inductive TrsReportQuantity where
  | none
  | tdcp
  | cjtcDd
  | cjtcF
  | cjtcDdF
  | other
  deriving DecidableEq, Repr

/-- A tracking set has no `repetition`, no channel measurement restriction, only
`none` for aperiodic sets, and only TDCP or CJT calibration quantities for periodic
ones. -/
@[req "REQ-38214-5.1.6.1.1-012" "REQ-38214-5.1.6.1.1-013" "REQ-38214-5.1.6.1.1-014"
  "REQ-38214-5.1.6.1.1-015"]
def trsReportConfigOk (aperiodic timeRestriction repetition : Bool) (q : Option TrsReportQuantity) :
    Bool :=
  !repetition &&
    match q with
    | Option.none => true
    | some q =>
      !timeRestriction &&
        if aperiodic then q == .none
        else q == .tdcp || q == .cjtcDd || q == .cjtcF || q == .cjtcDdF

/-- The configuration of TRS occasions for idle and inactive UEs. -/
structure TrsOccasionSet where
  nrofRbs : Nat
  startingRb : Nat
  periodSlots : Nat
  offsetSlots : Nat
  ssbIndex : Nat
  powerControlOffsetSs : Int
  indBitId : Nat
  commonScramblingId : Option Nat
  perResourceScramblingIds : List Nat
  deriving Repr

/-- The frequency location is not restricted by the initial DL BWP, but the UE need
not receive occasions outside it. -/
@[req "REQ-38214-5.1.6.1.1-041"]
def trsOccasionMandatory (s : TrsOccasionSet) (bwpStart bwpSize : Nat) : Bool :=
  decide (bwpStart ≤ s.startingRb ∧ s.startingRb + s.nrofRbs ≤ bwpStart + bwpSize)

/-- The first slot of the periodic resources is the slot offset. -/
@[req "REQ-38214-5.1.6.1.1-043" "REQ-38214-5.1.6.1.1-045"]
def trsOccasionSlot (s : TrsOccasionSet) (n : Nat) : Bool :=
  n % s.periodSlots == s.offsetSlots

/-- The scrambling ID of resource `i`: the common one if configured, else its own. -/
@[req "REQ-38214-5.1.6.1.1-051"]
def trsScramblingId (s : TrsOccasionSet) (i : Nat) : Option Nat :=
  s.commonScramblingId <|> s.perResourceScramblingIds[i]?

/-- The SCS of the occasions is that of the initial DL BWP; their QCL is the SS/PBCH
block `ssb-Index`, with `typeC` and, when applicable, `typeD`. -/
@[req "REQ-38214-5.1.6.1.1-047" "REQ-38214-5.1.6.1.1-049" "REQ-38214-5.1.6.1.1-050"
  "REQ-38214-5.1.6.1.1-053"]
def trsOccasionAssumption (initialBwpScs : Nat) (s : TrsOccasionSet) (typeD : Bool) :
    Nat × Nat × List QclType :=
  (initialBwpScs, s.ssbIndex, .typeC :: if typeD then [.typeD] else [])

/-- Fast SCell activation resources follow the restrictions of CSI-RS for
tracking. -/
@[req "REQ-38214-5.1.6.1.1.1-002"]
def fastScellTrsOk (fr2 noTwoDl : Bool) (perSlot : List Nat) (l : Nat × Nat) (ports density : Nat)
    (bw : TrsBandwidthContext) (x dlOutside : Nat) (sameRbSet : Bool)
    (offsets : List (Int × Int)) : Bool :=
  trsShapeOk fr2 noTwoDl perSlot && trsSymbolsOk fr2 l && trsResourceFormatOk ports density &&
    trsBandwidthAllowed bw x dlOutside sameRbSet && trsPowerOk offsets

/-! ### CSI-RS for L1-RSRP and beam management (clause 5.1.6.1.2) -/

/-- With `repetition` `on`, two resources of the set, which are in different symbols, may
be assumed sent with the same downlink spatial filter; with `off` there is no such
assumption. -/
@[req "REQ-38214-5.1.6.1.2-001" "REQ-38214-5.1.6.1.2-002"]
def sameTxFilterAssumed (repetitionOn : Bool) (a b : ReRegion) : Bool :=
  repetitionOn && !a.sharesSymbol b

/-- Resources of a repetition set (without `trs-Info`) have one and the same number
of ports, 1 or 2. -/
@[req "REQ-38214-5.1.6.1.2-003" "REQ-38214-5.1.6.1.2-006"]
def repetitionPortsOk (ports : List Nat) : Bool :=
  ports.all (fun p => p == 1 || p == 2) && ports.all fun p => ports.all (· == p)

/-- A CSI-RS in the symbols of an SS/PBCH block: `typeD` with it, no shared PRB and
the same SCS. -/
@[req "REQ-38214-5.1.6.1.2-005"]
def csiRsSsbOk (csiRs ssb : ReRegion) (csiScs ssbScs : Nat) : Bool :=
  !csiRs.overlaps ssb && (!csiRs.sharesSymbol ssb || csiScs == ssbScs)

/-- A logged measurement reporting setting is associated with one DL BWP. -/
@[req "REQ-38214-5.1.6.1.2-007"]
def loggedMeasurementBwpOk (bwpIds : List Nat) : Bool := bwpIds.length == 1

/-! ### CSI-RS for mobility (clause 5.1.6.1.3) -/

/-- A mobility CSI-RS resource. -/
structure MobilityCsiRs where
  cellId : Nat
  associatedSsb : Option Nat
  isQuasiColocated : Bool
  periodMs : Nat
  ports : Nat
  deriving DecidableEq, Repr

/-- The timing reference: the serving cell without `associatedSSB`, else the cell of
the resource. -/
@[req "REQ-38214-5.1.6.1.3-002"]
def mobilityTimingCell (servingCell : Nat) (r : MobilityCsiRs) : Nat :=
  if r.associatedSsb.isSome then r.cellId else servingCell

/-- A CSI-RS resource is a single antenna port with `cdm-Type` `noCDM`. -/
@[req "REQ-38214-5.1.6.1.3-017"]
def mobilityResourceOk (cdmTypeNoCdm : Bool) (ports : Nat) : Bool := cdmTypeNoCdm && ports == 1

/-- A resource whose associated SS/PBCH block is not detected need not be
monitored. -/
@[req "REQ-38214-5.1.6.1.3-003"]
def mobilityMustMonitor (ssbDetected : Nat → Bool) (r : MobilityCsiRs) : Bool :=
  match r.associatedSsb with
  | some s => ssbDetected s
  | none => true

/-- Without `associatedSSB` the UE measures the resource, with the timing of the
serving cell. -/
@[req "REQ-38214-5.1.6.1.3-001"]
theorem mobility_without_associatedSsb (servingCell : Nat) (ssbDetected : Nat → Bool)
    (r : MobilityCsiRs) (h : r.associatedSsb = none) :
    mobilityMustMonitor ssbDetected r = true ∧ mobilityTimingCell servingCell r = servingCell := by
  simp [mobilityMustMonitor, mobilityTimingCell, h]

/-- `isQuasiColocated` gives `typeD` between the block and the CSI-RS, when
applicable. -/
@[req "REQ-38214-5.1.6.1.3-004"]
def mobilityTypeDSource (typeDApplicable : Bool) (r : MobilityCsiRs) : Option Nat :=
  if typeDApplicable && r.isQuasiColocated then r.associatedSsb else none

/-- Above 10 ms periodicity in paired spectrum the frame offset between cells of the
same `refFreqCSI-RS` may be assumed below 153600 Ts. -/
@[req "REQ-38214-5.1.6.1.3-005"]
def mobilityFrameOffsetAssumption (paired : Bool) (periodMs offsetTs : Nat) : Bool :=
  !(paired && decide (10 < periodMs)) || decide (offsetTs < 153600)

/-- DRX state for mobility measurements. -/
structure MobilityDrx where
  drx : Bool
  wakeUpMonitoring : Bool
  cycleMs : Nat
  deriving Repr

/-- Whether the UE must measure mobility CSI-RS at a time. -/
@[req "REQ-38214-5.1.6.1.3-006" "REQ-38214-5.1.6.1.3-007"]
def mobilityMeasurementRequired (d : MobilityDrx) (active onDurationWindow : Bool) : Bool :=
  !d.drx || active || (d.wakeUpMonitoring && onDurationWindow)

/-- Whether the UE may assume the resources are available at a time: with cycles over
80 ms only in active time and, with wake-up monitoring, the on-duration window. -/
@[req "REQ-38214-5.1.6.1.3-008" "REQ-38214-5.1.6.1.3-009" "REQ-38214-5.1.6.1.3-010"]
def mobilityCsiRsAvailable (d : MobilityDrx) (active onDurationWindow : Bool) : Bool :=
  if d.drx && decide (80 < d.cycleMs) then active || (d.wakeUpMonitoring && onDurationWindow)
  else true

theorem mobilityRequired_le_available (d : MobilityDrx) (a o : Bool) (hd : d.drx = true)
    (h : mobilityMeasurementRequired d a o = true) : mobilityCsiRsAvailable d a o = true := by
  simp only [mobilityMeasurementRequired, hd, Bool.not_true, Bool.false_or] at h
  unfold mobilityCsiRsAvailable
  split
  · exact h
  · rfl

/-- The maximum number of CSI-RS resources per `MeasObjectNR`: 96 or 192 when all
have `associatedSSB` (by capability), 64 otherwise. -/
@[req "REQ-38214-5.1.6.1.3-012" "REQ-38214-5.1.6.1.3-013" "REQ-38214-5.1.6.1.3-014"]
def mobilityMaxResources (increasedCapability : Bool) (rs : List MobilityCsiRs) : Nat :=
  if rs.all (·.associatedSsb.isSome) then if increasedCapability then 192 else 96 else 64

/-- A measurement object configuration within the limits, with `associatedSSB` all or
none in FR2, and every resource single port with `noCDM`. -/
@[req "REQ-38214-5.1.6.1.3-015" "REQ-38214-5.1.6.1.3-016"]
def mobilityConfigOk (fr2 increased : Bool) (rs : List MobilityCsiRs) : Bool :=
  decide (rs.length ≤ mobilityMaxResources increased rs) &&
    (!fr2 || rs.all (·.associatedSsb.isSome) || rs.all (·.associatedSsb.isNone)) &&
    rs.all (·.ports == 1)

/-! ### DM-RS reception (clause 5.1.6.2) -/

/-- The DCI format scheduling a PDSCH. -/
inductive PdschDciFormat where
  | f10 | f11 | f12 | f13 | f40 | f41 | f42
  deriving DecidableEq, Repr

/-- Which `dmrs-Downlink...` parameter set applies. -/
inductive DmrsParamSet where
  | dedicated
  | dci12
  | multicast
  deriving DecidableEq, Repr

/-- DCI 1_2 uses its own parameters, DCI 4_2 those of `pdsch-ConfigMulticast`, DCI
1_3 the ones of DCI 1_1. -/
@[req "REQ-38214-5.1.6.2-001" "REQ-38214-5.1.6.2-002" "REQ-38214-5.1.6.2-003"]
def dmrsParamSet : PdschDciFormat → DmrsParamSet
  | .f12 => .dci12
  | .f42 => .multicast
  | _ => .dedicated

/-- The DM-RS configuration types of reception. -/
inductive DlDmrsType where
  | type1
  | type2
  | eType1
  | eType2
  deriving DecidableEq, Repr

/-- The configured type: `dmrs-TypeEnh` selects the enhanced variant of
`dmrs-Type`. -/
@[req "REQ-38214-5.1.6.2-008"]
def configuredDmrsType (type2 enh : Bool) : DlDmrsType :=
  match type2, enh with
  | false, false => .type1
  | true, false => .type2
  | false, true => .eType1
  | true, true => .eType2

/-- A UE has one or two DM-RS scrambling identities, shared by mapping types A and
B. -/
@[req "REQ-38214-5.1.6.2-013"]
def dmrsScramblingIdsOk (ids : List Nat) : Bool := ids.length == 1 || ids.length == 2

/-- The antenna port table family of TS 38.212 used by a scheduling: the base tables
or their `A` variants, for one or two maximum symbols. -/
inductive PortTable where
  | oneSymbol
  | oneSymbolA
  | twoSymbol
  | twoSymbolA
  deriving DecidableEq, Repr

/-- The antenna port indices with which the UE may assume no other UE on the remaining
ports, for one codeword. -/
def loneUeIndices : DlDmrsType → PortTable → List Nat
  | .type1, .oneSymbol | .type1, .twoSymbol => [2, 9, 10, 11, 30]
  | .type1, .oneSymbolA => [2, 9, 10, 11, 12]
  | .type1, .twoSymbolA => [2, 9, 10, 11, 30, 31]
  | .type2, .oneSymbol | .type2, .twoSymbol => [2, 10, 23]
  | .type2, .oneSymbolA => [2, 10, 23, 24]
  | .type2, .twoSymbolA => [2, 10, 23, 58]
  | .eType1, .oneSymbol | .eType1, .oneSymbolA => [9, 10, 11, 27]
  | .eType1, .twoSymbol | .eType1, .twoSymbolA => [9, 10, 11, 39, 40, 41, 42, 43, 44, 45, 66]
  | .eType2, .oneSymbol | .eType2, .oneSymbolA => [9, 10, 20, 21, 22, 23, 54]
  | .eType2, .twoSymbol | .eType2, .twoSymbolA =>
    [9, 10, 20, 21, 22, 23, 72, 73, 74, 75, 76, 77, 136]

/-- Which remaining orthogonal ports the UE may assume unused by other UEs. -/
inductive FreePorts where
  | all
  | ofIndicatedCdmGroups
  | noAssumption
  deriving DecidableEq, Repr

/-- With two codewords: all remaining ports. With one codeword and a listed index: all
remaining ports (types 1 and 2) or those of the indicated CDM groups (enhanced). -/
@[req "REQ-38214-5.1.6.2-016" "REQ-38214-5.1.6.2-017" "REQ-38214-5.1.6.2-021"
  "REQ-38214-5.1.6.2-022"]
def freePorts (t : DlDmrsType) (tbl : PortTable) (codewords index : Nat) : FreePorts :=
  if codewords == 2 then .all
  else if (loneUeIndices t tbl).contains index then
    match t with
    | .type1 | .type2 => .all
    | _ => .ofIndicatedCdmGroups
  else .noAssumption

/-- With two codewords the UE may assume all remaining ports free, for every type. -/
@[req "REQ-38214-5.1.6.2-029" "REQ-38214-5.1.6.2-034"]
theorem freePorts_twoCodewords (t : DlDmrsType) (tbl : PortTable) (i : Nat) :
    freePorts t tbl 2 i = .all := rfl

/-- Enhanced types free only the ports of the indicated CDM groups. -/
@[req "REQ-38214-5.1.6.2-028"]
theorem freePorts_enhanced_one (tbl : PortTable) (i : Nat)
    (h : (loneUeIndices .eType1 tbl).contains i = true) :
    freePorts .eType1 tbl 1 i = .ofIndicatedCdmGroups := by
  have h' : i ∈ loneUeIndices .eType1 tbl := List.mem_of_elem_eq_true h
  simp [freePorts, h']

/-- The same for enhanced type 2. -/
@[req "REQ-38214-5.1.6.2-033"]
theorem freePorts_enhanced_two (tbl : PortTable) (i : Nat)
    (h : (loneUeIndices .eType2 tbl).contains i = true) :
    freePorts .eType2 tbl 1 i = .ofIndicatedCdmGroups := by
  have h' : i ∈ loneUeIndices .eType2 tbl := List.mem_of_elem_eq_true h
  simp [freePorts, h']

/-- The CDM groups without data indicated by the value 1, 2 or 3 of the port
table. -/
@[req "REQ-38214-5.1.6.2-055" "REQ-38214-5.1.6.2-056" "REQ-38214-5.1.6.2-057"]
def cdmGroupsWithoutData (value : Nat) : List Nat := List.range (min value 3)

/-- DCI 1_0, 4_0 and 4_1: one CDM group without data for a 2 symbol PDSCH, two
otherwise. -/
@[req "REQ-38214-5.1.6.2-058"]
def defaultCdmGroupsWithoutData (durationSymbols : Nat) : List Nat :=
  if durationSymbols == 2 then [0] else [0, 1]

/-- With the enhanced type 1 and FDM repetition with ports of one CDM group, PRBs come
in even sizes at even offsets, unless both capabilities lift it. -/
def fdmEvenPrbsRequired (receptionSchemeCapability withoutRestrictionCapability : Bool) : Bool :=
  !receptionSchemeCapability || !withoutRestrictionCapability

/-- The `(start, size)` PRB sets of the two TCI states satisfy the assumption. -/
@[req "REQ-38214-5.1.6.2-037" "REQ-38214-5.1.6.2-039"]
def fdmPrbSetsOk (schemeCapability unrestrictedCapability : Bool) (sets : List (Nat × Nat)) :
    Bool :=
  !fdmEvenPrbsRequired schemeCapability unrestrictedCapability ||
    sets.all fun s => s.1 % 2 == 0 && s.2 % 2 == 0

/-- DM-RS ports that do not coexist with PT-RS and another UE on the same CDM
group. -/
def ptrsBlockedPorts : DlDmrsType → List Nat
  | .type1 => [1004, 1005, 1006, 1007]
  | .type2 => [1006, 1007, 1008, 1009, 1010, 1011]
  | .eType1 => [1004, 1005, 1006, 1007, 1012, 1013, 1014, 1015]
  | .eType2 => [1006, 1007, 1008, 1009, 1010, 1011, 1018, 1019, 1020, 1021, 1022, 1023]

/-- With `phaseTrackingRS`, the UE may assume those ports are not used together with a
shared CDM group and transmitted PT-RS. -/
@[req "REQ-38214-5.1.6.2-040" "REQ-38214-5.1.6.2-042" "REQ-38214-5.1.6.2-045"
  "REQ-38214-5.1.6.2-046"]
def ptrsDmrsAssumption (configured : Bool) (t : DlDmrsType) (ports : List Nat)
    (otherUeSharesCdmGroup ptrsTransmitted : Bool) : Bool :=
  !(configured && ports.any (ptrsBlockedPorts t).contains && otherUeSharesCdmGroup &&
    ptrsTransmitted)

/-- Maximum two front-loaded symbols excludes more than one additional DM-RS. -/
@[req "REQ-38214-5.1.6.2-047"]
def dmrsLengthOk (maxLength2 : Bool) (additionalPosition : Nat) : Bool :=
  !(maxLength2 && decide (1 < additionalPosition))

/-- A UE's view of one co-scheduled DM-RS configuration. -/
structure CoScheduledDmrs where
  dmrsType : DlDmrsType
  frontLoaded : Nat
  additional : Nat
  symbols : List Nat
  /-- `dmrs-TypeEnh` configured. -/
  enhConfigured : Bool
  /-- Indicated ports with index at least 1008 (type 1) or 1012 (type 2). -/
  enhancedPortsUsed : Bool
  precodingPrg : List Nat
  allocationPrg : List Nat
  deriving Repr

/-- Type 1 and enhanced type 1 form one family, type 2 and enhanced type 2 the
other. -/
def DlDmrsType.isType2 : DlDmrsType → Bool
  | .type2 | .eType2 => true
  | _ => false

/-- Co-scheduled UEs use the same number of front-loaded and additional DM-RS symbols
at the same locations. -/
@[req "REQ-38214-5.1.6.2-048"]
def coDmrsSymbolsOk (a b : CoScheduledDmrs) : Bool :=
  a.frontLoaded == b.frontLoaded && a.additional == b.additional && a.symbols == b.symbols

/-- Type 1 family and type 2 family are not mixed. -/
@[req "REQ-38214-5.1.6.2-049" "REQ-38214-5.1.6.2-050"]
def coDmrsTypeOk (a b : CoScheduledDmrs) : Bool := a.dmrsType.isType2 == b.dmrsType.isType2

/-- With PRG 2 or 4, precoding and resource allocation of co-scheduled UEs in the same
CDM group follow the PRG grid. -/
@[req "REQ-38214-5.1.6.2-051" "REQ-38214-5.1.6.2-054"]
def coDmrsPrgOk (prg : Nat) (a b : CoScheduledDmrs) : Bool :=
  !(prg == 2 || prg == 4) ||
    (a.precodingPrg == b.precodingPrg && a.allocationPrg == b.allocationPrg)

/-- Enhanced ports only with UEs also configured with `dmrs-TypeEnh`. -/
@[req "REQ-38214-5.1.6.2-052" "REQ-38214-5.1.6.2-053"]
def coDmrsEnhOk (mine other : CoScheduledDmrs) : Bool :=
  (!(mine.enhConfigured && mine.enhancedPortsUsed) || other.enhConfigured) &&
    (mine.enhConfigured || !(other.enhConfigured && other.enhancedPortsUsed))

/-- Two overlapping PDSCHs of two `coresetPoolIndex` values use the same DM-RS
symbol layout and type, and no CDM group with two TCI states. -/
@[req "REQ-38214-5.1.6.2-066" "REQ-38214-5.1.6.2-067"]
def multiPdschDmrsOk (a b : CoScheduledDmrs) (statesPerCdmGroup : List Nat) : Bool :=
  coDmrsSymbolsOk a b && a.dmrsType == b.dmrsType && statesPerCdmGroup.all (· ≤ 1)

/-- The CDM groups with potential DM-RS do not overlap a configured CSI-RS. -/
@[req "REQ-38214-5.1.6.2-059"]
def dmrsCsiRsOk (dmrs csiRs : ReRegion) : Bool := !dmrs.overlaps csiRs

/-- DM-RS of a PDSCH is associated with the additional PCI when its indicated TCI
state is. -/
@[req "REQ-38214-5.1.6.2-062"]
def dmrsPci (serving additional : Nat) (stateAdditional : Bool) : Nat :=
  if stateAdditional then additional else serving

/-- DM-RS with an SS/PBCH block of the same PCI in the same symbols: `typeD` with it,
no shared RE; 240 kHz blocks always have a different SCS from the DM-RS. -/
@[req "REQ-38214-5.1.6.2-061"]
def dmrsSsbOk (dmrs ssb : ReRegion) (dmrsScsKhz ssbScsKhz : Nat) : Bool :=
  !dmrs.overlaps ssb && (ssbScsKhz != 240 || dmrsScsKhz != ssbScsKhz)

/-- With two TCI states in play, only at least one DM-RS port is assumed `typeD` with
the SS/PBCH block. -/
@[req "REQ-38214-5.1.6.2-063" "REQ-38214-5.1.6.2-064"]
def dmrsPortsQclWithSsb (ports : List Nat) (twoStates twoPools : Bool) : Nat :=
  if twoStates || twoPools then min 1 ports.length else ports.length

/-- With two states and ports in two CDM groups (no repetition number, no SFN), the
first state goes with the group of the first indicated port. -/
@[req "REQ-38214-5.1.6.2-069"]
def tciStateOfCdmGroup (firstPortGroup : Nat) (states : Nat × Nat) (group : Nat) : Nat :=
  if group == firstPortGroup then states.1 else states.2

/-- With rank 1 and `dmrs-FD-OCC-DisabledForRank1-PDSCH` the ports of other frequency
codes of the CDM group are free; not with `dmrs-TypeEnh`. -/
@[req "REQ-38214-5.1.6.2-071"]
def fdOccDisabledOk (disabled enh : Bool) : Bool := !(disabled && enh)

/-- In SBFD symbols the DM-RS sequence maps to the assigned PRBs inside both the
active DL BWP and the DL subbands. -/
@[req "REQ-38214-5.1.6.2-072"]
def sbfdDmrsPrbs (assigned bwp dlSubbands : List Nat) : List Nat :=
  assigned.filter fun p => bwp.contains p && dlSubbands.contains p

theorem sbfdDmrsPrbs_sublist (a b d : List Nat) : (sbfdDmrsPrbs a b d).Sublist a :=
  List.filter_sublist

/-! ### PT-RS reception (clause 5.1.6.3) -/

/-- The clause applies to DCI 1_2 with the `-DCI-1-2` parameters, and to 1_0, 1_1,
1_3, 4_1 and 4_2 with the parameters of their DM-RS set. -/
@[req "REQ-38214-5.1.6.3-001" "REQ-38214-5.1.6.3-002"]
def ptrsProceduresApply (f : PdschDciFormat) (phaseTrackingConfigured : Bool) : Bool :=
  phaseTrackingConfigured && f != .f40

/-- `frequencyDensity` thresholds `N_RB0, N_RB1` lie in 1 to 276. -/
@[req "REQ-38214-5.1.6.3-029"]
def ptrsRbThresholdsOk (nRb0 nRb1 : Nat) : Bool :=
  decide (1 ≤ nRb0 ∧ nRb0 ≤ 276 ∧ 1 ≤ nRb1 ∧ nRb1 ≤ 276)

/-- The PT-RS port is associated with the lowest indexed DM-RS port of a single
codeword; the two are `typeA` and `typeD` quasi co-located. -/
@[req "REQ-38214-5.1.6.3-037"]
def ptrsAssociatedPort (dmrsPorts : List Nat) : Option Nat := dmrsPorts.min?

/-- With two ports in two CDM groups and two TCI states, one PT-RS port for each state,
on its lowest DM-RS port. -/
@[req "REQ-38214-5.1.6.3-040"]
def twoPtrsPorts (maxNrofPortsN2 twoStatesForPdsch sfnPdsch repetitionNumberIndicated : Bool)
    (group1 group2 : List Nat) : Option (Nat × Nat) :=
  if maxNrofPortsN2 && twoStatesForPdsch && !sfnPdsch && !repetitionNumberIndicated then
    match group1.min?, group2.min? with
    | some a, some b => some (a, b)
    | _, _ => none
  else none

/-- With FDM repetition and ports in one CDM group a single PT-RS port, with the
frequency density of the PRBs of each TCI state. -/
@[req "REQ-38214-5.1.6.3-041"]
def fdmPtrs (nRb0 nRb1 : Nat) (dmrsPorts : List Nat) (prbsState1 prbsState2 : Nat) :
    Option Nat × PtrsDensity × PtrsDensity :=
  (dmrsPorts.min?, freqDensity nRb0 nRb1 prbsState1, freqDensity nRb0 nRb1 prbsState2)

/-! ### SRS-RSRP measurement for cross-link interference (clause 5.1.6.4) -/

/-- The SRS resource to measure has the SCS of the active BWP that confines it
entirely. -/
@[req "REQ-38214-5.1.6.4-002" "REQ-38214-5.1.6.4-003"]
def srsRsrpResourceOk (scs bwpScs : Nat) (prbs bwpPrbs : List Nat) : Bool :=
  scs == bwpScs && prbs.all bwpPrbs.contains

/-- At most 32 SRS resources measured, and at most 8 in a slot. -/
@[req "REQ-38214-5.1.6.4-004"]
def srsRsrpLimitsOk (perSlot : List Nat) : Bool :=
  decide (perSlot.sum ≤ 32) && perSlot.all (· ≤ 8)

/-! ### Checks -/

#guard trsShapeOk false false [2, 2]
#guard !trsShapeOk false false [2]
#guard trsSymbolsOk true (9, 13) && !trsSymbolsOk false (9, 13)
#guard trsPeriodicityOk 1 20 52 && !trsPeriodicityOk 1 20 53
#guard mobilityConfigOk true false [⟨1, none, false, 20, 1⟩, ⟨1, none, false, 20, 1⟩]
#guard freePorts .type1 .oneSymbol 1 2 = .all
#guard freePorts .eType2 .twoSymbol 1 136 = .ofIndicatedCdmGroups
#guard freePorts .type2 .oneSymbol 1 3 = .noAssumption
#guard cdmGroupsWithoutData 3 = [0, 1, 2]

end FiveGLean.TS38214
