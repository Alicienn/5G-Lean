/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.ReceptionInvariants

/-!
# TS 38.331 clause 5.3.5.3: the completion of a reconfiguration

What the UE puts in `RRCReconfigurationComplete`, how it submits it and starts
or stops the SCG, and what it does with the conditional reconfiguration,
measurement and reporting variables once the reconfiguration has taken effect.
The configuration parts of the message are applied before, by `Reception`.

Conditions that depend on variables of other specifications or on physical
measurements are inputs (`Ctx`).
-/

namespace FiveGLean.TS38331.Completion

open FiveGLean.Spec FiveGLean.TS38331.Reception

/-! ## The context -/

/-- How the `RRCReconfiguration` reached the UE. -/
inductive Path where
  /-- NR SRB1, not within an MR-DC container. -/
  | srb1
  /-- Within `nr-SCG` of `mrdc-SecondaryCellGroup` received over SRB1 (NR-DC). -/
  | nrScg
  /-- NR SRB3 within `DLInformationTransferMRDC` (NR-DC); whether within the
  `nr-SCG` of `mrdc-SecondaryCellGroup`. -/
  | srb3Transfer (withinNrScg : Bool)
  /-- NR SRB3, not within `DLInformationTransferMRDC` (NR-DC). -/
  | srb3
  /-- E-UTRA SRB1 or `MobilityFromNRCommand`, (NG)EN-DC; whether in
  `RRCConnectionResume`, and whether the message is applied due to the execution
  of a CPC configured by `conditionalReconfiguration` in the E-UTRA
  `nr-SecondaryCellGroupConfig`. -/
  | eutra (inResume cpcExecution : Bool)
  /-- Within `nr-SecondaryCellGroupConfig` received over SRB3 in
  `DLInformationTransferMRDC` ((NG)EN-DC). -/
  | eutraSrb3Transfer
  /-- NR SRB3 in (NG)EN-DC, not within `DLInformationTransferMRDC`. -/
  | enDcSrb3
  deriving Repr, DecidableEq

/-- The registered network. -/
structure Net where
  plmn : Nat := 0
  snpn : Option Nat := none
  deriving Repr, DecidableEq

/-- The identities that a stored report was recorded for. -/
structure Stored where
  plmns : List Nat := []
  snpns : List Nat := []
  deriving Repr, DecidableEq

/-- The report may be announced in this network. -/
def Stored.here (r : Stored) (n : Net) : Bool :=
  r.plmns.contains n.plmn || n.snpn.any r.snpns.contains

structure Logged where
  net : Stored := {}
  bluetooth : Bool := false
  wlan : Bool := false
  deriving Repr, DecidableEq

/-- What a cell group asks about uplink Tx DC, with what the UE has to answer. -/
structure DcRequest where
  /-- `reportUplinkTxDirectCurrent`, `...TwoCarrier` and `...MoreCarrier`. -/
  single : Bool := false
  twoCarrier : Bool := false
  moreCarrier : Bool := false
  /-- The serving cells with uplink, and those configured with a SUL carrier. -/
  ulCells : List Nat := []
  sulCells : List Nat := []
  /-- The Tx DC locations of the configured intra-band uplink carrier
  aggregation. -/
  twoCarrierLocations : List Nat := []
  moreCarrierLocations : List Nat := []
  deriving Repr, DecidableEq

structure FlightPath where
  available : Bool := false
  /-- Not provided since last entering `RRC_CONNECTED`. -/
  neverProvided : Bool := false
  newWaypoint : Bool := false
  removedWaypoint : Bool := false
  /-- `flightPathUpdateDistanceThr` configured and exceeded. -/
  movedBeyondThreshold : Bool := false
  /-- `flightPathUpdateTimeThr` configured and exceeded. -/
  delayedBeyondThreshold : Bool := false
  deriving Repr, DecidableEq

/-- The applicability of the CSI reports and sets of one serving cell that the
message has to report. -/
structure CellApplicability where
  cell : Nat
  reports : List (Nat × Bool) := []
  sets : List (Nat × Bool) := []
  /-- The inapplicable reports and sets that the UE prefers to release. -/
  releaseReports : List Nat := []
  releaseSets : List Nat := []
  deriving Repr, DecidableEq

structure Ctx where
  path : Path := .srb1
  /-- `scg-State` is included in the message. -/
  scgState : Bool := false
  scgWasDeactivated : Bool := false
  /-- `bfd-and-RLM` not configured, or lower layers ask for random access. -/
  scgNeedsRa : Bool := false
  ltmSkipsRa : Bool := false
  nrDc : Bool := false
  /-- CPA, CPC or subsequent CPAC is configured. -/
  cpaConfigured : Bool := false
  /-- The conditional reconfiguration that is being applied: whether its entry
  is in the MCG `VarConditionalReconfig`, and its `condReconfigId`. -/
  appliedCond : Option (Bool × Nat) := none
  /-- The LTM candidate that is being applied, and whether it was configured in
  the `nr-SCG`. -/
  appliedLtm : Option Nat := none
  ltmInNrScg : Bool := false
  condInNrScg : Bool := false
  newSkCounter : Option Nat := none
  /-- `condExecutionCondPSCell` is configured for the selected PSCell. -/
  psCellForCho : Option Nat := none
  mcgDc : DcRequest := {}
  scgDc : DcRequest := {}
  net : Net := {}
  logged : Option Logged := none
  /-- `sigLoggedMeasType` is included, for NR or (with override protection)
  for E-UTRA. -/
  sigLoggedType : Bool := false
  t330Running : Bool := false
  loggedAny : Bool := false
  connEstFail : Option Stored := none
  rlf : Option Stored := none
  /-- The E-UTRA report of a UE capable of cross-RAT RLF reporting. -/
  rlfEutra : Option Stored := none
  successHoConfigured : Bool := false
  /-- The message is applied due to an MCG LTM cell switch upon cell selection
  while T311 was running. -/
  ltmAfterSelection : Bool := false
  t316Running : Bool := false
  successHo : Option Stored := none
  successPsCellConfigured : Bool := false
  successPsCell : Option Stored := none
  /-- `retainLoggedMeasurements` is included. -/
  retainCsiLog : Bool := false
  ltmHoReportSupported : Bool := false
  successHoAlreadySent : Bool := false
  gapInfoChanged : Bool := false
  interruptionEnabled : Bool := false
  interruptionSetInMessage : Bool := false
  interruptionChanged : Bool := false
  ncsgInfoChanged : Bool := false
  eutraNcsgInfoChanged : Bool := false
  servingCells : List Nat := []
  supportedBands : List Nat := []
  bandFilter : Option (List Nat) := none
  ncsgBandFilter : Option (List Nat) := none
  supportedEutraBands : List Nat := []
  eutraBandFilter : Option (List Nat) := none
  noGapCell : Nat → Bool := fun _ => false
  noGapBand : Nat → Bool := fun _ => false
  /-- Whether a measurement without gap causes an interruption. -/
  interruptsCell : Nat → Bool := fun _ => false
  interruptsBand : Nat → Bool := fun _ => false
  /-- The gap and NCSG requirement per serving cell, NR band and E-UTRA band. -/
  ncsgCell : Nat → Nat := fun _ => 0
  ncsgBand : Nat → Nat := fun _ => 0
  ncsgEutraBand : Nat → Nat := fun _ => 0
  flightPath : FlightPath := {}
  appIdleUnsent : Bool := false
  /-- `closestLocsToReport`, when this message configures the report. -/
  closestLocsToReport : Option Nat := none
  /-- The reference locations, closest first, when location information is
  available. -/
  referenceLocations : Option (List Nat) := none
  applicability : List CellApplicability := []
  taReport : Bool := false
  firstAfterReestablishment : Bool := false

/-- A reconfiguration with sync of the MCG. -/
def mcgSync (m : Message) : Bool := m.masterCellGroup.any (·.sync.isSome)

/-- A reconfiguration with sync of the SCG, direct or within `mrdc`. -/
def scgSync (m : Message) : Bool :=
  m.secondaryCellGroup.any (·.sync.isSome) ||
    match m.mrdc with
    | some (.setupNr _ scg) => scg.secondaryCellGroup.any (·.sync.isSome)
    | _ => false

/-- A reconfiguration with sync that has succeeded: the random access that it
triggered completed, or lower layers reported the RACH-less handover or LTM
switch done. It says which cell groups had `reconfigurationWithSync`. -/
structure SyncSuccess where
  mcg : Bool := false
  scg : Bool := false
  deriving Repr, DecidableEq

/-! ## The content of the message -/

inductive Item where
  | txDc (scg : Bool) (cells : List Nat)
  | txDcSul (scg : Bool) (cells : List Nat)
  | txDcTwo (scg : Bool) (locations : List Nat)
  | txDcMore (scg : Bool) (locations : List Nat)
  | eutraScgResponse
  | nrScgResponse
  | selectedCondReconfig (id : Nat)
  | selectedSkCounter (v : Nat)
  | selectedPsCell (cell : Nat)
  | logMeas
  | logMeasBluetooth
  | logMeasWlan
  | sigLogConfig (available : Bool)
  | connEstFailInfo
  | rlfInfo
  | successHoInfo
  | successPsCellInfo
  | csiLogMeas
  /-- `NeedForGapsInfoNR`: the serving cells and bands with whether no gap is
  needed. -/
  | intraFreqGap (cells : List (Nat × Bool))
  | interFreqGap (bands : List (Nat × Bool))
  /-- An entry per gap entry, in the same order: `some` is an
  `interruptionIndication`, with whether interruption is needed. -/
  | intraFreqInterruption (entries : List (Option Bool))
  | interFreqInterruption (entries : List (Option Bool))
  | intraFreqNcsg (cells : List (Nat × Nat))
  | interFreqNcsg (bands : List (Nat × Nat))
  | eutraNcsg (bands : List (Nat × Nat))
  | flightPathAvailable
  | appReportAvailable
  | appliedLtmCandidate (id : Nat)
  | closestLocations (refs : List Nat)
  | applicabilityCell (cell : Nat)
  | reportApplicability (cell report : Nat) (applicable releasePreferred : Bool)
  | setApplicability (cell set : Nat) (applicable releasePreferred : Bool)
  deriving Repr, DecidableEq

def opt (c : Bool) (i : Item) : List Item := if c then [i] else []

/-- The uplink DC locations that a cell group asks for. -/
def dcLocations (scg : Bool) (r : DcRequest) : List Item :=
  opt r.single (.txDc scg r.ulCells)
    ++ opt (r.single && !r.sulCells.isEmpty) (.txDcSul scg r.sulCells)
    ++ opt r.twoCarrier (.txDcTwo scg r.twoCarrierLocations)
    ++ opt r.moreCarrier (.txDcMore scg r.moreCarrierLocations)

/-- DC locations are reported per cell group that the message includes. -/
@[req "REQ-38331-5.3.5.3-076" "REQ-38331-5.3.5.3-077" "REQ-38331-5.3.5.3-078"
  "REQ-38331-5.3.5.3-079"]
def mcgDc (c : Ctx) (m : Message) : List Item :=
  if m.masterCellGroup.isSome then dcLocations false c.mcgDc else []

@[req "REQ-38331-5.3.5.3-080" "REQ-38331-5.3.5.3-081" "REQ-38331-5.3.5.3-082"
  "REQ-38331-5.3.5.3-083"]
def scgDc (c : Ctx) (m : Message) : List Item :=
  if m.secondaryCellGroup.isSome then dcLocations true c.scgDc else []

/-- The SCG response and what a conditional execution of it tells. -/
@[req "REQ-38331-5.3.5.3-084" "REQ-38331-5.3.5.3-085" "REQ-38331-5.3.5.3-086"
  "REQ-38331-5.3.5.3-087"]
def scgResponse (c : Ctx) (m : Message) : List Item :=
  match m.mrdc with
  | some (.setupEutra _ _) => [.eutraScgResponse]
  | some (.setupNr _ _) =>
    .nrScgResponse ::
      match c.appliedCond with
      | some (_, id) =>
        if !mcgSync m then
          .selectedCondReconfig id :: (c.newSkCounter.map .selectedSkCounter).toList
        else []
      | none => []
  | _ => []

@[req "REQ-38331-5.3.5.3-088"]
def selectedPsCell (c : Ctx) (m : Message) : List Item :=
  match m.mrdc with
  | some (.setupNr _ _) =>
    if c.appliedCond.isSome then (c.psCellForCho.map .selectedPsCell).toList else []
  | _ => []

/-- A reconfiguration with sync of the MCG announces the logged measurements of
this network, with their Bluetooth and WLAN results. -/
@[req "REQ-38331-5.3.5.3-089" "REQ-38331-5.3.5.3-090" "REQ-38331-5.3.5.3-091"]
def loggedAvailability (c : Ctx) (m : Message) : List Item :=
  match c.logged with
  | some l =>
    if mcgSync m && l.net.here c.net then
      .logMeas :: opt l.bluetooth .logMeasBluetooth ++ opt l.wlan .logMeasWlan
    else []
  | none => []

/-- With a reconfiguration with sync of the MCG and `sigLoggedMeasType`,
`sigLogMeasConfigAvailable` is true while T330 runs and false afterwards if
something was logged. -/
@[req "REQ-38331-5.3.5.3-092" "REQ-38331-5.3.5.3-093"]
def sigLogAvailability (c : Ctx) (m : Message) : List Item :=
  if mcgSync m && c.sigLoggedType then
    if c.t330Running then [.sigLogConfig true] else opt c.loggedAny (.sigLogConfig false)
  else []

def announce (c : Ctx) (r : Option Stored) (i : Item) : List Item :=
  opt (r.any (·.here c.net)) i

/-- With a reconfiguration with sync of the MCG the stored connection failure
and radio link failure reports of this network are announced. -/
@[req "REQ-38331-5.3.5.3-094" "REQ-38331-5.3.5.3-095"]
def failureAvailability (c : Ctx) (m : Message) : List Item :=
  if mcgSync m then
    announce c c.connEstFail .connEstFailInfo
    ++ opt (c.rlf.any (·.here c.net) || c.rlfEutra.any (·.here c.net)) .rlfInfo
  else []

/-- The availability indications of a reconfiguration with sync of the MCG. -/
@[req "REQ-38331-5.3.5.3-098" "REQ-38331-5.3.5.3-100" "REQ-38331-5.3.5.3-101"]
def syncAvailability (c : Ctx) (m : Message) (d : Config) : List Item :=
  if mcgSync m then
    loggedAvailability c m ++ sigLogAvailability c m ++ failureAvailability c m
    ++ announce c c.successHo .successHoInfo
    ++ announce c c.successPsCell .successPsCellInfo
    ++ opt (c.retainCsiLog && !d.csiLog.isEmpty) .csiLogMeas
  else []

def filtered (filter : Option (List Nat)) (supported : List Nat) : List Nat :=
  filter.elim supported fun f => supported.filter f.contains

/-- `NeedForGapsInfoNR`, for a message on SRB1 outside the MR-DC containers,
when gap reporting is configured and asked for or changed; the interruption
lists mirror the gap lists when interruption reporting is enabled. -/
@[req "REQ-38331-5.3.5.3-103" "REQ-38331-5.3.5.3-104" "REQ-38331-5.3.5.3-105"
  "REQ-38331-5.3.5.3-107"]
def gapInfo (c : Ctx) (m : Message) (d : Config) : List Item :=
  if c.path = .srb1 ∧ (d.reporting.needForGaps && (m.needForGaps.isSome || c.gapInfoChanged ||
      c.interruptionSetInMessage || (c.interruptionEnabled && c.interruptionChanged))) = true then
    let cells := c.servingCells.map fun x => (x, c.noGapCell x)
    let bands := (filtered c.bandFilter c.supportedBands).map fun b => (b, c.noGapBand b)
    [.intraFreqGap cells, .interFreqGap bands]
    ++ (if c.interruptionEnabled then
        [.intraFreqInterruption (cells.map fun x =>
            if x.2 then some (c.interruptsCell x.1) else none),
          .interFreqInterruption (bands.map fun x =>
            if x.2 then some (c.interruptsBand x.1) else none)]
      else [])
  else []

/-- An interruption indication is included exactly where the gap entry says that
no gap is needed, entry by entry in the same order. -/
@[req "REQ-38331-5.3.5.3-106" "REQ-38331-5.3.5.3-108"]
theorem interruption_mirrors_gaps (c : Ctx) (m : Message) (d : Config) :
    (∀ cells flags, .intraFreqGap cells ∈ gapInfo c m d →
      .intraFreqInterruption flags ∈ gapInfo c m d →
      flags.map (·.isSome) = cells.map (·.2)) ∧
    (∀ bands flags, .interFreqGap bands ∈ gapInfo c m d →
      .interFreqInterruption flags ∈ gapInfo c m d →
      flags.map (·.isSome) = bands.map (·.2)) := by
  constructor
  all_goals
    intro x flags h i
    unfold gapInfo at h i
    split at h
    · rename_i k
      rw [ite_eq_left k] at i
      cases e : c.interruptionEnabled
      · simp [e] at i
      · simp [e] at h i
        subst h i
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun a _ => ?_
        simp only [Function.comp]
        split <;> simp_all
    · simp at h

/-- The NCSG information for NR and E-UTRA bands, for a message on SRB1 outside
the MR-DC containers, when configured and asked for or changed. -/
@[req "REQ-38331-5.3.5.3-109" "REQ-38331-5.3.5.3-110"]
def ncsgInfo (c : Ctx) (m : Message) (d : Config) : List Item :=
  if c.path = .srb1 then
    (if d.reporting.needForNcsgNr && (m.needForNcsg.isSome || c.ncsgInfoChanged) then
      [.intraFreqNcsg (c.servingCells.map fun x => (x, c.ncsgCell x)),
        .interFreqNcsg ((filtered c.ncsgBandFilter c.supportedBands).map
          fun b => (b, c.ncsgBand b))]
    else [])
    ++ (if d.reporting.needForNcsgEutra &&
        (m.needForNcsgEutra.isSome || c.eutraNcsgInfoChanged) then
      [.eutraNcsg ((filtered c.eutraBandFilter c.supportedEutraBands).map
        fun b => (b, c.ncsgEutraBand b))]
    else [])
  else []

/-- After an MCG LTM cell switch capable UE's message on SRB1, the successful
handover report is announced once per serving cell. -/
@[req "REQ-38331-5.3.5.3-111"]
def ltmSuccessHo (c : Ctx) : List Item :=
  if c.path = .srb1 ∧ c.ltmHoReportSupported = true ∧ c.successHoAlreadySent = false then
    announce c c.successHo .successHoInfo
  else []

/-- The information reported only for a message received on SRB1 outside the
MR-DC containers. -/
def srb1Information (c : Ctx) (m : Message) (d : Config) : List Item :=
  gapInfo c m d ++ ncsgInfo c m d ++ ltmSuccessHo c

/-- Flight path information that the network does not have yet. -/
def flightPathNews (f : FlightPath) : Bool :=
  f.available && (f.neverProvided || f.newWaypoint || f.removedWaypoint ||
    f.movedBeyondThreshold || f.delayedBeyondThreshold)

@[req "REQ-38331-5.3.5.3-112" "REQ-38331-5.3.5.3-113"]
def laterAvailability (c : Ctx) : List Item :=
  opt (flightPathNews c.flightPath) .flightPathAvailable
  ++ opt c.appIdleUnsent .appReportAvailable

/-- The applied LTM candidate, with a new `sk-Counter` on SRB1 outside the
`nr-SCG`. -/
@[req "REQ-38331-5.3.5.3-114" "REQ-38331-5.3.5.3-115" "REQ-38331-5.3.5.3-116"]
def ltmAndLocation (c : Ctx) : List Item :=
  (match c.appliedLtm with
    | some id =>
      .appliedLtmCandidate id ::
        (if c.path = .srb1 then (c.newSkCounter.map .selectedSkCounter).toList else [])
    | none => [])
  ++ (match c.closestLocsToReport, c.referenceLocations with
    | some n, some l => [.closestLocations (l.take n)]
    | _, _ => [])

/-- One entry per serving cell concerned, with the status of each report and
set. -/
@[req "REQ-38331-5.3.5.3-117" "REQ-38331-5.3.5.3-118" "REQ-38331-5.3.5.3-119"]
def applicabilityEntries (a : CellApplicability) : List Item :=
  .applicabilityCell a.cell :: a.reports.map (fun r =>
      .reportApplicability a.cell r.1 r.2 (!r.2 && a.releaseReports.contains r.1))
    ++ a.sets.map (fun s => .setApplicability a.cell s.1 s.2 (!s.2 && a.releaseSets.contains s.1))

@[req "REQ-38331-5.3.5.3-120" "REQ-38331-5.3.5.3-121"]
theorem sets_reported (a : CellApplicability) (s : Nat × Bool) (h : s ∈ a.sets) :
    .setApplicability a.cell s.1 s.2 (!s.2 && a.releaseSets.contains s.1)
      ∈ applicabilityEntries a :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, h, rfl⟩))

/-- The content of `RRCReconfigurationComplete`. -/
def content (c : Ctx) (m : Message) (d : Config) : List Item :=
  mcgDc c m ++ scgDc c m ++ scgResponse c m ++ selectedPsCell c m ++ syncAvailability c m d
    ++ srb1Information c m d ++ laterAvailability c ++ ltmAndLocation c
    ++ c.applicability.flatMap applicabilityEntries
    ++ (if c.path = .srb3 then announce c c.successPsCell .successPsCellInfo else [])

/-- Availability of logged reports is only told after a reconfiguration with
sync of the MCG. -/
theorem no_log_without_sync (c : Ctx) (m : Message) (d : Config) (h : mcgSync m = false) :
    syncAvailability c m d = [] := by
  simp [syncAvailability, h]

/-! ## Submission and SCG state -/

inductive Route where
  | eutraMcgTransfer
  | eutraResumeComplete
  | eutraReconfigurationComplete
  | srb3
  /-- On SRB1 within `ULInformationTransferMRDC`. -/
  | srb1Embedded
  | srb1
  deriving Repr, DecidableEq

inductive Step where
  | submit (route : Route)
  | activateScg
  | activateScgWithoutSn
  | deactivateScg
  | randomAccess (onPsCell : Bool)
  /-- The successful PSCell change or addition report determination (5.7.10.7),
  once the random access of the reconfiguration with sync of the SCG succeeds. -/
  | determineSuccessPsCellAfterRa
  | releaseSuccessPsCellConfig
  /-- The successful handover report determination (5.7.10.6), once the random
  access of the MCG succeeds or lower layers report the LTM switch done. -/
  | determineSuccessHoAfterRaOrLtm
  | releaseSuccessHoConfig
  | releaseThresholdPercentageT304
  | releaseEutraConditional
  | taReportInitiation
  | resumeSuspended
  | procedureEnds
  deriving Repr, DecidableEq

def when_ (c : Bool) (l : List Step) : List Step := if c then l else []

/-- Deactivation of the SCG, releasing the successful PSCell configuration of
the source after a sync. -/
def deactivation (sync : Bool) : List Step :=
  .deactivateScg :: when_ sync [.releaseSuccessPsCellConfig] ++ [.procedureEnds]

/-- The SCG without `scg-State` in (NG)EN-DC. -/
@[req "REQ-38331-5.3.5.3-125" "REQ-38331-5.3.5.3-126" "REQ-38331-5.3.5.3-127"]
def activationEnDc (c : Ctx) (m : Message) : List Step :=
  match c.path, c.scgState with
  | .eutra _ _, false =>
    .activateScg ::
      if scgSync m then [.randomAccess true]
      else if c.scgWasDeactivated && c.scgNeedsRa then [.randomAccess false]
      else [.procedureEnds]
  | _, _ => []

/-- The SCG without `scg-State` for an `nr-SCG` received on SRB1 (NR-DC). -/
@[req "REQ-38331-5.3.5.3-136" "REQ-38331-5.3.5.3-137" "REQ-38331-5.3.5.3-138"
  "REQ-38331-5.3.5.3-139"]
def activationNrDc (c : Ctx) (m : Message) : List Step :=
  if c.path = .nrScg ∧ c.scgState = false then
    .activateScg ::
      if scgSync m then
        when_ (!(c.appliedLtm.isSome && c.ltmSkipsRa)) [.randomAccess true]
        ++ when_ c.successPsCellConfigured [.determineSuccessPsCellAfterRa]
      else if c.scgWasDeactivated && c.scgNeedsRa then [.randomAccess true]
      else [.procedureEnds]
  else []

/-- A reconfiguration with sync of the SCG over SRB3. -/
@[req "REQ-38331-5.3.5.3-143" "REQ-38331-5.3.5.3-144" "REQ-38331-5.3.5.3-145"]
def scgOverSrb3 (c : Ctx) (m : Message) : List Step :=
  if c.path = .srb3Transfer true ∧ c.scgState = false then
    if scgSync m then
      .randomAccess true :: when_ c.successPsCellConfigured [.determineSuccessPsCellAfterRa]
    else [.procedureEnds]
  else []

/-- Submission of the completion and the state of the SCG, by the path on which
the message arrived. -/
@[req "REQ-38331-5.3.5.3-122" "REQ-38331-5.3.5.3-123" "REQ-38331-5.3.5.3-124"]
def submission (c : Ctx) (m : Message) : List Step :=
  match c.path with
  | .eutra inResume cpc =>
    .submit (if cpc then .eutraMcgTransfer
      else if inResume then .eutraResumeComplete else .eutraReconfigurationComplete) ::
      if !c.scgState then activationEnDc c m else [.deactivateScg, .procedureEnds]
  | .eutraSrb3Transfer =>
    .submit .eutraReconfigurationComplete ::
      if !c.scgState then
        if scgSync m then [.randomAccess false] else [.procedureEnds]
      else [.deactivateScg, .procedureEnds]
  | .enDcSrb3 => [.submit .srb3]
  | .nrScg =>
    when_ ((c.appliedCond.isSome && c.condInNrScg) || (c.appliedLtm.isSome && c.ltmInNrScg))
      [.submit .srb1Embedded]
    ++ (if !c.scgState then activationNrDc c m else deactivation (scgSync m))
  | .srb3Transfer true =>
    if !c.scgState then scgOverSrb3 c m else deactivation (scgSync m)
  | .srb3Transfer false =>
    when_ (m.mrdc.isNone && c.scgState) [.deactivateScg] ++ [.submit .srb1]
  | .srb3 =>
    when_ (scgSync m && c.successPsCellConfigured) [.determineSuccessPsCellAfterRa] ++ [.submit .srb3]
  | .srb1 =>
    when_ (c.nrDc && m.mrdc.isNone)
      [if c.scgState then .deactivateScg else .activateScgWithoutSn]
    ++ when_ (mcgSync m && c.taReport) [.taReportInitiation]
    ++ [.submit .srb1]
    ++ when_ c.firstAfterReestablishment [.resumeSuspended]

/-- With `scg-State` in (NG)EN-DC the SCG is deactivated and the procedure
ends, for a message received from E-UTRA or over SRB3 within
`DLInformationTransferMRDC`. -/
@[req "REQ-38331-5.3.5.3-128" "REQ-38331-5.3.5.3-129" "REQ-38331-5.3.5.3-132"
  "REQ-38331-5.3.5.3-133"]
theorem deactivation_without_random_access (c : Ctx) (m : Message) (h : c.scgState = true) :
    (∀ inResume cpc, c.path = .eutra inResume cpc →
      (submission c m).tail = [.deactivateScg, .procedureEnds]) ∧
    (c.path = .eutraSrb3Transfer →
      (submission c m).tail = [.deactivateScg, .procedureEnds]) := by
  refine ⟨fun r k p => ?_, fun p => ?_⟩ <;> simp [submission, p, h]

/-- Over SRB3 in (NG)EN-DC: within `DLInformationTransferMRDC` the completion
goes in the E-UTRA message and, after a sync of the SCG without `scg-State`,
random access follows; otherwise it goes on SRB3. -/
@[req "REQ-38331-5.3.5.3-130" "REQ-38331-5.3.5.3-131" "REQ-38331-5.3.5.3-134"]
theorem en_dc_srb3 (c : Ctx) (m : Message) :
    (c.path = .eutraSrb3Transfer →
      (submission c m).head? = some (.submit .eutraReconfigurationComplete)) ∧
    (c.path = .eutraSrb3Transfer → c.scgState = false → scgSync m = true →
      (submission c m).tail = [.randomAccess false]) ∧
    (c.path = .enDcSrb3 → submission c m = [.submit .srb3]) := by
  refine ⟨fun p => ?_, fun p s y => ?_, fun p => ?_⟩
  · simp [submission, p]
  · simp [submission, p, s, y]
  · simp [submission, p]

/-- An `nr-SCG` received on SRB1: a conditional or LTM execution configured in
it submits on SRB1 within `ULInformationTransferMRDC`; with `scg-State` the SCG
is deactivated, the source PSCell configuration of the success report goes
after a sync, and the procedure ends. -/
@[req "REQ-38331-5.3.5.3-135" "REQ-38331-5.3.5.3-140" "REQ-38331-5.3.5.3-141"
  "REQ-38331-5.3.5.3-142"]
theorem nr_scg_execution (c : Ctx) (m : Message) (p : c.path = .nrScg) :
    ((c.appliedCond.isSome = true ∧ c.condInNrScg = true) ∨
        (c.appliedLtm.isSome = true ∧ c.ltmInNrScg = true) →
      (submission c m).head? = some (.submit .srb1Embedded)) ∧
    (c.scgState = true → .deactivateScg ∈ submission c m ∧
      (submission c m).getLast? = some .procedureEnds ∧
      (scgSync m = true → .releaseSuccessPsCellConfig ∈ submission c m)) := by
  refine ⟨fun h => ?_, fun s => ?_⟩
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [submission, p, a, b, when_]
  · have e : submission c m =
        when_ ((c.appliedCond.isSome && c.condInNrScg) || (c.appliedLtm.isSome && c.ltmInNrScg))
          [.submit .srb1Embedded] ++ deactivation (scgSync m) := by
      simp [submission, p, s]
    rw [e]
    refine ⟨by simp [deactivation], ?_, fun y => by simp [deactivation, y, when_]⟩
    rw [List.getLast?_append]
    cases scgSync m <;> rfl

@[req "REQ-38331-5.3.5.3-146" "REQ-38331-5.3.5.3-147" "REQ-38331-5.3.5.3-148"
  "REQ-38331-5.3.5.3-149"]
theorem srb3_transfer_deactivation (c : Ctx) (m : Message) :
    (c.path = .srb3Transfer true → c.scgState = true → submission c m = deactivation (scgSync m)) ∧
    (c.path = .srb3Transfer false → m.mrdc = none → c.scgState = true →
      submission c m = [.deactivateScg, .submit .srb1]) := by
  refine ⟨fun p s => ?_, fun p k s => ?_⟩
  · simp [submission, p, s]
  · simp [submission, p, k, s, when_]

@[req "REQ-38331-5.3.5.3-150" "REQ-38331-5.3.5.3-151" "REQ-38331-5.3.5.3-153"]
theorem srb3_submissions (c : Ctx) (m : Message) :
    (c.path = .srb3Transfer false → .submit .srb1 ∈ submission c m) ∧
    (c.path = .srb3 → .submit .srb3 ∈ submission c m ∧
      (scgSync m = true → c.successPsCellConfigured = true →
        .determineSuccessPsCellAfterRa ∈ submission c m)) := by
  refine ⟨fun p => by simp [submission, p], fun p => ⟨by simp [submission, p], fun y s => ?_⟩⟩
  simp [submission, p, y, s, when_]

@[req "REQ-38331-5.3.5.3-152"]
theorem srb3_reports_pscell (c : Ctx) (m : Message) (d : Config) (r : Stored)
    (p : c.path = .srb3) (h : c.successPsCell = some r) (n : r.here c.net = true) :
    .successPsCellInfo ∈ content c m d := by
  simp [content, p, announce, h, n, opt]

@[req "REQ-38331-5.3.5.3-154" "REQ-38331-5.3.5.3-155" "REQ-38331-5.3.5.3-156"
  "REQ-38331-5.3.5.3-157"]
theorem srb1_submission (c : Ctx) (m : Message) (p : c.path = .srb1) :
    .submit .srb1 ∈ submission c m ∧
    (c.nrDc = true → m.mrdc = none → c.scgState = true → .deactivateScg ∈ submission c m) ∧
    (c.nrDc = true → m.mrdc = none → c.scgState = false →
      .activateScgWithoutSn ∈ submission c m) ∧
    (mcgSync m = true → c.taReport = true → .taReportInitiation ∈ submission c m) := by
  refine ⟨by simp [submission, p], fun a b s => ?_, fun a b s => ?_, fun y t => ?_⟩
  · simp [submission, p, a, b, s, when_]
  · simp [submission, p, a, b, s, when_]
  · simp [submission, p, y, t, when_]

@[req "REQ-38331-5.3.5.3-158"]
theorem first_after_reestablishment (c : Ctx) (m : Message) (p : c.path = .srb1)
    (h : c.firstAfterReestablishment = true) :
    (submission c m).getLast? = some .resumeSuspended := by
  unfold submission
  rw [p, h]
  exact List.getLast?_concat

/-! ## The successful handover report (before the completion) -/

/-- With `successHO-Config` from the source PCell: the report is determined
unless the message comes from a conditional or LTM execution upon cell selection
while T311 ran, and also whenever it was not received while T316 ran; received
while T316 ran, the configurations are released. -/
@[req "REQ-38331-5.3.5.3-096" "REQ-38331-5.3.5.3-097" "REQ-38331-5.3.5.3-099"]
def successHandover (c : Ctx) (m : Message) : List Step :=
  if mcgSync m then
    when_ (c.successHoConfigured &&
      ((!m.condExecAfterSelection && !c.ltmAfterSelection) || !c.t316Running))
      [.determineSuccessHoAfterRaOrLtm]
    ++ when_ (c.successHoConfigured && c.t316Running)
      [.releaseSuccessHoConfig, .releaseThresholdPercentageT304]
    ++ [.releaseSuccessPsCellConfig]
  else []

/-! ## Conditional reconfiguration and measurement variables after sync -/

/-- Entry `k` takes the conditions that the applied entry stored for its
`condReconfigId`; in the MCG variable they are the SCG conditions. -/
def takeConditions (mcg : Bool) (conds : List (Nat × List Nat)) (k : Conditional.Entry) :
    Conditional.Entry :=
  match conds.find? (·.1 == k.id) with
  | some (_, ids) => if mcg then { k with scgMeasIds := ids } else { k with measIds := ids }
  | none => k

def updateConditions (mcg : Bool) (applied : Nat) (v : Conditional.Var) : Conditional.Var :=
  match v.entries.find? (fun e => e.id == applied && e.subsequent) with
  | some e => { v with entries := v.entries.map (takeConditions mcg e.execConds) }
  | none => v

/-- After a successful sync, a subsequent conditional reconfiguration that was
applied replaces the execution conditions of the entries it names. -/
@[req "REQ-38331-5.3.5.3-178" "REQ-38331-5.3.5.3-179"]
def storeSubsequentConditions (c : Ctx) (s : SyncSuccess) : Stage := fun d =>
  if s.mcg || s.scg then
    match c.appliedCond with
    | some (true, i) => ({ d with cond := updateConditions true i d.cond }, [])
    | some (false, i) => ({ d with scgCond := updateConditions false i d.scgCond }, [])
    | none => (d, [])
  else (d, [])

theorem takeConditions_id (mcg : Bool) (cs : List (Nat × List Nat)) (k : Conditional.Entry) :
    (takeConditions mcg cs k).id = k.id := by
  unfold takeConditions
  split
  · split <;> rfl
  · rfl

/-- No entry is added or removed by the new conditions. -/
theorem updateConditions_ids (mcg : Bool) (i : Nat) (v : Conditional.Var) :
    (updateConditions mcg i v).entries.map (·.id) = v.entries.map (·.id) := by
  unfold updateConditions
  split
  · rw [List.map_map]
    exact List.map_congr_left fun k _ => takeConditions_id _ _ _
  · rfl

def keepSubsequent (v : Conditional.Var) : Conditional.Var :=
  { v with entries := v.entries.filter (·.subsequent) }

theorem _root_.FiveGLean.TS38331.Conditional.IdsUnique.filter {v : Conditional.Var}
    (h : Conditional.IdsUnique v) : Conditional.IdsUnique (keepSubsequent v) :=
  h.sublist (List.Sublist.map _ List.filter_sublist)

/-- The measurement identities that the subsequent entries or the LTM execution
conditions still use. -/
def usedMeasIds (ltm : List Nat) (d : Config) : List Nat :=
  ((d.cond.entries ++ d.scgCond.entries).filter (·.subsequent)).flatMap
    (fun e => e.measIds ++ e.scgMeasIds) ++ ltm

def isCondReport (v : MeasCfg.VarMeas) (r : Nat) : Bool :=
  v.reports.any fun x => x.id == r && x.type == .condTrigger

/-- A report configuration that some used identity refers to. -/
def reportUsed (used : List Nat) (v : MeasCfg.VarMeas) (r : Nat) : Bool :=
  v.measIds.any fun m => m.report == r && used.contains m.id

/-- A measurement object that only conditional triggers refer to, none of them
used. -/
def objectOrphan (used : List Nat) (v : MeasCfg.VarMeas) (o : Nat) : Bool :=
  v.measIds.any (·.obj == o) &&
    v.measIds.all fun m => m.obj != o || (isCondReport v m.report && !used.contains m.id)

/-- Removal of what only served the conditional triggers: the identities, their
report configurations and their objects. -/
def pruneMeas (used : List Nat) (v : MeasCfg.VarMeas) : MeasCfg.VarMeas :=
  { v.dropWhere (fun m => isCondReport v m.report && !used.contains m.id) with
    reports := v.reports.filter fun r => !(r.type == .condTrigger && !reportUsed used v r.id)
    objects := v.objects.filter fun o => !objectOrphan used v o.id }

/-- Identities that are used, or not conditional, stay. -/
theorem used_and_ordinary_ids_kept (u : List Nat) (v : MeasCfg.VarMeas) (m : MeasCfg.MeasId)
    (h : m ∈ v.measIds) (k : isCondReport v m.report = false ∨ u.contains m.id = true)
    (unique : ∀ x ∈ v.measIds, x.id = m.id → x = m) : m ∈ (pruneMeas u v).measIds := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  have kept : m.id ∉ v.idsWhere (fun m => isCondReport v m.report && !u.contains m.id) := by
    intro hc
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hc
    obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
    have : x = m := unique x hx e
    subst this
    rcases k with k | k <;> simp_all
  simpa using kept

/-- After a successful sync of the MCG, or of the SCG with CPA, CPC or
subsequent CPAC configured, only the subsequent entries stay, and what served
the others goes. -/
@[req "REQ-38331-5.3.5.3-180" "REQ-38331-5.3.5.3-182" "REQ-38331-5.3.5.3-183"
  "REQ-38331-5.3.5.3-184"]
def cleanConditional (ltm : List Nat) (c : Ctx) (s : SyncSuccess) : Stage := fun d =>
  if s.mcg || (s.scg && c.cpaConfigured) then
    let used := usedMeasIds ltm d
    ({ d with
        cond := keepSubsequent d.cond
        scgCond := keepSubsequent d.scgCond
        meas := pruneMeas used d.meas
        scgMeas := pruneMeas used d.scgMeas }, [])
  else (d, [])

/-- After the same syncs, the E-UTRA `VarConditionalReconfiguration` of
TS 36.331 is emptied too. -/
@[req "REQ-38331-5.3.5.3-181"]
def eutraCleanup (c : Ctx) (s : SyncSuccess) : List Step :=
  when_ (s.mcg || (s.scg && c.cpaConfigured)) [.releaseEutraConditional]

/-- Without `retainLoggedMeasurements` the CSI log is discarded. -/
@[req "REQ-38331-5.3.5.3-102"]
def discardCsiLog (c : Ctx) (m : Message) : Stage := fun d =>
  if mcgSync m && !c.retainCsiLog then ({ d with csiLog := [] }, []) else (d, [])

/-! ## Messages to send again after a sync -/

structure Recent where
  /-- The UE still is configured to provide assistance information for the
  group and sent it during the last second, or since a conditional or LTM
  execution. -/
  assistanceMcg : Bool := false
  assistanceScg : Bool := false
  /-- The configured values of the prohibit timer and of the leave without
  response or wait timer of the concerned information, if they exist. -/
  prohibitValue : Option Nat := none
  leaveOrWaitValue : Option Nat := none
  sib12 : Bool := false
  sidelinkSentLastSecond : Bool := false
  sidelinkCapable : Bool := false
  sidelinkSentSinceConfigured : Bool := false
  reportPending : Bool := false
  reportSegmented : Bool := false
  segmentationAllowed : Bool := false
  /-- `reportingSRB`, if configured. -/
  reportingSrb : Option Nat := none
  srb4InTarget : Bool := false
  /-- The application layer measurement configurations: identity,
  `transmissionOfSessionStartStop` and whether the session status changed since
  the conditional reconfiguration was configured. -/
  sessions : List (Nat × Bool × Bool) := []
  targetMbs : Bool := false
  mbsSentLastSecond : Bool := false
  mbsSentSinceReception : Bool := false
  deriving Repr, DecidableEq

inductive Resend where
  /-- `UEAssistanceInformation` for a cell group. -/
  | assistance (scg : Bool)
  | prohibitTimer (scg : Bool) (value : Nat)
  | leaveOrWaitTimer (scg : Bool) (value : Nat)
  | sidelinkInformation
  | appSegments (srb : Nat)
  | discardAppSegments
  | appReport (srb : Nat)
  | appSessionStatus (id : Nat)
  | mbsInterest
  deriving Repr, DecidableEq

def assistanceFor (scg sync recent : Bool) (prohibit leaveOrWait : Option Nat) : List Resend :=
  if sync && recent then
    .assistance scg :: (prohibit.map (.prohibitTimer scg)).toList
      ++ (leaveOrWait.map (.leaveOrWaitTimer scg)).toList
  else []

@[req "REQ-38331-5.3.5.3-185" "REQ-38331-5.3.5.3-186" "REQ-38331-5.3.5.3-187"]
def resendAssistance (s : SyncSuccess) (r : Recent) : List Resend :=
  assistanceFor false s.mcg r.assistanceMcg r.prohibitValue r.leaveOrWaitValue
  ++ assistanceFor true s.scg r.assistanceScg r.prohibitValue r.leaveOrWaitValue

@[req "REQ-38331-5.3.5.3-188"]
def resendSidelink (c : Ctx) (s : SyncSuccess) (r : Recent) : List Resend :=
  if r.sib12 && ((s.mcg && r.sidelinkSentLastSecond) ||
      ((s.mcg || s.scg) && c.appliedCond.isSome && r.sidelinkCapable &&
        r.sidelinkSentSinceConfigured)) then [.sidelinkInformation]
  else []

/-- An unacknowledged application layer report is submitted again on the
reporting SRB, SRB4 if none is configured; segments are discarded if
segmentation is no longer allowed. -/
@[req "REQ-38331-5.3.5.3-189" "REQ-38331-5.3.5.3-190" "REQ-38331-5.3.5.3-191"]
def resendReport (s : SyncSuccess) (r : Recent) : List Resend :=
  if (s.mcg || s.scg) && r.reportPending then
    let srb := r.reportingSrb.getD 4
    [if r.reportSegmented then
      (if r.segmentationAllowed then .appSegments srb else .discardAppSegments)
    else .appReport srb]
  else []

@[req "REQ-38331-5.3.5.3-192" "REQ-38331-5.3.5.3-193"]
def resendSessionAndMbs (c : Ctx) (s : SyncSuccess) (r : Recent) : List Resend :=
  (if s.mcg && r.srb4InTarget && c.appliedCond.isSome then
    (r.sessions.filter fun x => x.2.1 && x.2.2).map fun x => .appSessionStatus x.1
  else [])
  ++ (if s.mcg && r.targetMbs &&
      (r.mbsSentLastSecond || (c.appliedCond.isSome && r.mbsSentSinceReception)) then
      [.mbsInterest]
    else [])

def resends (c : Ctx) (s : SyncSuccess) (r : Recent) : List Resend :=
  resendAssistance s r ++ resendSidelink c s r ++ resendReport s r ++ resendSessionAndMbs c s r

theorem nothing_resent_without_sync (c : Ctx) (s : SyncSuccess) (r : Recent)
    (a : s.mcg = false) (b : s.scg = false) : resends c s r = [] := by
  simp [resends, resendAssistance, assistanceFor, resendSidelink, resendReport,
    resendSessionAndMbs, a, b]

/-! ## The completion as a whole -/

inductive Out where
  | item (i : Item)
  | step (s : Step)
  | resend (r : Resend)
  deriving Repr, DecidableEq

/-- The inputs of the completion. -/
structure Env where
  ctx : Ctx := {}
  recent : Recent := {}
  /-- The `measId`s of the LTM execution conditions. -/
  ltmMeasIds : List Nat := []

/-- The completion after the configuration `d` was applied: the content, the
successful handover report and the submission. -/
def run (e : Env) (m : Message) (d : Config) : Config × List Out :=
  let outs := (content e.ctx m d).map .item
    ++ (successHandover e.ctx m).map .step
    ++ (submission e.ctx m).map .step
  let x := discardCsiLog e.ctx m d
  let y : Config := if e.ctx.path = .srb1 ∧ e.ctx.firstAfterReestablishment = true then
      { x.1 with suspended := {} } else x.1
  (y, outs)

/-! ## After success -/

/-- What the UE does with the conditional reconfiguration and measurement
variables, and which messages it sends again, once a reconfiguration with sync
succeeds. -/
def afterSuccess (e : Env) (s : SyncSuccess) (d : Config) : Config × List Out :=
  let x := (Stage.then (storeSubsequentConditions e.ctx s)
    (cleanConditional e.ltmMeasIds e.ctx s)) d
  (x.1, (eutraCleanup e.ctx s).map .step ++ (resends e.ctx s e.recent).map .resend)

/-- With `sl-IndirectPathAddChange`, T421 stops when the completion is
acknowledged on the indirect path, or without split SRB1 duplication on the
sidelink completion of the target relay. -/
@[req "REQ-38331-5.3.5.3-159" "REQ-38331-5.3.5.3-160"]
def stopsT421 (indirectAddChange splitWithDuplication ackOnIndirect sidelinkComplete : Bool) :
    Bool :=
  indirectAddChange && if splitWithDuplication then ackOnIndirect else sidelinkComplete

structure Success where
  /-- The successful reconfiguration with sync is of the SCG. -/
  scg : Bool := false
  rachLessOrLtm : Bool := false
  pathSwitch : Bool := false
  keepIndirect : Bool := false
  rachLessGrant : Bool := false
  /-- The SFN of the target SpCell has been acquired. -/
  sfnAcquired : Bool := false
  deriving Repr, DecidableEq

inductive Done where
  | stopT304 (scg : Bool)
  | stopTimer (name : String)
  | release (what : String)
  | resetSourceMac
  | apply (what : String)
  deriving Repr, DecidableEq

/-- T304 of the cell group stops, and after a RACH-less handover or LTM switch
the dedicated resources go. -/
@[req "REQ-38331-5.3.5.3-161" "REQ-38331-5.3.5.3-162" "REQ-38331-5.3.5.3-163"
  "REQ-38331-5.3.5.3-164"]
def timersAndPreambles (s : Success) : List Done :=
  .stopT304 s.scg ::
    if s.rachLessOrLtm then
      [.release "dedicated preambles", .release "msgA PUSCH resources",
        .release "LTM scheduling request"]
    else []

/-- A path switch releases the source side: all radio resources, or only those
of the direct path when the indirect one is maintained. -/
@[req "REQ-38331-5.3.5.3-165" "REQ-38331-5.3.5.3-166" "REQ-38331-5.3.5.3-168"]
def pathSwitchRelease (s : Success) : List Done :=
  if s.pathSwitch then
    if s.keepIndirect then
      [.release "direct path radio resources, RLC entities and MAC configuration",
        .resetSourceMac]
    else
      [.stopTimer "T420",
        .release "all source radio resources, RLC entities and MAC configuration",
        .resetSourceMac]
  else []

@[req "REQ-38331-5.3.5.3-170" "REQ-38331-5.3.5.3-171" "REQ-38331-5.3.5.3-172"]
def sourceAndTiming (s : Success) : List Done :=
  (if s.rachLessGrant then [.release "RACH-less uplink grant"] else [])
    ++ [.stopTimer "T310 of the source SpCell",
      .apply "CSI, SR and SRS parts not needing the target SFN"]

/-- The rest waits for the SFN of the target SpCell. -/
@[req "REQ-38331-5.3.5.3-173"]
def sfnDependent (s : Success) : List Done :=
  if s.sfnAcquired then
    [.apply "measurement and radio resource configuration needing the target SFN"]
  else []

/-- What follows a successful random access or LTM switch, in order. -/
def successActions (s : Success) : List Done :=
  timersAndPreambles s ++ pathSwitchRelease s ++ sourceAndTiming s ++ sfnDependent s

/-- T304 is stopped first and nothing needing the target SFN is applied before
it is acquired. -/
theorem success_order (s : Success) :
    (successActions s).head? = some (.stopT304 s.scg) ∧
      (s.sfnAcquired = false → sfnDependent s = []) := by
  refine ⟨rfl, fun h => by simp [sfnDependent, h]⟩

/-- With or without the indirect path kept, the source MAC is reset. -/
@[req "REQ-38331-5.3.5.3-167" "REQ-38331-5.3.5.3-169"]
theorem source_mac_reset_on_path_switch (s : Success) (h : s.pathSwitch = true) :
    Done.resetSourceMac ∈ pathSwitchRelease s := by
  unfold pathSwitchRelease
  cases k : s.keepIndirect <;> simp [h]

structure Mcg where
  /-- The reconfiguration with sync is of the MCG. -/
  sync : Bool := false
  t390 : Bool := false
  t350 : Bool := false
  dedicatedSib1 : Bool := false
  searchSpaceSib1 : Bool := false
  deriving Repr, DecidableEq

/-- After an MCG reconfiguration with sync, T390 stops for all access
categories and the barring actions follow, T350 stops, and SIB1 of the target
is acquired when it was not given and can be read. -/
@[req "REQ-38331-5.3.5.3-174" "REQ-38331-5.3.5.3-175" "REQ-38331-5.3.5.3-176"
  "REQ-38331-5.3.5.3-177"]
def mcgSyncDone (m : Mcg) : List Done :=
  if m.sync then
    (if m.t390 then [.stopTimer "T390 for all access categories", .apply "5.3.14.4"] else [])
    ++ (if m.t350 then [.stopTimer "T350"] else [])
    ++ (if !m.dedicatedSib1 && m.searchSpaceSib1 then [.apply "acquire SIB1"] else [])
  else []

/-! ## The configuration stays consistent -/

theorem pruneMeas_wf (used : List Nat) (v : MeasCfg.VarMeas) (h : v.Wf) :
    (pruneMeas used v).Wf := by
  have base := MeasCfg.wf_dropWhere v (fun m => isCondReport v m.report && !used.contains m.id) h
  refine ⟨fun m hm => ?_, fun m hm => ?_, base.entry, base.timer⟩
  all_goals
    obtain ⟨hm', hp⟩ := MeasCfg.mem_dropWhere v
      (fun m => isCondReport v m.report && !used.contains m.id) m hm
  · obtain ⟨o, ho, hoe⟩ := h.obj m hm'
    refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, hoe⟩
    rw [Bool.not_eq_true']
    unfold objectOrphan
    rw [Bool.and_eq_false_iff]
    refine Or.inr (List.all_eq_false.mpr ⟨m, hm', ?_⟩)
    simp only [hoe, bne_self_eq_false, Bool.false_or, hp]
    exact Bool.false_ne_true
  · obtain ⟨r, hr, hre⟩ := h.report m hm'
    refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hre⟩
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    cases k : r.type == .condTrigger
    · exact Or.inl rfl
    · refine Or.inr ?_
      have cond : isCondReport v m.report = true :=
        List.any_eq_true.mpr ⟨r, hr, by simp [hre, k]⟩
      have kept : used.contains m.id = true := by
        simpa [cond] using hp
      have : reportUsed used v r.id = true :=
        List.any_eq_true.mpr ⟨m, hm', by rw [hre, kept, beq_self_eq_true, Bool.and_self]⟩
      simp [this]

theorem updateConditions_unique (mcg : Bool) (i : Nat) (v : Conditional.Var)
    (h : Conditional.IdsUnique v) : Conditional.IdsUnique (updateConditions mcg i v) := by
  unfold Conditional.IdsUnique
  rw [updateConditions_ids]
  exact h

/-- The completion keeps the configuration well formed. -/
theorem run_wellFormed (e : Env) (m : Message) (d : Config) (h : WellFormed d) :
    WellFormed (run e m d).1 := by
  have csi : Preserves (discardCsiLog e.ctx m) := by
    intro x hx
    unfold discardCsiLog
    split
    · exact { hx with }
    · exact hx
  have all := csi _ h
  unfold run
  dsimp only
  split
  · exact { all with }
  · exact all

/-- So does what follows a successful sync. -/
theorem afterSuccess_wellFormed (e : Env) (s : SyncSuccess) (d : Config) (h : WellFormed d) :
    WellFormed (afterSuccess e s d).1 := by
  have conds : Preserves (storeSubsequentConditions e.ctx s) := by
    intro x hx
    unfold storeSubsequentConditions
    split
    · split
      · exact { hx with cond := updateConditions_unique _ _ _ hx.cond }
      · exact { hx with scgCond := updateConditions_unique _ _ _ hx.scgCond }
      · exact hx
    · exact hx
  have clean : Preserves (cleanConditional e.ltmMeasIds e.ctx s) := by
    intro x hx
    unfold cleanConditional
    split
    · exact { hx with
        meas := pruneMeas_wf _ _ hx.meas
        scgMeas := pruneMeas_wf _ _ hx.scgMeas
        cond := Conditional.IdsUnique.filter hx.cond
        scgCond := Conditional.IdsUnique.filter hx.scgCond }
    · exact hx
  exact clean _ (conds _ h)

/-! ## Examples -/

private def execution : Ctx := { path := .nrScg, appliedCond := some (true, 2), condInNrScg := true }

#guard submission execution {} =
  [.submit .srb1Embedded, .activateScg, .procedureEnds]
#guard submission { scgState := true, nrDc := true } {} = [.deactivateScg, .submit .srb1]
#guard gapInfo { servingCells := [1] } { needForGaps := some .setup }
    { reporting := { needForGaps := true } } =
  [.intraFreqGap [(1, false)], .interFreqGap []]

end FiveGLean.TS38331.Completion
