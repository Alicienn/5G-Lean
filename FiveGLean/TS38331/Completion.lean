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
  `RRCConnectionResume`, and whether CPC was configured from E-UTRA. -/
  | eutra (inResume cpcFromEutra : Bool)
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

structure DcRequest where
  single : Bool := false
  twoCarrier : Bool := false
  moreCarrier : Bool := false
  sul : Bool := false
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
  flightPath : FlightPath := {}
  appIdleUnsent : Bool := false
  closestLocations : Option (List Nat) := none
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

/-! ## The content of the message -/

inductive Item where
  | txDc (scg : Bool)
  | txDcSul (scg : Bool)
  | txDcTwo (scg : Bool)
  | txDcMore (scg : Bool)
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
  | intraFreqInterruption (entries : List Bool)
  | interFreqInterruption (entries : List Bool)
  | intraFreqNcsg (cells : List Nat)
  | interFreqNcsg (bands : List Nat)
  | eutraNcsg (bands : List Nat)
  | flightPathAvailable
  | appReportAvailable
  | appliedLtmCandidate (id : Nat)
  | closestLocations (refs : List Nat)
  | applicabilityCell (cell : Nat)
  | reportApplicability (cell report : Nat) (applicable : Bool)
  | setApplicability (cell set : Nat) (applicable : Bool)
  deriving Repr, DecidableEq

def opt (c : Bool) (i : Item) : List Item := if c then [i] else []

/-- The uplink DC locations that a cell group asks for. -/
def dcLocations (scg : Bool) (r : DcRequest) : List Item :=
  opt r.single (.txDc scg) ++ opt (r.single && r.sul) (.txDcSul scg)
    ++ opt r.twoCarrier (.txDcTwo scg) ++ opt r.moreCarrier (.txDcMore scg)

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

@[req "REQ-38331-5.3.5.3-089" "REQ-38331-5.3.5.3-090" "REQ-38331-5.3.5.3-091"]
def loggedAvailability (c : Ctx) : List Item :=
  match c.logged with
  | some l =>
    if l.net.here c.net then
      .logMeas :: opt l.bluetooth .logMeasBluetooth ++ opt l.wlan .logMeasWlan
    else []
  | none => []

/-- `sigLogMeasConfigAvailable`: true while T330 runs, false afterwards if
something was logged. -/
@[req "REQ-38331-5.3.5.3-092" "REQ-38331-5.3.5.3-093"]
def sigLogAvailability (c : Ctx) : List Item :=
  if c.sigLoggedType then
    if c.t330Running then [.sigLogConfig true] else opt c.loggedAny (.sigLogConfig false)
  else []

def announce (c : Ctx) (r : Option Stored) (i : Item) : List Item :=
  opt (r.any (·.here c.net)) i

@[req "REQ-38331-5.3.5.3-094" "REQ-38331-5.3.5.3-095"]
def failureAvailability (c : Ctx) : List Item :=
  announce c c.connEstFail .connEstFailInfo
  ++ opt (c.rlf.any (·.here c.net) || c.rlfEutra.any (·.here c.net)) .rlfInfo

/-- The availability indications of a reconfiguration with sync of the MCG. -/
@[req "REQ-38331-5.3.5.3-098" "REQ-38331-5.3.5.3-100" "REQ-38331-5.3.5.3-101"]
def syncAvailability (c : Ctx) (m : Message) (d : Config) : List Item :=
  if mcgSync m then
    loggedAvailability c ++ sigLogAvailability c ++ failureAvailability c
    ++ announce c c.successHo .successHoInfo
    ++ announce c c.successPsCell .successPsCellInfo
    ++ opt (c.retainCsiLog && !d.csiLog.isEmpty) .csiLogMeas
  else []

def filtered (filter : Option (List Nat)) (supported : List Nat) : List Nat :=
  filter.elim supported fun f => supported.filter f.contains

/-- `NeedForGapsInfoNR`, when gap reporting is configured and asked for or
changed; the interruption lists mirror the gap lists when interruption
reporting is enabled. -/
@[req "REQ-38331-5.3.5.3-103" "REQ-38331-5.3.5.3-104" "REQ-38331-5.3.5.3-105"
  "REQ-38331-5.3.5.3-107"]
def gapInfo (c : Ctx) (m : Message) (d : Config) : List Item :=
  if d.reporting.needForGaps && (m.needForGaps.isSome || c.gapInfoChanged ||
      c.interruptionSetInMessage || (c.interruptionEnabled && c.interruptionChanged)) then
    let cells := c.servingCells.map fun x => (x, c.noGapCell x)
    let bands := (filtered c.bandFilter c.supportedBands).map fun b => (b, c.noGapBand b)
    [.intraFreqGap cells, .interFreqGap bands]
    ++ (if c.interruptionEnabled then
        [.intraFreqInterruption (cells.map (·.2)), .interFreqInterruption (bands.map (·.2))]
      else [])
  else []

/-- An interruption indication is set exactly where the gap entry says that no
gap is needed: the interruption list is the list of those flags. -/
@[req "REQ-38331-5.3.5.3-106" "REQ-38331-5.3.5.3-108"]
theorem interruption_mirrors_gaps (c : Ctx) (m : Message) (d : Config)
    (cells : List (Nat × Bool)) (flags : List Bool) (e : c.interruptionEnabled = true)
    (h : .intraFreqGap cells ∈ gapInfo c m d)
    (i : .intraFreqInterruption flags ∈ gapInfo c m d) : flags = cells.map (·.2) := by
  unfold gapInfo at h i
  split at h
  · rename_i k
    rw [ite_eq_left k] at i
    simp [e] at h i
    subst h
    simpa using i
  · simp at h

@[req "REQ-38331-5.3.5.3-109" "REQ-38331-5.3.5.3-110"]
def ncsgInfo (c : Ctx) (m : Message) (d : Config) : List Item :=
  (if d.reporting.needForNcsgNr && (m.needForNcsg.isSome || c.ncsgInfoChanged) then
    [.intraFreqNcsg c.servingCells, .interFreqNcsg (filtered c.ncsgBandFilter c.supportedBands)]
  else [])
  ++ (if d.reporting.needForNcsgEutra &&
      (m.needForNcsgEutra.isSome || c.eutraNcsgInfoChanged) then
    [.eutraNcsg (filtered c.eutraBandFilter c.supportedEutraBands)]
  else [])

@[req "REQ-38331-5.3.5.3-111"]
def ltmSuccessHo (c : Ctx) : List Item :=
  if c.ltmHoReportSupported && !c.successHoAlreadySent then
    announce c c.successHo .successHoInfo
  else []

/-- The information reported only for a message received on SRB1 outside the
MR-DC containers. -/
def srb1Information (c : Ctx) (m : Message) (d : Config) : List Item :=
  if c.path = .srb1 then gapInfo c m d ++ ncsgInfo c m d ++ ltmSuccessHo c else []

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
  ++ (c.closestLocations.map .closestLocations).toList

/-- One entry per serving cell concerned, with the status of each report and
set. -/
@[req "REQ-38331-5.3.5.3-117" "REQ-38331-5.3.5.3-118" "REQ-38331-5.3.5.3-119"]
def applicabilityEntries (a : CellApplicability) : List Item :=
  .applicabilityCell a.cell :: a.reports.map (fun r => .reportApplicability a.cell r.1 r.2)
    ++ a.sets.map (fun s => .setApplicability a.cell s.1 s.2)

@[req "REQ-38331-5.3.5.3-120" "REQ-38331-5.3.5.3-121"]
theorem sets_reported (a : CellApplicability) (s : Nat × Bool) (h : s ∈ a.sets) :
    .setApplicability a.cell s.1 s.2 ∈ applicabilityEntries a :=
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
  | determineSuccessPsCell
  | releaseSuccessPsCellConfig
  | determineSuccessHo
  | releaseSuccessHoConfig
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
@[req "REQ-38331-5.3.5.3-125" "REQ-38331-5.3.5.3-126" "REQ-38331-5.3.5.3-127"
  "REQ-38331-5.3.5.3-129"]
def activationEnDc (c : Ctx) (m : Message) : List Step :=
  .activateScg ::
    if scgSync m then [.randomAccess true]
    else if c.scgWasDeactivated && c.scgNeedsRa then [.randomAccess false]
    else [.procedureEnds]

/-- The SCG without `scg-State` for an `nr-SCG` received on SRB1 (NR-DC). -/
@[req "REQ-38331-5.3.5.3-136" "REQ-38331-5.3.5.3-137" "REQ-38331-5.3.5.3-138"
  "REQ-38331-5.3.5.3-139"]
def activationNrDc (c : Ctx) (m : Message) : List Step :=
  .activateScg ::
    if scgSync m then
      when_ (!(c.appliedLtm.isSome && c.ltmSkipsRa)) [.randomAccess true]
      ++ when_ c.successPsCellConfigured [.determineSuccessPsCell]
    else if c.scgWasDeactivated && c.scgNeedsRa then [.randomAccess true]
    else [.procedureEnds]

/-- A reconfiguration with sync of the SCG over SRB3. -/
@[req "REQ-38331-5.3.5.3-143" "REQ-38331-5.3.5.3-144" "REQ-38331-5.3.5.3-145"]
def scgOverSrb3 (c : Ctx) (m : Message) : List Step :=
  if scgSync m then
    .randomAccess true :: when_ c.successPsCellConfigured [.determineSuccessPsCell]
  else [.procedureEnds]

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
    when_ (scgSync m && c.successPsCellConfigured) [.determineSuccessPsCell] ++ [.submit .srb3]
  | .srb1 =>
    when_ (c.nrDc && m.mrdc.isNone)
      [if c.scgState then .deactivateScg else .activateScgWithoutSn]
    ++ when_ (mcgSync m && c.taReport) [.taReportInitiation]
    ++ [.submit .srb1]
    ++ when_ c.firstAfterReestablishment [.resumeSuspended]

@[req "REQ-38331-5.3.5.3-128" "REQ-38331-5.3.5.3-132" "REQ-38331-5.3.5.3-133"]
theorem deactivation_without_random_access (c : Ctx) (m : Message) (h : c.scgState = true)
    (p : c.path = .eutraSrb3Transfer) :
    submission c m =
      [.submit .eutraReconfigurationComplete, .deactivateScg, .procedureEnds] := by
  simp [submission, p, h]

@[req "REQ-38331-5.3.5.3-130" "REQ-38331-5.3.5.3-131" "REQ-38331-5.3.5.3-134"]
theorem en_dc_srb3 (c : Ctx) (m : Message) :
    (c.path = .eutraSrb3Transfer → c.scgState = false → scgSync m = true →
      submission c m = [.submit .eutraReconfigurationComplete, .randomAccess false]) ∧
    (c.path = .enDcSrb3 → submission c m = [.submit .srb3]) := by
  refine ⟨fun p s y => ?_, fun p => ?_⟩
  · simp [submission, p, s, y]
  · simp [submission, p]

@[req "REQ-38331-5.3.5.3-135" "REQ-38331-5.3.5.3-140" "REQ-38331-5.3.5.3-141"
  "REQ-38331-5.3.5.3-142"]
theorem nr_scg_execution (c : Ctx) (m : Message) (p : c.path = .nrScg) :
    (c.appliedCond.isSome = true → c.condInNrScg = true →
      .submit .srb1Embedded ∈ submission c m) ∧
    (c.scgState = true → scgSync m = true →
      .releaseSuccessPsCellConfig ∈ submission c m ∧ .procedureEnds ∈ submission c m) := by
  refine ⟨fun a b => ?_, fun s y => ?_⟩
  · simp [submission, p, a, b, when_]
  · simp [submission, p, s, y, when_, deactivation]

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
        .determineSuccessPsCell ∈ submission c m)) := by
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

/-- The report is determined after random access, unless T316 was running, when
the configuration is released instead; a cell selection execution while T311
ran determines none. -/
@[req "REQ-38331-5.3.5.3-096" "REQ-38331-5.3.5.3-097" "REQ-38331-5.3.5.3-099"]
def successHandover (c : Ctx) (m : Message) : List Step :=
  if mcgSync m then
    when_ (c.successHoConfigured && !m.condExecAfterSelection)
      [if c.t316Running then .releaseSuccessHoConfig else .determineSuccessHo]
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

/-- A subsequent conditional reconfiguration replaces the execution conditions
of the entries it names. -/
@[req "REQ-38331-5.3.5.3-178" "REQ-38331-5.3.5.3-179"]
def storeSubsequentConditions (c : Ctx) : Stage := fun d =>
  match c.appliedCond with
  | some (true, i) => ({ d with cond := updateConditions true i d.cond }, [])
  | some (false, i) => ({ d with scgCond := updateConditions false i d.scgCond }, [])
  | none => (d, [])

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
@[req "REQ-38331-5.3.5.3-182" "REQ-38331-5.3.5.3-183" "REQ-38331-5.3.5.3-184"]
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

/-- After a sync of the MCG, or of the SCG with CPA, CPC or subsequent CPAC
configured, only the subsequent entries stay, and what served the others
goes. -/
@[req "REQ-38331-5.3.5.3-180" "REQ-38331-5.3.5.3-181"]
def cleanConditional (ltm : List Nat) (c : Ctx) (m : Message) : Stage := fun d =>
  if mcgSync m || (scgSync m && c.cpaConfigured) then
    let used := usedMeasIds ltm d
    ({ d with
        cond := keepSubsequent d.cond
        scgCond := keepSubsequent d.scgCond
        meas := pruneMeas used d.meas
        scgMeas := pruneMeas used d.scgMeas }, [])
  else (d, [])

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
  sib12 : Bool := false
  sidelinkSentLastSecond : Bool := false
  sidelinkCapable : Bool := false
  sidelinkSentSinceConfigured : Bool := false
  reportPending : Bool := false
  reportSegmented : Bool := false
  segmentationAllowed : Bool := false
  srb4InTarget : Bool := false
  sessionStatusChanged : Bool := false
  transmissionOfStartStop : Bool := false
  targetMbs : Bool := false
  mbsSentLastSecond : Bool := false
  mbsSentSinceReception : Bool := false
  deriving Repr, DecidableEq

inductive Resend where
  /-- `UEAssistanceInformation` for a cell group, restarting its prohibit,
  leave and wait timers. -/
  | assistance (scg : Bool)
  | prohibitTimer (scg : Bool)
  | leaveOrWaitTimer (scg : Bool)
  | sidelinkInformation
  | appSegments
  | discardAppSegments
  | appReport
  | appSessionStatus
  | mbsInterest
  deriving Repr, DecidableEq

def assistanceFor (scg sync recent : Bool) : List Resend :=
  if sync && recent then [.assistance scg, .prohibitTimer scg, .leaveOrWaitTimer scg] else []

@[req "REQ-38331-5.3.5.3-185" "REQ-38331-5.3.5.3-186" "REQ-38331-5.3.5.3-187"]
def resendAssistance (m : Message) (r : Recent) : List Resend :=
  assistanceFor false (mcgSync m) r.assistanceMcg
  ++ assistanceFor true (scgSync m) r.assistanceScg

@[req "REQ-38331-5.3.5.3-188"]
def resendSidelink (c : Ctx) (m : Message) (r : Recent) : List Resend :=
  if r.sib12 && ((mcgSync m && r.sidelinkSentLastSecond) ||
      ((mcgSync m || scgSync m) && c.appliedCond.isSome && r.sidelinkCapable &&
        r.sidelinkSentSinceConfigured)) then [.sidelinkInformation]
  else []

/-- An unacknowledged application layer report is submitted again; segments are
discarded if segmentation is no longer allowed. -/
@[req "REQ-38331-5.3.5.3-189" "REQ-38331-5.3.5.3-190" "REQ-38331-5.3.5.3-191"]
def resendReport (m : Message) (r : Recent) : List Resend :=
  if (mcgSync m || scgSync m) && r.reportPending then
    [if r.reportSegmented then
      (if r.segmentationAllowed then .appSegments else .discardAppSegments)
    else .appReport]
  else []

@[req "REQ-38331-5.3.5.3-192" "REQ-38331-5.3.5.3-193"]
def resendSessionAndMbs (c : Ctx) (m : Message) (r : Recent) : List Resend :=
  (if mcgSync m && r.srb4InTarget && c.appliedCond.isSome && r.transmissionOfStartStop &&
      r.sessionStatusChanged then [.appSessionStatus] else [])
  ++ (if mcgSync m && r.targetMbs &&
      (r.mbsSentLastSecond || (c.appliedCond.isSome && r.mbsSentSinceReception)) then
      [.mbsInterest]
    else [])

def resends (c : Ctx) (m : Message) (r : Recent) : List Resend :=
  resendAssistance m r ++ resendSidelink c m r ++ resendReport m r ++ resendSessionAndMbs c m r

theorem nothing_resent_without_sync (c : Ctx) (m : Message) (r : Recent)
    (a : mcgSync m = false) (b : scgSync m = false) : resends c m r = [] := by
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
successful handover report, the submission, and then the variables. -/
def run (e : Env) (m : Message) (d : Config) : Config × List Out :=
  let outs := (content e.ctx m d).map .item
    ++ (successHandover e.ctx m).map .step
    ++ (submission e.ctx m).map .step
    ++ (resends e.ctx m e.recent).map .resend
  let x := (Stage.then (discardCsiLog e.ctx m) <|
    Stage.then (storeSubsequentConditions e.ctx) (cleanConditional e.ltmMeasIds e.ctx m)) d
  let y : Config := if e.ctx.path = .srb1 ∧ e.ctx.firstAfterReestablishment = true then
      { x.1 with suspended := {} } else x.1
  (y, outs)

/-! ## After success -/

/-- The path switch timer T421 stops when the completion is acknowledged on
the indirect path, or on the sidelink completion without duplication. -/
@[req "REQ-38331-5.3.5.3-159" "REQ-38331-5.3.5.3-160"]
def stopsT421 (splitWithDuplication ackOnIndirect sidelinkComplete : Bool) : Bool :=
  if splitWithDuplication then ackOnIndirect else sidelinkComplete

structure Success where
  rachLessOrLtm : Bool := false
  pathSwitch : Bool := false
  keepIndirect : Bool := false
  rachLessGrant : Bool := false
  deriving Repr, DecidableEq

inductive Done where
  | stopTimer (name : String)
  | release (what : String)
  | resetSourceMac
  | apply (what : String)
  deriving Repr, DecidableEq

/-- T304 stops, and after a RACH-less handover or LTM switch the dedicated
resources go. -/
@[req "REQ-38331-5.3.5.3-161" "REQ-38331-5.3.5.3-162" "REQ-38331-5.3.5.3-163"
  "REQ-38331-5.3.5.3-164"]
def timersAndPreambles (s : Success) : List Done :=
  .stopTimer "T304" ::
    if s.rachLessOrLtm then
      [.release "dedicated preambles", .release "msgA PUSCH resources",
        .release "LTM scheduling request"]
    else []

/-- A path switch releases the source side: everything, or only the direct
path when the indirect one is kept. -/
@[req "REQ-38331-5.3.5.3-165" "REQ-38331-5.3.5.3-166" "REQ-38331-5.3.5.3-168"]
def pathSwitchRelease (s : Success) : List Done :=
  if s.pathSwitch then
    if s.keepIndirect then [.release "direct path radio resources", .resetSourceMac]
    else [.stopTimer "T420", .release "all source radio resources", .resetSourceMac]
  else []

@[req "REQ-38331-5.3.5.3-170" "REQ-38331-5.3.5.3-171" "REQ-38331-5.3.5.3-172"]
def sourceAndTiming (s : Success) : List Done :=
  (if s.rachLessGrant then [.release "RACH-less uplink grant"] else [])
    ++ [.stopTimer "T310", .apply "CSI, SR and SRS parts not needing the target SFN"]

@[req "REQ-38331-5.3.5.3-173"]
def sfnDependent : List Done := [.apply "parts needing the target SFN"]

/-- What follows a successful random access or LTM switch, in order. -/
def successActions (s : Success) : List Done :=
  timersAndPreambles s ++ pathSwitchRelease s ++ sourceAndTiming s ++ sfnDependent

/-- T304 is stopped first and the parts needing the target SFN come last. -/
theorem success_order (s : Success) :
    (successActions s).head? = some (.stopTimer "T304") ∧
      (successActions s).getLast? = some (.apply "parts needing the target SFN") := by
  refine ⟨rfl, ?_⟩
  simp only [successActions, sfnDependent]
  exact List.getLast?_concat

/-- With or without the indirect path kept, the source MAC is reset. -/
@[req "REQ-38331-5.3.5.3-167" "REQ-38331-5.3.5.3-169"]
theorem source_mac_reset_on_path_switch (s : Success) (h : s.pathSwitch = true) :
    Done.resetSourceMac ∈ pathSwitchRelease s := by
  unfold pathSwitchRelease
  cases k : s.keepIndirect <;> simp [h]

structure Mcg where
  t390 : Bool := false
  t350 : Bool := false
  dedicatedSib1 : Bool := false
  searchSpaceSib1 : Bool := false
  deriving Repr, DecidableEq

/-- After an MCG reconfiguration with sync, barring timers and T350 stop, and
SIB1 of the target is acquired when it was not given and can be read. -/
@[req "REQ-38331-5.3.5.3-174" "REQ-38331-5.3.5.3-175" "REQ-38331-5.3.5.3-176"
  "REQ-38331-5.3.5.3-177"]
def mcgSyncDone (m : Mcg) : List Done :=
  (if m.t390 then [.stopTimer "T390", .apply "5.3.14.4"] else [])
    ++ (if m.t350 then [.stopTimer "T350"] else [])
    ++ (if !m.dedicatedSib1 && m.searchSpaceSib1 then [.apply "acquire SIB1"] else [])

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
  have conds : Preserves (storeSubsequentConditions e.ctx) := by
    intro x hx
    unfold storeSubsequentConditions
    split
    · exact { hx with cond := updateConditions_unique _ _ _ hx.cond }
    · exact { hx with scgCond := updateConditions_unique _ _ _ hx.scgCond }
    · exact hx
  have clean : Preserves (cleanConditional e.ltmMeasIds e.ctx m) := by
    intro x hx
    unfold cleanConditional
    split
    · exact { hx with
        meas := pruneMeas_wf _ _ hx.meas
        scgMeas := pruneMeas_wf _ _ hx.scgMeas
        cond := Conditional.IdsUnique.filter hx.cond
        scgCond := Conditional.IdsUnique.filter hx.scgCond }
    · exact hx
  have all := clean _ (conds _ (csi _ h))
  unfold run
  dsimp only [Stage.then]
  split
  · exact { all with }
  · exact all

/-! ## Examples -/

private def execution : Ctx := { path := .nrScg, appliedCond := some (true, 2), condInNrScg := true }

#guard submission execution {} =
  [.submit .srb1Embedded, .activateScg, .procedureEnds]
#guard submission { scgState := true, nrDc := true } {} = [.deactivateScg, .submit .srb1]
#guard gapInfo { servingCells := [1] } { needForGaps := some .setup }
    { reporting := { needForGaps := true } } =
  [.intraFreqGap [(1, false)], .interFreqGap []]

end FiveGLean.TS38331.Completion
