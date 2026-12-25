/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.List.MinMax
import FiveGLean.TS38331.MeasEvaluation
import FiveGLean.TS38331.MeasPerform

/-!
# TS 38.331 clause 5.5.5: measurement reporting

The contents of the `MeasurementReport` for the measurement identity that
triggered it: serving cells and their best neighbours, SCG frequencies, RSSI,
relays, neighbouring cells and beams, CGI, SFTD, location, sidelink, CLI and
Rx-Tx results, the bookkeeping after sending and the path of the message. Then
the sorting quantities of 5.5.5.2 and 5.5.5.3.

Fields of the reporting configurations that `VarMeasConfig` does not keep are
inputs, as are the measurement results.
-/

namespace FiveGLean.TS38331.MeasReport

open FiveGLean.Spec
open MeasCfg (VarMeas MeasId MeasObject ObjRat MeasTimer)
open MeasTrig (Entry)
open MeasEval (Event Kind isNr)
open MeasPerf (Rs)

/-! ## Configuration and measurements -/

inductive Quantity where
  | rsrp
  | rsrq
  | sinr
  | rscp
  | ecN0
  deriving Repr, DecidableEq

/-- The available layer 3 filtered results of a cell or beam. -/
abbrev Results := List (Quantity × Int)

/-- The results of the quantities a configuration asks for. -/
def Results.only (r : Results) (qs : List Quantity) : Results := r.filter fun x => qs.contains x.1

/-- `reportOnBestCellChange`. -/
inductive BestChange where
  | n1
  | n2
  deriving Repr, DecidableEq

inductive Cli where
  | srsRsrp
  | cliRssi
  deriving Repr, DecidableEq

/-- The fields of a reporting configuration that the report depends on. -/
structure Cfg where
  kind : Kind := .eventTriggered
  event : Event := .a3
  rsType : Option Rs := some .ssb
  /-- `simulMultiTriggerSingleMeasReport`. -/
  simulMulti : Bool := false
  /-- `reportQuantityRS-Indexes` and `maxNrofRS-IndexesToReport`. -/
  rsIndexes : Option (List Quantity × Nat) := none
  includeBeamMeasurements : Bool := false
  /-- `reportQuantityCell`, or `reportQuantity` for E-UTRA. -/
  quantityCell : List Quantity := [.rsrp]
  quantityUtra : Option (List Quantity) := none
  quantityRelay : List Quantity := []
  /-- The quantity of the threshold or offset of the event, or the trigger
  quantity. -/
  eventQuantity : Quantity := .rsrp
  addNeighMeas : Bool := false
  maxReportCells : Nat := 8
  maxRelayMeas : Nat := 8
  maxReportCli : Nat := 8
  /-- `measRSSI-ReportConfig` and its `channelOccupancyThreshold`. -/
  rssiConfig : Bool := false
  occupancyThreshold : Int := 0
  bestChange : Option BestChange := none
  enteringLeavingReport : Bool := false
  includeCommonLocation : Bool := false
  coarseLocationRequest : Bool := false
  includeWlan : Bool := false
  includeBt : Bool := false
  includeSensor : Bool := false
  includeAltitude : Bool := false
  sftdMeas : Bool := false
  sftdNeighMeas : Bool := false
  reportRsrp : Bool := false
  /-- The quantity of `i1-Threshold`, and `reportQuantityCLI`. -/
  cliTrigger : Cli := .srsRsrp
  cliQuantity : Cli := .srsRsrp
  /-- A `reportConfigNR-SL`. -/
  sidelink : Bool := false
  /-- `reportAmount` and `reportInterval` in milliseconds. -/
  reportAmount : Nat := 1
  reportInterval : Nat := 1024
  deriving Repr

inductive Dc where
  | none
  | enDc
  | neDc
  | nrDc
  deriving Repr, DecidableEq

/-- The role and capabilities of the UE. -/
structure Ue where
  securityActivated : Bool := true
  dc : Dc := .none
  l2RemoteUe : Bool := false
  /-- It supports `sl-MeasQuantity`. -/
  namesSlQuantity : Bool := false
  /-- `remoteUE-MH-OperationL2`, `multipathRemoteUE-PC5L2` and idle/inactive
  relay UE reporting. -/
  multiHop : Bool := false
  multipathPc5 : Bool := false
  idleRelayReporting : Bool := false
  npnCgi : Bool := false
  hsdnCgi : Bool := false
  eutraHsdnCgi : Bool := false
  capable5gc : Bool := false
  deriving Repr

structure Beam where
  index : Nat
  results : Results

/-- A neighbouring cell: results per reference signal (NR), or `interRat`. -/
structure Cell where
  pci : Nat
  results : Rs → Results := fun _ => []
  interRat : Results := []
  beams : Rs → List Beam := fun _ => []

/-- A serving cell: what is measured on it, and the frequencies of its
`MeasObjectNR`. -/
structure Serving where
  servCellId : Nat
  /-- `servingCellMO` and `servingCellMO-OD`. -/
  mo : Option Nat := none
  moOd : Option Nat := none
  results : Rs → Results := fun _ => []
  beams : Rs → List Beam := fun _ => []
  ssbFrequency : Nat := 0
  refFreqCsiRs : Nat := 0

/-! ## The triggering identity -/

structure Ctx where
  s : VarMeas
  /-- By `reportConfigId`. -/
  cfg : Nat → Cfg
  /-- The `measId` that triggered the report. -/
  id : Nat
  entry : Entry

/-- The context of a report initiated by an evaluation of 5.5.4: the entry it
left, with the cells of `cellsMetLeavingCond`. -/
def Ctx.ofOutcome (s : VarMeas) (cfg : Nat → Cfg) (id : Nat) (o : MeasEval.Outcome) : Ctx :=
  let left := o.acts.flatMap fun a => match a with
    | .leavingCells cells => cells
    | _ => []
  ⟨s, cfg, id, { o.entry.getD {} with left := left }⟩

def Ctx.measId (c : Ctx) : Option MeasId := c.s.measIds.find? (·.id == c.id)

def Ctx.rc (c : Ctx) : Cfg := match c.measId with
  | some m => c.cfg m.report
  | none => {}

def Ctx.object (c : Ctx) : Option MeasObject :=
  c.measId.bind fun m => c.s.objects.find? (·.id == m.obj)

def Ctx.rat (c : Ctx) : ObjRat := (c.object.map (·.rat)).getD (.nr false)

/-! ## One report per group of altitude events (5.5.5.1) -/

private def altitudeEvents : List Event := [.h1, .h2]

private def combinedEvents : List Event := [.a3H1, .a3H2, .a4H1, .a4H2, .a5H1, .a5H2]

/-- The entries for which the procedure was triggered that share one report with
identity `c.id`: the same `eventID`, `simulMultiTriggerSingleMeasReport`, and
for the combined events the same `measObjectNR`. -/
def altitudeGroup (c : Ctx) (triggered : List Nat) : List Nat :=
  match c.measId with
  | some m =>
    let e := (c.cfg m.report).event
    if (altitudeEvents.contains e || combinedEvents.contains e) && (c.cfg m.report).simulMulti then
      (c.s.measIds.filter fun n => c.s.reportList.contains n.id && triggered.contains n.id &&
        (c.cfg n.report).event == e && (c.cfg n.report).simulMulti &&
        (!combinedEvents.contains e || n.obj == m.obj)).map (·.id)
    else []
  | none => []

/-- Only the entry whose altitude threshold is closest to the UE stays; the other
entries are removed and their periodical timers stopped. -/
@[req "REQ-38331-5.5.5.1-003" "REQ-38331-5.5.5.1-004"]
def keepClosest (c : Ctx) (triggered : List Nat) (threshold : Nat → Int) (altitude : Int) :
    VarMeas :=
  let group := altitudeGroup c triggered
  match group.argmin fun j => (threshold j - altitude).natAbs with
  | some k =>
    let removed := group.filter (· != k)
    { c.s with
      reportList := c.s.reportList.filter fun i => !removed.contains i
      timers := c.s.timers.filter fun t => !(removed.contains t.1 && t.2 == .periodical) }
  | none => c.s

/-! ## Sorting quantities (5.5.5.2, 5.5.5.3) -/

private def singleOr (configured : List Quantity) (otherwise : Quantity) : Quantity :=
  match configured with
  | [q] => q
  | _ => otherwise

/-- The sorting quantity of beams. Event triggered and SCell activation reports:
the trigger quantity, else the first available of RSRP, RSRQ and SINR.
Periodical reports: the single configured quantity, else RSRP, else RSRQ. -/
@[req "REQ-38331-5.5.5.2-002" "REQ-38331-5.5.5.2-003" "REQ-38331-5.5.5.2-004"
  "REQ-38331-5.5.5.2-005"]
def beamSorting (c : Cfg) (available : List Quantity) : Option Quantity :=
  if c.kind == .eventTriggered || c.kind == .scellActivation then
    if available.contains c.eventQuantity then some c.eventQuantity
    else [Quantity.rsrp, .rsrq, .sinr].find? available.contains
  else
    (c.rsIndexes.map fun x => singleOr x.1 (if x.1.contains .rsrp then .rsrp else .rsrq))

/-- UTRA-FDD cells in a periodical report: the single quantity of
`reportQuantityUTRA-FDD`, else RSCP. -/
@[req "REQ-38331-5.5.5.3-005" "REQ-38331-5.5.5.3-006"]
def utraSorting (c : Cfg) : Quantity :=
  if c.kind == .periodical then singleOr (c.quantityUtra.getD []) .rscp else c.eventQuantity

/-- The sorting quantity of cells: the event quantity, or for a periodical
report the single configured quantity, else RSRP, else RSRQ. -/
@[req "REQ-38331-5.5.5.3-002" "REQ-38331-5.5.5.3-003" "REQ-38331-5.5.5.3-004"]
def cellSorting (c : Cfg) (rat : ObjRat) : Quantity :=
  if rat == .utraFdd then utraSorting c
  else if c.kind == .periodical then
    if rat == .relayUe then c.quantityRelay.headD .rsrp
    else singleOr c.quantityCell (if c.quantityCell.contains .rsrp then .rsrp else .rsrq)
  else c.eventQuantity

private def byQuantity {α : Type} (value : α → Results) (q : Quantity) (l : List α) : List α :=
  let atMost : Option Int → Option Int → Bool
    | none, _ => true
    | some _, none => false
    | some x, some y => x ≤ y
  l.mergeSort fun a b => atMost ((value b).lookup q) ((value a).lookup q)

/-! ## Beams (5.5.5.2) -/

/-- The beams listed for a cell: the best one, then, when a consolidation
threshold is configured, those above it, at most
`maxNrofRS-IndexesToReport`, in decreasing order of the sorting quantity; with
their results when `includeBeamMeasurements` is set. `threshold` is
`absThreshSS-BlocksConsolidation` or `absThreshCSI-RS-Consolidation`. -/
@[req "REQ-38331-5.5.5.2-006" "REQ-38331-5.5.5.2-007"]
def beamReport (c : Cfg) (threshold : Rs → Option Int) (rs : Rs) (beams : List Beam) :
    List (Nat × Results) :=
  match c.rsIndexes, beamSorting c ((beams.flatMap (·.results)).map (·.1)) with
  | some (quantities, max), some q =>
    match byQuantity (·.results) q beams with
    | [] => []
    | best :: others =>
      ((best :: others.filter fun b =>
          (threshold rs).any fun t => (b.results.lookup q).any fun v => decide (t < v)).take max).map
        fun b => (b.index, if c.includeBeamMeasurements then b.results.only quantities else [])
  | _, _ => []

/-! ## Serving cells (5.5.5.1) -/

/-- The reference signal and results of a serving cell with `servingCellMO` or
`servingCellMO-OD`: those of `rsType`, or without it SSB, else CSI-RS. -/
@[req "REQ-38331-5.5.5.1-007" "REQ-38331-5.5.5.1-008" "REQ-38331-5.5.5.1-009"]
def servingResult (c : Cfg) (x : Serving) : Option (Rs × Results) :=
  if x.mo.isSome || x.moOd.isSome then
    match c.rsType with
    | some r => if (x.results r).isEmpty then none else some (r, x.results r)
    | none =>
      if !(x.results .ssb).isEmpty then some (.ssb, x.results .ssb)
      else if !(x.results .csiRs).isEmpty then some (.csiRs, x.results .csiRs) else none
  else none

/-- A non-serving cell in the report. -/
structure CellOut where
  pci : Nat
  /-- `resultsSSB-Cell`, `resultsCSI-RS-Cell` and the inter-RAT `measResult`. -/
  ssbCell : Results := []
  csiCell : Results := []
  interRat : Results := []
  beams : List (Nat × Results) := []
  deriving Repr, DecidableEq

/-- The cell with the highest RSRP when there are RSRP results, else the highest
RSRQ, else the highest SINR, on reference signal `r`. -/
def strongest (r : Rs) (cells : List Cell) : Option Cell :=
  let by_ (q : Quantity) := (cells.filter fun x => ((x.results r).lookup q).isSome).argmax
    fun x => ((x.results r).lookup q).getD 0
  (by_ .rsrp).or ((by_ .rsrq).or (by_ .sinr))

/-- The best non-serving cell of the frequency of a serving cell: its `pci`, the
available quantities of `reportQuantityCell`, and its beams when configured. -/
private def bestOn (c : Cfg) (threshold : Rs → Option Int) (moHas : Nat → Rs → Bool)
    (neighbours : Nat → List Cell) (o : Nat) : Option CellOut :=
  c.rsType.bind fun r =>
    if moHas o r then
      (strongest r (neighbours o)).map fun x =>
        { pci := x.pci,
          ssbCell := if r = .ssb then (x.results r).only c.quantityCell else [],
          csiCell := if r = .csiRs then (x.results r).only c.quantityCell else [],
          beams := beamReport c threshold r (x.beams r) }
    else none

/-- `measResultBestNeighCell` of a serving frequency other than the one of the
triggering identity, with `reportAddNeighMeas`, for a `measObject` that some
identity references. -/
@[req "REQ-38331-5.5.5.1-011" "REQ-38331-5.5.5.1-012"]
def bestNeighbour (x : Ctx) (threshold : Rs → Option Int) (moHas : Nat → Rs → Bool)
    (neighbours : Nat → List Cell) (cell : Serving) : Option CellOut :=
  if x.rc.addNeighMeas then
    cell.mo.bind fun o =>
      if x.s.measIds.any (·.obj == o) && !(x.measId.any (·.obj == o)) then
        bestOn x.rc threshold moHas neighbours o
      else none
  else none

/-- An entry of `measResultServingMOList`. -/
structure ServingOut where
  servCellId : Nat
  result : Option (Rs × Results)
  beams : List (Nat × Results)
  bestNeighbour : Option CellOut
  deriving Repr, DecidableEq

/-- One entry for each serving cell with `servingCellMO` or
`servingCellMO-OD`. -/
@[req "REQ-38331-5.5.5.1-010"]
def servingList (x : Ctx) (threshold : Rs → Option Int) (moHas : Nat → Rs → Bool)
    (neighbours : Nat → List Cell) (serving : List Serving) : List ServingOut :=
  (serving.filter fun cell => cell.mo.isSome || cell.moOd.isSome).map fun cell =>
    let result := servingResult x.rc cell
    { servCellId := cell.servCellId, result := result,
      beams := if cell.mo.isSome then
          result.elim [] fun r => beamReport x.rc threshold r.1 (cell.beams r.1)
        else [],
      bestNeighbour := bestNeighbour x threshold moHas neighbours cell }

/-! ## SCG frequencies (5.5.5.1) -/

private def scgEventsNr : List Event :=
  [.a3, .a4, .a5, .a3H1, .a3H2, .a4H1, .a4H2, .a5H1, .a5H2]

/-- An E-UTRA SCG serving frequency of an NE-DC UE, with the quantities the SCG
configuration has it measure. -/
structure EutraServing where
  carrierFreq : Nat
  measured : Results := []
  neighbours : List (Nat × Results) := []

structure EutraOut where
  carrierFreq : Nat
  result : Results
  bestNeighbour : Option (Nat × Results)
  deriving Repr, DecidableEq

/-- `measResultServFreqListEUTRA-SCG`: for an event on neighbours, in NE-DC,
for an MCG configuration. -/
@[req "REQ-38331-5.5.5.1-013" "REQ-38331-5.5.5.1-014" "REQ-38331-5.5.5.1-015"]
def eutraScgList (c : Cfg) (ue : Ue) (scgConfig : Bool) (frequencies : List EutraServing) :
    List EutraOut :=
  if c.kind == .eventTriggered && (scgEventsNr ++ [Event.b1, .b2]).contains c.event &&
      ue.dc == .neDc && !scgConfig then
    frequencies.map fun f =>
      ⟨f.carrierFreq, f.measured,
        if c.addNeighMeas then
          (f.neighbours.filter fun n => (n.2.lookup .rsrp).isSome).argmax
            fun n => (n.2.lookup .rsrp).getD 0
        else none⟩
  else []

/-- Whether the NR SCG serving frequencies are reported: an event on NR
neighbours, in NR-DC, for an MCG configuration. -/
def nrScgReported (c : Cfg) (ue : Ue) (scgConfig : Bool) : Bool :=
  c.kind == .eventTriggered && scgEventsNr.contains c.event && ue.dc == .nrDc && !scgConfig

/-- The serving cell result of an NR SCG cell, from what the SCG configuration
has the UE measure: on `rsType`, or without it on SSB, else CSI-RS. -/
@[req "REQ-38331-5.5.5.1-016" "REQ-38331-5.5.5.1-017" "REQ-38331-5.5.5.1-018"]
def nrScgResult (c : Cfg) (ue : Ue) (scgConfig : Bool) (cell : Serving) : Option (Rs × Results) :=
  if nrScgReported c ue scgConfig && cell.mo.isSome then servingResult c cell else none

/-- `ssbFrequency` with SSB based results, `refFreqCSI-RS` with CSI-RS based
ones. -/
@[req "REQ-38331-5.5.5.1-019" "REQ-38331-5.5.5.1-020"]
def nrScgFrequencies (c : Cfg) (ue : Ue) (scgConfig : Bool) (cell : Serving) :
    Option Nat × Option Nat :=
  match nrScgResult c ue scgConfig cell with
  | some (.ssb, _) => (some cell.ssbFrequency, none)
  | some (.csiRs, _) => (none, some cell.refFreqCsiRs)
  | none => (none, none)

/-- `measResultNeighCellListNR` of an SCG serving frequency: the best
non-serving cell, from the results of the SCG measurements. -/
@[req "REQ-38331-5.5.5.1-021" "REQ-38331-5.5.5.1-022"]
def nrScgNeighbour (c : Cfg) (ue : Ue) (scgConfig : Bool) (threshold : Rs → Option Int)
    (moHas : Nat → Rs → Bool) (neighbours : Nat → List Cell) (cell : Serving) : Option CellOut :=
  if nrScgReported c ue scgConfig && c.addNeighMeas then
    cell.mo.bind (bestOn c threshold moHas neighbours)
  else none

structure NrScgOut where
  servCellId : Nat
  result : Option (Rs × Results)
  ssbFrequency : Option Nat
  refFreqCsiRs : Option Nat
  beams : List (Nat × Results)
  bestNeighbour : Option CellOut
  deriving Repr, DecidableEq

/-- `measResultServFreqListNR-SCG`, for each NR SCG serving cell with
`servingCellMO`. -/
def nrScgList (c : Cfg) (ue : Ue) (scgConfig : Bool) (threshold : Rs → Option Int)
    (moHas : Nat → Rs → Bool) (neighbours : Nat → List Cell) (serving : List Serving) :
    List NrScgOut :=
  if nrScgReported c ue scgConfig then
    (serving.filter (·.mo.isSome)).map fun cell =>
      let result := nrScgResult c ue scgConfig cell
      let frequencies := nrScgFrequencies c ue scgConfig cell
      ⟨cell.servCellId, result, frequencies.1, frequencies.2,
        result.elim [] fun r => beamReport c threshold r.1 (cell.beams r.1),
        nrScgNeighbour c ue scgConfig threshold moHas neighbours cell⟩
  else []

/-! ## RSSI and channel occupancy (5.5.5.1) -/

/-- `rssi-Result`: the linear average of the samples of the report interval, with
`measRSSI-ReportConfig`; samples are linear power values. -/
@[req "REQ-38331-5.5.5.1-023"]
def rssiResult (c : Cfg) (samples : List Int) : Option Int :=
  if c.rssiConfig && !samples.isEmpty then some (samples.sum / samples.length) else none

/-- `channelOccupancy`: the rounded percentage of samples above
`channelOccupancyThreshold`. -/
@[req "REQ-38331-5.5.5.1-024"]
def channelOccupancy (c : Cfg) (samples : List Int) : Option Nat :=
  if c.rssiConfig && !samples.isEmpty then
    some (((samples.filter (c.occupancyThreshold < ·)).length * 200 + samples.length) /
      (2 * samples.length))
  else none

/-! ## The serving L2 U2N Relay UE (5.5.5.1) -/

inductive SlQuantity where
  | slRsrp
  | sdRsrp
  deriving Repr, DecidableEq

structure ServingRelay where
  /-- `cellAccessRelatedInfo` of its discovery message. -/
  cellAccess : Nat
  l2Id : Nat
  /-- The measurement of the relay is based on SL-RSRP rather than
  SD-RSRP. -/
  onSlRsrp : Bool
  slRsrp : Int := 0
  sdRsrp : Int := 0

/-- `sl-MeasQuantity`, from a remote UE that supports it. -/
@[req "REQ-38331-5.5.5.1-028" "REQ-38331-5.5.5.1-030"]
def relayQuantity (ue : Ue) (r : ServingRelay) : Option SlQuantity :=
  if ue.l2RemoteUe && ue.namesSlQuantity then some (if r.onSlRsrp then .slRsrp else .sdRsrp)
  else none

structure ServingRelayOut where
  cellIdentity : Nat
  relayIdentity : Nat
  measResult : Int
  quantity : Option SlQuantity
  deriving Repr, DecidableEq

/-- `sl-MeasResultServingRelay` of a L2 U2N Remote UE. -/
@[req "REQ-38331-5.5.5.1-025" "REQ-38331-5.5.5.1-026" "REQ-38331-5.5.5.1-027"
  "REQ-38331-5.5.5.1-029"]
def servingRelayResult (ue : Ue) (serving : Option ServingRelay) : Option ServingRelayOut :=
  if ue.l2RemoteUe then
    serving.map fun r =>
      ⟨r.cellAccess, r.l2Id, if r.onSlRsrp then r.slRsrp else r.sdRsrp, relayQuantity ue r⟩
  else none

/-! ## Candidate relays (5.5.5.1) -/

/-- The report is event triggered or periodical and concerns candidate L2 U2N
Relay UEs. -/
def relaysReported (c : Cfg) (rat : ObjRat) : Bool :=
  (c.kind == .eventTriggered || c.kind == .periodical) && rat == .relayUe

structure Relay where
  l2Id : Nat
  cellAccess : Nat
  sdRsrp : Int
  multiHop : Bool := false
  /-- Its discovery message contains `sl-RelayIndication`. -/
  relayIndication : Bool := false
  /-- The layer 3 filtered results. -/
  results : Results := []

structure RelayOut where
  cellIdentity : Nat
  relayIdentity : Nat
  measResult : Int
  /-- `sl-RelayUE-HopType`: multi-hop or single-hop. -/
  multiHop : Option Bool
  /-- `sl-RelayIndicationMP`. -/
  multipath : Bool
  results : Results
  deriving Repr, DecidableEq

/-- The entry of one candidate relay UE. -/
@[req "REQ-38331-5.5.5.1-033" "REQ-38331-5.5.5.1-034" "REQ-38331-5.5.5.1-035"
  "REQ-38331-5.5.5.1-036"]
def relayEntry (c : Cfg) (ue : Ue) (rat : ObjRat) (r : Relay) : Option RelayOut :=
  if relaysReported c rat then
    some ⟨r.cellAccess, r.l2Id, r.sdRsrp, if ue.multiHop then some r.multiHop else none,
      ue.multipathPc5 && ue.idleRelayReporting && r.relayIndication,
      r.results.only c.quantityRelay⟩
  else none

/-- A UE that supports multipath and idle relay reporting marks exactly the
relays whose discovery message carries the relay indication. -/
@[req "REQ-38331-5.5.5.1-038"]
theorem multipath_marked (c : Cfg) (ue : Ue) (r : Relay) (h : relaysReported c .relayUe = true)
    (hm : ue.multipathPc5 = true) (hi : ue.idleRelayReporting = true) :
    (relayEntry c ue .relayUe r).map (·.multipath) = some r.relayIndication := by
  simp [relayEntry, h, hm, hi]

/-- `sl-MeasResultsCandRelay`: the triggered relays for an event, else those
with new results, best first by the sorting quantity, at most
`maxNrofRelayMeas`. -/
@[req "REQ-38331-5.5.5.1-031" "REQ-38331-5.5.5.1-032" "REQ-38331-5.5.5.1-037"]
def relayList (c : Cfg) (ue : Ue) (rat : ObjRat) (entry : Entry) (newRelays : List Nat)
    (relays : List Relay) : List RelayOut :=
  if relaysReported c rat then
    let listed := if c.kind == .eventTriggered then entry.triggered else newRelays
    ((byQuantity (·.results) (cellSorting c rat) (relays.filter fun r => listed.contains r.l2Id)).take
      c.maxRelayMeas).filterMap (relayEntry c ue rat)
  else []

/-! ## Neighbouring cells (5.5.5.1) -/

private def locationEvents : List Event := [.d1, .d2, .h1, .h2]

def neighboursReported (c : Cfg) (rat : ObjRat) : Bool :=
  (c.kind == .eventTriggered || c.kind == .periodical) && rat != .relayUe

/-- The cells of the report: `cellsTriggeredList` for an event other than D1,
D2, H1 and H2, else the cells with new results. -/
@[req "REQ-38331-5.5.5.1-039" "REQ-38331-5.5.5.1-040"]
def listedCells (c : Cfg) (rat : ObjRat) (entry : Entry) (newCells : List Nat) : List Nat :=
  if neighboursReported c rat then
    if c.kind == .eventTriggered && !locationEvents.contains c.event then entry.triggered
    else newCells
  else []

/-- The results by which cells are ordered. -/
private def sortResults (c : Cfg) (rat : ObjRat) (x : Cell) : Results :=
  if isNr rat then x.results (c.rsType.getD .ssb) else x.interRat

/-- The results of one listed cell, by radio technology and reference
signal. -/
def cellOut (c : Cfg) (threshold : Rs → Option Int) (rat : ObjRat) (x : Cell) : CellOut :=
  match rat with
  | .nr _ =>
    match c.rsType with
    | some .ssb =>
      { pci := x.pci, ssbCell := (x.results .ssb).only c.quantityCell,
        beams := beamReport c threshold .ssb (x.beams .ssb) }
    | some .csiRs =>
      { pci := x.pci, csiCell := (x.results .csiRs).only c.quantityCell,
        beams := beamReport c threshold .csiRs (x.beams .csiRs) }
    | none => { pci := x.pci }
  | .eutra => { pci := x.pci, interRat := x.interRat.only c.quantityCell }
  | .utraFdd => { pci := x.pci, interRat := c.quantityUtra.elim [] x.interRat.only }
  | .relayUe => { pci := x.pci }

/-- `measResultNeighCells`: the listed cells, best first by the sorting
quantity, at most `maxReportCells`, each with the results of its radio
technology. -/
@[req "REQ-38331-5.5.5.1-041" "REQ-38331-5.5.5.1-042" "REQ-38331-5.5.5.1-043"
  "REQ-38331-5.5.5.1-044"]
def neighCells (c : Cfg) (threshold : Rs → Option Int) (rat : ObjRat) (entry : Entry)
    (newCells : List Nat) (cells : List Cell) : List CellOut :=
  let listed := listedCells c rat entry newCells
  ((byQuantity (sortResults c rat) (cellSorting c rat)
    (cells.filter fun x => listed.contains x.pci)).take c.maxReportCells).map
      (cellOut c threshold rat)

/-- `reportedBestNeighbourCell` with `reportOnBestCellChange`: the first cell of
the report, or the first two. -/
@[req "REQ-38331-5.5.5.1-045" "REQ-38331-5.5.5.1-046"]
def reportedBest (c : Cfg) (neighbours : List CellOut) (previous : List Nat) : List Nat :=
  if c.kind == .eventTriggered then
    match c.bestChange with
    | some .n1 => (neighbours.take 1).map (·.pci)
    | some .n2 => (neighbours.take 2).map (·.pci)
    | none => previous
  else previous

/-! ## Cell global identity (5.5.5.1) -/

/-- A `PLMN-IdentityInfo` of a `SIB1`. -/
structure PlmnInfo where
  plmns : List Nat
  tac : Option Nat := none
  tacList : Option (List Nat) := none
  ranac : Option Nat := none
  cellIdentity : Nat
  reserved : Bool := false
  gnbIdLength : Option Nat := none
  deriving Repr, DecidableEq

/-- An `NPN-IdentityInfo` of a `SIB1`. -/
structure NpnInfo where
  npns : List Nat
  tac : Nat
  ranac : Option Nat := none
  cellIdentity : Nat
  reserved : Bool := false
  gnbIdLength : Option Nat := none
  deriving Repr, DecidableEq

/-- What has been obtained from the NR cell `cellForWhichToReportCGI`. -/
structure NrAcquired where
  plmnInfo : Option (List PlmnInfo) := none
  frequencyBands : Option (List Nat) := none
  npnInfo : Option (List NpnInfo) := none
  reservedOtherUse : Option Bool := none
  hsdnCell : Option Bool := none
  /-- The `MIB` says `SIB1` is not broadcast: `ssb-SubcarrierOffset` and
  `pdcch-ConfigSIB1`. -/
  noSib1 : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

private def nrCgiReported (c : Cfg) (rat : ObjRat) : Bool := c.kind == .cgi && isNr rat

/-- The public network identities, with `frequencyBandList` when available. -/
@[req "REQ-38331-5.5.5.1-047" "REQ-38331-5.5.5.1-048" "REQ-38331-5.5.5.1-049"]
def plmnPart (c : Cfg) (rat : ObjRat) (a : NrAcquired) :
    Option (List PlmnInfo × Option (List Nat)) :=
  if nrCgiReported c rat then a.plmnInfo.map (·, a.frequencyBands) else none

/-- The non-public network identities, from a UE that supports reporting them,
with `cellReservedForOtherUse` when available. -/
@[req "REQ-38331-5.5.5.1-050" "REQ-38331-5.5.5.1-051" "REQ-38331-5.5.5.1-052"]
def npnPart (c : Cfg) (ue : Ue) (rat : ObjRat) (a : NrAcquired) :
    Option (List NpnInfo × Option Bool) :=
  if nrCgiReported c rat && ue.npnCgi then a.npnInfo.map (·, a.reservedOtherUse) else none

/-- `hsdn-Cell` from a UE that supports it and has obtained it; else `noSIB1`
when the `MIB` says `SIB1` is not broadcast. -/
@[req "REQ-38331-5.5.5.1-053" "REQ-38331-5.5.5.1-054"]
def hsdnPart (c : Cfg) (ue : Ue) (rat : ObjRat) (a : NrAcquired) :
    Option Bool × Option (Nat × Nat) :=
  if nrCgiReported c rat then
    if ue.hsdnCgi && a.hsdnCell.isSome then (a.hsdnCell, none) else (none, a.noSib1)
  else (none, none)

/-- What has been obtained from an E-UTRA cell; `epc` and `fiveGc` are present
when all their mandatory fields were. -/
structure EutraAcquired where
  epc : Option (List Nat) := none
  fiveGc : Option (List Nat) := none
  /-- `freqBandIndicator`, with the mandatory present fields of `cgi-Info`. -/
  band : Option Nat := none
  multiBand : Option (List Nat) := none
  bandPriority : Option Nat := none
  hsdnCell : Option Bool := none
  deriving Repr, DecidableEq

structure EutraCgiOut where
  epc : Option (List Nat) := none
  fiveGc : Option (List Nat) := none
  band : Option Nat := none
  multiBand : Option (List Nat) := none
  bandPriority : Option Nat := none
  hsdnCell : Option Bool := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-055" "REQ-38331-5.5.5.1-056" "REQ-38331-5.5.5.1-057"
  "REQ-38331-5.5.5.1-058"]
def eutraCgi (c : Cfg) (ue : Ue) (rat : ObjRat) (a : EutraAcquired) : Option EutraCgiOut :=
  if c.kind == .cgi && rat == .eutra then
    some
      { epc := a.epc
        fiveGc := if ue.capable5gc then a.fiveGc else none
        band := a.band
        multiBand := a.band.bind fun _ => a.multiBand
        bandPriority := a.band.bind fun _ => a.bandPriority
        hsdnCell := if ue.eutraHsdnCgi then a.hsdnCell else none }
  else none

/-! ## Entering and leaving (5.5.5.1) -/

/-- The reported NR cells for which `entering` is set: the entry condition is
fulfilled and the cell has just been listed. -/
@[req "REQ-38331-5.5.5.1-059"]
def enteringCells (c : Cfg) (rat : ObjRat) (neighbours : List CellOut)
    (fulfilled justListed : List Nat) : List Nat :=
  if c.kind == .eventTriggered && c.enteringLeavingReport && isNr rat then
    (neighbours.map (·.pci)).filter fun p => fulfilled.contains p && justListed.contains p
  else []

/-- `cellsMetReportOnLeaveList`: the cells of `cellsMetLeavingCond`. -/
@[req "REQ-38331-5.5.5.1-060"]
def leaveList (c : Cfg) (entry : Entry) : Option (List Nat) :=
  if c.kind == .eventTriggered && c.enteringLeavingReport && !entry.left.isEmpty then
    some entry.left
  else none

/-! ## SFTD (5.5.5.1) -/

/-- The SFTD measurement of one cell by lower layers, with its SSB based
RSRP. -/
structure SftdMeasured where
  pci : Nat
  sfnOffset : Int
  frameBoundaryOffset : Int
  rsrp : Int
  deriving Repr, DecidableEq

structure Sftd where
  pci : Option Nat := none
  sfnOffset : Int
  frameBoundaryOffset : Int
  rsrp : Option Int := none
  deriving Repr, DecidableEq

private def sftdOf (reportRsrp : Bool) (m : SftdMeasured) : Sftd :=
  { sfnOffset := m.sfnOffset, frameBoundaryOffset := m.frameBoundaryOffset,
    rsrp := if reportRsrp then some m.rsrp else none }

/-- `measResultSFTD-NR` of the NR PSCell. -/
@[req "REQ-38331-5.5.5.1-061" "REQ-38331-5.5.5.1-062"]
def sftdNrPsCell (c : Cfg) (rat : ObjRat) (psCell : SftdMeasured) : Option Sftd :=
  if isNr rat && c.sftdMeas then some (sftdOf c.reportRsrp psCell) else none

/-- `measResultSFTD-EUTRA` of the E-UTRA PSCell. -/
@[req "REQ-38331-5.5.5.1-066" "REQ-38331-5.5.5.1-067"]
def sftdEutraPsCell (c : Cfg) (rat : ObjRat) (psCell : SftdMeasured) : Option Sftd :=
  if rat == .eutra && c.sftdMeas then some (sftdOf c.reportRsrp psCell) else none

/-- `measResultCellListSFTD-NR`: one entry for each applicable NR neighbour with
results, with `reportSFTD-NeighMeas`. -/
@[req "REQ-38331-5.5.5.1-063" "REQ-38331-5.5.5.1-064" "REQ-38331-5.5.5.1-065"]
def sftdNeighbours (c : Cfg) (rat : ObjRat) (applicable : List Nat)
    (measured : List SftdMeasured) : List Sftd :=
  if isNr rat && !c.sftdMeas && c.sftdNeighMeas then
    (measured.filter fun m => applicable.contains m.pci).map fun m =>
      { sftdOf c.reportRsrp m with pci := some m.pci }
  else []

/-! ## Delay, location and altitude (5.5.5.1) -/

/-- Detailed location information that has not been reported. -/
structure Fix where
  coordinate : Option (Int × Int) := none
  velocity : Option Int := none
  error : Option Nat := none
  source : Option Nat := none
  todMsec : Option Nat := none
  deriving Repr, DecidableEq

structure LocationInfo where
  timestamp : Nat
  fix : Fix
  deriving Repr, DecidableEq

/-- `commonLocationInfo`: with `includeCommonLocationInfo` and an unreported
location, the time stamp and what is available. -/
@[req "REQ-38331-5.5.5.1-070" "REQ-38331-5.5.5.1-071" "REQ-38331-5.5.5.1-072"
  "REQ-38331-5.5.5.1-073"]
def commonLocationInfo (c : Cfg) (now : Nat) (unreported : Option Fix) : Option LocationInfo :=
  if c.includeCommonLocation then unreported.map (⟨now, ·⟩) else none

/-- The location source is carried when available. -/
@[req "REQ-38331-5.5.5.1-074"]
theorem location_source (c : Cfg) (now : Nat) (f : Option Fix) :
    (commonLocationInfo c now f).bind (·.fix.source) =
      if c.includeCommonLocation then f.bind (·.source) else none := by
  unfold commonLocationInfo
  split <;> cases f <;> rfl

/-- The other measurement results the UE has. -/
structure Extra where
  delay : Option (List Nat) := none
  excessDelay : Option (List Nat) := none
  coarse : Option Nat := none
  wlan : List (Nat × Int) := []
  bt : List (Nat × Int) := []
  sensorMeasurement : Option Nat := none
  sensorMotion : Option Nat := none
  altitude : Int := 0

/-- `ul-PDCP-DelayValueResultList` and `ul-PDCP-ExcessDelayResultList`, when the
values are available. -/
@[req "REQ-38331-5.5.5.1-068" "REQ-38331-5.5.5.1-069"]
def delayResults (m : Extra) : Option (List Nat) × Option (List Nat) := (m.delay, m.excessDelay)

/-- `coarseLocationInfo` with `coarseLocationRequest`. -/
@[req "REQ-38331-5.5.5.1-075"]
def coarseLocation (c : Cfg) (m : Extra) : Option Nat :=
  if c.coarseLocationRequest then m.coarse else none

/-- `altitudeUE` with `includeAltitudeUE`. -/
@[req "REQ-38331-5.5.5.1-076"]
def altitudeUe (c : Cfg) (m : Extra) : Option Int :=
  if c.includeAltitude then some m.altitude else none

/-- `LogMeasResultWLAN` and `LogMeasResultBT`, in decreasing order of RSSI, and
the sensor information, each when configured. -/
def otherLocationInfo (c : Cfg) (m : Extra) :
    List (Nat × Int) × List (Nat × Int) × Option Nat × Option Nat :=
  (if c.includeWlan then m.wlan.mergeSort fun a b => decide (b.2 ≤ a.2) else [],
    if c.includeBt then m.bt.mergeSort fun a b => decide (b.2 ≤ a.2) else [],
    if c.includeSensor then m.sensorMeasurement else none,
    if c.includeSensor then m.sensorMotion else none)

/-! ## Sidelink pools (5.5.5.1) -/

structure PoolOut where
  identity : Nat
  cbr : Option (Nat × Nat)
  deriving Repr, DecidableEq

/-- The pools of `measResultsListSL`, when some pool is applicable: the
triggered ones for an event, else those with new results. -/
@[req "REQ-38331-5.5.5.1-077" "REQ-38331-5.5.5.1-078"]
def reportedPools (c : Cfg) (entry : Entry) (applicable newPools : List Nat) : List Nat :=
  if !applicable.isEmpty then
    if c.kind == .eventTriggered then entry.triggered else newPools
  else []

/-- For NR sidelink: the identity of each pool and its CBR results on PSSCH and
PSCCH from lower layers, when available. -/
@[req "REQ-38331-5.5.5.1-079" "REQ-38331-5.5.5.1-080"]
def poolResults (c : Cfg) (entry : Entry) (applicable newPools : List Nat)
    (cbr : Nat → Option (Nat × Nat)) : List PoolOut :=
  if c.sidelink then (reportedPools c entry applicable newPools).map fun p => ⟨p, cbr p⟩ else []

/-! ## CLI and Rx-Tx (5.5.5.1) -/

structure CliResource where
  kind : Cli
  id : Nat
  /-- The layer 3 filtered result. -/
  level : Int
  deriving Repr, DecidableEq

/-- The resources of a CLI report: for an event those of
`cli-TriggeredList` of the quantity of `i1-Threshold`, else those of
`reportQuantityCLI` with new results. -/
@[req "REQ-38331-5.5.5.1-081" "REQ-38331-5.5.5.1-082" "REQ-38331-5.5.5.1-083"
  "REQ-38331-5.5.5.1-084"]
def cliListed (c : Cfg) (entry : Entry) (applicable newResults : List CliResource) :
    List CliResource :=
  match c.kind with
  | .cliEventTriggered =>
    applicable.filter fun r => r.kind == c.cliTrigger && entry.triggered.contains r.id
  | .cliPeriodical => newResults.filter (·.kind == c.cliQuantity)
  | _ => []

private def mostInterfering (max : Nat) (kind : Cli) (l : List CliResource) : List (Nat × Int) :=
  (((l.filter (·.kind == kind)).mergeSort fun a b => decide (b.level ≤ a.level)).take max).map
    fun r => (r.id, r.level)

/-- `measResultCLI`: the SRS and the CLI-RSSI resources with their identities and
results, most interfering first, up to `maxReportCLI`. -/
@[req "REQ-38331-5.5.5.1-085" "REQ-38331-5.5.5.1-086" "REQ-38331-5.5.5.1-087"
  "REQ-38331-5.5.5.1-088"]
def cliResults (c : Cfg) (entry : Entry) (applicable newResults : List CliResource) :
    List (Nat × Int) × List (Nat × Int) :=
  let listed := cliListed c entry applicable newResults
  (mostInterfering c.maxReportCli .srsRsrp listed, mostInterfering c.maxReportCli .cliRssi listed)

/-- `measResultRxTxTimeDiff`: the latest measurement, when there is one. -/
@[req "REQ-38331-5.5.5.1-089"]
def rxTxTimeDiff (measurements : List Int) : Option Int := measurements.getLast?

/-! ## The report (5.5.5.1) -/

/-- What the UE has measured when the report is initiated. -/
structure Meas where
  serving : List Serving := []
  /-- The NR SCG serving cells, as measured for the SCG configuration. -/
  scgServing : List Serving := []
  eutraScg : List EutraServing := []
  /-- The measurement configuration that triggered is the SCG one. -/
  scgConfig : Bool := false
  /-- `absThreshSS-BlocksConsolidation` and `absThreshCSI-RS-Consolidation`, and
  the reference signals configured in a `measObjectNR`. -/
  threshold : Rs → Option Int := fun _ => none
  moHas : Nat → Rs → Bool := fun _ _ => true
  neighbours : Nat → List Cell := fun _ => []
  cells : List Cell := []
  newCells : List Nat := []
  fulfilled : List Nat := []
  justListed : List Nat := []
  rssiSamples : List Int := []
  servingRelay : Option ServingRelay := none
  relays : List Relay := []
  newRelays : List Nat := []
  nrCgi : NrAcquired := {}
  eutraCgi : EutraAcquired := {}
  psCell : Option SftdMeasured := none
  sftdApplicable : List Nat := []
  sftd : List SftdMeasured := []
  now : Nat := 0
  fix : Option Fix := none
  extra : Extra := {}
  pools : List Nat := []
  newPools : List Nat := []
  cbr : Nat → Option (Nat × Nat) := fun _ => none
  cli : List CliResource := []
  newCli : List CliResource := []
  rxTx : List Int := []

/-- `measResults` of the `MeasurementReport`. -/
structure Report where
  measId : Nat
  serving : List ServingOut
  eutraScg : List EutraOut
  nrScg : List NrScgOut
  rssi : Option Int
  channelOccupancy : Option Nat
  servingRelay : Option ServingRelayOut
  relays : List RelayOut
  neighbours : List CellOut
  plmn : Option (List PlmnInfo × Option (List Nat))
  npn : Option (List NpnInfo × Option Bool)
  hsdn : Option Bool × Option (Nat × Nat)
  eutraCgi : Option EutraCgiOut
  entering : List Nat
  leaving : Option (List Nat)
  sftdNr : Option Sftd
  sftdEutra : Option Sftd
  sftdNeighbours : List Sftd
  delay : Option (List Nat) × Option (List Nat)
  location : Option LocationInfo
  coarse : Option Nat
  otherLocation : List (Nat × Int) × List (Nat × Int) × Option Nat × Option Nat
  altitude : Option Int
  pools : List PoolOut
  cli : List (Nat × Int) × List (Nat × Int)
  rxTx : Option Int

/-- The report of the identity `c.id`, only once AS security is activated. -/
@[req "REQ-38331-5.5.5.1-001" "REQ-38331-5.5.5.1-006"]
def report (ue : Ue) (c : Ctx) (m : Meas) : Option Report :=
  if ue.securityActivated then
    let rc := c.rc
    let rat := c.rat
    let neighbours := neighCells rc m.threshold rat c.entry m.newCells m.cells
    some
      { measId := c.id
        serving := servingList c m.threshold m.moHas m.neighbours m.serving
        eutraScg := eutraScgList rc ue m.scgConfig m.eutraScg
        nrScg := nrScgList rc ue m.scgConfig m.threshold m.moHas m.neighbours m.scgServing
        rssi := rssiResult rc m.rssiSamples
        channelOccupancy := channelOccupancy rc m.rssiSamples
        servingRelay := servingRelayResult ue m.servingRelay
        relays := relayList rc ue rat c.entry m.newRelays m.relays
        neighbours := neighbours
        plmn := plmnPart rc rat m.nrCgi
        npn := npnPart rc ue rat m.nrCgi
        hsdn := hsdnPart rc ue rat m.nrCgi
        eutraCgi := eutraCgi rc ue rat m.eutraCgi
        entering := enteringCells rc rat neighbours m.fulfilled m.justListed
        leaving := leaveList rc c.entry
        sftdNr := m.psCell.bind (sftdNrPsCell rc rat)
        sftdEutra := m.psCell.bind (sftdEutraPsCell rc rat)
        sftdNeighbours := sftdNeighbours rc rat m.sftdApplicable m.sftd
        delay := delayResults m.extra
        location := commonLocationInfo rc m.now m.fix
        coarse := coarseLocation rc m.extra
        otherLocation := otherLocationInfo rc m.extra
        altitude := altitudeUe rc m.extra
        pools := poolResults rc c.entry m.pools m.newPools m.cbr
        cli := cliResults rc c.entry m.cli m.newCli
        rxTx := rxTxTimeDiff m.rxTx }
  else none

/-! ## After the report (5.5.5.1) -/

private def periodicalKinds : List Kind := [.periodical, .cliPeriodical, .rxTxPeriodical]

structure Sent where
  numberOfReportsSent : Nat
  vars : VarMeas
  /-- The value with which the periodical reporting timer starts again. -/
  periodicalTimer : Option Nat
  deriving Repr

/-- Count the report and stop the periodical timer; while reports remain, start
it with `reportInterval`; after the last one of a periodical configuration,
remove the entry and the `measId`. -/
@[req "REQ-38331-5.5.5.1-090" "REQ-38331-5.5.5.1-091" "REQ-38331-5.5.5.1-092"]
def afterSending (c : Cfg) (i sent : Nat) (v : VarMeas) : Sent :=
  let n := sent + 1
  let stopped := { v with timers := v.timers.filter fun t => t != (i, MeasTimer.periodical) }
  if n < c.reportAmount then
    ⟨n, { stopped with timers := (i, MeasTimer.periodical) :: stopped.timers },
      some c.reportInterval⟩
  else if periodicalKinds.contains c.kind then
    ⟨n, MeasCfg.removeMeasIds (stopped.forget [i]) [i], none⟩
  else ⟨n, stopped, none⟩

@[req "REQ-38331-5.5.5.1-093" "REQ-38331-5.5.5.1-094"]
theorem last_periodical_removed (c : Cfg) (i s : Nat) (v : VarMeas)
    (hk : c.kind = .periodical ∨ c.kind = .cliPeriodical ∨ c.kind = .rxTxPeriodical)
    (h : c.reportAmount ≤ s + 1) :
    (∀ m ∈ (afterSending c i s v).vars.measIds, m.id ≠ i) ∧
      i ∉ (afterSending c i s v).vars.reportList := by
  have hp : periodicalKinds.contains c.kind = true := by
    rcases hk with k | k | k <;> rw [k] <;> rfl
  have e : (afterSending c i s v).vars = MeasCfg.removeMeasIds
      (VarMeas.forget { v with timers := v.timers.filter fun t => t != (i, MeasTimer.periodical) }
        [i]) [i] := by
    simp [afterSending, Nat.not_lt.mpr h, List.contains_iff_mem.mp hp]
  rw [e]
  refine ⟨fun m hm => ?_, fun hi => ?_⟩
  · have := (MeasCfg.mem_dropWhere _ _ m hm).2
    simpa using this
  · have := (List.mem_filter.mp ((List.mem_filter.mp hi).1)).2
    simp at this

/-! ## Path of the message (5.5.5.1) -/

structure SubmitCtx where
  /-- Configured by a `sl-ConfigDedicatedNR` received in an E-UTRA
  `RRCConnectionReconfiguration`. -/
  interRatSidelink : Bool := false
  dc : Dc := .none
  scgConfig : Bool := false
  srb3 : Bool := false
  scgDeactivated : Bool := false
  deriving Repr, DecidableEq

inductive Path where
  /-- SRB1, in E-UTRA `ULInformationTransferIRAT`. -/
  | srb1EutraIrat
  | srb3
  /-- E-UTRA `ULInformationTransferMRDC`. -/
  | eutraMcgMrdc
  /-- SRB1, in NR `ULInformationTransferMRDC`. -/
  | nrMcgMrdc
  | srb1
  /-- To lower layers, outside dual connectivity with NR as MCG. -/
  | lowerLayers
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-095" "REQ-38331-5.5.5.1-096" "REQ-38331-5.5.5.1-097"
  "REQ-38331-5.5.5.1-098"]
def submit (c : SubmitCtx) : Path :=
  if c.interRatSidelink then .srb1EutraIrat
  else match c.dc with
    | .enDc => if c.srb3 && !c.scgDeactivated then .srb3 else .eutraMcgMrdc
    | .nrDc =>
      if c.scgConfig then (if c.srb3 && !c.scgDeactivated then .srb3 else .nrMcgMrdc) else .srb1
    | _ => .lowerLayers

/-- Without SRB3, NR-DC goes over the MCG; other UEs submit to lower layers. -/
@[req "REQ-38331-5.5.5.1-099" "REQ-38331-5.5.5.1-100" "REQ-38331-5.5.5.1-101"]
theorem routes_over_master (c : SubmitCtx) (h : c.interRatSidelink = false) :
    (c.dc = .nrDc → c.scgConfig = true → (c.srb3 && !c.scgDeactivated) = false →
      submit c = .nrMcgMrdc) ∧
    (c.dc = .nrDc → c.scgConfig = false → submit c = .srb1) ∧
    (c.dc = .none ∨ c.dc = .neDc → submit c = .lowerLayers) := by
  refine ⟨fun a b d => ?_, fun a b => ?_, fun a => ?_⟩
  · unfold submit
    simp [h, a, b, d]
  · simp [submit, h, a, b]
  · rcases a with a | a <;> simp [submit, h, a]

/-! ## Examples -/

private def a3Cfg : Cfg := { rsIndexes := some ([.rsrp], 2), includeBeamMeasurements := true }

-- Without a consolidation threshold only the best beam is listed.
#guard beamReport a3Cfg (fun _ => none) .ssb [⟨1, [(.rsrp, -90)]⟩, ⟨2, [(.rsrp, -80)]⟩]
  = [(2, [(.rsrp, -80)])]
#guard beamReport a3Cfg (fun _ => some (-95)) .ssb [⟨1, [(.rsrp, -90)]⟩, ⟨2, [(.rsrp, -80)]⟩]
  = [(2, [(.rsrp, -80)]), (1, [(.rsrp, -90)])]
#guard channelOccupancy { rssiConfig := true, occupancyThreshold := 10 } [5, 11, 12] = some 67
#guard submit { dc := .nrDc, scgConfig := true } = .nrMcgMrdc
#guard (afterSending { reportAmount := 2 } 1 0 {}).periodicalTimer = some 1024

/-! ## Reports initiated by the evaluation of 5.5.4 -/

/-- What the measurement reporting procedure reads when the evaluation of 5.5.4
initiates it for the identity `id`; `available` says that the quantity a report
waits for has become available. -/
structure Initiation where
  ue : Ue
  s : VarMeas
  /-- By `reportConfigId`. -/
  cfg : Nat → Cfg
  id : Nat
  meas : Meas
  available : MeasEval.Wait → Bool := fun _ => false

/-- Whether an outcome initiates the report now. -/
def Initiation.now (i : Initiation) (o : MeasEval.Outcome) : Bool :=
  o.acts.any fun a => match a with
    | .report => true
    | .reportWhen w => i.available w
    | _ => false

/-- The measurement reporting procedure (5.5.5) on the entry that a block of
5.5.4 leaves, when the block initiates it. -/
def Initiation.run (i : Initiation) (o : Option MeasEval.Outcome) : Option Report :=
  o.bind fun o =>
    if i.now o then report i.ue (Ctx.ofOutcome i.s i.cfg i.id o) i.meas else none

/-- A first cell that triggers the event initiates the measurement report. -/
@[req "REQ-38331-5.5.4.1-023"]
def reportCellFirst (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cellFirst c e)

/-- A further cell that triggers the event initiates the measurement report. -/
@[req "REQ-38331-5.5.4.1-027"]
def reportCellFurther (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cellFurther c e)

/-- With `numberOfTriggeringCells`, the list reaching that size initiates the
measurement report. -/
@[req "REQ-38331-5.5.4.1-032"]
def reportCellCounting (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cellCounting c e)

/-- A leaving cell initiates the measurement report when `reportOnLeave` asks for
it. -/
@[req "REQ-38331-5.5.4.1-035"]
def reportCellLeave (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cellLeave c e)

/-- A first L2 U2N Relay UE that triggers the event initiates the measurement
report. -/
@[req "REQ-38331-5.5.4.1-042"]
def reportRelayFirst (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.relayFirst c e)

/-- A further L2 U2N Relay UE that triggers the event initiates the measurement
report. -/
@[req "REQ-38331-5.5.4.1-045"]
def reportRelayFurther (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.relayFurther c e)

/-- A leaving L2 U2N Relay UE initiates the measurement report when
`reportOnLeave` asks for it. -/
@[req "REQ-38331-5.5.4.1-047"]
def reportRelayLeave (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.relayLeave c e)

/-- A first transmission resource pool that triggers the event initiates the
measurement report. -/
@[req "REQ-38331-5.5.4.1-053"]
def reportPoolFirst (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.poolFirst c e)

/-- A further transmission resource pool that triggers the event initiates the
measurement report. -/
@[req "REQ-38331-5.5.4.1-056"]
def reportPoolFurther (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.poolFurther c e)

/-- The entering condition of an event on the UE itself initiates the measurement
report. -/
@[req "REQ-38331-5.5.4.1-062"]
def reportUeEnter (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.ueEnter c e)

/-- The leaving condition of an event on the UE itself initiates the measurement
report when `reportOnLeave` asks for it. -/
@[req "REQ-38331-5.5.4.1-063"]
def reportUeLeave (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.ueLeave c e)

/-- A periodical sidelink report is initiated once the SpCell quantity and the CBR
results are available. -/
@[req "REQ-38331-5.5.4.1-078"]
def reportSidelinkPeriodical (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.sidelinkPeriodical c e)

/-- A first CLI measurement resource that triggers the event initiates the
measurement report. -/
@[req "REQ-38331-5.5.4.1-082"]
def reportCliFirst (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cliFirst c e)

/-- A further CLI measurement resource that triggers the event initiates the
measurement report. -/
@[req "REQ-38331-5.5.4.1-085"]
def reportCliFurther (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cliFurther c e)

/-- A leaving CLI measurement resource initiates the measurement report when
`reportOnLeave` asks for it. -/
@[req "REQ-38331-5.5.4.1-087"]
def reportCliLeave (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cliLeave c e)

/-- A periodical CLI report is initiated once one CLI measurement resource is
available. -/
@[req "REQ-38331-5.5.4.1-092"]
def reportCliPeriodical (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cliPeriodical c e)

/-- The first Rx-Tx time difference result initiates the measurement report. -/
@[req "REQ-38331-5.5.4.1-095"]
def reportRxTxPeriodical (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.rxTxPeriodical c e)

/-- The expiry of the periodical reporting timer initiates the measurement report,
unless the best cells are those already reported. -/
@[req "REQ-38331-5.5.4.1-098" "REQ-38331-5.5.4.1-099"]
def reportPeriodicalExpiry (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.periodicalExpiry c e)

/-- The SFTD report is initiated once the awaited pairs are available or the
maximal reporting delay is reached. -/
@[req "REQ-38331-5.5.4.1-101" "REQ-38331-5.5.4.1-102" "REQ-38331-5.5.4.1-103"]
def reportSftd (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.sftdReport c e)

/-- The acquisition of `SIB1` of the requested cell, or its absence, initiates the
CGI report. -/
@[req "REQ-38331-5.5.4.1-107"]
def reportCgi (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.cgiAcquired c e)

/-- The expiry of T321 initiates the measurement report. -/
@[req "REQ-38331-5.5.4.1-110"]
def reportT321Expiry (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.t321Expiry c e)

/-- The expiry of T322 initiates the measurement report. -/
@[req "REQ-38331-5.5.4.1-111"]
def reportT322Expiry (i : Initiation) (c : MeasEval.Id) (e : Option Entry) : Option Report :=
  i.run (MeasEval.t322Expiry c e)

/-- The first result of a periodical report initiates it once what it waits for
is there: the RSSI samples, or the first result of the DRBs, with or without a
threshold per DRB. -/
@[req "REQ-38331-5.5.4.1-071" "REQ-38331-5.5.4.1-072" "REQ-38331-5.5.4.1-073"]
def reportPeriodicalFirst (i : Initiation) (c : MeasEval.Id) (e : Option Entry) :
    Option Report :=
  i.run (MeasEval.periodicalFirst c e)

/-- With neither RSSI nor delay configuration, the report is initiated once the
SpCell quantity is available, together with that of the strongest cell when
`reportAmount` is 1. -/
@[req "REQ-38331-5.5.4.1-074" "REQ-38331-5.5.4.1-075"]
theorem reportPeriodicalFirst_amount (i : Initiation) (c : MeasEval.Id)
    (hk : c.kind = .periodical) (hs : c.info.sidelink = false)
    (hr : c.facts.resultAvailable = true) (h1 : c.info.rssiConfig = false)
    (h2 : c.info.ulDelayValue = false) (h3 : c.info.ulExcessDelay = false)
    (ha : i.available (if 1 < c.info.reportAmount then .spCellAvailable
      else .spCellAndStrongestAvailable) = true) :
    reportPeriodicalFirst i c none =
      report i.ue (Ctx.ofOutcome i.s i.cfg i.id ⟨some { sent := 0 },
        [.reportWhen (if 1 < c.info.reportAmount then .spCellAvailable
          else .spCellAndStrongestAvailable)]⟩) i.meas := by
  simp [reportPeriodicalFirst, MeasEval.periodicalFirst_amount c hk hs hr h1 h2 h3,
    Initiation.run, Initiation.now, ha]

/-- Fast unknown SCell activation: each initiated identity gets its report. -/
@[req "REQ-38331-5.5.4.1-068"]
def reportScellActivation (inputs : Nat → Initiation)
    (securityActivated indication meetsRequirement : Bool) (s : VarMeas) : List Report :=
  (MeasEval.scellActivation securityActivated indication meetsRequirement s).filterMap
    fun r => (inputs r.1).run (some r.2)

end FiveGLean.TS38331.MeasReport
