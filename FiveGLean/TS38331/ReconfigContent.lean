/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.3: the other parts and the content of the completion

The parts of an `RRCReconfiguration` after the radio bearers (see
`ReconfigProc` for the parts up to them), and what the UE puts in
`RRCReconfigurationComplete`.
-/

namespace FiveGLean.TS38331.ReconfigContent

open FiveGLean.Spec

/-! ## The configuration parts -/

/-- `setup` or `release` of a `SetupRelease` field. -/
inductive Sr where
  | setup
  | release
  deriving Repr, DecidableEq

structure Fields where
  radioBearer : Bool := false
  radioBearer2 : Bool := false
  measConfig : Bool := false
  nas : List Nat := []
  sib1 : Bool := false
  systemInfo : Bool := false
  posSystemInfo : Bool := false
  allRequestedSibsAcquired : Bool := false
  otherConfig : Bool := false
  bapConfig : Bool := false
  ipRelease : Bool := false
  ipAddMod : Bool := false
  conditional : Bool := false
  sidelink : Bool := false
  relay : Bool := false
  remote : Bool := false
  paging : Bool := false
  v2xEutra : Bool := false
  fr2Gap : Bool := false
  musimGap : Bool := false
  txTeg : Option Sr := none
  aerial : Bool := false
  slIndirect : Bool := false
  n3cRemote : Bool := false
  n3cRelay : Bool := false
  ltm : Option Sr := none
  ltmNrdc : Option Sr := none
  ltmScg : Bool := false
  skCounterRelease : Bool := false
  skCounterAddMod : Bool := false
  srsAggregation : Option Sr := none
  deriving Repr, DecidableEq

inductive Act where
  | radioBearer (second : Bool)
  | measurement
  | toUpper (nas : Nat)
  | sib1
  | systemInfo
  | posSib
  | stopT350
  | perform (clause : String)
  deriving Repr, DecidableEq

def when_ (c : Bool) (l : List Act) : List Act := if c then l else []

@[req "REQ-38331-5.3.5.3-022" "REQ-38331-5.3.5.3-023" "REQ-38331-5.3.5.3-024"]
def bearersAndMeasurements (f : Fields) : List Act :=
  when_ f.radioBearer [.radioBearer false] ++ when_ f.radioBearer2 [.radioBearer true]
    ++ when_ f.measConfig [.measurement]

/-- NAS messages go up one by one, in the order listed. -/
@[req "REQ-38331-5.3.5.3-025"]
def nasDelivery (f : Fields) : List Act := f.nas.map .toUpper

theorem nas_in_order (f : Fields) : nasDelivery f = f.nas.map .toUpper := rfl

/-- Dedicated SIB1, SI and positioning SI; T350 stops once everything asked
for has come. -/
@[req "REQ-38331-5.3.5.3-026" "REQ-38331-5.3.5.3-027" "REQ-38331-5.3.5.3-028"
  "REQ-38331-5.3.5.3-029"]
def systemInformation (f : Fields) : List Act :=
  when_ f.sib1 [.sib1]
    ++ when_ f.systemInfo (.systemInfo :: when_ f.allRequestedSibsAcquired [.stopT350])
    ++ when_ f.posSystemInfo [.posSib]

@[req "REQ-38331-5.3.5.3-030"]
def posStopsT350 (f : Fields) : List Act :=
  when_ (f.posSystemInfo && f.allRequestedSibsAcquired) [.stopT350]

@[req "REQ-38331-5.3.5.3-031" "REQ-38331-5.3.5.3-032" "REQ-38331-5.3.5.3-033"
  "REQ-38331-5.3.5.3-034"]
def networkParts (f : Fields) : List Act :=
  when_ f.otherConfig [.perform "5.3.5.9"] ++ when_ f.bapConfig [.perform "5.3.5.12"]
    ++ when_ f.ipRelease [.perform "5.3.5.12a.1.1"] ++ when_ f.ipAddMod [.perform "5.3.5.12a.1.2"]

@[req "REQ-38331-5.3.5.3-035" "REQ-38331-5.3.5.3-045" "REQ-38331-5.3.5.3-046"
  "REQ-38331-5.3.5.3-047"]
def conditionalAndSidelink (f : Fields) : List Act :=
  when_ f.conditional [.perform "5.3.5.13"] ++ when_ f.sidelink [.perform "5.3.5.14"]
    ++ when_ f.relay [.perform "5.3.5.15"] ++ when_ f.remote [.perform "5.3.5.16"]

@[req "REQ-38331-5.3.5.3-048" "REQ-38331-5.3.5.3-049" "REQ-38331-5.3.5.3-050"
  "REQ-38331-5.3.5.3-051"]
def pagingAndGaps (f : Fields) : List Act :=
  when_ f.paging [.perform "5.3.2.3"] ++ when_ f.v2xEutra [.perform "36.331 5.3.10"]
    ++ when_ f.fr2Gap [.perform "5.3.5.13c"] ++ when_ f.musimGap [.perform "5.3.5.9a"]

@[req "REQ-38331-5.3.5.3-062" "REQ-38331-5.3.5.3-063" "REQ-38331-5.3.5.3-064"]
def positioningAndAerial (f : Fields) : List Act :=
  (match f.txTeg with
    | some .setup => [.perform "5.7.14"]
    | some .release => [.perform "release positioning assistance configuration"]
    | none => [])
    ++ when_ f.aerial [.perform "aerial-Config"]

@[req "REQ-38331-5.3.5.3-065" "REQ-38331-5.3.5.3-066" "REQ-38331-5.3.5.3-067"]
def indirectPaths (f : Fields) : List Act :=
  when_ f.slIndirect [.perform "5.3.5.17.2.2"] ++ when_ f.n3cRemote [.perform "5.3.5.17.3.2"]
    ++ when_ f.n3cRelay [.perform "5.3.5.17.3.3"]

@[req "REQ-38331-5.3.5.3-068" "REQ-38331-5.3.5.3-069"]
def ltm (f : Fields) : List Act :=
  match f.ltm with
  | some .setup => [.perform "5.3.5.18.1"]
  | some .release => [.perform "5.3.5.18.7"]
  | none => []

@[req "REQ-38331-5.3.5.3-070" "REQ-38331-5.3.5.3-071" "REQ-38331-5.3.5.3-072"
  "REQ-38331-5.3.5.3-073"]
def ltmNrdc (f : Fields) : List Act :=
  match f.ltmNrdc with
  | some .setup =>
    when_ f.ltmScg [.perform "5.3.5.18.1"] ++ when_ f.skCounterRelease [.perform "5.3.5.18.10"]
      ++ when_ f.skCounterAddMod [.perform "5.3.5.18.9"]
  | some .release => [.perform "5.3.5.18.7"]
  | none => []

@[req "REQ-38331-5.3.5.3-074" "REQ-38331-5.3.5.3-075"]
def srsAggregation (f : Fields) : List Act :=
  match f.srsAggregation with
  | some .setup => [.perform "SRS bandwidth aggregation"]
  | some .release => [.perform "release SRS-PosResourceSetLinkedForAggBW"]
  | none => []

/-- An empty message causes nothing. -/
theorem nothing_included_nothing_done :
    bearersAndMeasurements {} ++ systemInformation {} ++ networkParts {}
      ++ conditionalAndSidelink {} ++ pagingAndGaps {} ++ ltm {} ++ ltmNrdc {} = [] := rfl

/-! ## Gap reporting and on demand SIB requests -/

/-- Which information the UE is configured to report or request. -/
structure Reporting where
  needForGaps : Bool := false
  needForNcsgNr : Bool := false
  needForNcsgEutra : Bool := false
  onDemandSib : Bool := false
  t350Running : Bool := false
  deriving Repr, DecidableEq

/-- A `setup` configures the reporting, a `release` removes it, and absence
leaves it. -/
def applySr (field : Option Sr) (old : Bool) : Bool :=
  match field with
  | some .setup => true
  | some .release => false
  | none => old

@[req "REQ-38331-5.3.5.3-036" "REQ-38331-5.3.5.3-037" "REQ-38331-5.3.5.3-038"
  "REQ-38331-5.3.5.3-039"]
def updateNrGapReporting (gaps ncsg : Option Sr) (r : Reporting) : Reporting :=
  { r with needForGaps := applySr gaps r.needForGaps, needForNcsgNr := applySr ncsg r.needForNcsgNr }

@[req "REQ-38331-5.3.5.3-040" "REQ-38331-5.3.5.3-041"]
def updateEutraGapReporting (ncsg : Option Sr) (r : Reporting) : Reporting :=
  { r with needForNcsgEutra := applySr ncsg r.needForNcsgEutra }

/-- Releasing the on demand SIB request also stops T350. -/
@[req "REQ-38331-5.3.5.3-042" "REQ-38331-5.3.5.3-043" "REQ-38331-5.3.5.3-044"]
def updateOnDemandSib (field : Option Sr) (r : Reporting) : Reporting :=
  { r with onDemandSib := applySr field r.onDemandSib,
           t350Running := r.t350Running && field != some .release }

theorem release_stops_t350 (r : Reporting) :
    (updateOnDemandSib (some .release) r).t350Running = false ∧
      (updateOnDemandSib (some .release) r).onDemandSib = false := by
  simp [updateOnDemandSib, applySr]

/-! ## Application layer measurements -/

structure AppConfig where
  id : Nat
  idleInactive : Bool
  plmns : List Nat
  deriving Repr, DecidableEq

structure AppState where
  configs : List AppConfig := []
  /-- Reports not yet fully given to lower layers. -/
  pending : List (Nat × Nat) := []
  released : List Nat := []
  deriving Repr, DecidableEq

/-- Release the idle/inactive configurations that satisfy `drop`: upper layers
are told, variables and pending reports go. -/
def releaseApp (drop : AppConfig → Bool) (s : AppState) : AppState :=
  let gone := (s.configs.filter fun c => c.idleInactive && drop c).map (·.id)
  { configs := s.configs.filter fun c => !(c.idleInactive && drop c),
    pending := s.pending.filter fun p => !gone.contains p.1,
    released := s.released ++ gone }

/-- A configuration whose PLMN list lacks the registered PLMN is released. -/
@[req "REQ-38331-5.3.5.3-052" "REQ-38331-5.3.5.3-053" "REQ-38331-5.3.5.3-054"
  "REQ-38331-5.3.5.3-055"]
def releaseOutsidePlmn (rplmn : Nat) (s : AppState) : AppState :=
  releaseApp (fun c => !c.plmns.contains rplmn) s

/-- Without `idleInactiveReportAllowed`, the idle/inactive ones are all
released. -/
@[req "REQ-38331-5.3.5.3-057" "REQ-38331-5.3.5.3-058" "REQ-38331-5.3.5.3-059"
  "REQ-38331-5.3.5.3-060"]
def releaseNotAllowed (s : AppState) : AppState := releaseApp (fun _ => true) s

theorem released_reports_discarded (drop : AppConfig → Bool) (s : AppState) (i : Nat)
    (c : AppConfig) (h : c ∈ s.configs) (hd : c.idleInactive && drop c = true) (hi : c.id = i) :
    ∀ p ∈ (releaseApp drop s).pending, p.1 ≠ i := by
  intro p hp hpi
  have := (List.mem_filter.mp hp).2
  have mem : i ∈ (s.configs.filter fun c => c.idleInactive && drop c).map (·.id) :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨h, hd⟩, hi⟩
  rw [hpi] at this
  simp [mem] at this

/-- With permission, the idle reporting runs after the completion message;
the configuration procedure then applies. -/
@[req "REQ-38331-5.3.5.3-056" "REQ-38331-5.3.5.3-061"]
def appLayerFollowUp (allowed hasIdleConfig : Bool) : List Act :=
  when_ (allowed && hasIdleConfig) [.perform "5.7.16.2 after completion"]
    ++ [.perform "5.3.5.13d"]

/-! ## Content of the completion message -/

structure DcRequest where
  single : Bool := false
  twoCarrier : Bool := false
  moreCarrier : Bool := false
  deriving Repr, DecidableEq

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
  | available (what : String)
  | sigLogMeasConfigAvailable (value : Bool)
  | gapInfo (what : String) (bands : List Nat)
  | appliedLtmCandidate (id : Nat)
  | closestLocations (refs : List Nat)
  | applicability (cell : Nat) (entries : List (Nat × Bool))
  deriving Repr, DecidableEq

def opt (c : Bool) (i : Item) : List Item := if c then [i] else []

/-- The uplink DC locations asked for by a cell group. -/
@[req "REQ-38331-5.3.5.3-076" "REQ-38331-5.3.5.3-077" "REQ-38331-5.3.5.3-078"
  "REQ-38331-5.3.5.3-079"]
def mcgDcLocations (r : DcRequest) (sul : Bool) : List Item :=
  opt r.single (.txDc false) ++ opt (r.single && sul) (.txDcSul false)
    ++ opt r.twoCarrier (.txDcTwo false) ++ opt r.moreCarrier (.txDcMore false)

@[req "REQ-38331-5.3.5.3-080" "REQ-38331-5.3.5.3-081" "REQ-38331-5.3.5.3-082"
  "REQ-38331-5.3.5.3-083"]
def scgDcLocations (r : DcRequest) (sul : Bool) : List Item :=
  opt r.single (.txDc true) ++ opt (r.single && sul) (.txDcSul true)
    ++ opt r.twoCarrier (.txDcTwo true) ++ opt r.moreCarrier (.txDcMore true)

theorem no_dc_request_no_dc (sul : Bool) : mcgDcLocations {} sul = [] := rfl

structure CondExec where
  applied : Bool := false
  syncInMcg : Bool := false
  condId : Nat := 0
  newSkCounter : Option Nat := none
  psCellForCho : Option Nat := none
  deriving Repr, DecidableEq

/-- The SCG responses, and what a conditional execution tells. -/
@[req "REQ-38331-5.3.5.3-084" "REQ-38331-5.3.5.3-085" "REQ-38331-5.3.5.3-086"
  "REQ-38331-5.3.5.3-087"]
def scgResponses (eutraScg nrScg : Bool) (e : CondExec) : List Item :=
  opt eutraScg .eutraScgResponse ++ opt nrScg .nrScgResponse ++
    (if nrScg && e.applied && !e.syncInMcg then
      .selectedCondReconfig e.condId :: (e.newSkCounter.map .selectedSkCounter).toList
    else [])

@[req "REQ-38331-5.3.5.3-088"]
def selectedPsCell (nrScg : Bool) (e : CondExec) : List Item :=
  if nrScg && e.applied then (e.psCellForCho.map .selectedPsCell).toList else []

structure Logs where
  loggedNr : Bool := false
  loggedForThisNetwork : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  sigType : Bool := false
  t330Running : Bool := false
  anyLogged : Bool := false
  connEstFailHere : Bool := false
  rlfHere : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.5.3-089" "REQ-38331-5.3.5.3-090" "REQ-38331-5.3.5.3-091"]
def loggedMeasurements (l : Logs) : List Item :=
  if l.loggedNr && l.loggedForThisNetwork then
    .available "logMeas" :: opt l.bluetooth (.available "logMeasBT")
      ++ opt l.wlan (.available "logMeasWLAN")
  else []

/-- `sigLogMeasConfigAvailable`: true while T330 runs, false afterwards if
something was logged. -/
@[req "REQ-38331-5.3.5.3-092" "REQ-38331-5.3.5.3-093"]
def sigLogAvailability (l : Logs) : List Item :=
  if l.sigType then
    if l.t330Running then [.sigLogMeasConfigAvailable true]
    else opt l.anyLogged (.sigLogMeasConfigAvailable false)
  else []

@[req "REQ-38331-5.3.5.3-094" "REQ-38331-5.3.5.3-095"]
def failureInfo (l : Logs) : List Item :=
  opt l.connEstFailHere (.available "connEstFailInfo") ++ opt l.rlfHere (.available "rlf-Info")

structure SuccessReports where
  hoConfigured : Bool := false
  /-- The message is a cell selection conditional reconfiguration or an MCG
  LTM switch, for which no new report is determined. -/
  excluded : Bool := false
  t316Running : Bool := false
  hoInfoHere : Bool := false
  ltmHoSupported : Bool := false
  psCellInfoHere : Bool := false
  deriving Repr, DecidableEq

inductive HoAction where
  | determine
  | releaseConfig
  deriving Repr, DecidableEq

/-- The successful handover report is determined after random access, unless
T316 was running, when the configuration is released instead. -/
@[req "REQ-38331-5.3.5.3-096" "REQ-38331-5.3.5.3-097"]
def successHandover (s : SuccessReports) : Option HoAction :=
  if s.hoConfigured && !s.excluded then
    some (if s.t316Running then .releaseConfig else .determine)
  else none

@[req "REQ-38331-5.3.5.3-098" "REQ-38331-5.3.5.3-099" "REQ-38331-5.3.5.3-100"
  "REQ-38331-5.3.5.3-152"]
def successAvailability (s : SuccessReports) : List Item × Bool :=
  (opt s.hoInfoHere (.available "successHO-Info")
    ++ opt s.psCellInfoHere (.available "successPSCell-Info"), true)

theorem success_config_released (s : SuccessReports) : (successAvailability s).2 = true := rfl

/-- Without `retainLoggedMeasurements` the CSI log is discarded, otherwise its
availability is told. -/
@[req "REQ-38331-5.3.5.3-101" "REQ-38331-5.3.5.3-102"]
def csiLog (retain : Bool) (entries : Nat) : List Item × Nat :=
  if retain then (opt (entries != 0) (.available "csi-LogMeas"), entries) else ([], 0)

theorem retained_csi_log_kept (n : Nat) : (csiLog true n).2 = n := rfl

/-- The gap requirement information, when configured and asked for or
changed. -/
@[req "REQ-38331-5.3.5.3-103" "REQ-38331-5.3.5.3-104"]
def needForGaps (configured included changed : Bool) (supported : List Nat)
    (filter : Option (List Nat)) : List Item :=
  if configured && (included || changed) then
    [.gapInfo "intraFreq-needForGap" [],
      .gapInfo "interFreq-needForGap" (filter.elim supported fun f => supported.filter f.contains)]
  else []

/-- The interruption lists mirror the gap lists, with an indication where no
gap is needed. -/
@[req "REQ-38331-5.3.5.3-105" "REQ-38331-5.3.5.3-106" "REQ-38331-5.3.5.3-107"
  "REQ-38331-5.3.5.3-108"]
def interruptionList (needGap : List Bool) (interrupts : Nat → Bool) : List (Option Bool) :=
  needGap.mapIdx fun i gap => if gap then none else some (interrupts i)

theorem interruption_entries_match (g : List Bool) (f : Nat → Bool) :
    (interruptionList g f).length = g.length := by
  simp [interruptionList]

@[req "REQ-38331-5.3.5.3-109" "REQ-38331-5.3.5.3-110"]
def needForNcsg (configured included changed : Bool) (supported : List Nat)
    (filter : Option (List Nat)) : List Item :=
  if configured && (included || changed) then
    [.gapInfo "intraFreq-needForNCSG" [],
      .gapInfo "interFreq-needForNCSG" (filter.elim supported fun f => supported.filter f.contains)]
  else []

@[req "REQ-38331-5.3.5.3-111" "REQ-38331-5.3.5.3-112" "REQ-38331-5.3.5.3-113"]
def otherAvailability (ltmHoInfo flightPathUpdated appIdleUnsent : Bool) : List Item :=
  opt ltmHoInfo (.available "successHO-Info") ++ opt flightPathUpdated (.available "flightPathInfo")
    ++ opt appIdleUnsent (.available "measConfigReportAppLayer")

@[req "REQ-38331-5.3.5.3-114" "REQ-38331-5.3.5.3-115" "REQ-38331-5.3.5.3-116"]
def ltmAndLocation (applied : Option Nat) (overSrb1 : Bool) (skCounter : Option Nat)
    (locations : Option (List Nat)) : List Item :=
  (match applied with
    | some c =>
      .appliedLtmCandidate c :: (if overSrb1 then (skCounter.map .selectedSkCounter).toList else [])
    | none => [])
    ++ (locations.map .closestLocations).toList

/-- One applicability entry per serving cell concerned, saying for each report
or set configuration whether it applies. -/
@[req "REQ-38331-5.3.5.3-117" "REQ-38331-5.3.5.3-118" "REQ-38331-5.3.5.3-119"]
def applicabilityReport (cells : List (Nat × List Nat)) (applicable : Nat → Bool) : List Item :=
  cells.map fun c => .applicability c.1 (c.2.map fun r => (r, applicable r))

@[req "REQ-38331-5.3.5.3-120" "REQ-38331-5.3.5.3-121"]
def applicabilitySets (cell : Nat) (sets : List Nat) (applicable : Nat → Bool) : Item :=
  .applicability cell (sets.map fun s => (s, applicable s))

/-! ## Submission -/

inductive Route where
  | eutraMcgTransfer
  | eutraResumeComplete
  | eutraReconfigurationComplete
  | srb3
  | srb1EmbeddedNr
  | srb1
  deriving Repr, DecidableEq

structure EnDc where
  viaEutra : Bool
  cpcFromEutra : Bool := false
  inResume : Bool := false
  overSrb3InMrdc : Bool := false
  deriving Repr, DecidableEq

/-- Where the completion goes in (NG)EN-DC. -/
@[req "REQ-38331-5.3.5.3-122" "REQ-38331-5.3.5.3-123" "REQ-38331-5.3.5.3-124"
  "REQ-38331-5.3.5.3-130"]
def routeEnDc (c : EnDc) : Route :=
  if c.viaEutra then
    if c.cpcFromEutra then .eutraMcgTransfer
    else if c.inResume then .eutraResumeComplete
    else .eutraReconfigurationComplete
  else if c.overSrb3InMrdc then .eutraReconfigurationComplete
  else .srb3

/-- In NR-DC: within the MR-DC SCG configuration, a conditional or LTM
execution reports through SRB1; SRB3 and SRB1 otherwise. -/
@[req "REQ-38331-5.3.5.3-134" "REQ-38331-5.3.5.3-135" "REQ-38331-5.3.5.3-150"
  "REQ-38331-5.3.5.3-153"]
def routeNr (withinNrScg conditionalOrLtm overSrb3 inMrdcTransfer : Bool) : Option Route :=
  if withinNrScg then (if conditionalOrLtm then some .srb1EmbeddedNr else none)
  else if overSrb3 then (if inMrdcTransfer then some .srb1 else some .srb3)
  else some .srb1

theorem mcg_message_answered_on_srb1 (c m : Bool) : routeNr false c false m = some .srb1 := rfl

@[req "REQ-38331-5.3.5.3-157"]
def routeDefault : Route := .srb1

/-! ## SCG activation and random access -/

inductive ScgStep where
  | activate
  | activateWithoutSn
  | deactivate
  | randomAccess (onPsCell : Bool)
  | releaseSuccessPsCellConfig
  | determineSuccessPsCell
  | procedureEnds
  deriving Repr, DecidableEq

structure Scg where
  /-- `scg-State` present: the SCG is deactivated. -/
  deactivate : Bool
  withSync : Bool := false
  wasDeactivated : Bool := false
  /-- `bfd-and-RLM` was not set, or lower layers need random access. -/
  needsRa : Bool := false
  skipRa : Bool := false
  successPsCellConfigured : Bool := false
  deriving Repr, DecidableEq

/-- SCG activation: a reconfiguration with sync starts random access, and so
does reactivating a deactivated SCG that needs it. -/
@[req "REQ-38331-5.3.5.3-125" "REQ-38331-5.3.5.3-126" "REQ-38331-5.3.5.3-127"
  "REQ-38331-5.3.5.3-129"]
def activationEnDc (c : Scg) : List ScgStep :=
  .activate ::
    if c.withSync then [.randomAccess true]
    else if c.wasDeactivated && c.needsRa then [.randomAccess false]
    else [.procedureEnds]

@[req "REQ-38331-5.3.5.3-128" "REQ-38331-5.3.5.3-132" "REQ-38331-5.3.5.3-133"]
def deactivation : List ScgStep := [.deactivate, .procedureEnds]

theorem deactivation_without_random_access (b : Bool) : ScgStep.randomAccess b ∉ deactivation := by
  cases b <;> decide

@[req "REQ-38331-5.3.5.3-131"]
def raOnSpCellViaSrb3 (withSync : Bool) : List ScgStep :=
  if withSync then [.randomAccess false] else [.procedureEnds]

/-- NR-DC activation: random access unless lower layers skip it, then the
successful PSCell report where configured. -/
@[req "REQ-38331-5.3.5.3-136" "REQ-38331-5.3.5.3-137" "REQ-38331-5.3.5.3-138"
  "REQ-38331-5.3.5.3-139"]
def activationNrDc (c : Scg) : List ScgStep :=
  .activate ::
    if c.withSync then
      (if c.skipRa then [] else [.randomAccess true])
        ++ (if c.successPsCellConfigured then [.determineSuccessPsCell] else [])
    else if c.wasDeactivated && c.needsRa then [.randomAccess true]
    else [.procedureEnds]

@[req "REQ-38331-5.3.5.3-140" "REQ-38331-5.3.5.3-141" "REQ-38331-5.3.5.3-142"]
def deactivationNrDc (withSync : Bool) : List ScgStep :=
  [.deactivate] ++ (if withSync then [.releaseSuccessPsCellConfig] else []) ++ [.procedureEnds]

@[req "REQ-38331-5.3.5.3-143" "REQ-38331-5.3.5.3-144" "REQ-38331-5.3.5.3-145"
  "REQ-38331-5.3.5.3-151"]
def scgOverSrb3 (c : Scg) : List ScgStep :=
  if c.withSync then
    .randomAccess true :: (if c.successPsCellConfigured then [.determineSuccessPsCell] else [])
  else [.procedureEnds]

@[req "REQ-38331-5.3.5.3-146" "REQ-38331-5.3.5.3-147" "REQ-38331-5.3.5.3-148"
  "REQ-38331-5.3.5.3-149"]
def scgOverSrb3Deactivated (withSync : Bool) : List ScgStep := deactivationNrDc withSync

/-- On SRB3 without a transfer, and on SRB1 without the SCG configuration. -/
@[req "REQ-38331-5.3.5.3-154" "REQ-38331-5.3.5.3-155"]
def scgChangeByMcg (nrDc hasMrdc scgState : Bool) : List ScgStep :=
  if nrDc && !hasMrdc then
    if scgState then [.deactivate] else [.activateWithoutSn]
  else []

theorem mrdc_config_decides_itself (s : Bool) : scgChangeByMcg true true s = [] := rfl

/-- TA reporting after a reconfiguration with sync, and the bearers suspended
by re-establishment resume with the first reconfiguration after it. -/
@[req "REQ-38331-5.3.5.3-156" "REQ-38331-5.3.5.3-158"]
def afterSubmission (mcgSync taReport taSupported firstAfterReestablishment : Bool) :
    List String :=
  (if mcgSync && taReport && taSupported then ["indicate TA report initiation"] else [])
    ++ (if firstAfterReestablishment then ["resume suspended bearers"] else [])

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

/-! ## Conditional reconfiguration bookkeeping -/

structure Entry where
  condId : Nat
  /-- Present for a subsequent conditional reconfiguration. -/
  subsequent : Option (List (Nat × List Nat)) := none
  execution : List Nat := []
  deriving Repr, DecidableEq

/-- A subsequent configuration replaces the execution conditions of the
entries it names. -/
@[req "REQ-38331-5.3.5.3-178" "REQ-38331-5.3.5.3-179"]
def updateConditions (next : List (Nat × List Nat)) (entries : List Entry) : List Entry :=
  entries.map fun e =>
    match next.find? (·.1 == e.condId) with
    | some (_, conds) => { e with execution := conds }
    | none => e

theorem update_keeps_entries (n : List (Nat × List Nat)) (es : List Entry) :
    (updateConditions n es).map (·.condId) = es.map (·.condId) := by
  unfold updateConditions
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split <;> rfl

/-- After a sync, only the entries of subsequent configurations stay. -/
@[req "REQ-38331-5.3.5.3-180" "REQ-38331-5.3.5.3-181"]
def pruneEntries (entries : List Entry) : List Entry := entries.filter (·.subsequent.isSome)

structure MeasId where
  id : Nat
  object : Nat
  report : Nat
  condTrigger : Bool
  deriving Repr, DecidableEq

/-- The measurement identities for conditional triggers that neither a
subsequent configuration nor LTM still uses are removed, with their report
configurations and objects. -/
@[req "REQ-38331-5.3.5.3-184"]
def pruneMeasIds (used : List Nat) (ids : List MeasId) : List MeasId :=
  ids.filter fun m => !m.condTrigger || used.contains m.id

@[req "REQ-38331-5.3.5.3-182"]
def orphanReports (used : List Nat) (ids : List MeasId) : List Nat :=
  (ids.filter fun m => m.condTrigger &&
      !(ids.any fun k => k.report == m.report && used.contains k.id)).map (·.report)

@[req "REQ-38331-5.3.5.3-183"]
def orphanObjects (used : List Nat) (ids : List MeasId) : List Nat :=
  (ids.filter fun m => ids.all (fun k => k.object != m.object || k.condTrigger) &&
      !(ids.any fun k => k.object == m.object && used.contains k.id)).map (·.object)

theorem used_and_ordinary_ids_kept (u : List Nat) (ids : List MeasId) (m : MeasId) (h : m ∈ ids)
    (k : m.condTrigger = false ∨ m.id ∈ u) : m ∈ pruneMeasIds u ids := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  cases k with
  | inl k => simp [k]
  | inr k => simp [k]

/-! ## Messages to resend or send again after a sync -/

structure Recent where
  assistanceSentLastSecond : Bool := false
  assistanceConfigured : Bool := false
  conditionalOrLtm : Bool := false
  sidelinkSentLastSecond : Bool := false
  sib12 : Bool := false
  reportPending : Bool := false
  reportSegmented : Bool := false
  segmentationAllowed : Bool := false
  mbsSentLastSecond : Bool := false
  targetMbs : Bool := false
  deriving Repr, DecidableEq

/-- Assistance information sent just before, or since a conditional or LTM
execution, is sent again, restarting its timers. -/
@[req "REQ-38331-5.3.5.3-185" "REQ-38331-5.3.5.3-186" "REQ-38331-5.3.5.3-187"]
def resendAssistance (r : Recent) : List String :=
  if r.assistanceConfigured && (r.assistanceSentLastSecond || r.conditionalOrLtm) then
    ["UEAssistanceInformation", "restart prohibit timer", "restart leave or wait timer"]
  else []

@[req "REQ-38331-5.3.5.3-188"]
def resendSidelinkInfo (r : Recent) : Bool :=
  r.sib12 && (r.sidelinkSentLastSecond || r.conditionalOrLtm)

inductive Resend where
  | segments
  | discardSegments
  | message
  deriving Repr, DecidableEq

/-- An unacknowledged application layer report is submitted again; segments are
discarded if segmentation is no longer allowed. -/
@[req "REQ-38331-5.3.5.3-189" "REQ-38331-5.3.5.3-190" "REQ-38331-5.3.5.3-191"]
def resendReport (r : Recent) : Option Resend :=
  if !r.reportPending then none
  else if r.reportSegmented then
    some (if r.segmentationAllowed then .segments else .discardSegments)
  else some .message

theorem nothing_pending_nothing_resent (r : Recent) (h : r.reportPending = false) :
    resendReport r = none := by
  simp [resendReport, h]

@[req "REQ-38331-5.3.5.3-192"]
def reportSessionStatus (conditional transmissionOfStartStop changed : Bool) : Bool :=
  conditional && transmissionOfStartStop && changed

@[req "REQ-38331-5.3.5.3-193" "REQ-38331-5.3.5.3-194"]
def resendMbsInterest (r : Recent) : List String :=
  (if r.targetMbs && (r.mbsSentLastSecond || r.conditionalOrLtm) then ["MBSInterestIndication"]
    else []) ++ ["procedure ends"]

end FiveGLean.TS38331.ReconfigContent
