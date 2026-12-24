/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.MeasConfig

/-!
# TS 38.331 clause 5.5.3: performing measurements

What a UE with a `VarMeasConfig` measures: the serving cell quantities, then,
for each measurement identity, CGI, delay, neighbour, SFTD and CLI
measurements; how cell results are built from beams, the layer 3 filter, relay
and Rx-Tx measurements, and the sidelink channel busy ratio.

Fields of the reporting configurations and measurement objects that
`VarMeasConfig` does not keep are inputs. Measurement values are integers in one
unit; the physical layer definitions are those of TS 38.215.
-/

namespace FiveGLean.TS38331.MeasPerf

open FiveGLean.Spec
open MeasCfg (VarMeas MeasId ReportConfig ReportType ObjRat MeasTimer)

/-! ## Configuration -/

/-- The reference signal of a derivation. -/
inductive Rs where
  | ssb
  | csiRs
  deriving Repr, DecidableEq

/-- RSRP with RSRQ, or SINR. -/
inductive Family where
  | rsrpRsrq
  | sinr
  deriving Repr, DecidableEq

/-- The fields of a reporting configuration that `VarMeasConfig` does not
keep. -/
structure ReportInfo where
  /-- `rsType`. -/
  rs : Rs := .ssb
  /-- SINR is a trigger or reporting quantity. -/
  sinr : Bool := false
  /-- `reportQuantityRS-Indexes` and `maxNrofRS-IndexesToReport`. -/
  rsIndexes : Bool := false
  /-- The event is `eventD1`, `eventD2`, `condEventD1` or `condEventD2`. -/
  eventD : Bool := false
  /-- The event is `condEventT1`. -/
  eventT1 : Bool := false
  /-- `ul-ExcessDelayConfig` rather than `ul-DelayValueConfig`. -/
  excessDelay : Bool := false
  /-- `measRSSI-ReportConfig`. -/
  rssiConfig : Bool := false
  /-- The `reportType` is `cli-Periodical` or `cli-EventTriggered`. -/
  cli : Bool := false
  /-- `reportSFTD-Meas` is true. -/
  sftdMeas : Bool := false
  /-- `reportSFTD-NeighMeas`. -/
  sftdNeighMeas : Bool := false
  reportRsrp : Bool := false
  deriving Repr, DecidableEq

structure Cfg where
  /-- By `reportConfigId`. -/
  report : Nat → ReportInfo
  /-- By `measObjectId`: `ssb-ConfigMobility` is configured. -/
  ssbMobility : Nat → Bool := fun _ => true
  /-- By `measObjectId`: `CSI-RS-ResourceConfigMobility` is configured. -/
  csiMobility : Nat → Bool := fun _ => true

/-! ## Serving cells (5.5.3.1) -/

structure ServingCell where
  index : Nat
  /-- `servingCellMO` and `servingCellMO-OD`. -/
  mo : Option Nat := none
  moOd : Option Nat := none
  /-- `absoluteFrequencySSB` is configured in `ServingCellConfigCommon`. -/
  ssbConfigured : Bool := true
  /-- `od-ssb` has its own `od-SSB-AbsoluteFrequency`. -/
  odOwnFrequency : Bool := false
  /-- OD-SSB transmission is activated. -/
  odActivated : Bool := false
  deriving Repr

/-- Which case of 5.5.3.1 applies. -/
inductive Case where
  /-- The always-on SSB and CSI-RS of `servingCellMO`. -/
  | alwaysOn
  /-- No SSB at all: CSI-RS only. -/
  | csiOnly
  /-- On demand SSB, with `servingCellMO-OD`. -/
  | onDemand
  deriving Repr, DecidableEq

def ssbCase (c : ServingCell) : Case :=
  if c.ssbConfigured then
    if c.odOwnFrequency && c.odActivated then .onDemand else .alwaysOn
  else if c.odActivated then .onDemand else .csiOnly

/-- One derivation: per beam (filtered at layer 3) or per cell. -/
structure Derivation where
  cell : Nat
  family : Family
  rs : Rs
  perBeam : Bool
  /-- Measured on `servingCellMO-OD` rather than `servingCellMO`. -/
  onDemandObject : Bool := false
  deriving Repr, DecidableEq

/-- Whether some identity asks for a quantity family on a reference signal of a
serving cell object, and then whether one of them also asks for beam
results. -/
def wanted (s : VarMeas) (c : Cfg) (f : Family) (rs : Rs) (mo : Nat) : Option Bool :=
  let mobility := match rs with
    | .ssb => c.ssbMobility mo
    | .csiRs => c.csiMobility mo
  let asking := s.measIds.filter fun m =>
    (c.report m.report).rs == rs && (f == .rsrpRsrq || (c.report m.report).sinr)
  if mobility && !asking.isEmpty then some (asking.any fun m => (c.report m.report).rsIndexes)
  else none

/-- The derivations of one reference signal on a configured serving cell
object. -/
def derivations (s : VarMeas) (c : Cfg) (cell : Nat) (f : Family) (rs : Rs) (mo : Option Nat)
    (od : Bool) : List Derivation :=
  match mo.bind (wanted s c f rs) with
  | none => []
  | some beams => (if beams then [⟨cell, f, rs, true, od⟩] else []) ++ [⟨cell, f, rs, false, od⟩]

@[req "REQ-38331-5.5.3.1-004" "REQ-38331-5.5.3.1-005" "REQ-38331-5.5.3.1-006"
  "REQ-38331-5.5.3.1-007"]
def rsrpAlwaysOn (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  if ssbCase x = .alwaysOn then
    derivations s c x.index .rsrpRsrq .ssb x.mo false ++
      derivations s c x.index .rsrpRsrq .csiRs x.mo false
  else []

@[req "REQ-38331-5.5.3.1-008" "REQ-38331-5.5.3.1-009"]
def rsrpCsiOnly (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  if ssbCase x = .csiOnly then derivations s c x.index .rsrpRsrq .csiRs x.mo false else []

@[req "REQ-38331-5.5.3.1-010" "REQ-38331-5.5.3.1-011" "REQ-38331-5.5.3.1-012"
  "REQ-38331-5.5.3.1-013"]
def rsrpOnDemand (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  if ssbCase x = .onDemand then
    derivations s c x.index .rsrpRsrq .ssb x.moOd true ++
      derivations s c x.index .rsrpRsrq .csiRs x.moOd true
  else []

@[req "REQ-38331-5.5.3.1-014" "REQ-38331-5.5.3.1-015" "REQ-38331-5.5.3.1-016"
  "REQ-38331-5.5.3.1-017"]
def sinrAlwaysOn (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  if ssbCase x = .alwaysOn then
    derivations s c x.index .sinr .ssb x.mo false ++ derivations s c x.index .sinr .csiRs x.mo false
  else []

@[req "REQ-38331-5.5.3.1-018" "REQ-38331-5.5.3.1-019"]
def sinrCsiOnly (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  if ssbCase x = .csiOnly then derivations s c x.index .sinr .csiRs x.mo false else []

@[req "REQ-38331-5.5.3.1-020" "REQ-38331-5.5.3.1-021" "REQ-38331-5.5.3.1-022"
  "REQ-38331-5.5.3.1-023"]
def sinrOnDemand (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  if ssbCase x = .onDemand then
    derivations s c x.index .sinr .ssb x.moOd true ++
      derivations s c x.index .sinr .csiRs x.moOd true
  else []

/-- All derivations of a serving cell. -/
def servingDerivations (s : VarMeas) (c : Cfg) (x : ServingCell) : List Derivation :=
  rsrpAlwaysOn s c x ++ rsrpCsiOnly s c x ++ rsrpOnDemand s c x ++
    sinrAlwaysOn s c x ++ sinrCsiOnly s c x ++ sinrOnDemand s c x

/-! ## Measurement identities (5.5.3.1) -/

/-- CGI measurements while T321 runs. -/
inductive CgiStep where
  | measureWithAutonomousGaps
  | measureInIdlePeriods
  | acquireNrSib1
  | acquireEutraSib1
  deriving Repr, DecidableEq

inductive SftdCell where
  | eutraPsCell
  | nrPsCell
  | nrNeighbours
  deriving Repr, DecidableEq

/-- One measurement task of an identity (`measId`) on its object (`obj`). -/
inductive Task where
  | derive (d : Derivation)
  | cgi (measId obj : Nat) (step : CgiStep)
  | ignoreObject (measId obj : Nat)
  /-- The PDCP layer measures the uplink delay, or excess delay, of a DRB. -/
  | pdcpDelay (excess : Bool) (drb : Nat)
  | beams (measId obj : Nat) (rs : Rs)
  | cells (measId obj : Nat) (rs : Rs)
  /-- Neighbouring cells of E-UTRA or UTRA-FDD. -/
  | interRat (measId obj : Nat)
  | candidateRelays (measId obj : Nat)
  | rssiAndOccupancy (measId obj : Nat)
  | sftd (measId : Nat) (cell : SftdCell) (idlePeriods : Bool)
  | sftdRsrp (measId : Nat) (cell : SftdCell) (ssbBased : Bool)
  | cli (measId obj : Nat)
  | evaluate (measId : Nat)
  deriving Repr, DecidableEq

/-- How a `condTriggerConfig` identity is used by the conditional
reconfiguration. -/
inductive CondUse where
  | notIndicated
  /-- Indicated by `condExecutionCond` or `condExecutionCondPSCell` of the MCG
  `VarConditionalReconfig`, on an MCG identity. -/
  | mcgExecution
  /-- Indicated by one of the other conditions of the list. -/
  | otherExecution
  deriving Repr, DecidableEq

/-- `s-MeasureConfig`: a threshold on the SpCell RSRP of one reference
signal. -/
inductive SMeasure where
  | absent
  | ssbRsrp (threshold : Int)
  | csiRsrp (threshold : Int)
  deriving Repr, DecidableEq

/-- What is known outside `VarMeasConfig`. -/
structure Facts where
  /-- A gap configuration is set up, or the identity needs none. -/
  gapOk : Nat → Bool := fun _ => true
  condUse : Nat → CondUse := fun _ => .notIndicated
  /-- The `reportCGI` cell is an NR cell that broadcasts SIB1. -/
  nrCellWithSib1 : Nat → Bool := fun _ => false
  eutraCell : Nat → Bool := fun _ => false
  /-- `numberOfReportsSent` of the `measId`. -/
  reportsSent : Nat → Nat := fun _ => 0
  sMeasure : SMeasure := .absent
  /-- The SpCell RSRP on SSB and on CSI-RS, after layer 3 filtering. -/
  spSsb : Int := 0
  spCsi : Int := 0
  drbs : List Nat := []

def typeOf (s : VarMeas) (m : MeasId) : Option ReportType :=
  (s.reports.find? (·.id == m.report)).map (·.type)

def ratOf (s : VarMeas) (m : MeasId) : Option ObjRat :=
  (s.objects.find? (·.id == m.obj)).map (·.rat)

/-- `ul-DelayValueConfig` or `ul-ExcessDelayConfig` is configured. -/
def delayOnly (s : VarMeas) (m : MeasId) : Bool :=
  (s.reports.find? (·.id == m.report)).any (·.delayConfig)

@[req "REQ-38331-5.5.3.1-024" "REQ-38331-5.5.3.1-025" "REQ-38331-5.5.3.1-026"
  "REQ-38331-5.5.3.1-027"]
def cgiTasks (s : VarMeas) (f : Facts) (m : MeasId) : List Task :=
  match typeOf s m with
  | some (.reportCgi autonomousGaps) =>
    if s.timers.any (fun t => t.1 == m.id && t.2 matches .t321 _) then
      .cgi m.id m.obj (if autonomousGaps then .measureWithAutonomousGaps
          else .measureInIdlePeriods) ::
        ((if f.nrCellWithSib1 m.id then [.cgi m.id m.obj .acquireNrSib1] else []) ++
          (if f.eutraCell m.id then [.cgi m.id m.obj .acquireEutraSib1] else []))
    else []
  | _ => []

/-- Uplink PDCP delay configurations ignore the measurement object and have the
delay of each DRB measured. -/
@[req "REQ-38331-5.5.3.1-028" "REQ-38331-5.5.3.1-029"]
def delayTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  if delayOnly s m then
    .ignoreObject m.id m.obj :: f.drbs.map (.pdcpDelay (c.report m.report).excessDelay)
  else []

/-- The reporting configurations whose neighbouring cells are measured. -/
def measuresNeighbours (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : Bool :=
  !delayOnly s m && !(c.report m.report).cli &&
    match typeOf s m with
    | some .periodical => true
    | some .eventTriggered => !(c.report m.report).eventD
    | some .condTrigger =>
      match f.condUse m.id with
      | .notIndicated => false
      | .mcgExecution => !((c.report m.report).eventD || (c.report m.report).eventT1)
      | .otherExecution => true
    | _ => false

/-- Neighbour measurements are needed when there is no threshold or the SpCell
is below it. -/
def sMeasureAllows (s : SMeasure) (spSsb spCsi : Int) : Bool :=
  match s with
  | .absent => true
  | .ssbRsrp t => decide (spSsb < t)
  | .csiRsrp t => decide (spCsi < t)

/-- The conditions above the technology of the measurement object: gaps, the
reporting configuration and `s-MeasureConfig`. -/
def neighbourGate (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : Bool :=
  measuresNeighbours s c f m && f.gapOk m.id && sMeasureAllows f.sMeasure f.spSsb f.spCsi

@[req "REQ-38331-5.5.3.1-030" "REQ-38331-5.5.3.1-031"]
def nrCsiRsTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  match ratOf s m with
  | some (.nr _) =>
    if neighbourGate s c f m && (c.report m.report).rs == .csiRs then
      (if (c.report m.report).rsIndexes then [.beams m.id m.obj .csiRs] else []) ++
        [.cells m.id m.obj .csiRs]
    else []
  | _ => []

@[req "REQ-38331-5.5.3.1-032" "REQ-38331-5.5.3.1-033"]
def nrSsbTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  match ratOf s m with
  | some (.nr _) =>
    if neighbourGate s c f m && (c.report m.report).rs == .ssb then
      (if (c.report m.report).rsIndexes then [.beams m.id m.obj .ssb] else []) ++
        [.cells m.id m.obj .ssb]
    else []
  | _ => []

@[req "REQ-38331-5.5.3.1-034" "REQ-38331-5.5.3.1-035" "REQ-38331-5.5.3.1-036"]
def otherRatTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  if neighbourGate s c f m then
    match ratOf s m with
    | some .eutra => [.interRat m.id m.obj]
    | some .utraFdd => [.interRat m.id m.obj]
    | some .relayUe => [.candidateRelays m.id m.obj]
    | _ => []
  else []

/-- RSSI and channel occupancy are measured whatever `s-MeasureConfig` says. -/
@[req "REQ-38331-5.5.3.1-037"]
def rssiTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  if measuresNeighbours s c f m && f.gapOk m.id && (c.report m.report).rssiConfig then
    [.rssiAndOccupancy m.id m.obj]
  else []

/-- SFTD towards the PSCell, until it has been reported once. -/
@[req "REQ-38331-5.5.3.1-054" "REQ-38331-5.5.3.1-055" "REQ-38331-5.5.3.1-056"
  "REQ-38331-5.5.3.1-057"]
def pscellSftdTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  match typeOf s m with
  | some (.reportSftd _) =>
    if f.reportsSent m.id < 1 && (c.report m.report).sftdMeas then
      let rsrp (t : Task) := if (c.report m.report).reportRsrp then [t] else []
      match ratOf s m with
      | some .eutra =>
        .sftd m.id .eutraPsCell false :: rsrp (.sftdRsrp m.id .eutraPsCell false)
      | some (.nr _) => .sftd m.id .nrPsCell false :: rsrp (.sftdRsrp m.id .nrPsCell true)
      | _ => []
    else []
  | _ => []

/-- SFTD towards NR neighbouring cells, until it has been reported once. -/
@[req "REQ-38331-5.5.3.1-058" "REQ-38331-5.5.3.1-059" "REQ-38331-5.5.3.1-060"]
def neighbourSftdTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  match typeOf s m, ratOf s m with
  | some (.reportSftd drx), some (.nr _) =>
    if f.reportsSent m.id < 1 && !(c.report m.report).sftdMeas &&
        (c.report m.report).sftdNeighMeas then
      .sftd m.id .nrNeighbours drx ::
        (if (c.report m.report).reportRsrp then [.sftdRsrp m.id .nrNeighbours true] else [])
    else []
  | _, _ => []

@[req "REQ-38331-5.5.3.1-061"]
def cliTasks (c : Cfg) (m : MeasId) : List Task :=
  if (c.report m.report).cli then [.cli m.id m.obj] else []

/-- Everything one identity asks for, then the evaluation of its reporting
criteria (5.5.4), except for conditional triggers. -/
def identityTasks (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) : List Task :=
  cgiTasks s f m ++ delayTasks s c f m ++ nrCsiRsTasks s c f m ++ nrSsbTasks s c f m ++
    otherRatTasks s c f m ++ rssiTasks s c f m ++ pscellSftdTasks s c f m ++
    neighbourSftdTasks s c f m ++ cliTasks c m ++
    (if typeOf s m = some .condTrigger then [] else [.evaluate m.id])

/-- The measurements of a UE with a `VarMeasConfig`. -/
def performMeasurements (s : VarMeas) (c : Cfg) (f : Facts) (serving : List ServingCell) :
    List Task :=
  (serving.flatMap (servingDerivations s c)).map .derive ++
    s.measIds.flatMap (identityTasks s c f)

/-! ## Layer 3 filtering (5.5.3.2) -/

/-- `F_n = (1 - a) F_{n-1} + a M_n` with `a = num / den`; the first
measurement initialises the filter. -/
def l3Filter (num den : Nat) (previous : Option Int) (m : Int) : Int :=
  match previous with
  | none => m
  | some f => (((den - num : Nat) : Int) * f + (num : Int) * m) / (den : Int)

/-- A filtered value lies between the previous value and the new
measurement. -/
theorem l3Filter_between (num den : Nat) (f m lo hi : Int) (hd : 0 < den) (hn : num ≤ den)
    (hf : lo ≤ f) (hf' : f ≤ hi) (hm : lo ≤ m) (hm' : m ≤ hi) :
    lo ≤ l3Filter num den (some f) m ∧ l3Filter num den (some f) m ≤ hi := by
  have hden : (0 : Int) < (den : Int) := by omega
  have hsum : ((den - num : Nat) : Int) + (num : Int) = (den : Int) := by omega
  have ha : (0 : Int) ≤ ((den - num : Nat) : Int) := Int.natCast_nonneg _
  have hb : (0 : Int) ≤ (num : Int) := Int.natCast_nonneg _
  have low : lo * (den : Int) ≤ ((den - num : Nat) : Int) * f + (num : Int) * m := by
    have h1 := Int.mul_le_mul_of_nonneg_left hf ha
    have h2 := Int.mul_le_mul_of_nonneg_left hm hb
    have : lo * (den : Int) = ((den - num : Nat) : Int) * lo + (num : Int) * lo := by
      rw [← Int.add_mul, hsum, Int.mul_comm]
    omega
  have high : ((den - num : Nat) : Int) * f + (num : Int) * m ≤ hi * (den : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hf' ha
    have h2 := Int.mul_le_mul_of_nonneg_left hm' hb
    have : hi * (den : Int) = ((den - num : Nat) : Int) * hi + (num : Int) * hi := by
      rw [← Int.add_mul, hsum, Int.mul_comm]
    omega
  exact ⟨Int.le_ediv_of_mul_le hden low, Int.ediv_le_of_le_mul hden high⟩

/-! ## Cell and beam results (5.5.3.3) -/

/-- The consolidation parameters of a measurement object. -/
structure Consolidation where
  /-- `nrofSS-BlocksToAverage` or `nrofCSI-RS-ResourcesToAverage`. -/
  count : Option Nat := none
  /-- `absThresh…-Consolidation`. -/
  threshold : Option Int := none
  deriving Repr

/-- The beams averaged: the highest ones above the threshold, at most `n`. -/
def averagedBeams (n : Nat) (t : Int) (beams : List Int) : List Int :=
  ((beams.filter (t < ·)).mergeSort fun a b => decide (b ≤ a)).take n

/-- A cell value from beam values. `avg` is the average in linear power. -/
@[req "REQ-38331-5.5.3.3-004" "REQ-38331-5.5.3.3-005" "REQ-38331-5.5.3.3-007"
  "REQ-38331-5.5.3.3-008"]
def cellValue (c : Consolidation) (avg : List Int → Int) (beams : List Int) : Option Int :=
  beams.max?.map fun best =>
    match c.count, c.threshold with
    | some n, some t => if best ≤ t then best else avg (averagedBeams n t beams)
    | _, _ => best

/-- CSI-RS resources count when listed in `csi-rs-CellMobility` of the cell. -/
@[req "REQ-38331-5.5.3.3-006"]
def applicableCsiRs (configured measured : List Nat) : List Nat := measured.filter configured.contains

/-- A connected UE derives the cell result from the beams and filters it at
layer 3. -/
@[req "REQ-38331-5.5.3.1-001" "REQ-38331-5.5.3.3-009"]
def filteredCellValue (c : Consolidation) (avg : List Int → Int) (num den : Nat)
    (previous : Option Int) (beams : List Int) : Option Int :=
  (cellValue c avg beams).map (l3Filter num den previous)

/-- Without a count of beams to average, the cell value is the best beam. -/
theorem cellValue_best (avg : List Int → Int) (l : List Int) (t : Option Int) :
    cellValue { count := none, threshold := t } avg l = l.max? := by
  simp [cellValue]

/-- A best beam at or below the threshold is the cell value. -/
theorem cellValue_low (avg : List Int → Int) (b t : Int) (n : Nat) (l : List Int)
    (hb : l.max? = some b) (h : b ≤ t) :
    cellValue { count := some n, threshold := some t } avg l = some b := by
  simp [cellValue, hb, h]

/-- Idle and inactive UEs derive cell values with the same rule, from
`measIdleCarrierListNR`. -/
def idleCellValue := cellValue

private def filterEach (num den : Nat) (previous : Nat → Option Int)
    (measured : List (Nat × Int)) : List (Nat × Int) :=
  measured.map fun m => (m.1, l3Filter num den (previous m.1) m.2)

/-- Each configured beam has its own filtered value. -/
@[req "REQ-38331-5.5.3.3-011" "REQ-38331-5.5.3.3-012"]
def beamValues (configured : List Nat) (num den : Nat) (previous : Nat → Option Int)
    (measured : List (Nat × Int)) : List (Nat × Int) :=
  filterEach num den previous (measured.filter fun m => configured.contains m.1)

/-! ## L2 U2N Relay measurements (5.5.3.4) -/

/-- The value of each relay UE from DM-RS measurements, filtered at layer 3. -/
@[req "REQ-38331-5.5.3.4-003" "REQ-38331-5.5.3.4-004"]
def relayValues (num den : Nat) (previous : Nat → Option Int) (dmrs : List (Nat × Int)) :
    List (Nat × Int) :=
  filterEach num den previous dmrs

/-- Without any identity nothing is measured. -/
theorem no_identity_no_measurement (s : VarMeas) (c : Cfg) (f : Facts) (serving : List ServingCell)
    (h : s.measIds = []) : performMeasurements s c f serving = [] := by
  have hw : ∀ fam rs mo, wanted s c fam rs mo = none := by simp [wanted, h]
  have hd : ∀ cell fam rs (mo : Option Nat) od, derivations s c cell fam rs mo od = [] := by
    intro cell fam rs mo od
    cases mo <;> simp [derivations, hw]
  simp [performMeasurements, servingDerivations, rsrpAlwaysOn, rsrpCsiOnly, rsrpOnDemand,
    sinrAlwaysOn, sinrCsiOnly, sinrOnDemand, hd, h]

/-- A strong SpCell switches the neighbour cell measurements off. -/
theorem strong_spcell_skips (s : VarMeas) (c : Cfg) (f : Facts) (m : MeasId) (t : Int)
    (hs : f.sMeasure = .ssbRsrp t) (h : t ≤ f.spSsb) :
    nrCsiRsTasks s c f m = [] ∧ nrSsbTasks s c f m = [] ∧ otherRatTasks s c f m = [] := by
  have hg : neighbourGate s c f m = false := by
    simp [neighbourGate, sMeasureAllows, hs, Int.not_lt.mpr h]
  refine ⟨?_, ?_, ?_⟩
  · unfold nrCsiRsTasks
    split <;> simp [hg]
  · unfold nrSsbTasks
    split <;> simp [hg]
  · simp [otherRatTasks, hg]

/-! ## Relay, Rx-Tx and channel busy ratio measurements (5.5.3.1) -/

/-- A L2 U2N Remote UE with a `measConfig` measures its serving relay. -/
@[req "REQ-38331-5.5.3.1-038" "REQ-38331-5.5.3.1-039"]
def servingRelayValues (remoteUe hasMeasConfig : Bool) (num den : Nat)
    (previous : Nat → Option Int) (serving : Option (Nat × Int)) : List (Nat × Int) :=
  if remoteUe && hasMeasConfig then relayValues num den previous serving.toList else []

/-- The downlink reference signals of `measObjectRxTxDiff` that a capable UE
measures. -/
@[req "REQ-38331-5.5.3.1-040" "REQ-38331-5.5.3.1-041"]
def rxTxDiffMeasurements (capable : Bool) (measObjectRxTxDiff : Option (List Nat)) : List Nat :=
  if capable then measObjectRxTxDiff.getD [] else []

/-- The sidelink services the UE is configured for. -/
structure SlServices where
  communication : Bool := false
  discovery : Bool := false
  positioning : Bool := false
  deriving Repr

/-- The pools that a SIB12 or SIB23 or a preconfiguration gives for the
concerned frequency. -/
structure Pools where
  normal : List Nat := []
  exceptional : List Nat := []
  discovery : List Nat := []
  positioning : List Nat := []
  deriving Repr

/-- The pools of SIB12 and SIB23 for the configured services. Discovery uses its
own pools when they are given, else the communication pools. -/
def sibPools (s : SlServices) (p : Pools) : List Nat :=
  (if s.communication || (s.discovery && p.discovery.isEmpty) then p.normal ++ p.exceptional
   else [])
    ++ (if s.discovery && !p.discovery.isEmpty then p.discovery ++ p.exceptional else [])
    ++ (if s.positioning then p.positioning ++ p.normal ++ p.exceptional else [])

/-- Idle or inactive, on an included frequency. -/
@[req "REQ-38331-5.5.3.1-043" "REQ-38331-5.5.3.1-044" "REQ-38331-5.5.3.1-045"]
def broadcastPools (included connected : Bool) (s : SlServices) (p : Pools) : List Nat :=
  if included && !connected then sibPools s p else []

/-- Connected: the pools of `tx-PoolMeas` in `VarMeasConfig`. -/
@[req "REQ-38331-5.5.3.1-046"]
def poolMeasPools (included connected : Bool) (v : VarMeas) : List Nat :=
  if included && connected then v.objects.flatMap fun o => o.txPoolMeas.map (·.2) else []

/-- Connected: the pools of `sl-ConfigDedicatedNR` for the frequency, else those
of system information. -/
@[req "REQ-38331-5.5.3.1-047" "REQ-38331-5.5.3.1-048" "REQ-38331-5.5.3.1-049"
  "REQ-38331-5.5.3.1-050"]
def dedicatedOrBroadcast (included connected : Bool) (s : SlServices) (dedicated : List Nat)
    (broadcast : Pools) : List Nat :=
  if included && connected then
    if dedicated.isEmpty then sibPools s broadcast else dedicated
  else []

/-- A frequency that is not included: the preconfigured pools. -/
@[req "REQ-38331-5.5.3.1-051" "REQ-38331-5.5.3.1-052" "REQ-38331-5.5.3.1-053"]
def cbrPreconfigured (included : Bool) (s : SlServices) (p : Pools) : List Nat :=
  if included then []
  else
    (if s.communication || (s.discovery && p.discovery.isEmpty) then p.normal else [])
      ++ (if s.discovery then p.discovery else [])
      ++ (if s.positioning then p.normal ++ p.positioning else [])

/-- The pools on which a capable UE measures the channel busy ratio, for one
frequency. -/
@[req "REQ-38331-5.5.3.1-042"]
def cbrPools (capable included connected : Bool) (s : SlServices) (v : VarMeas)
    (dedicated : List Nat) (broadcast preconfigured : Pools) : List Nat :=
  if capable then
    broadcastPools included connected s broadcast ++ poolMeasPools included connected v ++
      dedicatedOrBroadcast included connected s dedicated broadcast ++
      cbrPreconfigured included s preconfigured
  else []

/-! ## Examples -/

#guard l3Filter 1 4 (some (-100)) (-80) = -95
#guard cellValue { count := some 2, threshold := some (-110) } (fun l => l.sum / l.length)
  [-100, -80, -90] = some (-85)
#guard (servingDerivations { measIds := [⟨1, 1, 1⟩] } { report := fun _ => {} }
  { index := 0, mo := some 1 }).length = 1

end FiveGLean.TS38331.MeasPerf
