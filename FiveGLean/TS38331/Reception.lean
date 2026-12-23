/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.LinkFailure
import FiveGLean.Core.Spec
import FiveGLean.TS38331.Bap
import FiveGLean.TS38331.CellGroup
import FiveGLean.TS38331.Conditional
import FiveGLean.TS38331.IndirectPath
import FiveGLean.TS38331.KeyUpdate
import FiveGLean.TS38331.Ltm
import FiveGLean.TS38331.MeasConfig
import FiveGLean.TS38331.OtherConfig
import FiveGLean.TS38331.RadioBearer
import FiveGLean.TS38331.ReconfigContent
import FiveGLean.TS38331.RelayConfig
import FiveGLean.TS38331.ScgActivation
import FiveGLean.TS38331.ScgRelease
import FiveGLean.TS38331.SidelinkConfig

/-!
# TS 38.331 clause 5.3.5.3: reception of `RRCReconfiguration`

`receive` executes the reception procedure on the dedicated configuration of the
UE, in the order of the specification. Each part of the message runs the
sub-procedure that models it (`CellGroup`, `KeyUpdate`, `RadioBearer`,
`MeasConfig`, `OtherConfig`, `Bap`, `Conditional`, `ScgRelease`, `Ltm`, ...) on
the corresponding part of the state, and the instructions to the lower and upper
layers are collected in order. An absent part leaves its state unchanged.

The content of the completion message and its submission are in
`ReconfigContent`. The connection with the UE state machine is in `Dedicated`.
-/

namespace FiveGLean.TS38331.Reception

open FiveGLean.Spec

/-! ## State -/

/-- The parts of `measConfig` outside `VarMeasConfig` lists. -/
structure MeasSettings where
  gaps : Option Nat := none
  gapSharing : Option Nat := none
  /-- `s-MeasureConfig`: whether the threshold is `ssb-RSRP`, and its value. -/
  sMeasure : Option (Bool × Nat) := none
  effectiveWindow : Option Nat := none
  speedState : Option Nat := none
  deriving Repr, DecidableEq

/-- The radio bearers and channels that are suspended. -/
structure Suspended where
  srbs : List (Fin 7) := []
  drbs : List (Fin 32) := []
  mrbs : List Nat := []
  bhChannels : List Nat := []
  relayChannels : List Nat := []
  deriving Repr, DecidableEq

/-- The fields of `VarRLF-Report` that the re-establishment sets. -/
structure RlfReport where
  noSuitableCellFound : Bool := false
  reestablishmentCellId : Option Nat := none
  /-- Set when the report was stored at a radio link failure of the MCG. -/
  rlfCause : Option LinkFail.Cause := none
  deriving Repr, DecidableEq

/-- The dedicated configuration of the UE and the variables that the procedures
change. -/
structure Config where
  mcg : CellGroup.Group := {}
  scg : CellGroup.Group := { hasMac := false }
  scgConfigured : Bool := false
  scgMonitoring : ScgActivation.Scg := {}
  bearers : Rbc.State := {}
  meas : MeasCfg.VarMeas := {}
  measSettings : MeasSettings := {}
  scgMeas : MeasCfg.VarMeas := {}
  other : OtherConfig.State := {}
  bap : Bap.State := {}
  cond : Conditional.Var := {}
  scgCond : Conditional.Var := {}
  ltm : Ltm.State := { configured := false }
  reporting : ReconfigContent.Reporting := {}
  app : ReconfigContent.AppState := {}
  t348 : Bool := false
  sidelinkFrequencies : List Nat := []
  relayUeMappings : IndirectPath.Mapping := []
  srapRemote : Bool := false
  txTeg : Bool := false
  aerial : Option Nat := none
  srsAggregation : Option Nat := none
  indirectRelay : Option Nat := none
  /-- `spCellConfig` of the MCG is configured. -/
  spCell : Bool := false
  suspended : Suspended := {}
  /-- `sl-L2RelayUE-Config` and `sl-L2RemoteUE-Config` are configured. -/
  relayUeConfig : Bool := false
  remoteUeConfig : Bool := false
  /-- The relay UE of the N3C indirect path, and the configuration of a UE
  that is itself the N3C relay. -/
  n3cIndirect : Option Nat := none
  n3cRelayConfig : Bool := false
  musimGap : Option Nat := none
  ulGapFr2 : Option Nat := none
  /-- The entries of `VarCSI-LogMeasReport`. -/
  csiLog : List Nat := []
  rlfReport : RlfReport := {}

/-! ## The message -/

/-- A `CellGroupConfig` (clause 5.3.5.5.1). -/
structure CellGroupIe where
  sync : Option CellGroup.ReconfigSync := none
  rlcRelease : List Nat := []
  rlcAddMod : List CellGroup.RlcConfig := []
  mac : Option CellGroup.MacConfig := none
  sCellRelease : List Nat := []
  spCell : Option CellGroup.SpCellConfig := none
  sCellAddMod : List CellGroup.SCellConfig := []
  bhRelease : List Nat := []
  /-- BH RLC channel identities with the re-establishment flag. -/
  bhAddMod : List (Nat × Bool) := []
  relayRelease : List Nat := []
  relayAddMod : List (Nat × Bool) := []
  /-- `ncr-FwdConfig`: setup, and whether periodic. -/
  ncr : Option (Bool × Bool) := none

/-- A `setup` or `release` field. -/
inductive SetupRelease (α : Type) where
  | setup (value : α)
  | release

/-- A `measConfig` (clause 5.5.2.1). -/
structure MeasIe where
  objectRemove : List Nat := []
  objectAddMod : List MeasCfg.ObjectUpdate := []
  reportRemove : List Nat := []
  reportAddMod : List MeasCfg.ReportConfig := []
  /-- `quantityConfig` is included. -/
  quantity : Bool := false
  measIdRemove : List Nat := []
  measIdAddMod : List MeasCfg.MeasId := []
  gaps : Option MeasCfg.SetupRelease := none
  gapSharing : Option MeasCfg.SetupRelease := none
  sMeasure : Option (Bool × Nat) := none
  effectiveWindow : Option MeasCfg.SetupRelease := none
  speedState : Option Nat := none

/-- The parts of an `nr-SCG` reconfiguration that this model applies. -/
structure NrScgIe where
  secondaryCellGroup : Option CellGroupIe := none
  radioBearerConfig : Option Rbc.Config := none
  measConfig : Option MeasIe := none

/-- `mrdc-SecondaryCellGroupConfig`. -/
inductive MrdcIe where
  | release
  | setupNr (releaseAndAdd : Bool) (scg : NrScgIe)
  | setupEutra (releaseAndAdd : Bool) (container : Nat)

/-- `iab-IP-AddressConfigurationList`. -/
structure IabIe where
  release : List Nat := []
  addMod : List Bap.Address := []

/-- `conditionalReconfiguration`. -/
structure ConditionalIe where
  remove : List Nat := []
  addMod : List Conditional.Update := []

/-- `ltm-Config` set to `setup`. -/
structure LtmIe where
  noResetId : Option Nat := none
  taId : Option Nat := none
  securityId : Option Nat := none
  candidateRelease : List Nat := []
  candidates : List Ltm.Candidate := []
  executionCondition : Bool := false

/-- `ltm-ConfigNRDC`. -/
structure LtmNrdcIe where
  configurationScg : Option LtmIe := none
  skCounterRelease : List Nat := []
  skCounterAddMod : List (Nat × List Nat) := []

/-- `sl-ConfigDedicatedNR`. -/
structure SidelinkIe where
  release : List Nat := []
  addMod : List Nat := []
  ability : SidelinkConfig.Ability := {}
  scheduled : Bool := false
  ueSelected : Bool := false

/-- The content of an `RRCReconfiguration`. -/
structure Message where
  /-- Applied by conditional reconfiguration execution upon cell selection while
  T311 was running. -/
  condExecAfterSelection : Bool := false
  dapsSourceRelease : Bool := false
  /-- T348 is running and the configuration stays within the restriction the UE
  indicated. -/
  t348WithinRestriction : Bool := false
  /-- Received through another RAT (handover to NR). -/
  interRat : Bool := false
  fullConfig : Bool := false
  connected5gc : Bool := false
  masterCellGroup : Option CellGroupIe := none
  /-- `masterKeyUpdate`: `nas-Container`, `keySetChangeIndicator`,
  `nextHopChainingCount` and `securityAlgorithmConfig`. -/
  masterKeyUpdate : Option (Bool × Bool × Nat × Bool) := none
  skCounter : Option Nat := none
  /-- Applied by an LTM cell switch that updates the master key. -/
  ltmKeyUpdate : Bool := false
  /-- Applied by an LTM cell switch execution at all. -/
  ltmExecution : Bool := false
  secondaryCellGroup : Option CellGroupIe := none
  mrdc : Option MrdcIe := none
  radioBearerConfig : Option Rbc.Config := none
  radioBearerConfig2 : Option Rbc.Config := none
  measConfig : Option MeasIe := none
  nas : List Nat := []
  sib1 : Bool := false
  systemInfo : Bool := false
  posSystemInfo : Bool := false
  allRequestedSibsAcquired : Bool := false
  otherConfig : List (OtherConfig.Feature × Bool) := []
  bapConfig : Option (SetupRelease Bap.BapConfig) := none
  iabIp : Option IabIe := none
  conditional : Option ConditionalIe := none
  needForGaps : Option ReconfigContent.Sr := none
  needForNcsg : Option ReconfigContent.Sr := none
  needForNcsgEutra : Option ReconfigContent.Sr := none
  onDemandSib : Option ReconfigContent.Sr := none
  sidelink : Option SidelinkIe := none
  relay : Option RelayConfig.Setting := none
  remote : Option (Option RelayConfig.RemoteConfig) := none
  paging : Option (List Nat) := none
  v2xEutra : Option Nat := none
  fr2Gap : Option Nat := none
  musimGap : Option Nat := none
  txTeg : Option (SetupRelease Unit) := none
  aerial : Option Nat := none
  slIndirect : Option IndirectPath.Change := none
  /-- `n3c-IndirectPathAddChange`. -/
  n3cRemote : Option Nat := none
  /-- `n3c-ExtIndirectPathAddChange`: setup with the relays, or release. -/
  n3cExtended : Option (Option (List Nat)) := none
  n3cRelay : Option (Option (List Nat × List (Nat × Nat))) := none
  ltm : Option (SetupRelease LtmIe) := none
  ltmNrdc : Option (SetupRelease LtmNrdcIe) := none
  srsAggregation : Option (SetupRelease Nat) := none
  /-- `appLayerMeasConfig` is included; the value says whether it includes
  `idleInactiveReportAllowed`. -/
  appLayerMeasConfig : Option Bool := none

/-- What the procedures read of the context. -/
structure Ctx where
  cellGroup : CellGroup.Ctx
  rbc : Rbc.Ctx
  eutraSrbs : List (Fin 7) := []
  timerUe : MeasCfg.TimerUe := {}
  delayKept : Bool := false
  mrdc : ScgRelease.MrdcCtx
  rplmn : Nat := 0

/-! ## Outputs -/

/-- Instructions of the reception procedure, to lower and upper layers or to
procedures of other specifications. -/
inductive Out where
  | resetSourceMac
  | releaseSourceRlc (lcid : Nat)
  | releaseSourceLch (lcid : Nat)
  | releaseDapsPdcp (lcid : Nat)
  | releaseSourceSrbPdcp (srb : Fin 7)
  | releaseSourceSrbRlc (srb : Fin 7)
  | releaseSourcePhysical
  | discardSourceKeys
  | stopT348
  | reuseSourceSdapPdcp
  | group (mcg : Bool) (a : CellGroup.Action)
  | resumeSuspendedBearers
  | key (a : KeyUpdate.Action)
  | mrdc (a : ScgRelease.MrdcAction)
  | eutraScgReconfiguration (container : Nat)
  | bearer (a : Rbc.Action)
  | toUpper (nas : Nat)
  | sib1
  | systemInfo
  | posSib
  | stopT350
  | sidelink (a : SidelinkConfig.Action)
  | relay (a : RelayConfig.Action)
  | indirect (a : IndirectPath.Action)
  | ltm (a : Ltm.Action)
  | paging (records : List Nat)
  | eutraSidelink (container : Nat)
  | fr2UlGap (config : Nat)
  | musimGap (config : Nat)
  | upperReleaseAppLayer (id : Nat)
  | appLayer (clause : ReconfigContent.Act)
  | positioningAssistance

/-- A procedure result: the new configuration and the instructions. -/
abbrev Step := Config × List Out

/-- A part of the procedure. -/
abbrev Stage := Config → Step

/-- Run `f`, then `g` on the configuration that `f` returns. -/
def Stage.then (f g : Stage) : Stage := fun d =>
  let r1 := f d
  let r2 := g r1.1
  (r2.1, r1.2 ++ r2.2)

/-- A part that applies `f` to the field `x` when it is present. -/
def when_ {α : Type} (x : Option α) (f : α → Stage) : Stage := fun d =>
  match x with
  | some a => f a d
  | none => (d, [])

theorem when_none {α : Type} (f : α → Stage) (d : Config) : when_ none f d = (d, []) := rfl

/-! ## Conditional entries, DAPS source release, T348, source configuration -/

/-- Keep only the entries of subsequent conditional reconfigurations. -/
def keepSubsequent (v : Conditional.Var) : Conditional.Var :=
  Conditional.remove ((v.entries.filter (fun e => !e.subsequent)).map (·.id)) v

/-- A conditional reconfiguration executed upon cell selection during
re-establishment drops the stored entries, except the subsequent ones. -/
@[req "REQ-38331-5.3.5.3-002"]
def conditionalCleanup (m : Message) : Stage := fun d =>
  if m.condExecAfterSelection then
    ({ d with cond := keepSubsequent d.cond, scgCond := keepSubsequent d.scgCond }, [])
  else (d, [])

/-- With `daps-SourceRelease` the source MAC is reset, and for each DAPS bearer
the source RLC entity and logical channel are released and PDCP leaves DAPS. -/
@[req "REQ-38331-5.3.5.3-003" "REQ-38331-5.3.5.3-004" "REQ-38331-5.3.5.3-005"]
def dapsReleaseBearers : Stage := fun d =>
  let daps := d.mcg.bearers.filter (·.daps)
  ({ d with mcg := { d.mcg with bearers := d.mcg.bearers.map (fun b => { b with daps := false }) } },
    .resetSourceMac :: daps.flatMap (fun b =>
      [.releaseSourceRlc b.lcid, .releaseSourceLch b.lcid, .releaseDapsPdcp b.lcid]))

/-- Then, for each SRB, the source PDCP and RLC entities, the source physical
channels and the source keys. -/
@[req "REQ-38331-5.3.5.3-006" "REQ-38331-5.3.5.3-007" "REQ-38331-5.3.5.3-008"
  "REQ-38331-5.3.5.3-009"]
def dapsReleaseSource : Stage := fun d =>
  (d, d.bearers.srbs.flatMap (fun s => [.releaseSourceSrbPdcp s, .releaseSourceSrbRlc s]) ++
    [.releaseSourcePhysical, .discardSourceKeys])

/-- T348 stops when the configuration respects the restriction the UE asked
for. -/
@[req "REQ-38331-5.3.5.3-010"]
def stopT348 (m : Message) : Stage := fun d =>
  if d.t348 && m.t348WithinRestriction then ({ d with t348 := false }, [.stopT348]) else (d, [])

/-- A full configuration releases every dedicated configuration except the
radio bearers (their release per PDU session is 5.3.5.11). -/
def fullConfiguration : Stage := fun d =>
  ({ bearers := d.bearers, t348 := d.t348, app := d.app,
     mcg := { hasMac := d.mcg.hasMac } }, [])

/-- A handover from E-UTRA without `fullConfig` in 5GC re-uses the source SDAP
and PDCP configurations; otherwise `fullConfig` runs the full configuration. -/
@[req "REQ-38331-5.3.5.3-011" "REQ-38331-5.3.5.3-012"]
def sourceOrFullConfiguration (m : Message) : Stage := fun d =>
  if m.interRat && !m.fullConfig && m.connected5gc then (d, [.reuseSourceSdapPdcp])
  else if !m.interRat && m.fullConfig then fullConfiguration d
  else (d, [])

/-- The start of the procedure. -/
def preamble (m : Message) : Stage :=
  (conditionalCleanup m).then <|
  (if m.dapsSourceRelease then dapsReleaseBearers.then dapsReleaseSource
    else fun d => (d, [])).then <|
  (stopT348 m).then (sourceOrFullConfiguration m)

/-! ## Cell groups (5.3.5.5.1) -/

/-- Fold the entries of a list through a cell group procedure. -/
def foldGroup {α : Type} (f : CellGroup.Group → α → CellGroup.Step) (l : List α)
    (s : CellGroup.Step) : CellGroup.Step :=
  l.foldl (fun st a => let r := f st.1 a; (r.1, st.2 ++ r.2)) s

/-- Run a procedure after `s`. -/
def andThen (s : CellGroup.Step) (f : CellGroup.Group → CellGroup.Step) : CellGroup.Step :=
  let r := f s.1
  (r.1, s.2 ++ r.2)

/-- Reception of a `CellGroupConfig`, in the order of clause 5.3.5.5.1. -/
def cellGroup (c : CellGroup.Ctx) (ie : CellGroupIe) (g : CellGroup.Group) : CellGroup.Step :=
  let s0 : CellGroup.Step := match ie.sync with
    | some m => CellGroup.reconfigWithSync c m g
    | none => (g, [])
  let s1 := andThen s0 (CellGroup.releaseRlcBearers ie.rlcRelease)
  let s2 := foldGroup (CellGroup.addModRlc c) ie.rlcAddMod s1
  let s3 := match ie.mac with
    | some m => andThen s2 (CellGroup.macCellGroup c m)
    | none => s2
  let s4 := andThen s3 (CellGroup.releaseSCells ie.sCellRelease)
  let s5 := match ie.spCell with
    | some sp => (s4.1, s4.2 ++ CellGroup.spCell c sp)
    | none => s4
  let s6 := foldGroup (CellGroup.addModSCell ie.sync.isSome) ie.sCellAddMod s5
  let s7 := andThen s6 (CellGroup.releaseBhChannels ie.bhRelease)
  let s8 := foldGroup (fun g e => CellGroup.modifyBhChannel g e.1 e.2) ie.bhAddMod s7
  let s9 := andThen s8 (CellGroup.releaseRelayChannels ie.relayRelease)
  let s10 := foldGroup (fun g e => CellGroup.modifyRelayChannel g e.1 e.2) ie.relayAddMod s9
  match ie.ncr with
  | some (setup, periodic) => andThen s10 (CellGroup.ncrConfig setup periodic)
  | none => s10

/-- The MCG cell group of `masterCellGroup`. -/
@[req "REQ-38331-5.3.5.3-013"]
def masterCellGroup (c : Ctx) (ie : CellGroupIe) : Stage := fun d =>
  let r := cellGroup c.cellGroup ie d.mcg
  let susp := if ie.sync.isSome then ({} : Suspended) else d.suspended
  let sp := d.spCell || ie.spCell.isSome
  ({ d with mcg := r.1, spCell := sp, suspended := susp }, r.2.map (.group true) ++
    (if ie.sync.isSome then [.resumeSuspendedBearers] else []))

/-! ## Security keys (5.3.5.7) -/

/-- The master key update, then the secondary key update from `sk-Counter`. -/
@[req "REQ-38331-5.3.5.3-014" "REQ-38331-5.3.5.3-015" "REQ-38331-5.3.5.3-016"]
def keys (m : Message) : Stage := fun d =>
  (d, (match m.masterKeyUpdate with
      | some (nas, kamf, ncc, alg) =>
        (KeyUpdate.keyUpdate (.masterKeyUpdate nas kamf ncc alg)).map .key
      | none => []) ++
    (match m.skCounter with
      | some v =>
        if m.ltmKeyUpdate || !m.ltmExecution then
          (KeyUpdate.keyUpdate (.skCounter v)).map .key
        else []
      | none => []))

/-- The cell group of `secondaryCellGroup`, which configures the SCG. -/
@[req "REQ-38331-5.3.5.3-017"]
def secondaryCellGroup (c : Ctx) (ie : CellGroupIe) : Stage := fun d =>
  let r := cellGroup { c.cellGroup with mcg := false } ie d.scg
  ({ d with scg := r.1, scgConfigured := true }, r.2.map (.group false))

/-! ## Radio bearers, measurements and the parts of the nr-SCG -/

/-- Apply a `RadioBearerConfig` (5.3.5.6). -/
def radioBearers (c : Ctx) (mk : Bool) (cfg : Rbc.Config) : Stage := fun d =>
  let r := Rbc.apply { c.rbc with masterKeyUpdate := mk } c.eutraSrbs cfg d.bearers
  ({ d with bearers := r.1 }, r.2.map .bearer)

/-- The measurement configuration procedure (5.5.2.1) on one `VarMeasConfig`:
object and reporting configuration lists, quantity configuration, then the
measurement identities. -/
@[req "REQ-38331-5.5.2.1-001" "REQ-38331-5.5.2.1-002" "REQ-38331-5.5.2.1-003"
  "REQ-38331-5.5.2.1-004"]
def measLists (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) : MeasCfg.VarMeas :=
  let s1 := MeasCfg.removeObjects s ie.objectRemove
  let s2 := ie.objectAddMod.foldl (MeasCfg.addModObject c.delayKept) s1
  let s3 := MeasCfg.removeReports s2 ie.reportRemove
  let s4 := ie.reportAddMod.foldl MeasCfg.addModReport s3
  let s5 := if ie.quantity then MeasCfg.applyQuantityConfig s4 else s4
  let s6 := MeasCfg.removeMeasIds s5 ie.measIdRemove
  ie.measIdAddMod.foldl (MeasCfg.addModMeasId c.timerUe) s6

/-- The gap, gap sharing, s-measure, effective window and speed state fields. -/
@[req "REQ-38331-5.5.2.1-009" "REQ-38331-5.5.2.1-010" "REQ-38331-5.5.2.1-011"
  "REQ-38331-5.5.2.1-012"]
def measSettings (ie : MeasIe) (s : MeasSettings) : MeasSettings :=
  { gaps := MeasCfg.applySetup s.gaps ie.gaps,
    gapSharing := MeasCfg.applySetup s.gapSharing ie.gapSharing,
    sMeasure := ie.sMeasure <|> s.sMeasure,
    effectiveWindow := MeasCfg.applySetup s.effectiveWindow ie.effectiveWindow,
    speedState := ie.speedState <|> s.speedState }

/-- `measConfig` of the MCG. -/
@[req "REQ-38331-5.5.2.1-005" "REQ-38331-5.5.2.1-006" "REQ-38331-5.5.2.1-007"
  "REQ-38331-5.5.2.1-008"]
def measConfig (c : Ctx) (ie : MeasIe) : Stage := fun d =>
  ({ d with meas := measLists c ie d.meas, measSettings := measSettings ie d.measSettings }, [])

/-- The SCG configuration carried in `nr-SCG`. -/
def nrScg (c : Ctx) (ie : NrScgIe) : Stage :=
  (when_ ie.secondaryCellGroup (secondaryCellGroup c)).then <|
  (when_ ie.radioBearerConfig (radioBearers c false)).then <|
  when_ ie.measConfig (fun mc d => ({ d with scgMeas := measLists c mc d.scgMeas }, []))

/-! ## MR-DC -/

/-- MR-DC release (5.3.5.10): the SCG release, its measurement configuration
and, in NR-DC, the conditional entries of the MCG that reconfigure only the
SCG and are not subsequent. -/
def mrdcRelease (c : Ctx) : Stage := fun d =>
  let r := ScgRelease.mrdcRelease c.mrdc
    { scg := d.scg, scgConfigured := d.scgConfigured, scgCondEntries := d.scgCond.entries.map (·.id) }
  let cond := if c.mrdc.nrScg && c.mrdc.trigger == .nr then
      Conditional.remove ((d.cond.entries.filter fun e =>
        !e.subsequent && match e.target with
          | .pscell _ => true
          | .pcell _ _ => false).map (·.id)) d.cond
    else d.cond
  ({ d with scg := r.1.scg, scgConfigured := false, scgCond := {}, scgMeas := {}, cond := cond },
    r.2.map .mrdc)

/-- `mrdc-SecondaryCellGroupConfig`: release, or setup with an optional release
first and the reconfiguration of the carried SCG message. -/
@[req "REQ-38331-5.3.5.3-018" "REQ-38331-5.3.5.3-019" "REQ-38331-5.3.5.3-020"
  "REQ-38331-5.3.5.3-021"]
def secondary (c : Ctx) : MrdcIe → Stage
  | .release => mrdcRelease c
  | .setupNr releaseAndAdd scg =>
    (if releaseAndAdd then mrdcRelease c else fun d => (d, [])).then (nrScg c scg)
  | .setupEutra releaseAndAdd container =>
    (if releaseAndAdd then mrdcRelease c else fun d => (d, [])).then
      (fun d => (d, [.eutraScgReconfiguration container]))

/-! ## The other parts -/

/-- `radioBearerConfig`, `radioBearerConfig2` and `measConfig`. -/
@[req "REQ-38331-5.3.5.3-022" "REQ-38331-5.3.5.3-023" "REQ-38331-5.3.5.3-024"]
def bearersAndMeasurements (c : Ctx) (m : Message) : Stage :=
  (when_ m.radioBearerConfig (radioBearers c m.masterKeyUpdate.isSome)).then <|
  (when_ m.radioBearerConfig2 (radioBearers c m.masterKeyUpdate.isSome)).then <|
  when_ m.measConfig (measConfig c)

/-- Each NAS message goes to upper layers, in the order listed. -/
@[req "REQ-38331-5.3.5.3-025"]
def nasDelivery (m : Message) : Stage := fun d => (d, m.nas.map .toUpper)

/-- Dedicated SIB1, SI and positioning SI; T350 stops once everything that was
requested has come. -/
@[req "REQ-38331-5.3.5.3-026" "REQ-38331-5.3.5.3-027" "REQ-38331-5.3.5.3-028"
  "REQ-38331-5.3.5.3-029"]
def systemInformation (m : Message) : Stage := fun d =>
  let t350 := d.reporting.t350Running && m.allRequestedSibsAcquired &&
    (m.systemInfo || m.posSystemInfo)
  ({ d with reporting := { d.reporting with
      t350Running := d.reporting.t350Running && !t350 } },
    (if m.sib1 then [.sib1] else []) ++ (if m.systemInfo then [.systemInfo] else []) ++
      (if m.posSystemInfo then [.posSib] else []) ++ (if t350 then [.stopT350] else []))

/-- T350 runs after a positioning SI delivery only if not everything came. -/
@[req "REQ-38331-5.3.5.3-030"]
theorem t350_stops_when_all_acquired (m : Message) (d : Config)
    (ha : m.allRequestedSibsAcquired = true) (hp : m.posSystemInfo = true) :
    (systemInformation m d).1.reporting.t350Running = false := by
  simp [systemInformation, ha, hp]

/-- `otherConfig`: each function that the message sets up or releases. -/
def otherFeatures (l : List (OtherConfig.Feature × Bool)) (s : OtherConfig.State) :
    OtherConfig.State :=
  l.foldl (fun s f => OtherConfig.set f.1 f.2 s) s

/-- `otherConfig` (5.3.5.9). -/
@[req "REQ-38331-5.3.5.3-031"]
def otherConfig (m : Message) : Stage := fun d =>
  ({ d with other := otherFeatures m.otherConfig d.other }, [])

/-- `bap-Config` of the MCG (5.3.5.12). -/
@[req "REQ-38331-5.3.5.3-032"]
def bapConfig (s : SetupRelease Bap.BapConfig) : Stage := fun d =>
  ({ d with bap := match s with
    | .setup cfg => Bap.setup true cfg d.bap
    | .release => Bap.release true d.bap }, [])

/-- `iab-IP-AddressConfigurationList`: releases (5.3.5.12a.1.1), then additions
and updates (5.3.5.12a.1.2). -/
@[req "REQ-38331-5.3.5.3-033" "REQ-38331-5.3.5.3-034"]
def iabAddresses (ie : IabIe) : Stage := fun d =>
  ({ d with bap := ie.addMod.foldl Bap.addModAddress (Bap.releaseAddresses ie.release d.bap) }, [])

/-- `conditionalReconfiguration` (5.3.5.13): removals, then additions and
modifications. -/
@[req "REQ-38331-5.3.5.3-035"]
def conditional (ie : ConditionalIe) : Stage := fun d =>
  ({ d with cond := ie.addMod.foldl Conditional.addMod (Conditional.remove ie.remove d.cond) }, [])

/-- The gap, NCSG and on demand SIB reporting fields, which the UE records
(`ReconfigContent`). -/
def reportingFields (m : Message) : Stage := fun d =>
  let r := ReconfigContent.updateOnDemandSib m.onDemandSib
    (ReconfigContent.updateEutraGapReporting m.needForNcsgEutra
      (ReconfigContent.updateNrGapReporting m.needForGaps m.needForNcsg d.reporting))
  ({ d with reporting := r }, [])

/-- `sl-ConfigDedicatedNR` (5.3.5.14). -/
def sidelinkProcedure (ie : SidelinkIe) : Stage := fun d =>
  let r := SidelinkConfig.releaseFrequencies d.sidelinkFrequencies ie.release
  let kept := r.1 ++ ie.addMod.filter (· ∉ r.1)
  ({ d with sidelinkFrequencies := kept },
    r.2.map .sidelink ++ ie.addMod.flatMap (fun f =>
      (SidelinkConfig.communicationPools ie.ability f ++
        SidelinkConfig.positioningAndCommon ie.ability f).map .sidelink) ++
      (SidelinkConfig.macActions ie.scheduled ie.ueSelected).map .sidelink)

/-- Relay and remote UE configurations (5.3.5.15, 5.3.5.16). -/
def relayProcedures (m : Message) : Stage :=
  (when_ m.relay (fun s d =>
    ({ d with relayUeConfig := s != .release },
      (RelayConfig.u2nRelayConfig s).map .relay))).then <|
  when_ m.remote (fun r d =>
    ({ d with remoteUeConfig := r.isSome, srapRemote := match r with
        | some c => d.srapRemote || c.srapConfig
        | none => false },
      (RelayConfig.remoteConfig d.srapRemote false r).map .relay))

/-- Conditional, sidelink and relay parts. -/
@[req "REQ-38331-5.3.5.3-045" "REQ-38331-5.3.5.3-046" "REQ-38331-5.3.5.3-047"]
def sidelinkAndRelay (m : Message) : Stage :=
  (when_ m.sidelink sidelinkProcedure).then (relayProcedures m)

/-- Dedicated paging, E-UTRA V2X configuration, FR2 UL gap and MUSIM gaps are
handed to their procedures. -/
@[req "REQ-38331-5.3.5.3-048" "REQ-38331-5.3.5.3-049" "REQ-38331-5.3.5.3-050"
  "REQ-38331-5.3.5.3-051"]
def pagingAndGaps (m : Message) : Stage := fun d =>
  ({ d with musimGap := m.musimGap <|> d.musimGap, ulGapFr2 := m.fr2Gap <|> d.ulGapFr2 },
    (m.paging.map .paging).toList ++ (m.v2xEutra.map .eutraSidelink).toList ++
    (m.fr2Gap.map .fr2UlGap).toList ++ (m.musimGap.map .musimGap).toList)

/-- Application layer measurement configuration: the idle and inactive
configurations outside the RPLMN, or all of them when reporting is not allowed,
are released, then the configuration procedure runs. -/
def appLayer (c : Ctx) (allowed : Bool) : Stage := fun d =>
  let a1 := ReconfigContent.releaseOutsidePlmn c.rplmn d.app
  let a2 := if allowed then a1 else ReconfigContent.releaseNotAllowed a1
  let follow := ReconfigContent.appLayerFollowUp allowed (a2.configs.any (·.idleInactive))
  ({ d with app := a2 },
    (a2.released.drop d.app.released.length).map .upperReleaseAppLayer ++ follow.map .appLayer)

/-- Positioning assistance (`ue-TxTEG-RequestUL-TDOA-Config`) and aerial
parameters. -/
@[req "REQ-38331-5.3.5.3-062" "REQ-38331-5.3.5.3-063" "REQ-38331-5.3.5.3-064"]
def positioningAndAerial (m : Message) : Stage := fun d =>
  let t := match m.txTeg with
    | some (.setup _) => true
    | some .release => false
    | none => d.txTeg
  ({ d with txTeg := t, aerial := m.aerial <|> d.aerial },
    match m.txTeg with
    | some (.setup _) => [.positioningAssistance]
    | _ => [])

/-- Sidelink and N3C indirect paths (5.3.5.17). -/
@[req "REQ-38331-5.3.5.3-065" "REQ-38331-5.3.5.3-066" "REQ-38331-5.3.5.3-067"]
def indirectPaths (m : Message) : Stage :=
  (when_ m.slIndirect (fun ch d =>
    ({ d with indirectRelay := if ch.maintain then d.indirectRelay else some ch.relay },
      (IndirectPath.setupIndirect d.indirectRelay ch).map .indirect))).then <|
  (when_ m.n3cRemote (fun relay d =>
    ({ d with n3cIndirect := some relay },
      (IndirectPath.n3cSetup d.n3cIndirect relay).map .indirect))).then <|
  (when_ m.n3cExtended (fun x d => (d, (IndirectPath.n3cExtended x).map .indirect))).then <|
  when_ m.n3cRelay (fun x d =>
    let r := IndirectPath.relaySide x d.relayUeMappings
    ({ d with relayUeMappings := r.1, n3cRelayConfig := x.isSome }, r.2.map .indirect))

/-- Apply an `ltm-Config` (5.3.5.18.1). -/
def ltmConfigure (ie : LtmIe) : Stage := fun d =>
  let r := Ltm.receiveConfig ie.noResetId ie.taId ie.securityId
    ie.candidateRelease ie.candidates ie.executionCondition { d.ltm with configured := true }
  ({ d with ltm := r.1 }, r.2.map .ltm)

/-- Release the LTM configuration (5.3.5.18.7). -/
def ltmRelease (scg : Bool) : Stage := fun d =>
  let r := Ltm.releaseConfiguration scg d.ltm
  ({ d with ltm := r.1 }, r.2.map .ltm)

/-- `ltm-Config`. -/
@[req "REQ-38331-5.3.5.3-068" "REQ-38331-5.3.5.3-069"]
def ltm : SetupRelease LtmIe → Stage
  | .setup ie => ltmConfigure ie
  | .release => ltmRelease false

/-- `ltm-ConfigNRDC`: the SCG configuration, then the release and the addition
of `sk-CounterList`s. -/
@[req "REQ-38331-5.3.5.3-070" "REQ-38331-5.3.5.3-071" "REQ-38331-5.3.5.3-072"
  "REQ-38331-5.3.5.3-073"]
def ltmNrdc : SetupRelease LtmNrdcIe → Stage
  | .setup ie =>
    (when_ ie.configurationScg ltmConfigure).then fun d =>
      ({ d with ltm := Ltm.addSkLists ie.skCounterAddMod
                  (Ltm.releaseSkLists ie.skCounterRelease d.ltm) }, [])
  | .release => ltmRelease true

/-- `srs-PosResourceSetAggBW-CombinationList`: keep, or release, the
configuration of the linked SRS resource sets. -/
@[req "REQ-38331-5.3.5.3-074" "REQ-38331-5.3.5.3-075"]
def srsAggregation : SetupRelease Nat → Stage
  | .setup v => fun d => ({ d with srsAggregation := some v }, [])
  | .release => fun d => ({ d with srsAggregation := none }, [])

/-! ## The procedure -/

/-- The security part, which precedes the radio bearer part. -/
def beforeBearers (c : Ctx) (m : Message) : Stage :=
  (preamble m).then <|
  (when_ m.masterCellGroup (masterCellGroup c)).then <|
  (keys m).then <|
  (when_ m.secondaryCellGroup (secondaryCellGroup c)).then <|
  when_ m.mrdc (secondary c)

/-- The radio bearers and every part after them. -/
def afterKeys (c : Ctx) (m : Message) : Stage :=
  (bearersAndMeasurements c m).then <|
  (nasDelivery m).then <|
  (systemInformation m).then <|
  (otherConfig m).then <|
  (when_ m.bapConfig bapConfig).then <|
  (when_ m.iabIp iabAddresses).then <|
  (when_ m.conditional conditional).then <|
  (reportingFields m).then <|
  (sidelinkAndRelay m).then <|
  (pagingAndGaps m).then <|
  (when_ m.appLayerMeasConfig (appLayer c)).then <|
  (positioningAndAerial m).then <|
  (indirectPaths m).then <|
  (when_ m.ltm ltm).then <|
  (when_ m.ltmNrdc ltmNrdc).then <|
  when_ m.srsAggregation srsAggregation

/-- Reception of an `RRCReconfiguration` (5.3.5.3), also upon execution of a
conditional reconfiguration or of an LTM cell switch, up to the completion
message. -/
@[req "REQ-38331-5.3.5.3-001"]
def receive (c : Ctx) (m : Message) : Stage := (beforeBearers c m).then (afterKeys c m)

/-! ## Frame and order -/

/-- Every instruction of `f` satisfies `P`. -/
def Emits (P : Out → Prop) (f : Stage) : Prop := ∀ d, ∀ o ∈ (f d).2, P o

theorem Emits.seq {P : Out → Prop} {f g : Stage} (hf : Emits P f) (hg : Emits P g) :
    Emits P (f.then g) := by
  intro d o h
  simp only [Stage.then, List.mem_append] at h
  exact h.elim (hf d o) (hg _ o)

theorem Emits.opt {P : Out → Prop} {α : Type} {x : Option α} {f : α → Stage}
    (hf : ∀ a, Emits P (f a)) : Emits P (when_ x f) := by
  intro d o h
  cases x with
  | none => simp [when_] at h
  | some a => exact hf a d o h

/-- An instruction that derives, stores or forwards a security key. -/
def Out.isKey : Out → Bool
  | .key _ => true
  | _ => false

/-- No key is derived once the radio bearers are being configured: every key
instruction of the procedure comes from the part that precedes them. -/
theorem no_key_update_after_bearers (c : Ctx) (m : Message) :
    Emits (fun o => o.isKey = false) (afterKeys c m) := by
  have leaf : ∀ {l : List Out}, (∀ o ∈ l, o.isKey = false) → ∀ o ∈ l, o.isKey = false := id
  have map : ∀ {α : Type} (f : α → Out) (l : List α), (∀ a, (f a).isKey = false) →
      ∀ o ∈ l.map f, o.isKey = false := by
    intro α f l h o ho
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    exact h a
  have rb : ∀ mk cfg, Emits (fun o => o.isKey = false) (radioBearers c mk cfg) :=
    fun mk cfg d => map _ _ (fun _ => rfl)
  refine .seq (.seq (.opt (rb _)) (.seq (.opt (rb _)) (.opt ?_))) ?_
  · intro mc d o h
    simp [measConfig] at h
  refine .seq (fun d => map _ _ (fun _ => rfl)) ?_
  refine .seq (fun d o h => ?_) ?_
  · simp only [systemInformation, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp_all [Out.isKey]
  refine .seq (fun d o h => by simp [otherConfig] at h) ?_
  refine .seq (.opt fun s d o h => by simp [bapConfig] at h) ?_
  refine .seq (.opt fun s d o h => by simp [iabAddresses] at h) ?_
  refine .seq (.opt fun s d o h => by simp [conditional] at h) ?_
  refine .seq (fun d o h => by simp [reportingFields] at h) ?_
  refine .seq (.seq (.opt fun ie d o h => ?_) (.seq (.opt fun s d => map _ _ (fun _ => rfl))
    (.opt fun r d => map _ _ (fun _ => rfl)))) ?_
  · simp only [sidelinkProcedure, List.mem_append, List.mem_map, List.mem_flatMap] at h
    rcases h with (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  refine .seq (fun d o h => ?_) ?_
  · simp only [pagingAndGaps, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at h
    rcases h with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
  refine .seq (.opt fun a d o h => ?_) ?_
  · simp only [appLayer, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  refine .seq (fun d o h => ?_) ?_
  · simp only [positioningAndAerial] at h
    split at h <;> simp_all [Out.isKey]
  refine .seq (.seq (.opt fun ch d => map _ _ (fun _ => rfl))
    (.seq (.opt fun r d => map _ _ (fun _ => rfl))
      (.seq (.opt fun r d => map _ _ (fun _ => rfl)) (.opt fun x d => map _ _ (fun _ => rfl))))) ?_
  have ltmc : ∀ ie, Emits (fun o => o.isKey = false) (ltmConfigure ie) :=
    fun ie d => map _ _ (fun _ => rfl)
  have ltmr : ∀ scg, Emits (fun o => o.isKey = false) (ltmRelease scg) :=
    fun scg d => map _ _ (fun _ => rfl)
  refine .seq (.opt fun x => ?_) (.seq (.opt fun x => ?_) (.opt fun x => ?_))
  · cases x with
    | setup ie => exact ltmc ie
    | release => exact ltmr false
  · cases x with
    | setup ie => exact .seq (.opt ltmc) (fun d o h => by simp at h)
    | release => exact ltmr true
  · cases x <;> intro d o h <;> simp [srsAggregation] at h

/-- `g` of the configuration is not changed by `f`. -/
def Keeps {β : Type} (g : Config → β) (f : Stage) : Prop := ∀ d, g (f d).1 = g d

theorem Keeps.seq {β : Type} {g : Config → β} {f h : Stage} (hf : Keeps g f) (hh : Keeps g h) :
    Keeps g (f.then h) := fun d => by
  show g (h (f d).1).1 = g d
  rw [hh, hf]

theorem Keeps.opt {β α : Type} {g : Config → β} {x : Option α} {f : α → Stage}
    (hf : ∀ a, x = some a → Keeps g (f a)) : Keeps g (when_ x f) := by
  intro d
  cases x with
  | none => rfl
  | some a => exact hf a rfl d

/-- An empty message changes nothing and causes no instruction. -/
theorem receive_empty (c : Ctx) (d : Config) : receive c {} d = (d, []) := by
  have h : ∀ b : Bool, (b && (none : Option ReconfigContent.Sr) != some .release) = b := by
    intro b; cases b <;> rfl
  simp [receive, beforeBearers, afterKeys, preamble, bearersAndMeasurements, sidelinkAndRelay,
    relayProcedures, indirectPaths, Stage.then, when_, conditionalCleanup, stopT348,
    sourceOrFullConfiguration, keys, nasDelivery, systemInformation, otherConfig, otherFeatures,
    reportingFields, pagingAndGaps, positioningAndAerial, ReconfigContent.updateOnDemandSib,
    ReconfigContent.updateEutraGapReporting, ReconfigContent.updateNrGapReporting,
    ReconfigContent.applySr, h]

end FiveGLean.TS38331.Reception
