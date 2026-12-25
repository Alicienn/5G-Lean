/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.LinkFailure
import FiveGLean.Core.Spec
import FiveGLean.TS38331.Bap
import FiveGLean.TS38331.CellGroup
import FiveGLean.TS38331.FullConfigRest
import FiveGLean.TS38331.Conditional
import FiveGLean.TS38331.IndirectPath
import FiveGLean.TS38331.KeyUpdate
import FiveGLean.TS38331.Ltm
import FiveGLean.TS38331.MeasConfig
import FiveGLean.TS38331.OtherConfigRest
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
  gapSharing : MeasCfg.GapSharing := {}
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
  /-- The LTM configuration of the SCG (NR-DC). -/
  scgLtm : Ltm.State := { configured := false }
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
  /-- `autonomousDenialParameters` is included. -/
  autonomousDenial : Bool := false
  /-- The `sCellState` values apply although there is no reconfiguration with
  sync: the list came in an `RRCResume` or activates a deactivated SCG. -/
  resumeOrScgActivation : Bool := false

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
  quantity : Option MeasCfg.QuantityParams := none
  measIdRemove : List Nat := []
  measIdAddMod : List MeasCfg.MeasId := []
  gaps : Option MeasCfg.SetupRelease := none
  gapSharing : MeasCfg.GapSharingUpdate := {}
  sMeasure : Option (Bool × Nat) := none
  effectiveWindow : Option MeasCfg.SetupRelease := none
  speedState : Option Nat := none

/-- `iab-IP-AddressConfigurationList`. -/
structure IabIe where
  release : List Nat := []
  addMod : List Bap.Address := []

/-- `conditionalReconfiguration`. -/
structure ConditionalIe where
  remove : List Nat := []
  addMod : List Conditional.Update := []
  /-- `scpac-ReferenceConfiguration`: setup with its value, or release. -/
  referenceConfig : Option (Option Nat) := none
  /-- `sk-CounterConfiguration`: the lists to add or modify and the
  `securityCellSetId`s to release. -/
  skCounterAddMod : List (Nat × List Nat) := []
  skCounterRelease : List Nat := []
  servingSecurityCellSetId : Option Nat := none

/-- `ltm-Config` set to `setup`. -/
structure LtmIe where
  noResetId : Option Nat := none
  taId : Option Nat := none
  securityId : Option Nat := none
  candidateRelease : List Nat := []
  candidates : List Ltm.Candidate := []
  executionCondition : Option (Ltm.Field (List Ltm.ExecutionCondition)) := none
  otherFields : List (Nat × Nat) := []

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

/-- `sl-L2RelayUE-Config`: setup with the lists for U2N and U2U Remote UEs, or
release. -/
inductive RelayIe where
  | setup (u2nRelease u2nAddMod u2uRelease u2uAddMod : List Nat)
  | release
  deriving Repr, DecidableEq

/-- The content of an `RRCReconfiguration`, without
`mrdc-SecondaryCellGroupConfig`: also what the message carried in `nr-SCG`
holds. -/
structure Content where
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
  radioBearerConfig : Option Rbc.Config := none
  radioBearerConfig2 : Option Rbc.Config := none
  measConfig : Option MeasIe := none
  nas : List Nat := []
  sib1 : Bool := false
  systemInfo : Bool := false
  posSystemInfo : Bool := false
  allRequestedSibsAcquired : Bool := false
  otherConfig : Option OtherConfigRest.Ie := none
  bapConfig : Option (SetupRelease Bap.BapConfig) := none
  iabIp : Option IabIe := none
  conditional : Option ConditionalIe := none
  needForGaps : Option ReconfigContent.Sr := none
  needForNcsg : Option ReconfigContent.Sr := none
  needForNcsgEutra : Option ReconfigContent.Sr := none
  onDemandSib : Option ReconfigContent.Sr := none
  sidelink : Option SidelinkIe := none
  relay : Option RelayIe := none
  /-- `sl-L2RemoteUE-Config` of an L2 U2N Remote UE: setup, or release. -/
  remote : Option (Option RelayConfig.RemoteConfig) := none
  /-- `sl-L2RemoteUE-Config` of an L2 U2U Remote UE: its Relay UE lists. -/
  remoteU2u : Option RelayConfig.Setting := none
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

/-- `mrdc-SecondaryCellGroupConfig`. -/
inductive MrdcIe where
  | release
  | setupNr (releaseAndAdd : Bool) (scg : Content)
  | setupEutra (releaseAndAdd : Bool) (container : Nat)

/-- The content of an `RRCReconfiguration`. -/
structure Message extends Content where
  mrdc : Option MrdcIe := none

/-- What the procedures read of the context. -/
structure Ctx where
  cellGroup : CellGroup.Ctx
  rbc : Rbc.Ctx
  eutraSrbs : List (Fin 7) := []
  timerUe : MeasCfg.TimerUe := {}
  delayKept : Bool := false
  mrdc : ScgRelease.MrdcCtx
  rplmn : Nat := 0
  /-- SL-RLC1 is established. -/
  slRlc1 : Bool := false
  /-- The L1 parameters that have a specified default value, and those for
  which SIB1 provides a value. -/
  l1Parameters : List Nat := []
  sib1Parameters : List Nat := []
  /-- The message is the first one after a re-establishment, or an
  `RRCResume`. -/
  restoring : Bool := false

/-! ## Outputs -/

/-- A key used in the source SpCell of a DAPS handover: `KgNB`, or one of the
AS keys derived from it. -/
inductive SourceKey where
  | kgnb
  | asKey (k : KeyUpdate.AsKey)
  deriving Repr, DecidableEq

/-- `KgNB`, `KRRCenc`, `KRRCint`, `KUPint` and `KUPenc`. -/
def sourceKeys : List SourceKey :=
  [.kgnb, .asKey .rrcEnc, .asKey .rrcInt, .asKey .upInt, .asKey .upEnc]

/-- Instructions of the reception procedure, to lower and upper layers or to
procedures of other specifications. -/
inductive Out where
  | resetSourceMac
  | releaseSourceMacConfig
  | releaseSourceRlc (lcid : Nat)
  | releaseSourceLch (lcid : Nat)
  | releaseDapsPdcp (lcid : Nat)
  | releaseSourceSrbPdcp (srb : Fin 7)
  | releaseSourceSrbRlc (srb : Fin 7)
  | releaseSourceSrbLch (srb : Fin 7)
  | releaseSourcePhysical
  | discardSourceKeys (keys : List SourceKey)
  | stopT348
  | measurement (i : MeasCfg.Indication)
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
  | srsAggregatedTransmission (config : Nat)
  /-- The steps of the full configuration (5.3.5.11). -/
  | releaseCommonConfiguration
  | timerValue (timer : FullConfigRest.Timer) (source : FullConfigRest.Source)
  | lowerDefault (step : FullConfigRest.Step)
  | userPlaneRelease (session : Nat) (when_ : FullConfigRest.When)
  | mbsUserPlaneRelease (session : Nat) (when_ : FullConfigRest.When)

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

/-- The source MAC is reset, and for each DAPS bearer the source RLC entity and
logical channel are released and PDCP leaves DAPS. -/
@[req "REQ-38331-5.3.7.2-057"]
def dapsReleaseBearers : Stage := fun d =>
  let daps := d.mcg.bearers.filter (·.daps)
  ({ d with mcg := { d.mcg with bearers := d.mcg.bearers.map (fun b => { b with daps := false }) } },
    .resetSourceMac :: .releaseSourceMacConfig :: daps.flatMap (fun b =>
      [.releaseSourceRlc b.lcid, .releaseSourceLch b.lcid, .releaseDapsPdcp b.lcid]))

/-- Then, for each SRB, the source PDCP and RLC entities and the logical
channel, then the source physical channels and the source keys. -/
def dapsReleaseSource : Stage := fun d =>
  (d, d.bearers.srbs.flatMap (fun s =>
      [.releaseSourceSrbPdcp s, .releaseSourceSrbRlc s, .releaseSourceSrbLch s]) ++
    [.releaseSourcePhysical, .discardSourceKeys sourceKeys])

/-- With `daps-SourceRelease`, the source MAC and the source side of every DAPS
bearer go. -/
@[req "REQ-38331-5.3.5.3-003" "REQ-38331-5.3.5.3-004" "REQ-38331-5.3.5.3-005"]
def dapsBearersOnSourceRelease (m : Message) : Stage := fun d =>
  if m.dapsSourceRelease then dapsReleaseBearers d else (d, [])

/-- With `daps-SourceRelease`, the source SRB entities, physical channel
configuration and keys go too. -/
@[req "REQ-38331-5.3.5.3-006" "REQ-38331-5.3.5.3-007" "REQ-38331-5.3.5.3-008"
  "REQ-38331-5.3.5.3-009"]
def dapsSourceOnSourceRelease (m : Message) : Stage := fun d =>
  if m.dapsSourceRelease then dapsReleaseSource d else (d, [])

/-- T348 stops when the configuration respects the restriction the UE asked
for. -/
@[req "REQ-38331-5.3.5.3-010"]
def stopT348 (m : Message) : Stage := fun d =>
  if d.t348 && m.t348WithinRestriction then ({ d with t348 := false }, [.stopT348]) else (d, [])

/-- What the full configuration reads: whether the MCG `spCellConfig` has a
`reconfigurationWithSync`, with `sl-PathSwitchConfig` or not, and whether the UE
acts as L2 U2N Remote UE, at the target side of that sync, after
re-establishment or during resume. -/
def fullCtx (restoring : Bool) (m : Message) (d : Config) : FullConfigRest.Ctx :=
  let sync := m.masterCellGroup.bind (·.sync)
  { syncReconfiguration := sync.isSome, pathSwitch := sync.any (·.pathSwitch.isSome),
    remoteUe := d.remoteUeConfig,
    remoteAtTargetOrResume := d.remoteUeConfig && (sync.isSome || restoring) }

/-- The DRBs and multicast MRBs of each PDU session and MBS session. -/
def pduSessions (s : Rbc.State) : List FullConfigRest.Session :=
  s.sdap.map fun p => ⟨p, (s.drbs.filter (·.pduSession = some p)).map (·.id.val)⟩

def mbsSessions (s : Rbc.State) : List FullConfigRest.Session :=
  s.mbsSdap.map fun p => ⟨p, (s.mrbs.filter (·.session = p)).map (·.id)⟩

/-- Without any `measConfigAppLayerId` in the message, every application layer
measurement configuration is released with its variables, upper layers are told,
pending reports are discarded and the UE is no longer configured to report. -/
@[req "REQ-38331-5.3.5.11-013" "REQ-38331-5.3.5.11-014" "REQ-38331-5.3.5.11-015"
  "REQ-38331-5.3.5.11-016"]
def releaseAllAppLayer (idIncluded : Bool) (s : ReconfigContent.AppState) :
    ReconfigContent.AppState × List Nat :=
  if idIncluded then (s, [])
  else ({ configs := [], pending := [], released := s.released ++ s.configs.map (·.id) },
    s.configs.map (·.id))

/-- The full configuration (5.3.5.11): the dedicated configuration goes except
the SRB configurations and the success report configurations, and the UE
variables stay; then the timers, the application layer measurements, the lower
layer and SRB defaults and the release of every PDU session's and MBS session's
SDAP entity and bearers, told to upper layers for the sessions that the message
does not add again. -/
def fullConfiguration (c : Ctx) (m : Message) : Stage := fun d =>
  let fc := fullCtx c.restoring m d
  let pdu := FullConfigRest.releasePduSessions (pduSessions d.bearers)
  let mbs := FullConfigRest.releaseMulticastSessions (mbsSessions d.bearers)
  let drbIds := (d.bearers.drbs.filter (fun x => .bearer x.id.val ∈ pdu)).map (·.id)
  let drbs := Rbc.releaseDrbs drbIds [] d.bearers
  let mrbs := Rbc.releaseMrbs
    ((drbs.1.mrbs.filter (fun x => .bearer x.id ∈ mbs)).map (·.id)) drbs.1
  let addedPdu := (m.radioBearerConfig.toList ++ m.radioBearerConfig2.toList).flatMap
    fun r => r.drbAddMod.filterMap fun x => x.sdap.map (·.pduSession)
  let addedMbs := (m.radioBearerConfig.toList ++ m.radioBearerConfig2.toList).flatMap
    fun r => r.mrbAddMod.map (·.session)
  let srbs := (m.radioBearerConfig.toList ++ m.radioBearerConfig2.toList).flatMap
    fun r => r.srbAddMod.map (·.id.val)
  let app := releaseAllAppLayer m.appLayerMeasConfig.isSome d.app
  ({ bearers := { mrbs.1 with sdap := [], mbsSdap := [] }, t348 := d.t348,
     app := app.1,
     other := { d.other with
       running := []
       configured := d.other.configured.filter (fun f => f = .successHo || f = .successPsCell) },
     rlfReport := d.rlfReport, csiLog := d.csiLog,
     mcg := { hasMac := d.mcg.hasMac }, remoteUeConfig := d.remoteUeConfig },
    (FullConfigRest.releaseCommon fc).map (fun _ => .releaseCommonConfiguration) ++
    (FullConfigRest.timers fc).map (fun t => .timerValue t.1 t.2) ++
    app.2.map .upperReleaseAppLayer ++
    (FullConfigRest.lowerDefaults fc c.l1Parameters c.sib1Parameters srbs).map .lowerDefault ++
    d.bearers.sdap.map (fun p => .bearer (.releaseSdap p)) ++ drbs.2.map .bearer ++
    d.bearers.mbsSdap.map (fun p => .bearer (.releaseMbsSdap p)) ++ mrbs.2.map .bearer ++
    (FullConfigRest.pduSessionIndications fc (pduSessions d.bearers) addedPdu).map
      (fun x => .userPlaneRelease x.1 x.2) ++
    (FullConfigRest.mbsSessionIndications fc (mbsSessions d.bearers) addedMbs).map
      (fun x => .mbsUserPlaneRelease x.1 x.2))

/-- A full configuration keeps the SRB configurations, and every DRB and
multicast MRB that no PDU or MBS session release covers. -/
@[req "REQ-38331-5.3.5.11-004"]
theorem fullConfiguration_keeps_bearers (c : Ctx) (m : Message) (d : Config) :
    (fullConfiguration c m d).1.bearers.srbs = d.bearers.srbs ∧
    (∀ x ∈ d.bearers.drbs, (∀ y ∈ d.bearers.drbs, y.id = x.id → y.pduSession = none) →
      x ∈ (fullConfiguration c m d).1.bearers.drbs) ∧
    ∀ x ∈ d.bearers.mrbs,
      .bearer x.id ∉ FullConfigRest.releaseMulticastSessions (mbsSessions d.bearers) →
      x ∈ (fullConfiguration c m d).1.bearers.mrbs := by
  refine ⟨rfl, fun x hx h => ?_, fun x hx h => ?_⟩
  · simp only [fullConfiguration, Rbc.releaseMrbs, Rbc.releaseDrbs, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨hx, fun hm => ?_⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    obtain ⟨hy, hb⟩ := List.mem_filter.mp hy
    have hb := of_decide_eq_true hb
    simp only [FullConfigRest.releasePduSessions, pduSessions, List.mem_flatMap, List.mem_map,
      List.mem_cons] at hb
    obtain ⟨s, ⟨p, _, rfl⟩, hb⟩ := hb
    rcases hb with hb | ⟨n, hn, hb⟩
    · cases hb
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hn
      obtain ⟨hz, hp⟩ := List.mem_filter.mp hz
      have hzy : z.id = y.id := by
        injection hb with hb
        exact Fin.ext hb
      have := h z hz (hzy.trans he)
      simp [this] at hp
  · simp only [fullConfiguration, Rbc.releaseMrbs, Rbc.releaseDrbs, List.mem_filter]
    refine ⟨hx, decide_eq_true fun hm => ?_⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    obtain ⟨_, hb⟩ := List.mem_filter.mp hy
    exact h (he ▸ of_decide_eq_true hb)

/-- A full configuration keeps the `successHO-Config` and the
`successPSCell-Config`. -/
@[req "REQ-38331-5.3.5.11-006" "REQ-38331-5.3.5.11-007"]
theorem fullConfiguration_keeps_success_configs (c : Ctx) (m : Message) (d : Config)
    (f : OtherConfig.Feature) (hf : f = .successHo ∨ f = .successPsCell) :
    f ∈ (fullConfiguration c m d).1.other.configured ↔ f ∈ d.other.configured := by
  rcases hf with rfl | rfl <;> simp [fullConfiguration]

/-- A handover from E-UTRA without `fullConfig` in 5GC re-uses the source SDAP
and PDCP configurations; otherwise `fullConfig` runs the full configuration. -/
@[req "REQ-38331-5.3.5.3-011" "REQ-38331-5.3.5.3-012"]
def sourceOrFullConfiguration (c : Ctx) (m : Message) : Stage := fun d =>
  if m.interRat && !m.fullConfig && m.connected5gc then (d, [.reuseSourceSdapPdcp])
  else if !m.interRat && m.fullConfig then fullConfiguration c m d
  else (d, [])

/-- The start of the procedure. -/
def preamble (c : Ctx) (m : Message) : Stage :=
  (conditionalCleanup m).then <|
  (dapsBearersOnSourceRelease m).then <|
  (dapsSourceOnSourceRelease m).then <|
  (stopT348 m).then (sourceOrFullConfiguration c m)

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
  let s6 := foldGroup (CellGroup.addModSCell (ie.sync.isSome || ie.resumeOrScgActivation))
    ie.sCellAddMod s5
  let s7 := andThen s6 (CellGroup.releaseBhChannels ie.bhRelease)
  let s8 := foldGroup (fun g e => CellGroup.modifyBhChannel g e.1 e.2) ie.bhAddMod s7
  let s9 := andThen s8 (CellGroup.releaseRelayChannels ie.relayRelease)
  let s10 := foldGroup (fun g e => CellGroup.modifyRelayChannel g e.1 e.2) ie.relayAddMod s9
  let s11 := match ie.ncr with
    | some (setup, periodic) => andThen s10 (CellGroup.ncrConfig setup periodic)
    | none => s10
  (s11.1, s11.2 ++ (if ie.autonomousDenial then [.allowAutonomousDenial] else []))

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

/-- The object, reporting configuration and quantity parts of a `measConfig`
(5.5.2.1), before the measurement identities. -/
@[req "REQ-38331-5.5.2.1-002" "REQ-38331-5.5.2.1-003" "REQ-38331-5.5.2.1-004"]
def measListsBeforeIds (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) : MeasCfg.VarMeas :=
  let s1 := MeasCfg.removeObjects s ie.objectRemove
  let s2 := ie.objectAddMod.foldl (MeasCfg.addModObject c.delayKept) s1
  let s3 := MeasCfg.removeReports s2 ie.reportRemove
  let s4 := ie.reportAddMod.foldl MeasCfg.addModReport s3
  (MeasCfg.quantityConfigProcedure s4 [] ie.quantity).1

/-- The lists of a `measConfig` applied to a `VarMeasConfig`. -/
def measLists (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) : MeasCfg.VarMeas :=
  let s6 := MeasCfg.removeMeasIds (measListsBeforeIds c ie s) ie.measIdRemove
  ie.measIdAddMod.foldl (MeasCfg.addModMeasId c.timerUe) s6

/-- What lower layers are told: the identities removed and added. -/
def measIndications (c : Ctx) (ie : MeasIe) (s : MeasCfg.VarMeas) : List MeasCfg.Indication :=
  let s5 := measListsBeforeIds c ie s
  (MeasCfg.scellReportingToDisable s5 ie.measIdRemove).map (.scellReporting · false) ++
    (ie.measIdAddMod.foldl
      (fun st m => (MeasCfg.addModMeasId c.timerUe st.1 m, st.2 ++ MeasCfg.addedIndications st.1 m))
      (MeasCfg.removeMeasIds s5 ie.measIdRemove, [])).2

/-- The gap, gap sharing, s-measure, effective window and speed state fields.
`measGapConfig` is kept as one opaque value: the measurement gap configuration
procedure of clause 5.5.2.9 is not modelled. -/
@[req "REQ-38331-5.5.2.1-010" "REQ-38331-5.5.2.1-011" "REQ-38331-5.5.2.1-012"
  "REQ-38331-5.5.2.12-002"]
def measSettings (ie : MeasIe) (s : MeasSettings) : MeasSettings :=
  { gaps := MeasCfg.applySetup s.gaps ie.gaps,
    gapSharing := MeasCfg.applyGapSharing s.gapSharing ie.gapSharing,
    sMeasure := ie.sMeasure <|> s.sMeasure,
    effectiveWindow := MeasCfg.applySetup s.effectiveWindow ie.effectiveWindow,
    speedState := ie.speedState <|> s.speedState }

/-- `measConfig` of the MCG. -/
@[req "REQ-38331-5.5.2.1-005" "REQ-38331-5.5.2.1-007" "REQ-38331-5.5.2.1-008"]
def measConfig (c : Ctx) (ie : MeasIe) : Stage := fun d =>
  ({ d with meas := measLists c ie d.meas, measSettings := measSettings ie d.measSettings },
    (measIndications c ie d.meas).map .measurement)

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
  ({ d with scg := r.1.scg, scgConfigured := false, scgCond := {}, scgMeas := {}, cond := cond,
             bap := if c.mrdc.nrScg then Bap.release false d.bap else d.bap },
    r.2.map .mrdc)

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
@[req "REQ-38331-5.3.5.3-028" "REQ-38331-5.3.5.3-029"]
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

/-- A received `otherConfig`; without the field nothing changes. -/
def otherFeatures (ie : Option OtherConfigRest.Ie) (s : OtherConfig.State) :
    OtherConfig.State :=
  (ie.map fun ie => OtherConfigRest.apply ie s).getD s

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

/-- `conditionalReconfiguration` (5.3.5.13.1): removals, additions and
modifications, the subsequent CPAC reference configuration, the
`sk-CounterList`s and the serving security cell set. -/
@[req "REQ-38331-5.3.5.3-035"]
def conditional (ie : ConditionalIe) : Stage := fun d =>
  let v := ie.addMod.foldl Conditional.addMod (Conditional.remove ie.remove d.cond)
  let v := match ie.referenceConfig with
    | some r => Conditional.referenceConfig r v
    | none => v
  let v := Conditional.skCounterLists ie.skCounterAddMod ie.skCounterRelease v
  ({ d with cond := { v with servingSecurityCellSetId :=
      ie.servingSecurityCellSetId <|> v.servingSecurityCellSetId } }, [])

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

/-- The L2 U2N and U2U Relay UE configuration procedure (5.3.5.15). -/
def relayUe : RelayIe → List RelayConfig.Action
  | .setup rel add rel' add' =>
    RelayConfig.u2nRelayConfig (.setup rel add) ++ RelayConfig.u2uRelayConfig (.setup rel' add')
  | .release => RelayConfig.u2nRelayConfig .release

/-- Relay and remote UE configurations (5.3.5.15, 5.3.5.16). -/
def relayProcedures (c : Ctx) (m : Message) : Stage :=
  (when_ m.relay (fun s d =>
    ({ d with relayUeConfig := s != .release }, (relayUe s).map .relay))).then <|
  (when_ m.remote (fun r d =>
    ({ d with remoteUeConfig := r.isSome, srapRemote := match r with
        | some x => d.srapRemote || x.srapConfig
        | none => false },
      (RelayConfig.remoteConfig d.srapRemote c.slRlc1 r).map .relay))).then <|
  when_ m.remoteU2u (fun s d => (d, (RelayConfig.u2uRemoteConfig s).map .relay))

/-- Conditional, sidelink and relay parts. -/
@[req "REQ-38331-5.3.5.3-046" "REQ-38331-5.3.5.3-047"]
def sidelinkAndRelay (c : Ctx) (m : Message) : Stage :=
  (when_ m.sidelink sidelinkProcedure).then (relayProcedures c m)

/-- Dedicated paging, E-UTRA V2X configuration, FR2 UL gap and MUSIM gaps are
handed to their procedures. -/
@[req "REQ-38331-5.3.5.3-049"]
def pagingAndGaps (m : Message) : Stage := fun d =>
  ({ d with musimGap := m.musimGap <|> d.musimGap, ulGapFr2 := m.fr2Gap <|> d.ulGapFr2 },
    (m.paging.map .paging).toList ++ (m.v2xEutra.map .eutraSidelink).toList ++
    (m.fr2Gap.map .fr2UlGap).toList ++ (m.musimGap.map .musimGap).toList)

/-- Application layer measurement configuration: the idle and inactive
configurations outside the RPLMN, or all of them when reporting is not allowed,
are released, then the configuration procedure runs. -/
def appLayer (c : Ctx) (allowed : Bool) : Stage := fun d =>
  let a1 := ReconfigContent.releaseOutsidePlmn c.rplmn d.app
  let a2 := ReconfigContent.releaseNotAllowed allowed a1
  let follow := ReconfigContent.appLayerFollowUp allowed (a2.configs.any (·.idleInactive))
  ({ d with app := a2 },
    (a2.released.drop d.app.released.length).map .upperReleaseAppLayer ++ follow.map .appLayer)

/-- Positioning assistance (`ue-TxTEG-RequestUL-TDOA-Config`) and aerial
parameters. -/
@[req "REQ-38331-5.3.5.3-063" "REQ-38331-5.3.5.3-064"]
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
    ie.candidateRelease ie.candidates ie.executionCondition ie.otherFields
    { d.ltm with configured := true }
  ({ d with ltm := r.1 }, r.2.map .ltm)

/-- Release the LTM configuration (5.3.5.18.7). -/
def ltmRelease (scg : Bool) : Stage := fun d =>
  let r := Ltm.releaseConfiguration scg d.ltm
  ({ d with ltm := r.1 }, r.2.map .ltm)

/-- The LTM configuration procedure on the SCG configuration. -/
def ltmConfigureScg (ie : LtmIe) : Stage := fun d =>
  let r := ltmConfigure ie { d with ltm := d.scgLtm }
  ({ d with scgLtm := r.1.ltm }, r.2)

/-- The LTM configuration release procedure on the SCG configuration. -/
def ltmReleaseScg : Stage := fun d =>
  let r := ltmRelease true { d with ltm := d.scgLtm }
  ({ d with scgLtm := r.1.ltm }, r.2)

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
    (when_ ie.configurationScg ltmConfigureScg).then fun d =>
      ({ d with scgLtm := Ltm.addSkLists ie.skCounterAddMod
                  (Ltm.releaseSkLists ie.skCounterRelease d.scgLtm) }, [])
  | .release => ltmReleaseScg

/-- `srs-PosResourceSetAggBW-CombinationList`: with `setup` the SRS for
positioning is transmitted with the provided configuration of the linked
resource sets; with `release` all of it goes. -/
@[req "REQ-38331-5.3.5.3-074" "REQ-38331-5.3.5.3-075"]
def srsAggregation : SetupRelease Nat → Stage
  | .setup v => fun d => ({ d with srsAggregation := some v }, [.srsAggregatedTransmission v])
  | .release => fun d => ({ d with srsAggregation := none }, [])

/-! ## The procedure -/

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
  (sidelinkAndRelay c m).then <|
  (pagingAndGaps m).then <|
  (when_ m.appLayerMeasConfig (appLayer c)).then <|
  (positioningAndAerial m).then <|
  (indirectPaths m).then <|
  (when_ m.ltm ltm).then <|
  (when_ m.ltmNrdc ltmNrdc).then <|
  when_ m.srsAggregation srsAggregation

/-! ## The nr-SCG message and the order of the parts -/

/-- The variables of the SCG, in the places of those of the MCG. -/
def swapSides (d : Config) : Config :=
  { d with meas := d.scgMeas, scgMeas := d.meas, cond := d.scgCond, scgCond := d.cond,
           ltm := d.scgLtm, scgLtm := d.ltm,
           bap := { d.bap with mcgConfig := d.bap.scgConfig, scgConfig := d.bap.mcgConfig } }

/-- Run `f` on the SCG variables. The model has one set of `measConfig`
settings, kept for the MCG. -/
def scgSide (f : Stage) : Stage := fun d =>
  let r := f (swapSides d)
  ({ swapSides r.1 with measSettings := d.measSettings }, r.2)

/-- The RRC reconfiguration procedure for the message carried in `nr-SCG`, on
the SCG variables. The DAPS release and the full configuration of the MCG are
not part of such a message. -/
def nrScg (c : Ctx) (msg : Content) : Stage :=
  let m : Message := { toContent := msg }
  scgSide <|
  (conditionalCleanup m).then <|
  (stopT348 m).then <|
  (when_ m.masterCellGroup (masterCellGroup c)).then <|
  (keys m).then <|
  (when_ m.secondaryCellGroup (secondaryCellGroup c)).then (afterKeys c m)

/-- `mrdc-SecondaryCellGroupConfig`: release, or setup with an optional release
first and the reconfiguration of the carried SCG message. -/
@[req "REQ-38331-5.3.5.3-018" "REQ-38331-5.3.5.3-020" "REQ-38331-5.3.5.3-021"]
def secondary (c : Ctx) : MrdcIe → Stage
  | .release => mrdcRelease c
  | .setupNr releaseAndAdd msg =>
    (if releaseAndAdd then mrdcRelease c else fun d => (d, [])).then (nrScg c msg)
  | .setupEutra releaseAndAdd container =>
    (if releaseAndAdd then mrdcRelease c else fun d => (d, [])).then
      (fun d => (d, [.eutraScgReconfiguration container]))

/-- The security part, which precedes the radio bearer part. -/
def beforeBearers (c : Ctx) (m : Message) : Stage :=
  (preamble c m).then <|
  (when_ m.masterCellGroup (masterCellGroup c)).then <|
  (keys m).then <|
  (when_ m.secondaryCellGroup (secondaryCellGroup c)).then <|
  when_ m.mrdc (secondary c)

/-- Reception of an `RRCReconfiguration` (5.3.5.3), also upon execution of a
conditional reconfiguration or of an LTM cell switch, up to the completion
message. -/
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
  · exact fun mc d => map _ _ (fun _ => rfl)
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
    (.seq (.opt fun r d => map _ _ (fun _ => rfl))
      (.opt fun r d => map _ _ (fun _ => rfl))))) ?_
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
  have ltmcs : ∀ ie, Emits (fun o => o.isKey = false) (ltmConfigureScg ie) :=
    fun ie d => map _ _ (fun _ => rfl)
  have ltmrs : Emits (fun o => o.isKey = false) ltmReleaseScg :=
    fun d => map _ _ (fun _ => rfl)
  refine .seq (.opt fun x => ?_) (.seq (.opt fun x => ?_) (.opt fun x => ?_))
  · cases x with
    | setup ie => exact ltmc ie
    | release => exact ltmr false
  · cases x with
    | setup ie => exact .seq (.opt ltmcs) (fun d o h => by simp at h)
    | release => exact ltmrs
  · cases x <;> intro d o h <;> simp [srsAggregation] at h
    subst h; rfl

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
    dapsBearersOnSourceRelease, dapsSourceOnSourceRelease, relayProcedures, indirectPaths, Stage.then, when_, conditionalCleanup, stopT348,
    sourceOrFullConfiguration, keys, nasDelivery, systemInformation, otherConfig, otherFeatures,
    reportingFields, pagingAndGaps, positioningAndAerial, ReconfigContent.updateOnDemandSib,
    ReconfigContent.updateEutraGapReporting, ReconfigContent.updateNrGapReporting,
    ReconfigContent.applySr, h]

end FiveGLean.TS38331.Reception
