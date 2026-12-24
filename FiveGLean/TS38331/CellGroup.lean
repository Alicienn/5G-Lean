/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.5: cell group configuration

The UE actions on a received `CellGroupConfig`: reconfiguration with sync
(5.3.5.5.2), RLC bearer release and addition (5.3.5.5.3, 5.3.5.5.4), MAC main
configuration and TAGs (5.3.5.5.5), RLF timers and constants (5.3.5.5.6),
SpCell configuration (5.3.5.5.7), SCells (5.3.5.5.8, 5.3.5.5.9), BH RLC,
Uu relay RLC channels and NCR forwarding (5.3.5.5.10 to 5.3.5.5.14). Each
procedure is a function returning the new configuration and the ordered
instructions to the lower and upper layers.
-/

namespace FiveGLean.TS38331.CellGroup

open FiveGLean.Spec

/-- The radio bearer a logical channel serves. -/
inductive Served where
  | srb (id : Fin 7)
  | drb (id : Fin 32)
  | mrb (id : Nat)
  deriving Repr, DecidableEq

/-- Whether the bearer is a signalling radio bearer. -/
def Served.isSrb : Served → Bool
  | .srb _ => true
  | _ => false

/-- An RLC bearer of the cell group: logical channel identity, served radio
bearer and whether it belongs to a DAPS bearer. -/
structure RlcBearer where
  lcid : Nat
  served : Served
  daps : Bool := false
  deriving Repr, DecidableEq

/-- A secondary cell of the cell group. -/
structure SCell where
  index : Nat
  activated : Bool
  deriving Repr, DecidableEq

/-- The parts of a cell group configuration that the procedures change. -/
structure Group where
  hasMac : Bool := true
  bearers : List RlcBearer := []
  tags : List Nat := []
  sCells : List SCell := []
  bhChannels : List Nat := []
  relayChannels : List Nat := []
  ncrForwarding : Bool := false
  deriving Repr, DecidableEq

/-- What the procedures read of the context. -/
structure Ctx where
  asSecurity : Bool
  dapsConfigured : Bool
  /-- The procedure runs for the MCG. -/
  mcg : Bool
  /-- The SCG is indicated as deactivated in the embedding RRC message. -/
  scgDeactivated : Bool
  /-- The UE acts as L2 U2N Remote UE at the source side. -/
  l2Remote : Bool
  /-- L2 U2N Remote UE that is not configured with multi-path. -/
  l2RemoteNoMp : Bool
  t316Running : Bool
  rlfReportForFastRecovery : Bool
  mcgSuspended : Bool
  deriving Repr, DecidableEq

/-- `sl-PathSwitchConfig`. -/
structure PathSwitch where
  targetRelay : Nat
  t420 : Nat
  deriving Repr, DecidableEq

/-- `reconfigurationWithSync`. -/
structure ReconfigSync where
  newUeIdentity : Nat
  t304 : Nat
  pathSwitch : Option PathSwitch := none
  /-- `sl-IndirectPathMaintain` is included. -/
  keepIndirectPath : Bool := false
  frequencyInfoDL : Bool := false
  physCellId : Nat
  rachLess : Bool := false
  /-- The procedure is an LTM cell switch execution. -/
  ltm : Bool := false
  targetDiffers : Bool := true
  /-- `VarLTM-ExecutionConditionList` is not empty. -/
  ltmConditions : Bool := false
  /-- `NTN-Config` is configured for the target cell. -/
  ntn : Bool := false
  /-- DL synchronisation to the LTM candidate cell has already been acquired. -/
  dlSynced : Bool := false
  /-- SCell indices in `sCellToAddModList` of the same message. -/
  sCellsToAddMod : List Nat := []
  deriving Repr, DecidableEq

/-- Instructions of the cell group procedures. -/
inductive Action where
  | goIdleOther
  | stopT430
  | stopT310
  | stopT312
  | stopT316
  | recordElapsedT316
  | recordPscell
  | clearRlfReport
  | resumeMcgTransmission
  | applyCrnti (crnti : Nat)
  | releasePc5Link
  | selectTargetRelay (relay : Nat)
  | startT420 (ms : Nat)
  | establishPc5Link (relay : Nat)
  | applyDefaultSlRlc1
  | keepRelayPc5
  | startT304 (ms : Nat)
  | targetSpCell (onSignalledFrequency : Bool) (pci : Nat)
  | modifyLtmConditions
  | synchroniseDl
  | applyBcchConfig
  | acquireMib
  | startT430
  | createTargetMac
  | establishTargetRlc (lcid : Nat)
  | establishTargetLch (lcid : Nat)
  | suspendSourceSrbs
  | applyTargetCrnti (crnti : Nat)
  | configureSpCellCommon
  | configureRachLess
  | configureRemaining
  | resetMac
  | deactivateSCell (index : Nat)
  | releaseRlc (lcid : Nat)
  | releaseLch (lcid : Nat)
  | reestablishRlc (lcid : Nat)
  | reconfigureRlc (lcid : Nat)
  | reconfigureLch (lcid : Nat)
  | reconfigureTargetRlc (lcid : Nat)
  | reconfigureTargetLch (lcid : Nat)
  | establishRlc (lcid : Nat)
  | establishDefaultRlc (lcid : Nat)
  | configureLch (lcid : Nat)
  | configureDefaultLch (lcid : Nat)
  | associatePdcp (lcid : Nat) (bearer : Served)
  | createScgMac
  | reconfigureTargetMacMain
  | reconfigureMacMain
  | releaseTag (id : Nat)
  | addTag (id : Nat)
  | reconfigureTag (id : Nat)
  | useSib1Values (targetOnly : Bool)
  | useDedicatedValues (targetOnly : Bool)
  | resetN310N311
  | useSib1T311
  | useDedicatedT311
  | configureSpCellDedicated
  | activeUplinkBwp
  | rlmBwpDeactivatedScg
  | activeDownlinkBwp
  | logMeasurements
  | mayEvaluateLowMobility
  | mayEvaluateGoodCellRlm
  | mayEvaluateGoodCellBfd
  | releaseSCell (index : Nat)
  | addSCell (index : Nat)
  | setSCellActivated (index : Nat) (activated : Bool)
  | modifySCell (index : Nat)
  /-- Remove the SCell from `cellsTriggeredList` of every measurement for which
  SCells are not applicable. -/
  | dropFromInapplicableTriggerLists (index : Nat)
  | allowAutonomousDenial
  | releaseBhRlc (id : Nat)
  | releaseBhLch (id : Nat)
  | reestablishBhRlc (id : Nat)
  | reconfigureBhRlc (id : Nat)
  | reconfigureBhLch (id : Nat)
  | establishBhRlc (id : Nat)
  | configureBhLch (id : Nat)
  | releaseRelayRlc (id : Nat)
  | releaseRelayLch (id : Nat)
  | reestablishRelayRlc (id : Nat)
  | reconfigureRelayRlc (id : Nat)
  | reconfigureRelayLch (id : Nat)
  | establishRelayRlc (id : Nat)
  | configureRelayLch (id : Nat)
  | ncrForward
  | releaseNcrConfig
  | ncrCease
  deriving Repr, DecidableEq

/-- A step of a procedure. -/
abbrev Step := Group × List Action

/-! ## Reconfiguration with sync (5.3.5.5.2) -/

/-- The timer and MCG recovery actions that open a reconfiguration with sync.
The fast recovery report is written or cleared only when T316 is running. -/
def syncTimers (c : Ctx) : List Action :=
  [.stopT430] ++ (if c.dapsConfigured then [] else [.stopT310]) ++
  (if c.mcg then
    (if c.t316Running then
      .stopT316 ::
        (if c.rlfReportForFastRecovery then [.recordElapsedT316, .recordPscell]
         else [.clearRlfReport])
     else []) ++
    (if c.mcgSuspended then [.resumeMcgTransmission] else [])
   else []) ++
  [.stopT312]

/-- The part of the procedure that starts the target side: PC5 actions with
`sl-PathSwitchConfig`, otherwise T304 and the target SpCell. -/
def syncTarget (c : Ctx) (m : ReconfigSync) : List Action :=
  match m.pathSwitch with
  | some ps =>
    [.applyCrnti m.newUeIdentity] ++
    (if m.keepIndirectPath then [.keepRelayPc5]
     else
      (if c.l2Remote then [.releasePc5Link] else []) ++
      [.selectTargetRelay ps.targetRelay, .startT420 ps.t420, .establishPc5Link ps.targetRelay,
        .applyDefaultSlRlc1])
  | none =>
    (if c.mcg || !c.scgDeactivated then [.startT304 m.t304] else []) ++
    [.targetSpCell m.frequencyInfoDL m.physCellId] ++
    (if m.ltm then .modifyLtmConditions :: (if m.dlSynced then [] else [.synchroniseDl])
     else if m.targetDiffers then
       (if m.ltmConditions then [.modifyLtmConditions] else []) ++ [.synchroniseDl]
     else []) ++
    [.applyBcchConfig, .acquireMib] ++
    (if m.ntn then [.startT430] else [])

/-- Without `sl-PathSwitchConfig`: with a DAPS bearer, a second MAC entity and the RLC entities of the DAPS
bearers and SRBs are set up for the target cell group; otherwise the MAC is
reset and the SCells that are not in the add/mod list are deactivated. -/
def syncMac (c : Ctx) (m : ReconfigSync) (g : Group) : List Action :=
  if m.pathSwitch.isSome then []
  else if c.dapsConfigured then
    [.createTargetMac] ++
    ((g.bearers.filter (fun b => b.daps || b.served.isSrb)).flatMap
      (fun b => [.establishTargetRlc b.lcid, .establishTargetLch b.lcid])) ++
    [.suspendSourceSrbs, .applyTargetCrnti m.newUeIdentity, .configureSpCellCommon,
      .configureRemaining]
  else
    [.resetMac] ++
    ((g.sCells.filter (fun s => s.index ∉ m.sCellsToAddMod)).map (fun s => .deactivateSCell s.index)) ++
    [.applyCrnti m.newUeIdentity, .configureSpCellCommon] ++
    (if m.rachLess then [.configureRachLess] else []) ++ [.configureRemaining]

/-- The SCells that the procedure keeps deactivated. -/
def syncDeactivate (c : Ctx) (m : ReconfigSync) (g : Group) : Group :=
  if m.pathSwitch.isSome || c.dapsConfigured then g
  else { g with sCells := g.sCells.map (fun s =>
    if s.index ∈ m.sCellsToAddMod then s else { s with activated := false }) }

/-- Reconfiguration with sync (5.3.5.5.2). Without AS security the UE goes to
`RRC_IDLE` and the procedure ends. -/
@[req "REQ-38331-5.3.5.5.2-001"]
def reconfigWithSync (c : Ctx) (m : ReconfigSync) (g : Group) : Step :=
  if !c.asSecurity then (g, [.goIdleOther])
  else
    (syncDeactivate c m g,
      syncTimers c ++ syncTarget c m ++ syncMac c m g ++
      (if m.pathSwitch.isNone && c.l2Remote && !m.keepIndirectPath then [.releasePc5Link] else []))

/-- Without AS security nothing else happens. -/
theorem sync_needs_security (c : Ctx) (m : ReconfigSync) (g : Group) (h : c.asSecurity = false) :
    reconfigWithSync c m g = (g, [.goIdleOther]) := by
  simp [reconfigWithSync, h]

private theorem startT304_not_mem_syncTimers (c : Ctx) (v : Nat) :
    Action.startT304 v ∉ syncTimers c := by
  unfold syncTimers
  cases c.dapsConfigured <;> cases c.mcg <;> cases c.t316Running <;>
    cases c.rlfReportForFastRecovery <;> cases c.mcgSuspended <;> simp

private theorem startT304_not_mem_syncMac (c : Ctx) (m : ReconfigSync) (g : Group) (v : Nat) :
    Action.startT304 v ∉ syncMac c m g := by
  unfold syncMac
  cases c.dapsConfigured <;> cases m.rachLess <;> simp

/-- T304 is never started for a path switch to a relay. -/
theorem no_t304_on_path_switch (c : Ctx) (m : ReconfigSync) (g : Group) (ps : PathSwitch)
    (h : m.pathSwitch = some ps) (v : Nat) :
    Action.startT304 v ∉ (reconfigWithSync c m g).2 := by
  unfold reconfigWithSync
  cases hs : c.asSecurity
  · simp
  · have h1 := startT304_not_mem_syncTimers c v
    have h2 := startT304_not_mem_syncMac c m g v
    have h3 : Action.startT304 v ∉ syncTarget c m := by
      unfold syncTarget
      rw [h]
      cases m.keepIndirectPath <;> cases c.l2Remote <;> simp
    cases c.l2Remote <;> cases m.keepIndirectPath <;> simp [h1, h2, h3]

/-- Without a path switch, the MAC entity is reset exactly when no DAPS bearer is
configured. -/
theorem resetMac_iff_no_daps (c : Ctx) (m : ReconfigSync) (g : Group) (h : c.asSecurity = true)
    (hp : m.pathSwitch = none) :
    Action.resetMac ∈ (reconfigWithSync c m g).2 ↔ c.dapsConfigured = false := by
  have h1 : Action.resetMac ∉ syncTimers c := by
    unfold syncTimers
    cases c.dapsConfigured <;> cases c.mcg <;> cases c.t316Running <;>
      cases c.rlfReportForFastRecovery <;> cases c.mcgSuspended <;> simp
  have h2 : Action.resetMac ∉ syncTarget c m := by
    unfold syncTarget
    split
    · cases m.keepIndirectPath <;> cases c.l2Remote <;> simp
    · cases c.mcg <;> cases c.scgDeactivated <;> cases m.ltm <;> cases m.targetDiffers <;>
        cases m.ltmConditions <;> cases m.ntn <;> simp
  have h3 : Action.resetMac ∈ syncMac c m g ↔ c.dapsConfigured = false := by
    unfold syncMac
    cases c.dapsConfigured <;> simp [hp]
  unfold reconfigWithSync
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_append, h1, h2, h3,
    false_or]
  cases c.l2Remote <;> cases m.keepIndirectPath <;> simp

/-! ## RLC bearers (5.3.5.5.3, 5.3.5.5.4) -/

/-- Release of the logical channels of `ids` (release list, SCG release or LTM
cell switch) that are configured in the cell group. -/
@[req "REQ-38331-5.3.5.5.3-002" "REQ-38331-5.3.5.5.3-003"]
def releaseRlcBearers (ids : List Nat) (g : Group) : Step :=
  ({ g with bearers := g.bearers.filter (fun b => b.lcid ∉ ids) },
    (g.bearers.filter (fun b => b.lcid ∈ ids)).flatMap
      (fun b => [.releaseRlc b.lcid, .releaseLch b.lcid]))

/-- One `RLC-BearerConfig` of `rlc-BearerToAddModList`. -/
structure RlcConfig where
  lcid : Nat
  served : Served
  rlcConfig : Bool := false
  macConfig : Bool := false
  reestablishRlc : Bool := false
  /-- `servedMBS-RadioBearer` is received. -/
  mbs : Bool := false
  daps : Bool := false
  deriving Repr, DecidableEq

/-- Modification of a configured logical channel. In the DAPS case the target
cell group entities are reconfigured instead. -/
@[req "REQ-38331-5.3.5.5.4-002" "REQ-38331-5.3.5.5.4-003" "REQ-38331-5.3.5.5.4-004"]
def modifyRlc (c : Ctx) (b : RlcBearer) (m : RlcConfig) : List Action :=
  if b.daps || (c.dapsConfigured && b.served.isSrb) then
    [.reconfigureTargetRlc m.lcid, .reconfigureTargetLch m.lcid]
  else
    (if m.reestablishRlc then [.reestablishRlc m.lcid] else []) ++
    [.reconfigureRlc m.lcid, .reconfigureLch m.lcid] ++
    (if m.mbs then [.associatePdcp m.lcid m.served] else [])

/-- The RLC entity of a new logical channel: the default configuration for an
SRB without `rlc-Config`, otherwise the received one. -/
@[req "REQ-38331-5.3.5.5.4-008" "REQ-38331-5.3.5.5.4-009"]
def establishRlcEntity (m : RlcConfig) : List Action :=
  if m.served.isSrb && !m.rlcConfig then [.establishDefaultRlc m.lcid]
  else [.establishRlc m.lcid]

/-- The MAC logical channel of a new logical channel: the default configuration
for an SRB without `mac-LogicalChannelConfig`, otherwise the received one. -/
@[req "REQ-38331-5.3.5.5.4-010" "REQ-38331-5.3.5.5.4-011"]
def establishLogicalChannel (m : RlcConfig) : List Action :=
  if m.served.isSrb && !m.macConfig then [.configureDefaultLch m.lcid]
  else [.configureLch m.lcid]

/-- A new logical channel: RLC entity, logical channel and the association with
the PDCP entity of the served radio bearer. -/
@[req "REQ-38331-5.3.5.5.4-012"]
def establishRlcBearer (m : RlcConfig) : List Action :=
  establishRlcEntity m ++ establishLogicalChannel m ++ [.associatePdcp m.lcid m.served]

/-- One entry of the add/mod list. -/
@[req "REQ-38331-5.3.5.5.4-005" "REQ-38331-5.3.5.5.4-006"
  "REQ-38331-5.3.5.5.4-007"]
def addModRlc (c : Ctx) (g : Group) (m : RlcConfig) : Step :=
  match g.bearers.find? (fun b => b.lcid = m.lcid) with
  | some b =>
    (g, modifyRlc c b m)
  | none =>
    ({ g with bearers := g.bearers ++ [⟨m.lcid, m.served, m.daps⟩] }, establishRlcBearer m)

/-- Logical channel identities stay unique within the cell group. -/
def LcidsUnique (g : Group) : Prop := (g.bearers.map (·.lcid)).Nodup

theorem releaseRlcBearers_unique (ids : List Nat) (g : Group) (h : LcidsUnique g) :
    LcidsUnique (releaseRlcBearers ids g).1 := by
  unfold LcidsUnique releaseRlcBearers at *
  exact h.sublist (List.Sublist.map _ List.filter_sublist)

theorem addModRlc_unique (c : Ctx) (g : Group) (m : RlcConfig) (h : LcidsUnique g) :
    LcidsUnique (addModRlc c g m).1 := by
  unfold addModRlc
  split
  · exact h
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    unfold LcidsUnique at *
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    subst hb
    intro heq
    exact hnone x hx (by simp [heq])

/-! ## MAC configuration and TAGs (5.3.5.5.5) -/

/-- The `mac-CellGroupConfig` fields read by the procedure. -/
structure MacConfig where
  tagRelease : List Nat := []
  tagAddMod : List Nat := []
  deriving Repr, DecidableEq

/-- The MAC main configuration, creating the SCG MAC entity when the SCG is
established. -/
@[req "REQ-38331-5.3.5.5.5-002" "REQ-38331-5.3.5.5.5-003" "REQ-38331-5.3.5.5.5-004"]
def macMain (c : Ctx) (g : Group) : Step :=
  let create : List Action := if !c.mcg && !g.hasMac then [.createScgMac] else []
  ({ g with hasMac := true },
    create ++ (if c.dapsConfigured then [.reconfigureTargetMacMain] else [.reconfigureMacMain]))

/-- TAG release, addition and modification. -/
@[req "REQ-38331-5.3.5.5.5-005" "REQ-38331-5.3.5.5.5-006" "REQ-38331-5.3.5.5.5-007"]
def tagConfig (m : MacConfig) (g : Group) : Step :=
  let kept := g.tags.filter (fun t => t ∉ m.tagRelease)
  ({ g with tags := kept ++ (m.tagAddMod.filter (fun t => t ∉ kept)).eraseDups },
    (g.tags.filter (fun t => t ∈ m.tagRelease)).map Action.releaseTag ++
    m.tagAddMod.map (fun t => if t ∈ kept then .reconfigureTag t else .addTag t))

/-- The MAC entity configuration of the cell group. -/
def macCellGroup (c : Ctx) (m : MacConfig) (g : Group) : Step :=
  let r1 := macMain c g
  let r2 := tagConfig m r1.1
  (r2.1, r1.2 ++ r2.2)

/-! ## RLF timers and constants (5.3.5.5.6) and SpCell (5.3.5.5.7) -/

/-- `rlf-TimersAndConstants` as received. -/
inductive RlfSetting where
  | release
  | setup
  deriving Repr, DecidableEq

/-- Release of `rlf-TimersAndConstants`: back to the values of SIB1 (for the
target cell group with a DAPS bearer). -/
@[req "REQ-38331-5.3.5.5.6-002" "REQ-38331-5.3.5.5.6-003"]
def rlfRelease (c : Ctx) : List Action := [.useSib1Values c.dapsConfigured]

/-- Dedicated values, configured for the target cell group with a DAPS bearer. -/
@[req "REQ-38331-5.3.5.5.6-004" "REQ-38331-5.3.5.5.6-005"]
def rlfDedicated (c : Ctx) : List Action := [.useDedicatedValues c.dapsConfigured]

/-- Without a DAPS bearer a dedicated configuration also stops T310 and T312
and resets the counters N310 and N311. -/
@[req "REQ-38331-5.3.5.5.6-006" "REQ-38331-5.3.5.5.6-007" "REQ-38331-5.3.5.5.6-008"]
def rlfRestart (c : Ctx) (s : RlfSetting) : List Action :=
  if s = .release || c.dapsConfigured then [] else [.stopT310, .stopT312, .resetN310N311]

/-- RLF timers and constants (5.3.5.5.6). -/
def rlfSetting (c : Ctx) : RlfSetting → List Action
  | .release => rlfRelease c
  | .setup => rlfDedicated c ++ rlfRestart c .setup

/-- The timers are only stopped and the counters only reset by a dedicated
setup without DAPS. -/
theorem rlf_reset_iff (c : Ctx) (s : RlfSetting) :
    Action.resetN310N311 ∈ rlfSetting c s ↔ s = .setup ∧ c.dapsConfigured = false := by
  cases s <;> cases h : c.dapsConfigured <;> simp [rlfSetting, rlfRelease, rlfDedicated,
    rlfRestart, h]

/-- The `spCellConfigDedicated` fields read by the procedure. -/
structure SpCellDedicated where
  firstActiveUplinkBwp : Bool := false
  firstActiveDownlinkBwp : Bool := false
  loggedCsi : Bool := false
  /-- A reference signal used for radio link monitoring is reconfigured. -/
  rlmChanged : Bool := false
  deriving Repr, DecidableEq

/-- `SpCellConfig`. -/
structure SpCellConfig where
  rlf : Option RlfSetting := none
  /-- Dedicated `rlf-TimersAndConstants` is already configured for this cell
  group. -/
  rlfConfigured : Bool := false
  dedicated : Option SpCellDedicated := none
  lowMobility : Bool := false
  goodCellRlm : Bool := false
  goodCellBfd : Bool := false
  deriving Repr, DecidableEq

/-- Timers of an L2 U2N Remote UE without multi-path: only T311. -/
@[req "REQ-38331-5.3.5.5.7-002" "REQ-38331-5.3.5.5.7-003"]
def remoteUeTimers (c : Ctx) (sp : SpCellConfig) : List Action :=
  if !c.l2RemoteNoMp then []
  else match sp.rlf with
    | some .setup => [.useDedicatedT311]
    | some .release => [.useSib1T311]
    | none => if sp.rlfConfigured then [] else [.useSib1T311]

/-- Any other UE: the RLF timers of the cell group, from the dedicated
configuration or from SIB1. -/
@[req "REQ-38331-5.3.5.5.7-004" "REQ-38331-5.3.5.5.7-005" "REQ-38331-5.3.5.5.7-006"]
def spCellTimers (c : Ctx) (sp : SpCellConfig) : List Action :=
  if c.l2RemoteNoMp then []
  else match sp.rlf with
    | some r => rlfSetting c r
    | none => if sp.rlfConfigured then [] else [.useSib1Values c.dapsConfigured]

/-- The first active bandwidth parts. With the SCG indicated as deactivated the
downlink one only serves radio link monitoring, beam failure detection and
measurements. -/
@[req "REQ-38331-5.3.5.5.7-011" "REQ-38331-5.3.5.5.7-012" "REQ-38331-5.3.5.5.7-013"]
def activeBwps (c : Ctx) (d : SpCellDedicated) : List Action :=
  (if d.firstActiveUplinkBwp then [.activeUplinkBwp] else []) ++
  (if d.firstActiveDownlinkBwp then
    (if !c.mcg && c.scgDeactivated then [.rlmBwpDeactivatedScg] else [.activeDownlinkBwp])
   else [])

/-- Logging of measurements for network-side data collection (5.5c). -/
@[req "REQ-38331-5.3.5.5.7-014"]
def loggedCsi (d : SpCellDedicated) : List Action :=
  if d.loggedCsi then [.logMeasurements] else []

/-- A reconfigured radio link monitoring reference signal stops T310 and T312
and resets N310 and N311. -/
@[req "REQ-38331-5.3.5.5.7-015" "REQ-38331-5.3.5.5.7-016" "REQ-38331-5.3.5.5.7-017"]
def rlmReconfigured (d : SpCellDedicated) : List Action :=
  if d.rlmChanged then [.stopT310, .stopT312, .resetN310N311] else []

/-- The dedicated SpCell configuration, for a UE other than an L2 U2N Remote UE
without multi-path. -/
@[req "REQ-38331-5.3.5.5.7-007"]
def spCellDedicated (c : Ctx) (sp : SpCellConfig) : List Action :=
  if c.l2RemoteNoMp then []
  else match sp.dedicated with
    | some d =>
      [.configureSpCellDedicated] ++ activeBwps c d ++ loggedCsi d ++ rlmReconfigured d
    | none => []

/-- The SpCell configuration (5.3.5.5.7). -/
@[req "REQ-38331-5.3.5.5.7-008" "REQ-38331-5.3.5.5.7-009" "REQ-38331-5.3.5.5.7-010"]
def spCell (c : Ctx) (sp : SpCellConfig) : List Action :=
  remoteUeTimers c sp ++ spCellTimers c sp ++ spCellDedicated c sp ++
  (if sp.lowMobility then [.mayEvaluateLowMobility] else []) ++
  (if sp.goodCellRlm then [.mayEvaluateGoodCellRlm] else []) ++
  (if sp.goodCellBfd then [.mayEvaluateGoodCellBfd] else [])

/-- With the SCG indicated as deactivated, the first active downlink bandwidth
part never becomes the active one. -/
theorem no_active_downlink_bwp_when_deactivated (c : Ctx) (d : SpCellDedicated)
    (hm : c.mcg = false) (h : c.scgDeactivated = true) :
    Action.activeDownlinkBwp ∉ activeBwps c d := by
  unfold activeBwps
  cases d.firstActiveUplinkBwp <;> cases d.firstActiveDownlinkBwp <;> simp [hm, h]

/-! ## SCells (5.3.5.5.8, 5.3.5.5.9) -/

/-- Release the listed SCells that are configured. -/
@[req "REQ-38331-5.3.5.5.8-002"]
def releaseSCells (ids : List Nat) (g : Group) : Step :=
  ({ g with sCells := g.sCells.filter (fun s => s.index ∉ ids) },
    (g.sCells.filter (fun s => s.index ∈ ids)).map (fun s => .releaseSCell s.index))

/-- One entry of `sCellToAddModList`. -/
structure SCellConfig where
  index : Nat
  /-- `sCellState` is included. -/
  stateActivated : Bool := false
  goodCellBfd : Bool := false
  loggedCsi : Bool := false
  deriving Repr, DecidableEq

/-- Optional evaluations and logging that an SCell entry configures. -/
def sCellExtras (m : SCellConfig) : List Action :=
  (if m.goodCellBfd then [.mayEvaluateGoodCellBfd] else []) ++
  (if m.loggedCsi then [.logMeasurements] else [])

/-- Addition of an SCell, activated only when `sCellState` is included. -/
@[req "REQ-38331-5.3.5.5.9-002" "REQ-38331-5.3.5.5.9-003"]
def addSCellEntry (g : Group) (m : SCellConfig) : Step :=
  ({ g with sCells := g.sCells ++ [⟨m.index, m.stateActivated⟩] },
    [.addSCell m.index, .setSCellActivated m.index m.stateActivated,
      .dropFromInapplicableTriggerLists m.index] ++ sCellExtras m)

/-- Modification of an SCell. The activation state changes only when the list
came with a reconfiguration with sync, a resume or an SCG activation
(`fromSync`). -/
@[req "REQ-38331-5.3.5.5.9-004"]
def modifySCellEntry (fromSync : Bool) (g : Group) (m : SCellConfig) : Step :=
  let sCells := if fromSync then
      g.sCells.map (fun s => if s.index = m.index then { s with activated := m.stateActivated } else s)
    else g.sCells
  ({ g with sCells := sCells },
    [.modifySCell m.index] ++
    (if fromSync then [.setSCellActivated m.index m.stateActivated] else []) ++ sCellExtras m)

/-- One entry of the SCell add/mod list. -/
def addModSCell (fromSync : Bool) (g : Group) (m : SCellConfig) : Step :=
  if g.sCells.any (fun s => s.index = m.index) then modifySCellEntry fromSync g m
  else addSCellEntry g m

/-- A newly added SCell without `sCellState` is deactivated. -/
theorem new_scell_deactivated (fromSync : Bool) (g : Group) (m : SCellConfig)
    (hnew : g.sCells.any (fun s => s.index = m.index) = false) (hst : m.stateActivated = false) :
    ∀ s ∈ (addModSCell fromSync g m).1.sCells, s.index = m.index → s.activated = false := by
  intro s hs hi
  simp only [addModSCell, hnew, Bool.false_eq_true, ite_false, addSCellEntry, List.mem_append,
    List.mem_singleton] at hs
  rcases hs with hs | rfl
  · have : g.sCells.any (fun t => t.index = m.index) = true := by
      rw [List.any_eq_true]; exact ⟨s, hs, by simp [hi]⟩
    rw [hnew] at this
    exact Bool.noConfusion this
  · exact hst

/-! ## IAB, relay channels and NCR (5.3.5.5.10 to 5.3.5.5.14) -/

/-- Release the listed BH RLC channels of the cell group. -/
@[req "REQ-38331-5.3.5.5.10-002" "REQ-38331-5.3.5.5.10-003"]
def releaseBhChannels (ids : List Nat) (g : Group) : Step :=
  ({ g with bhChannels := g.bhChannels.filter (· ∉ ids) },
    (g.bhChannels.filter (· ∈ ids)).flatMap (fun i => [.releaseBhRlc i, .releaseBhLch i]))

/-- Modification of a configured BH RLC channel. -/
@[req "REQ-38331-5.3.5.5.11-002" "REQ-38331-5.3.5.5.11-003"
  "REQ-38331-5.3.5.5.11-004"]
def reconfigureBhActions (id : Nat) (reestablish : Bool) : List Action :=
  (if reestablish then [.reestablishBhRlc id] else []) ++
    [.reconfigureBhRlc id, .reconfigureBhLch id]

/-- Establishment of a new BH RLC channel with its logical channel. -/
@[req "REQ-38331-5.3.5.5.11-005" "REQ-38331-5.3.5.5.11-006"]
def establishBhChannelStep (g : Group) (id : Nat) : Step :=
  ({ g with bhChannels := g.bhChannels ++ [id] }, [.establishBhRlc id, .configureBhLch id])

/-- Addition or modification of a BH RLC channel. -/
def modifyBhChannel (g : Group) (id : Nat) (reestablish : Bool) : Step :=
  if id ∈ g.bhChannels then (g, reconfigureBhActions id reestablish)
  else establishBhChannelStep g id

/-- A new BH RLC channel is established, and it is then configured. -/
theorem new_bhChannel_established (g : Group) (id : Nat) (r : Bool) (h : id ∉ g.bhChannels) :
    (modifyBhChannel g id r).2 = [.establishBhRlc id, .configureBhLch id] ∧
    id ∈ (modifyBhChannel g id r).1.bhChannels := by
  simp [modifyBhChannel, establishBhChannelStep, h]

/-- Release the listed Uu relay RLC channels. -/
@[req "REQ-38331-5.3.5.5.12-002" "REQ-38331-5.3.5.5.12-003"]
def releaseRelayChannels (ids : List Nat) (g : Group) : Step :=
  ({ g with relayChannels := g.relayChannels.filter (· ∉ ids) },
    (g.relayChannels.filter (· ∈ ids)).flatMap (fun i => [.releaseRelayRlc i, .releaseRelayLch i]))

/-- Modification of a configured Uu relay RLC channel. -/
@[req "REQ-38331-5.3.5.5.13-002" "REQ-38331-5.3.5.5.13-003"
  "REQ-38331-5.3.5.5.13-004"]
def reconfigureRelayActions (id : Nat) (reestablish : Bool) : List Action :=
  (if reestablish then [.reestablishRelayRlc id] else []) ++
    [.reconfigureRelayRlc id, .reconfigureRelayLch id]

/-- Establishment of a new Uu relay RLC channel with its logical channel. -/
@[req "REQ-38331-5.3.5.5.13-005" "REQ-38331-5.3.5.5.13-006"]
def establishRelayChannelStep (g : Group) (id : Nat) : Step :=
  ({ g with relayChannels := g.relayChannels ++ [id] }, [.establishRelayRlc id, .configureRelayLch id])

/-- Addition or modification of a Uu relay RLC channel. -/
def modifyRelayChannel (g : Group) (id : Nat) (reestablish : Bool) : Step :=
  if id ∈ g.relayChannels then (g, reconfigureRelayActions id reestablish)
  else establishRelayChannelStep g id

/-- A new Uu relay RLC channel is established, and it is then configured. -/
theorem new_relayChannel_established (g : Group) (id : Nat) (r : Bool) (h : id ∉ g.relayChannels) :
    (modifyRelayChannel g id r).2 = [.establishRelayRlc id, .configureRelayLch id] ∧
    id ∈ (modifyRelayChannel g id r).1.relayChannels := by
  simp [modifyRelayChannel, establishRelayChannelStep, h]

/-- `ncr-FwdConfig`: `setup` (with or without periodic forwarding resources) or
`release`. -/
@[req "REQ-38331-5.3.5.5.14-002" "REQ-38331-5.3.5.5.14-003" "REQ-38331-5.3.5.5.14-004"]
def ncrConfig (setup periodic : Bool) (g : Group) : Step :=
  if setup then ({ g with ncrForwarding := g.ncrForwarding || periodic },
    if periodic then [.ncrForward] else [])
  else ({ g with ncrForwarding := false }, [.releaseNcrConfig, .ncrCease])

/-! ## Executed examples -/

def exCtx : Ctx := ⟨true, false, true, false, false, false, false, false, false⟩

def exSync : ReconfigSync := { newUeIdentity := 17, t304 := 1000, physCellId := 3 }

#guard Action.startT304 1000 ∈ (reconfigWithSync exCtx exSync {}).2
#guard Action.resetMac ∈ (reconfigWithSync exCtx exSync {}).2
#guard (reconfigWithSync { exCtx with asSecurity := false } exSync {}).2 = [.goIdleOther]
-- SCG indicated as deactivated: no T304.
#guard Action.startT304 1000 ∉
  (reconfigWithSync { exCtx with mcg := false, scgDeactivated := true } exSync {}).2

end FiveGLean.TS38331.CellGroup
