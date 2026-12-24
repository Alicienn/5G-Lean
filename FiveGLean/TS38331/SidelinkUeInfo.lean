/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemInfo
import FiveGLean.TS38331.SidelinkRelaySelect

/-!
# TS 38.331 clauses 5.8.2 and 5.8.3.2: sidelink operation and the initiation
of `SidelinkUEInformationNR`

When sidelink operation is allowed, when the UE may initiate the procedure,
and which parts of the message it initiates a transmission for.

`initiate` follows the text block by block: each block has its conditions on
the PCell (SIB12, SIB23), on the upper layer configuration and on what the
last transmission included. Modelling choice: the transmission record keeps
one entry per block, also where two blocks report in the same field of the
message.
-/

namespace FiveGLean.TS38331.SlUeInfo

open FiveGLean.Spec

/-! ## Conditions for sidelink operation (5.8.2) -/

inductive Rrc where
  | idle
  | inactive
  | connected
  deriving Repr, DecidableEq

structure CellCondition where
  rrc : Rrc
  hasServingCell : Bool
  suitable : Bool := false
  /-- The selected cell on the sidelink frequency belongs to the registered or
  an equivalent PLMN, or to the subscribed SNPN. -/
  ownNetwork : Bool := false
  outOfCoverage : Bool := false
  /-- The conditions for limited service state of TS 23.287. -/
  limitedServiceConditions : Bool := false
  servingOnFrequency : Bool := false

/-- Sidelink operation is performed only in one of the three cases of the
clause. -/
@[req "REQ-38331-5.8.2-001"]
def sidelinkAllowed (c : CellCondition) : Bool :=
  (c.hasServingCell && c.suitable && (c.ownNetwork || c.outOfCoverage)) ||
    (c.hasServingCell && c.rrc != .inactive && c.limitedServiceConditions &&
      (c.servingOnFrequency || c.outOfCoverage)) ||
    (!c.hasServingCell && c.rrc == .idle)

/-! ## When the procedure may be initiated (5.8.3.2) -/

/-- The capabilities of the UE and what has happened to it. -/
structure Status where
  communication : Bool := false
  discovery : Bool := false
  u2nRelay : Bool := false
  u2uRelay : Bool := false
  positioning : Bool := false
  connected : Bool := false
  scheduledConfig : Bool := false
  /-- A DRX configuration from the peer was accepted. -/
  acceptedPeerDrx : Bool := false
  unicastTransmitting : Bool := false
  /-- DRX assistance or reject information was received from the peer. -/
  receivedDrxInfo : Bool := false
  groupcastTransmitting : Bool := false

/-- Capable of some kind of sidelink operation. -/
def Status.capable (u : Status) : Bool :=
  u.communication || u.discovery || u.u2nRelay || u.u2uRelay || u.positioning

/-- The cases in which the UE indicates its interest. -/
inductive Trigger where
  | connectionSetupOrResume
  | interestChange
  | qosProfileChange
  | peerCapabilityReceived
  | rlcModeUpdated
  | pcellWithSib12
  | pcellWithSib23
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.2-001"]
def mayIndicateInterest (u : Status) (_ : Trigger) : Bool := u.capable && u.connected

@[req "REQ-38331-5.8.3.2-002"]
def mayRequestCommunicationResources (u : Status) : Bool := u.communication

@[req "REQ-38331-5.8.3.2-003"]
def mayReportFailure (u : Status) : Bool := u.communication

@[req "REQ-38331-5.8.3.2-004"]
def mayRequestDiscoveryResources (u : Status) : Bool := u.discovery

@[req "REQ-38331-5.8.3.2-005"]
def mayReportU2nRelay (u : Status) : Bool := u.u2nRelay

@[req "REQ-38331-5.8.3.2-006"]
def mayReportU2uRelay (u : Status) : Bool := u.u2uRelay

@[req "REQ-38331-5.8.3.2-007"]
def mayReportPositioning (u : Status) : Bool := u.positioning

@[req "REQ-38331-5.8.3.2-008"]
def mayReportDrxConfig (u : Status) : Bool := u.capable && u.connected && u.acceptedPeerDrx

@[req "REQ-38331-5.8.3.2-009"]
def mayReportDrxAssistance (u : Status) : Bool :=
  u.communication && u.scheduledConfig && u.unicastTransmitting && u.receivedDrxInfo

@[req "REQ-38331-5.8.3.2-010"]
def mayReportDrxIndication (u : Status) : Bool :=
  u.communication && u.scheduledConfig && u.groupcastTransmitting

/-- The frequencies of the QoS flows, for groupcast or broadcast (with their Tx
profiles) and for unicast. -/
@[req "REQ-38331-5.8.3.2-011" "REQ-38331-5.8.3.2-012"]
def mayReportQosFrequencies (u : Status) : Bool := u.communication && u.connected

@[req "REQ-38331-5.8.3.2-013"]
def mayReportDrxInterest (u : Status) : Bool := u.capable && u.connected

/-! ## What the PCell, the upper layers and the UE provide -/

/-- The kinds of relay operation, each with its own SIB12 entry. -/
inductive RelayKind where
  | l2u2n
  | l2u2nMh
  | l3u2n
  | l2u2u
  | l3u2u
  deriving Repr, DecidableEq

def relayKinds : List RelayKind := [.l2u2n, .l2u2nMh, .l3u2n, .l2u2u, .l3u2u]

structure Sib12 where
  /-- `sl-FreqInfoList` and `sl-FreqInfoListSizeExt`. -/
  frequencies : List Nat := []
  /-- The relay entries present: `sl-L2U2N-Relay`, `sl-L2U2N-MH-Relay`,
  `sl-L3U2N-RelayDiscovery`, `sl-L2-U2U-Relay`, `sl-L3-U2U-RelayDiscovery`. -/
  supports : List RelayKind := []
  nonRelayDiscovery : Bool := false
  relayUeConfig : Bool := false
  relayUeConfigMh : Bool := false
  remoteUeConfig : Bool := false
  relayUeConfigU2u : Bool := false
  remoteUeConfigU2u : Bool := false
  drxCommonGcBc : Bool := false
  freqInfoListSizeExt : Bool := false
  /-- The frequency of `sl-PRS-ResourcesSharedSL-PRS-RP`, when included. -/
  prsSharedFrequency : Option Nat := none

structure Pcell where
  /-- `SIB12` including `sl-ConfigCommonNR`, when provided, with its
  scheduling information. -/
  sib12 : Option (Si.SchedInfo × Sib12) := none
  /-- `SIB23` including `sl-PosConfigCommonNR`, when provided. -/
  sib23 : Option (Si.SchedInfo × List Nat) := none

/-- What the upper layers configure on frequencies. -/
inductive Service where
  | commRx
  | commTx
  | l3U2uCommTx
  | nonRelayDiscRx
  | nonRelayDiscTx
  | relayDiscRx (k : RelayKind)
  | relayDiscTx (k : RelayKind)
  | relayCommTx (k : RelayKind)
  | slReception
  | slTransmission
  | posMeasurement
  | posTransmission
  deriving Repr, DecidableEq

/-- The parts of the message that a transmission is initiated for. -/
inductive Field where
  | rx
  | tx
  | nonRelayDiscRx
  | relayDiscRx
  | nonRelayDiscTx
  | relayDiscTx
  | relayCommTx
  | drxConfig
  | drxDestinations
  | drxFromPeer
  | drxIndication
  | posRx
  | posTx
  deriving Repr, DecidableEq

/-- A threshold condition of clauses 5.8.14 to 5.8.19 with its state and the
current measurement. -/
structure Measured (α : Type) where
  condition : SlRelaySel.Hysteresis α
  wasMet : Bool := false
  value : α

def Measured.met {α : Type} (m : Measured α) : Bool := m.condition.step m.wasMet m.value

structure Thresholds where
  /-- 5.8.14.2, on the PCell RSRP. -/
  relay : Measured Int
  /-- 5.8.19.2 for the last and the intermediate relay. -/
  lastRelayMh : Measured (Option Int)
  intermediateRelay : Measured (Option Int)
  /-- 5.8.15.2. -/
  remote : Measured (Option Int)
  /-- 5.8.16.2 and 5.8.17.2. -/
  u2uRelay : Measured (Option Int)
  u2uRemote : Measured (Option Int)

/-- The relay roles of the UE. -/
structure Roles where
  u2nRelayCapable : Bool := false
  u2nRelaySingleHop : Bool := false
  lastRelay : Bool := false
  intermediateRelay : Bool := false
  selectingU2nRelay : Bool := false
  measuringU2nRelays : Bool := false
  u2uRelayCapable : Bool := false
  l2U2uRelayCapable : Bool := false
  selectingU2uRelay : Bool := false
  selectingL2U2uRelay : Bool := false
  modelA : Bool := false
  modelB : Bool := false
  pc5WithCandidateChild : Bool := false
  pc5WithParent : Bool := false

structure Ue where
  /-- The frequencies the upper layers configure for each service. -/
  configured : Service → List Nat := fun _ => []
  /-- The information the message would carry in each part. -/
  info : Field → List Nat := fun _ => []
  roles : Roles := {}
  thresholds : Thresholds
  scheduledConfig : Bool := false
  /-- A DRX configuration was received in `RRCReconfigurationSidelink` for
  unicast reception and accepted. -/
  acceptedDrxConfig : Bool := false
  /-- DRX assistance or reject information was received from the peer. -/
  receivedDrxInfo : Bool := false
  /-- Groupcast or broadcast reception with interest in a service that DRX
  applies to. -/
  drxGroupReception : Bool := false
  groupcastTransmission : Bool := false

/-- The last `SidelinkUEInformationNR`. -/
structure Last where
  sentSinceConnected : Bool := false
  /-- The PCells the UE connected to since that message. -/
  visited : List Pcell := []
  included : Field → Option (List Nat) := fun _ => none
  /-- It had both `sl-TxResourceReqL2U2N-Relay` and
  `sl-TxResourceReqL3U2N-Relay`. -/
  includedBothU2n : Bool := false

inductive Send where
  | report (content : List Nat)
  /-- The UE is no longer interested or no longer needs resources. -/
  | withdraw
  deriving Repr, DecidableEq

/-- Not sent since entering RRC_CONNECTED, a PCell without the needed support
visited since, or not included or changed. -/
def due (l : Last) (f : Field) (support : Pcell → Bool) (now : List Nat) : Bool :=
  !l.sentSinceConnected || l.visited.any (fun p => !support p) || l.included f != some now

/-- One block of the procedure: while `wanted`, report when `changed` and the
further conditions `gate` hold; otherwise withdraw what was included. -/
def block (l : Last) (f : Field) (wanted changed gate : Bool) (content : List Nat) :
    Option Send :=
  if wanted then
    if changed && gate then some (.report content) else none
  else if (l.included f).isSome then some .withdraw else none

/-- The configured frequencies that are in the list of the system
information. -/
def listed (u : Ue) (s : Service) (frequencies : List Nat) : List Nat :=
  (u.configured s).filter frequencies.contains

def hasSib12 (p : Pcell) : Bool := p.sib12.isSome

/-! ## Communication and non-relay discovery -/

@[req "REQ-38331-5.8.3.2-016" "REQ-38331-5.8.3.2-017"]
def commReception (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    let f := listed u .commRx s.frequencies
    block l .rx (!f.isEmpty) (due l .rx hasSib12 f) true f

@[req "REQ-38331-5.8.3.2-018" "REQ-38331-5.8.3.2-019"]
def commTransmission (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    let wanted := !(listed u .commTx s.frequencies).isEmpty ||
      (s.supports.contains .l3u2u && !(listed u .l3U2uCommTx s.frequencies).isEmpty)
    block l .tx wanted (due l .tx hasSib12 (u.info .tx)) true (u.info .tx)

def hasNonRelayDiscovery (p : Pcell) : Bool := p.sib12.any (·.2.nonRelayDiscovery)

@[req "REQ-38331-5.8.3.2-020" "REQ-38331-5.8.3.2-021"]
def discoveryReception (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    let f := listed u .nonRelayDiscRx s.frequencies
    block l .nonRelayDiscRx (s.nonRelayDiscovery && !f.isEmpty)
      (due l .nonRelayDiscRx hasNonRelayDiscovery f) true f

@[req "REQ-38331-5.8.3.2-024" "REQ-38331-5.8.3.2-025"]
def discoveryTransmission (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    block l .nonRelayDiscTx
      (s.nonRelayDiscovery && !(listed u .nonRelayDiscTx s.frequencies).isEmpty)
      (due l .nonRelayDiscTx hasNonRelayDiscovery (u.info .nonRelayDiscTx)) true
      (u.info .nonRelayDiscTx)

/-! ## Relay discovery -/

/-- Some kind of relay operation is configured on a listed frequency of a PCell
that has its entry. -/
def relayWanted (s : Sib12) (u : Ue) (service : RelayKind → Service)
    (kinds : List RelayKind) : Bool :=
  kinds.any fun k => s.supports.contains k && !(listed u (service k) s.frequencies).isEmpty

/-- A PCell supports the relay operation the UE is in: SIB12 with the entry of
every configured kind. -/
def supportsRelay (u : Ue) (service : RelayKind → Service) (p : Pcell) : Bool :=
  p.sib12.any fun (_, s) =>
    relayKinds.all fun k => (u.configured (service k)).isEmpty || s.supports.contains k

/-- The role and SIB12 cases of relay discovery reception. -/
def relayDiscoveryRxGate (s : Sib12) (r : Roles) : Bool :=
  ((r.u2nRelaySingleHop || r.lastRelay) && s.relayUeConfig) ||
    (r.intermediateRelay && s.relayUeConfigMh) ||
    (r.selectingU2nRelay && s.remoteUeConfig) ||
    (r.u2uRelayCapable && s.relayUeConfigU2u) ||
    (r.selectingU2uRelay && s.remoteUeConfigU2u)

@[req "REQ-38331-5.8.3.2-022" "REQ-38331-5.8.3.2-023"]
def relayDiscoveryReception (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    let f := relayKinds.flatMap fun k => listed u (.relayDiscRx k) s.frequencies
    block l .relayDiscRx (relayWanted s u .relayDiscRx relayKinds)
      (due l .relayDiscRx (supportsRelay u .relayDiscRx) f) (relayDiscoveryRxGate s u.roles) f

/-- The role, SIB12 and threshold cases of relay discovery transmission. -/
def relayDiscoveryTxGate (s : Sib12) (r : Roles) (t : Thresholds) : Bool :=
  (r.u2nRelaySingleHop && s.relayUeConfig && t.relay.met) ||
    (r.lastRelay && s.relayUeConfig && t.relay.met && r.modelA) ||
    (r.lastRelay && s.relayUeConfig && s.relayUeConfigMh && t.relay.met && t.lastRelayMh.met &&
      r.modelB && !r.pc5WithCandidateChild) ||
    (r.intermediateRelay && s.remoteUeConfig && t.remote.met && r.modelA && r.pc5WithParent) ||
    (r.intermediateRelay && s.remoteUeConfig && s.relayUeConfigMh && t.remote.met &&
      t.intermediateRelay.met && r.modelB) ||
    ((r.selectingU2nRelay || r.measuringU2nRelays) && s.remoteUeConfig && t.remote.met) ||
    (r.u2uRelayCapable && s.relayUeConfigU2u && t.u2uRelay.met) ||
    (r.selectingU2uRelay && s.remoteUeConfigU2u && t.u2uRemote.met)

@[req "REQ-38331-5.8.3.2-026" "REQ-38331-5.8.3.2-027"]
def relayDiscoveryTransmission (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    block l .relayDiscTx (relayWanted s u .relayDiscTx relayKinds)
      (due l .relayDiscTx (supportsRelay u .relayDiscTx) (u.info .relayDiscTx))
      (relayDiscoveryTxGate s u.roles u.thresholds) (u.info .relayDiscTx)

/-! ## Relay communication -/

/-- The kinds with their own relay communication resource request. -/
def communicationRelayKinds : List RelayKind := [.l2u2n, .l2u2nMh, .l3u2n, .l2u2u]

/-- The upper layers no longer configure both L2 and L3 U2N relay
communication although both were requested. -/
def u2nRequestStale (u : Ue) (l : Last) : Bool :=
  ((u.configured (.relayCommTx .l2u2n) ++ u.configured (.relayCommTx .l2u2nMh)).isEmpty ||
    (u.configured (.relayCommTx .l3u2n)).isEmpty) && l.includedBothU2n

@[req "REQ-38331-5.8.3.2-028" "REQ-38331-5.8.3.2-029"]
def relayCommTransmission (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    block l .relayCommTx (relayWanted s u .relayCommTx communicationRelayKinds)
      (due l .relayCommTx (supportsRelay u .relayCommTx) (u.info .relayCommTx) ||
        u2nRequestStale u l)
      (u.roles.u2nRelayCapable || u.roles.selectingU2nRelay || u.roles.l2U2uRelayCapable ||
        u.roles.selectingL2U2uRelay)
      (u.info .relayCommTx)

/-! ## Sidelink DRX -/

def hasDrxCommon (p : Pcell) : Bool := p.sib12.any (·.2.drxCommonGcBc)

/-- The UE performs reception on a listed frequency and SIB12 has
`sl-DRX-ConfigCommonGC-BC`. -/
def drxReceiving (s : Sib12) (u : Ue) : Bool :=
  !(listed u .slReception s.frequencies).isEmpty && s.drxCommonGcBc

/-- As for reception, on the transmission side with `sl-ScheduledConfig`. -/
def drxTransmitting (s : Sib12) (u : Ue) : Bool :=
  !(listed u .slTransmission s.frequencies).isEmpty && s.drxCommonGcBc && u.scheduledConfig

@[req "REQ-38331-5.8.3.2-030" "REQ-38331-5.8.3.2-031"]
def drxConfigReport (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    if drxReceiving s u then
      block l .drxConfig u.acceptedDrxConfig (due l .drxConfig hasDrxCommon (u.info .drxConfig))
        true (u.info .drxConfig)
    else none

@[req "REQ-38331-5.8.3.2-032" "REQ-38331-5.8.3.2-033"]
def drxDestinationReport (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    if drxReceiving s u then
      block l .drxDestinations u.drxGroupReception
        (due l .drxDestinations hasDrxCommon (u.info .drxDestinations)) true
        (u.info .drxDestinations)
    else none

@[req "REQ-38331-5.8.3.2-034"]
def drxAssistanceReport (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    if drxTransmitting s u && u.receivedDrxInfo &&
        due l .drxFromPeer hasDrxCommon (u.info .drxFromPeer)
    then some (.report (u.info .drxFromPeer)) else none

@[req "REQ-38331-5.8.3.2-035"]
def drxIndicationReport (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib12.bind fun (_, s) =>
    if drxTransmitting s u && u.groupcastTransmission &&
        due l .drxIndication hasDrxCommon (u.info .drxIndication)
    then some (.report (u.info .drxIndication)) else none

/-! ## Positioning -/

def hasSib23 (p : Pcell) : Bool := p.sib23.isSome

@[req "REQ-38331-5.8.3.2-037" "REQ-38331-5.8.3.2-038"]
def positioningReception (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib23.bind fun (_, frequencies) =>
    let f := listed u .posMeasurement frequencies
    block l .posRx (!f.isEmpty) (due l .posRx hasSib23 f) true f

@[req "REQ-38331-5.8.3.2-039" "REQ-38331-5.8.3.2-040"]
def positioningTransmission (p : Pcell) (u : Ue) (l : Last) : Option Send :=
  p.sib23.bind fun (_, frequencies) =>
    block l .posTx (!(listed u .posTransmission frequencies).isEmpty)
      (due l .posTx hasSib23 (u.info .posTx)) true (u.info .posTx)

/-! ## The procedure -/

/-- No stored version of `SIB n` is valid for the PCell. -/
def sibMissing (cell : Si.CellCtx) (stored : List Si.Stored) (n : Nat) (i : Si.SchedInfo) :
    Bool :=
  !stored.any fun s => s.block == .sib n && Si.validSib cell s i

/-- The system information to acquire before the procedure goes on. -/
@[req "REQ-38331-5.8.3.2-015" "REQ-38331-5.8.3.2-036"]
def sibsToAcquire (cell : Si.CellCtx) (stored : List Si.Stored) (p : Pcell) : List Si.Block :=
  (if p.sib12.any (fun (i, _) => sibMissing cell stored 12 i) then [.sib 12] else []) ++
    (if p.sib23.any (fun (i, _) => sibMissing cell stored 23 i) then [.sib 23] else [])

/-- Upon initiating the procedure: what to acquire and what to initiate a
transmission of `SidelinkUEInformationNR` for. -/
def initiate (cell : Si.CellCtx) (stored : List Si.Stored) (p : Pcell) (u : Ue) (l : Last) :
    List Si.Block × List (Field × Send) :=
  (sibsToAcquire cell stored p,
    [(Field.rx, commReception p u l), (.tx, commTransmission p u l),
      (.nonRelayDiscRx, discoveryReception p u l),
      (.relayDiscRx, relayDiscoveryReception p u l),
      (.nonRelayDiscTx, discoveryTransmission p u l),
      (.relayDiscTx, relayDiscoveryTransmission p u l),
      (.relayCommTx, relayCommTransmission p u l), (.drxConfig, drxConfigReport p u l),
      (.drxDestinations, drxDestinationReport p u l),
      (.drxFromPeer, drxAssistanceReport p u l),
      (.drxIndication, drxIndicationReport p u l), (.posRx, positioningReception p u l),
      (.posTx, positioningTransmission p u l)].filterMap fun (f, o) => o.map (f, ·))

/-- A PCell with neither SIB12 nor SIB23 gets no report. -/
theorem silent_without_support (cell : Si.CellCtx) (stored : List Si.Stored) (u : Ue)
    (l : Last) : initiate cell stored {} u l = ([], []) := rfl

/-! ## Examples -/

private def quiet : Measured Int := { condition := ⟨fun _ => false, fun _ => true⟩, value := 0 }

private def quietOpt : Measured (Option Int) :=
  { condition := ⟨fun _ => false, fun _ => true⟩, value := none }

private def exampleUe : Ue :=
  { configured := fun s => if s = .commRx then [3, 9] else [],
    thresholds := ⟨quiet, quietOpt, quietOpt, quietOpt, quietOpt, quietOpt⟩ }

private def examplePcell : Pcell :=
  { sib12 := some ({ plmn := 1, cellIdentity := 7 }, { frequencies := [3] }) }

#guard commReception examplePcell exampleUe {} = some (.report [3])
#guard commReception examplePcell exampleUe
  { sentSinceConnected := true, included := fun _ => some [3] } = none
#guard commReception examplePcell { exampleUe with configured := fun _ => [] }
  { included := fun _ => some [3] } = some .withdraw
#guard sibsToAcquire {} [] examplePcell = [.sib 12]

end FiveGLean.TS38331.SlUeInfo
