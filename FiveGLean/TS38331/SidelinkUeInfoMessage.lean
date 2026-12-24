/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SidelinkUeInfo

/-!
# TS 38.331 clause 5.8.3.3: the contents of `SidelinkUEInformationNR`

`message` builds the message from what SIB12 offers and what the upper layers
and the peers provide. Each list of the message is a function that tests the
conditions of its `3>` item before setting the fields.
-/

namespace FiveGLean.TS38331.SlUeInfo

open FiveGLean.Spec

inductive UeType where
  | relayUE
  | remoteUE
  deriving Repr, DecidableEq

inductive Failure where
  | rlf
  | configFailure
  | drxReject
  deriving Repr, DecidableEq

/-- A connected L2 U2U Remote UE, as the relay reports it. -/
structure U2uSource where
  sourceId : Nat
  /-- End-to-end SLRB index of `UEInformationRequestSidelink` and the
  second-hop QoS profile. -/
  slrbs : List (Nat × Nat) := []
  deriving Repr, DecidableEq

/-- One destination, as configured by upper layers or known from the peer. -/
structure Peer where
  identity : Nat
  cast : Nat := 0
  frequencies : List Nat := []
  /-- Frequencies and Tx profiles of the groupcast and broadcast QoS flows. -/
  frequencyProfiles : List (Nat × Option Nat) := []
  qos : List Nat := []
  rlcModes : List Nat := []
  /-- The bidirectional bearers or relay RLC channels were established by
  `RRCReconfigurationSidelink`. -/
  establishedByPeer : Bool := false
  peerCapability : Option Nat := none
  discoveryType : Nat := 0
  /-- Declared according to 5.8.9.3. -/
  radioLinkFailure : Bool := false
  /-- `RRCReconfigurationFailureSidelink`, 5.8.9.1.8. -/
  reconfigurationFailure : Bool := false
  /-- Carriers for which the MAC layer indicated a failure. -/
  failedCarriers : List Nat := []
  /-- A L2 U2N Remote UE in or transiting to RRC_CONNECTED that needs a local
  identity. -/
  needsLocalId : Bool := false
  /-- Paging identity of the direct child or Remote UE, and whether it was
  released (5.8.9.8.3). -/
  childPaging : Option (Nat × Bool) := none
  indirectPaging : List (Nat × Bool) := []
  /-- DRX assistance information received from the peer. -/
  drxAssistance : Option Nat := none
  /-- `RRCReconfigurationCompleteSidelink` of the peer included
  `sl-DRX-ConfigReject`. -/
  drxRejected : Bool := false
  /-- DRX on/off indication for groupcast transmission. -/
  groupcastDrxIndication : Option Bool := none
  /-- SL-PRS transmission QoS profile. -/
  posQos : Option Nat := none
  /-- The connected L2 U2U Remote UEs using this destination. -/
  sources : List U2uSource := []

/-- What the upper layers and the peers provide for the message. -/
structure MsgCtx where
  /-- Frequencies configured to receive NR sidelink communication. -/
  commRx : List Nat := []
  /-- Configured to transmit non-relay and/or relay communication. -/
  commTx : Bool := false
  l3U2uCommTx : Bool := false
  commDests : List Peer := []
  nonRelayDiscRx : List Nat := []
  relayDiscRx : RelayKind → List Nat := fun _ => []
  nonRelayDiscTx : Bool := false
  relayDiscTx : RelayKind → Bool := fun _ => false
  discDests : List Peer := []
  capableL2U2nRemote : Bool := false
  remoteSourceId : Nat := 0
  relaySourceId : Nat := 0
  actingL2U2nRelay : Bool := false
  actingU2uRelay : Bool := false
  actingU2uRemote : Bool := false
  actingL3U2nRelay : Bool := false
  actingL2U2uRelay : Bool := false
  /-- Configured to transmit relay communication of each kind. -/
  relayCommTx : RelayKind → Bool := fun _ => false
  selectedL2U2nRelay : Bool := false
  /-- An Intermediate U2N Relay UE. -/
  intermediate : Bool := false
  connectedChild : Bool := false
  lastRelay : Bool := false
  selectedL2U2uRelay : Bool := false
  l2u2nDests : List Peer := []
  /-- The frequencies and peer capability for the selected L2 U2N relay. -/
  remoteFrequencies : List Nat := []
  remotePeerCapability : Option Nat := none
  l3Dests : List Peer := []
  u2uTargets : List Peer := []
  u2uRelayPeer : Option Peer := none
  /-- First-hop split PDB per target, from `UEInformationResponseSidelink`. -/
  split : List (Nat × List Nat) := []
  /-- The synchronisation reference type in use on a frequency. -/
  syncRef : Nat → Nat := fun _ => 0
  drxReception : Bool := false
  /-- Accepted DRX configuration per destination. -/
  acceptedDrx : List (Nat × Option Nat) := []
  /-- Groupcast or broadcast destination identity and QoS profiles of the
  interested services that DRX applies to. -/
  drxInterest : List (Nat × List Nat) := []
  /-- Configured with `sl-ScheduledConfig`. -/
  scheduledConfig : Bool := false
  /-- Configured to perform SL-PRS measurements. -/
  posMeasure : Bool := false
  /-- Configured to transmit SL-PRS, to these destinations. -/
  posTx : Bool := false
  posDests : List Peer := []
  posRxFrequency : Nat := 0

/-! ## Communication -/

@[req "REQ-38331-5.8.3.3-002"]
def rxInterestedFreqList (_s : Sib12) (c : MsgCtx) : Option (List Nat) :=
  if c.commRx.isEmpty then none else some c.commRx

/-- The `3>` conditions of `sl-TxResourceReqList`. -/
def commTxSection (s : Sib12) (c : MsgCtx) : Option (List Peer) :=
  if c.commTx || (c.l3U2uCommTx && s.supports.contains .l3u2u) then some c.commDests else none

structure Destination where
  identity : Nat
  cast : Nat
  rlcModes : List Nat := []
  qos : List Nat := []
  frequencies : List Nat := []
  syncTypes : List Nat := []
  frequencyProfiles : List (Nat × Option Nat) := []
  peerCapability : Option Nat := none
  deriving Repr, DecidableEq

/-- Identity, cast type, RLC modes of established bearers and QoS. -/
def identityEntry (d : Peer) : Destination :=
  { identity := d.identity, cast := d.cast,
    rlcModes := if d.establishedByPeer then d.rlcModes else [], qos := d.qos }

@[req "REQ-38331-5.8.3.3-003" "REQ-38331-5.8.3.3-004" "REQ-38331-5.8.3.3-005"
  "REQ-38331-5.8.3.3-006"]
def txDestinations (s : Sib12) (c : MsgCtx) : Option (List (Peer × Destination)) :=
  (commTxSection s c).map (·.map fun d => (d, identityEntry d))

/-- The frequencies, synchronisation reference types, peer capability and, with
`sl-FreqInfoListSizeExt`, the frequencies and Tx profiles of the QoS flows. -/
@[req "REQ-38331-5.8.3.3-007" "REQ-38331-5.8.3.3-008" "REQ-38331-5.8.3.3-009"
  "REQ-38331-5.8.3.3-010"]
def txResourceList (s : Sib12) (c : MsgCtx) : Option (List Destination) :=
  (txDestinations s c).map (·.map fun (d, e) =>
    { e with
      frequencies := d.frequencies, syncTypes := d.frequencies.map c.syncRef,
      peerCapability := d.peerCapability,
      frequencyProfiles := if s.freqInfoListSizeExt then d.frequencyProfiles else [] })

def nonEmpty {α : Type} (l : List α) : Option (List α) := if l.isEmpty then none else some l

/-- `sl-FailureList`: the destinations with a declared radio link or
reconfiguration failure. -/
@[req "REQ-38331-5.8.3.3-011" "REQ-38331-5.8.3.3-012" "REQ-38331-5.8.3.3-013"]
def failureList (s : Sib12) (c : MsgCtx) : Option (List (Nat × Failure)) :=
  (commTxSection s c).bind fun dests => nonEmpty (dests.filterMap fun d =>
    if d.radioLinkFailure then some (d.identity, .rlf)
    else if d.reconfigurationFailure then some (d.identity, .configFailure) else none)

@[req "REQ-38331-5.8.3.3-014" "REQ-38331-5.8.3.3-015"]
def carrierFailureList (s : Sib12) (c : MsgCtx) : Option (List (Nat × List Nat)) :=
  (commTxSection s c).bind fun dests => nonEmpty (dests.filterMap fun d =>
    if d.failedCarriers.isEmpty then none else some (d.identity, d.failedCarriers))

/-! ## Discovery -/

@[req "REQ-38331-5.8.3.3-016"]
def discoveryRxFreqList (s : Sib12) (c : MsgCtx) : Option (List Nat) :=
  nonEmpty ((if s.nonRelayDiscovery then c.nonRelayDiscRx else []) ++
    (relayKinds.filter s.supports.contains).flatMap c.relayDiscRx)

@[req "REQ-38331-5.8.3.3-017"]
def remoteSourceIdentity (s : Sib12) (c : MsgCtx) : Option Nat :=
  if (s.supports.contains .l2u2n || s.supports.contains .l2u2nMh) && c.capableL2U2nRemote then
    some c.remoteSourceId
  else none

/-- The `3>` conditions of `sl-TxResourceReqListDisc`. -/
def discTxSection (s : Sib12) (c : MsgCtx) : Option (List Peer) :=
  if (s.nonRelayDiscovery && c.nonRelayDiscTx) ||
      relayKinds.any (fun k => s.supports.contains k && c.relayDiscTx k)
  then some c.discDests else none

structure DiscoveryEntry where
  identity : Nat
  cast : Nat
  frequencies : List Nat
  syncTypes : List Nat
  discoveryType : Nat := 0
  relaySourceIdentity : Option Nat := none
  u2uRole : Option UeType := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-018" "REQ-38331-5.8.3.3-020" "REQ-38331-5.8.3.3-021"
  "REQ-38331-5.8.3.3-022"]
def discoveryDestinations (s : Sib12) (c : MsgCtx) :
    Option (List (Peer × DiscoveryEntry)) :=
  (discTxSection s c).map (·.map fun d =>
    (d, { identity := d.identity, cast := d.cast, frequencies := d.frequencies,
          syncTypes := d.frequencies.map c.syncRef }))

/-- The discovery type, the relay source identity and the U2U role. -/
@[req "REQ-38331-5.8.3.3-019" "REQ-38331-5.8.3.3-023" "REQ-38331-5.8.3.3-024"
  "REQ-38331-5.8.3.3-025"]
def discoveryTxList (s : Sib12) (c : MsgCtx) : Option (List DiscoveryEntry) :=
  (discoveryDestinations s c).map (·.map fun (d, e) =>
    { e with
      discoveryType := d.discoveryType,
      relaySourceIdentity := if c.actingL2U2nRelay then some c.relaySourceId else none,
      u2uRole :=
        if c.actingU2uRelay then some .relayUE
        else if c.actingU2uRemote then some .remoteUE else none })

/-! ## L2 U2N relay communication -/

/-- The `3>` conditions of the Relay UE's request. -/
def l2u2nRelaySection (s : Sib12) (c : MsgCtx) : Option (List Peer) :=
  if ((s.supports.contains .l2u2n && c.relayCommTx .l2u2n) ||
      (s.supports.contains .l2u2nMh && c.relayCommTx .l2u2nMh)) && c.actingL2U2nRelay
  then some c.l2u2nDests else none

structure RelayEntry where
  identity : Nat
  frequencies : List Nat
  syncTypes : List Nat
  localIdRequested : Bool := false
  pagingIdentity : Option Nat := none
  pagingIdentityList : List Nat := []
  peerCapability : Option Nat := none
  deriving Repr, DecidableEq

def relayEntry (c : MsgCtx) (d : Peer) : RelayEntry :=
  { identity := d.identity, frequencies := d.frequencies,
    syncTypes := d.frequencies.map c.syncRef }

@[req "REQ-38331-5.8.3.3-026" "REQ-38331-5.8.3.3-027" "REQ-38331-5.8.3.3-028"
  "REQ-38331-5.8.3.3-029"]
def relayDestinations (s : Sib12) (c : MsgCtx) : Option (List (Peer × RelayEntry)) :=
  (l2u2nRelaySection s c).map (·.map fun d =>
    (d, { relayEntry c d with localIdRequested := d.needsLocalId }))

/-- A paging identity that was not released. -/
def kept (p : Nat × Bool) : Option Nat := if p.2 then none else some p.1

structure RelayRequest where
  entries : List RelayEntry
  ueType : UeType
  deriving Repr, DecidableEq

/-- The Relay UE's `sl-TxResourceReqL2U2N-Relay`: paging identities, peer
capability and `ue-Type`. -/
@[req "REQ-38331-5.8.3.3-030" "REQ-38331-5.8.3.3-031" "REQ-38331-5.8.3.3-032"
  "REQ-38331-5.8.3.3-033"]
def l2u2nRelayRequest (s : Sib12) (c : MsgCtx) : Option RelayRequest :=
  (relayDestinations s c).map fun dests =>
    { entries := dests.map fun (d, e) =>
        { e with
          pagingIdentity := if c.intermediate then none else d.childPaging.bind kept,
          pagingIdentityList := if c.lastRelay then d.indirectPaging.filterMap kept else [],
          peerCapability := d.peerCapability },
      ueType := .relayUE }

structure RemoteRequest where
  frequencies : List Nat
  syncTypes : List Nat
  peerCapability : Option Nat
  ueType : UeType
  deriving Repr, DecidableEq

/-- The Remote UE's `sl-TxResourceReqL2U2N-Relay`, except for an Intermediate
Relay UE with a connected child. -/
@[req "REQ-38331-5.8.3.3-034" "REQ-38331-5.8.3.3-035" "REQ-38331-5.8.3.3-036"
  "REQ-38331-5.8.3.3-037"]
def l2u2nRemoteRequest (s : Sib12) (c : MsgCtx) : Option RemoteRequest :=
  if ((s.supports.contains .l2u2n && c.relayCommTx .l2u2n) ||
      (s.supports.contains .l2u2nMh && c.relayCommTx .l2u2nMh)) && c.selectedL2U2nRelay &&
      !(c.intermediate && c.connectedChild)
  then some
    { frequencies := c.remoteFrequencies, syncTypes := c.remoteFrequencies.map c.syncRef,
      peerCapability := c.remotePeerCapability, ueType := .remoteUE }
  else none

/-! ## L3 U2N relay communication -/

def l3Section (s : Sib12) (c : MsgCtx) : Option (List Peer) :=
  if s.supports.contains .l3u2n && c.relayCommTx .l3u2n then some c.l3Dests else none

@[req "REQ-38331-5.8.3.3-038" "REQ-38331-5.8.3.3-039" "REQ-38331-5.8.3.3-040"
  "REQ-38331-5.8.3.3-041"]
def l3Destinations (s : Sib12) (c : MsgCtx) : Option (List (Peer × Destination)) :=
  (l3Section s c).map (·.map fun d => (d, identityEntry d))

structure L3Request where
  entries : List Destination
  ueType : UeType
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-042" "REQ-38331-5.8.3.3-043" "REQ-38331-5.8.3.3-044"
  "REQ-38331-5.8.3.3-045"]
def l3Request (s : Sib12) (c : MsgCtx) : Option L3Request :=
  (l3Destinations s c).map fun dests =>
    { entries := dests.map fun (d, e) =>
        { e with
          frequencies := d.frequencies, syncTypes := d.frequencies.map c.syncRef,
          peerCapability := d.peerCapability },
      ueType := if c.actingL3U2nRelay then .relayUE else .remoteUE }

/-! ## L2 U2U relay communication -/

def u2uRelaySection (s : Sib12) (c : MsgCtx) : Option (List Peer) :=
  if s.supports.contains .l2u2u && c.relayCommTx .l2u2u && c.actingL2U2uRelay then
    some c.u2uTargets
  else none

structure U2uInfo where
  sourceId : Nat
  /-- `sl-RemoteUE-SLRB-Identity` and second-hop QoS profile. -/
  slrbs : List (Nat × Nat)
  deriving Repr, DecidableEq

structure U2uRelayEntry where
  identity : Nat
  frequencies : List Nat
  syncTypes : List Nat
  peerCapability : Option Nat
  info : List U2uInfo := []
  rlcModes : List Nat := []
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-046" "REQ-38331-5.8.3.3-047" "REQ-38331-5.8.3.3-048"
  "REQ-38331-5.8.3.3-049"]
def u2uRelayDestinations (s : Sib12) (c : MsgCtx) :
    Option (List (Peer × U2uRelayEntry)) :=
  (u2uRelaySection s c).map (·.map fun d =>
    (d, { identity := d.identity, frequencies := d.frequencies,
          syncTypes := d.frequencies.map c.syncRef, peerCapability := d.peerCapability }))

/-- `sl-U2U-InfoList` of the Relay UE: each connected Remote UE, its SLRBs
under the end-to-end indices received, and the RLC modes of established relay
channels. -/
@[req "REQ-38331-5.8.3.3-050" "REQ-38331-5.8.3.3-051" "REQ-38331-5.8.3.3-052"]
def u2uRelayRequest (s : Sib12) (c : MsgCtx) : Option (List U2uRelayEntry) :=
  (u2uRelayDestinations s c).map (·.map fun (d, e) =>
    { e with
      info := d.sources.map fun x => { sourceId := x.sourceId, slrbs := x.slrbs },
      rlcModes := if d.establishedByPeer then d.rlcModes else [] })

structure U2uTargetInfo where
  target : Nat
  endToEndQos : List Nat
  perHop : List Nat
  capability : Option Nat
  deriving Repr, DecidableEq

structure U2uRemoteRequest where
  destination : Nat
  frequencies : List Nat
  syncTypes : List Nat
  relayCapability : Option Nat
  targets : List U2uTargetInfo := []
  deriving Repr, DecidableEq

/-- The `3>` conditions of the Remote UE's request towards its relay. -/
def u2uRemoteSection (s : Sib12) (c : MsgCtx) : Option Peer :=
  if s.supports.contains .l2u2u && c.relayCommTx .l2u2u && c.selectedL2U2uRelay then
    c.u2uRelayPeer
  else none

@[req "REQ-38331-5.8.3.3-053" "REQ-38331-5.8.3.3-054" "REQ-38331-5.8.3.3-055"
  "REQ-38331-5.8.3.3-056"]
def u2uRemoteFirstHop (s : Sib12) (c : MsgCtx) : Option U2uRemoteRequest :=
  (u2uRemoteSection s c).map fun r =>
    { destination := r.identity, frequencies := r.frequencies,
      syncTypes := r.frequencies.map c.syncRef, relayCapability := r.peerCapability }

/-- With the end-to-end and first-hop information of each target Remote UE. -/
@[req "REQ-38331-5.8.3.3-057" "REQ-38331-5.8.3.3-058" "REQ-38331-5.8.3.3-059"
  "REQ-38331-5.8.3.3-060"]
def u2uRemoteRequest (s : Sib12) (c : MsgCtx) : Option U2uRemoteRequest :=
  (u2uRemoteFirstHop s c).map fun request =>
    { request with
      targets := c.u2uTargets.map fun t =>
        { target := t.identity, endToEndQos := t.qos,
          perHop := (c.split.lookup t.identity).getD [], capability := t.peerCapability } }

/-! ## Sidelink DRX -/

/-- The accepted DRX configurations received from peers. -/
@[req "REQ-38331-5.8.3.3-061"]
def rxDrxReportList (s : Sib12) (c : MsgCtx) : Option (List (Nat × Nat)) :=
  if s.drxCommonGcBc && c.drxReception then
    nonEmpty (c.acceptedDrx.filterMap fun (d, config) => config.map (d, ·))
  else none

@[req "REQ-38331-5.8.3.3-062" "REQ-38331-5.8.3.3-063"]
def rxInterestedGcBcDestList (s : Sib12) (c : MsgCtx) : Option (List (Nat × List Nat)) :=
  if s.drxCommonGcBc && c.drxReception then nonEmpty c.drxInterest else none

structure DrxTxReport where
  /-- `sl-DRX-InfoFromRxList` -/
  infoFromRx : List (Nat × Nat)
  failures : List (Nat × Failure)
  /-- `sl-DRX-Indication` -/
  indications : List (Nat × Bool)
  deriving Repr, DecidableEq

/-- Reported for sidelink transmission in network scheduled operation. -/
@[req "REQ-38331-5.8.3.3-064" "REQ-38331-5.8.3.3-065" "REQ-38331-5.8.3.3-066"]
def drxTxReport (s : Sib12) (c : MsgCtx) : Option DrxTxReport :=
  if s.drxCommonGcBc && c.commTx && c.scheduledConfig then
    some
      { infoFromRx := c.commDests.filterMap fun d => d.drxAssistance.map (d.identity, ·),
        failures := c.commDests.filterMap fun d =>
          if d.drxRejected then some (d.identity, .drxReject) else none,
        indications := c.commDests.filterMap fun d =>
          d.groupcastDrxIndication.map (d.identity, ·) }
  else none

/-! ## SL-PRS -/

structure PosEntry where
  destination : Nat
  cast : Nat
  frequencies : List Nat := []
  syncTypes : List Nat := []
  qos : Option Nat := none
  capability : Option Nat := none
  deriving Repr, DecidableEq

def posIdentity (d : Peer) : PosEntry := { destination := d.identity, cast := d.cast }

/-- Shared SL-PRS resource pool of SIB12: the reception frequency. -/
@[req "REQ-38331-5.8.3.3-067"]
def posRxFreqShared (s : Sib12) (c : MsgCtx) : Option Nat :=
  if c.posMeasure then s.prsSharedFrequency else none

/-- `sl-PosTxResourceReqList` for the shared pool: the destinations. -/
@[req "REQ-38331-5.8.3.3-068" "REQ-38331-5.8.3.3-069"]
def posTxSharedDestinations (s : Sib12) (c : MsgCtx) :
    Option (Nat × List (Peer × PosEntry)) :=
  if c.posTx then
    s.prsSharedFrequency.map fun f => (f, c.posDests.map fun d => (d, posIdentity d))
  else none

/-- With the pool's frequency, its synchronisation reference and the QoS. -/
@[req "REQ-38331-5.8.3.3-070" "REQ-38331-5.8.3.3-071" "REQ-38331-5.8.3.3-072"]
def posTxShared (s : Sib12) (c : MsgCtx) : Option (List PosEntry) :=
  (posTxSharedDestinations s c).map fun (f, dests) => dests.map fun (d, e) =>
    { e with frequencies := [f], syncTypes := [c.syncRef f], qos := d.posQos }

/-- The same destinations in `sl-TxResourceReqList`, with their capability. -/
@[req "REQ-38331-5.8.3.3-073" "REQ-38331-5.8.3.3-074"]
def posTxResourceShared (s : Sib12) (c : MsgCtx) : Option (List (Nat × Option Nat)) :=
  if c.posTx && s.prsSharedFrequency.isSome then
    some (c.posDests.map fun d => (d.identity, d.peerCapability))
  else none

/-- The `sl-PosConfigCommonNR` of SIB23. -/
structure Sib23 where
  frequencies : List Nat := []

/-- `sl-PosTxResourceReqList` on dedicated pools: destinations, frequencies and
synchronisation reference. -/
@[req "REQ-38331-5.8.3.3-075" "REQ-38331-5.8.3.3-076" "REQ-38331-5.8.3.3-077"
  "REQ-38331-5.8.3.3-078"]
def posTxDedicatedDestinations (_s : Sib23) (c : MsgCtx) : Option (List (Peer × PosEntry)) :=
  if c.posTx then
    some (c.posDests.map fun d =>
      (d, { posIdentity d with
            frequencies := d.frequencies, syncTypes := d.frequencies.map c.syncRef }))
  else none

@[req "REQ-38331-5.8.3.3-079" "REQ-38331-5.8.3.3-080"]
def posTxDedicated (s : Sib23) (c : MsgCtx) : Option (List PosEntry) :=
  (posTxDedicatedDestinations s c).map (·.map fun (d, e) =>
    { e with qos := d.posQos, capability := d.peerCapability })

@[req "REQ-38331-5.8.3.3-081"]
def posRxFreqDedicated (_s : Sib23) (c : MsgCtx) : Option Nat :=
  if c.posMeasure then some c.posRxFrequency else none

/-! ## The message -/

structure Message where
  rxFreq : Option (List Nat) := none
  txResources : Option (List Destination) := none
  failures : Option (List (Nat × Failure)) := none
  carrierFailures : Option (List (Nat × List Nat)) := none
  discRxFreq : Option (List Nat) := none
  remoteSource : Option Nat := none
  discTx : Option (List DiscoveryEntry) := none
  l2u2nRelay : Option RelayRequest := none
  l2u2nRemote : Option RemoteRequest := none
  l3u2n : Option L3Request := none
  u2uRelay : Option (List U2uRelayEntry) := none
  u2uRemote : Option U2uRemoteRequest := none
  drxConfigs : Option (List (Nat × Nat)) := none
  drxDestinations : Option (List (Nat × List Nat)) := none
  drxTx : Option DrxTxReport := none
  posRxShared : Option Nat := none
  posTxShared : Option (List PosEntry) := none
  posTxResource : Option (List (Nat × Option Nat)) := none
  posTxDedicated : Option (List PosEntry) := none
  posRxDedicated : Option Nat := none
  deriving Repr, DecidableEq

/-- What depends on SIB12 of the PCell. -/
def sib12Part (s : Option Sib12) (c : MsgCtx) : Message :=
  match s with
  | none => {}
  | some s =>
    { drxTx := drxTxReport s c, posRxShared := posRxFreqShared s c,
      posTxShared := posTxShared s c, posTxResource := posTxResourceShared s c,
      rxFreq := rxInterestedFreqList s c, txResources := txResourceList s c,
      failures := failureList s c, carrierFailures := carrierFailureList s c,
      discRxFreq := discoveryRxFreqList s c, remoteSource := remoteSourceIdentity s c,
      discTx := discoveryTxList s c, l2u2nRelay := l2u2nRelayRequest s c,
      l2u2nRemote := l2u2nRemoteRequest s c, l3u2n := l3Request s c,
      u2uRelay := u2uRelayRequest s c, u2uRemote := u2uRemoteRequest s c,
      drxConfigs := rxDrxReportList s c, drxDestinations := rxInterestedGcBcDestList s c }

/-- All concerned information, whatever triggered the procedure, from what the
PCell provides in SIB12 and SIB23. -/
def message (s : Option Sib12) (s23 : Option Sib23) (c : MsgCtx) : Message :=
  { sib12Part s c with
    posTxDedicated := s23.bind (posTxDedicated · c),
    posRxDedicated := s23.bind (posRxFreqDedicated · c) }

/-! ## Examples -/

private def exampleCtx : MsgCtx :=
  { commTx := true,
    commDests := [{ identity := 5, frequencies := [3], radioLinkFailure := true }] }

#guard (message (some {}) none exampleCtx).failures = some [(5, .rlf)]
#guard (message (some {}) none exampleCtx).txResources =
  some [{ identity := 5, cast := 0, frequencies := [3], syncTypes := [0] }]
#guard (message (some {}) none { exampleCtx with commTx := false }).failures = none
#guard (message none none exampleCtx) = {}

end FiveGLean.TS38331.SlUeInfo
