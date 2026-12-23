/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.SidelinkLink

/-!
# TS 38.331 clauses 5.8.9.7 to 5.8.9.11: relaying over PC5

PC5 Relay RLC channels, Remote UE information, the transfer of Uu messages
over sidelink, the relay notification and the sidelink UE information between
two ends of a relayed connection.
-/

namespace FiveGLean.TS38331.SlRelayMsg

open FiveGLean.Spec

/-! ## PC5 Relay RLC channels (5.8.9.7) -/

/-- Why a relay channel is released, added or modified. -/
inductive Trigger where
  | peerReconfiguration
  | dedicatedConfig
  | derivation
  | upperLayersOrRlf
  deriving Repr, DecidableEq

/-- Changes of the UE's own wait for the complete message. -/
@[req "REQ-38331-5.8.9.7.1-002" "REQ-38331-5.8.9.7.1-003" "REQ-38331-5.8.9.7.1-004"]
def appliesNow (t : Trigger) (completeReceived : Bool) : Bool :=
  match t with
  | .peerReconfiguration | .upperLayersOrRlf => true
  | .dedicatedConfig | .derivation => completeReceived

/-- Configure a channel: modify it if present, else establish it. -/
inductive ChannelStep where
  | reconfigureRlc
  | reconfigureLogicalChannel
  | establishRlc
  | configureLogicalChannel
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.7.2-009" "REQ-38331-5.8.9.7.2-010"]
def channelSteps (configured : List Nat) (id : Nat) : List ChannelStep :=
  if configured.contains id then [.reconfigureRlc, .reconfigureLogicalChannel]
  else [.establishRlc, .configureLogicalChannel]

@[req "REQ-38331-5.8.9.7.2-011" "REQ-38331-5.8.9.7.2-012"]
def addChannel (configured : List Nat) (id : Nat) : List Nat :=
  if configured.contains id then configured else id :: configured

theorem mem_addChannel (c : List Nat) (id : Nat) : (addChannel c id).contains id = true := by
  unfold addChannel
  split
  · assumption
  · simp

theorem add_is_idempotent (c : List Nat) (id : Nat) :
    addChannel (addChannel c id) id = addChannel c id :=
  ite_eq_left (mem_addChannel c id)

/-- A second configuration of a channel reconfigures it. -/
theorem reconfigured_second_time (c : List Nat) (id : Nat) :
    channelSteps (addChannel c id) id = [.reconfigureRlc, .reconfigureLogicalChannel] :=
  ite_eq_left (mem_addChannel c id)

/-- A UE out of coverage or not connected derives the channel configuration
from SIB12 or preconfiguration, by hop. -/
@[req "REQ-38331-5.8.9.7.0-001"]
def derivesItself (connected inCoverage : Bool) : Bool := !connected || !inCoverage

/-- The specified and default configurations applied when the connection is
established. -/
inductive Setup where
  | srapEntity
  | slRlc0
  | slRlc1Default
  | slU2uRlc
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.7.2-002" "REQ-38331-5.8.9.7.2-003"]
def u2nSetup (srapExists relayConnected : Bool) : List Setup :=
  (if srapExists then [] else [.srapEntity]) ++ [.slRlc0]
    ++ (if relayConnected then [] else [.slRlc1Default])

@[req "REQ-38331-5.8.9.7.2-005" "REQ-38331-5.8.9.7.2-006"]
def u2uSetup (srapExists : Bool) : List Setup :=
  (if srapExists then [] else [.srapEntity]) ++ [.slU2uRlc]

/-! ## Remote UE information (5.8.9.8.2) -/

inductive RrcState where
  | idle
  | inactive
  | connected
  deriving Repr, DecidableEq

/-- What a Remote UE needs from the relay. -/
structure Needs where
  state : RrcState
  missingSibs : List Nat := []
  missingPosSibs : List Nat := []
  sfnDfnOffset : Bool := false
  relaySupportsSfnDfn : Bool := false
  /-- UE-specific Uu DRX cycle of upper layers. -/
  upperDrx : Option Nat := none
  /-- UE-specific DRX cycle configured by RRC, in RRC_INACTIVE. -/
  rrcDrx : Option Nat := none

/-- The identities a relay uses to monitor the Remote UE's paging. -/
inductive PagingIdentity where
  | ng5gSTmsi
  | fullIRnti
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.8.2-005" "REQ-38331-5.8.9.8.2-006"]
def pagingIdentities : RrcState → List PagingIdentity
  | .idle => [.ng5gSTmsi]
  | .inactive => [.ng5gSTmsi, .fullIRnti]
  | .connected => []

/-- In RRC_INACTIVE the shortest of the two cycles counts. -/
@[req "REQ-38331-5.8.9.8.2-007" "REQ-38331-5.8.9.8.2-008"]
def pagingCycle (state : RrcState) (upper rrc : Option Nat) : Option Nat :=
  match state, upper, rrc with
  | .idle, u, _ => u
  | .inactive, some u, some r => some (min u r)
  | .inactive, some u, none => some u
  | .inactive, none, r => r
  | .connected, _, _ => none

theorem inactive_cycle_le (u r c : Nat) (h : pagingCycle .inactive (some u) (some r) = some c) :
    c ≤ u ∧ c ≤ r := by
  cases h
  exact ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

structure RemoteUeInformation where
  requestedSibs : List Nat
  requestedPosSibs : List Nat
  sfnDfnRequested : Bool
  pagingIdentities : List PagingIdentity
  pagingCycle : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.8.2-002" "REQ-38331-5.8.9.8.2-003" "REQ-38331-5.8.9.8.2-004"]
def remoteUeInformation (n : Needs) : RemoteUeInformation :=
  { requestedSibs := n.missingSibs,
    requestedPosSibs := n.missingPosSibs,
    sfnDfnRequested := n.sfnDfnOffset && n.relaySupportsSfnDfn,
    pagingIdentities := pagingIdentities n.state,
    pagingCycle := pagingCycle n.state n.upperDrx n.rrcDrx }

/-- An intermediate relay aggregates the requests of its child UEs. -/
@[req "REQ-38331-5.8.9.8.2-011" "REQ-38331-5.8.9.8.2-012"]
def aggregated (requests : List (Nat × List Nat)) : List Nat :=
  (requests.flatMap (·.2)).eraseDups

/-- A child that left contributes nothing. -/
@[req "REQ-38331-5.8.9.8.2-013"]
def withoutChild (requests : List (Nat × List Nat)) (child : Nat) : List (Nat × List Nat) :=
  requests.filter (·.1 != child)

theorem gone_child (requests : List (Nat × List Nat)) (child : Nat) :
    ∀ r ∈ withoutChild requests child, r.1 ≠ child := by
  intro r hr
  simpa using (List.mem_filter.mp hr).2

/-- On entering RRC_CONNECTED, whatever was requested is released. -/
inductive ReleaseField where
  | requestedSibs
  | requestedPosSibs
  | pagingInfo
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.8.2-016" "REQ-38331-5.8.9.8.2-017" "REQ-38331-5.8.9.8.2-018"]
def releaseOnConnect (sent : List ReleaseField) : List ReleaseField :=
  [.requestedSibs, .requestedPosSibs, .pagingInfo].filter sent.contains

/-- Only what had been sent is released. -/
theorem releases_only_sent (sent : List ReleaseField) :
    ∀ f ∈ releaseOnConnect sent, f ∈ sent := by
  intro f hf
  simpa using (List.mem_filter.mp hf).2

@[req "REQ-38331-5.8.9.8.2-021"]
def connectedSfnDfn (needs relaySupports : Bool) : Bool := needs && relaySupports

@[req "REQ-38331-5.8.9.8.2-024"]
def asksForMultiPath (indirectPathSetup splitSrb1Duplication : Bool) : Bool :=
  indirectPathSetup && !splitSrb1Duplication

@[req "REQ-38331-5.8.9.8.2-027"]
def reportsEndToEnd (releaseOrFailure : Bool) (destination : Nat) : Option Nat :=
  if releaseOrFailure then some destination else none

/-! ## Reception of Remote UE information (5.8.9.8.3) -/

/-- What the relay does with a paging request. -/
inductive PagingAction where
  | monitor
  | stopMonitoring
  | releaseInfo
  | tellNetwork
  | releaseAtNetwork
  deriving Repr, DecidableEq

/-- A relay with a paging search space, or not connected, monitors the paging
itself; else the network pages the Remote UE through it. -/
@[req "REQ-38331-5.8.9.8.3-002" "REQ-38331-5.8.9.8.3-003" "REQ-38331-5.8.9.8.3-004"]
def handlePaging (state : RrcState) (hasPagingSearchSpace setup : Bool) : List PagingAction :=
  if state != .connected || hasPagingSearchSpace then
    if setup then [.monitor] else [.stopMonitoring, .releaseInfo]
  else if setup then [.tellNetwork] else [.releaseAtNetwork, .releaseInfo]

def monitorsItself (state : RrcState) (hasPagingSearchSpace : Bool) : Bool :=
  state != .connected || hasPagingSearchSpace

/-- A relay that cannot monitor asks the network, and releases there and
locally on release. -/
@[req "REQ-38331-5.8.9.8.3-005" "REQ-38331-5.8.9.8.3-006" "REQ-38331-5.8.9.8.3-007"]
theorem connected_without_search_space (s : RrcState) (h : Bool)
    (m : monitorsItself s h = false) :
    handlePaging s h true = [.tellNetwork] ∧
      handlePaging s h false = [.releaseAtNetwork, .releaseInfo] := by
  unfold handlePaging
  unfold monitorsItself at m
  simp [m]

/-- A release never leaves the relay monitoring or asking. -/
theorem release_stops (s : RrcState) (h : Bool) :
    .monitor ∉ handlePaging s h false ∧ .tellNetwork ∉ handlePaging s h false := by
  cases s <;> cases h <;> decide

inductive RelayRole where
  /-- U2N Relay UE of a single hop, or last relay. -/
  | lastRelay
  | intermediateRelay
  | u2uRelay
  deriving Repr, DecidableEq

/-- What the relay does with a request for SIBs. -/
inductive SibAction where
  | acquire
  | transfer
  | releaseRequest
  | updateList
  | askParent
  deriving Repr, DecidableEq

/-- A request for SIBs or posSIBs: acquire what is not stored and transfer it,
or release the request. -/
@[req "REQ-38331-5.8.9.8.3-008" "REQ-38331-5.8.9.8.3-009" "REQ-38331-5.8.9.8.3-011"
  "REQ-38331-5.8.9.8.3-012"]
def handleSibRequest (stored setup : Bool) : List SibAction :=
  if setup then (if stored then [.transfer] else [.acquire, .transfer]) else [.releaseRequest]

@[req "REQ-38331-5.8.9.8.3-010" "REQ-38331-5.8.9.8.3-013"]
theorem sib_request_released (stored : Bool) :
    handleSibRequest stored false = [.releaseRequest] := rfl

/-- A multi-path request makes a relay that is not connected connect. -/
inductive Connect where
  | establish
  | resume
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.8.3-014" "REQ-38331-5.8.9.8.3-015"]
def connectForMultiPath : RrcState → Option Connect
  | .idle => some .establish
  | .inactive => some .resume
  | .connected => none

@[req "REQ-38331-5.8.9.8.3-017" "REQ-38331-5.8.9.8.3-018" "REQ-38331-5.8.9.8.3-019"]
def intermediateActions (idleOrInactive includesSibs sibListChanged includesPaging : Bool) :
    List SibAction :=
  (if includesSibs && idleOrInactive then
      .updateList :: (if sibListChanged then [.askParent] else [])
    else [])
    ++ (if includesPaging then [.askParent] else [])

/-- A request relayed by a Remote UE removes its end-to-end connection and
starts the relay's failure and release actions. -/
@[req "REQ-38331-5.8.9.8.3-021" "REQ-38331-5.8.9.8.3-022"]
def u2uRelayReleases (connections : List (Nat × Nat)) (source destination : Nat)
    (otherLinkAvailable connected : Bool) :
    List (Nat × Nat) × List SlLink.E2eAction :=
  (connections.filter (· != (source, destination)),
    SlLink.relayUeE2eFailure otherLinkAvailable connected)

theorem released_connection_gone (c : List (Nat × Nat)) (s d : Nat) (a b : Bool) :
    (s, d) ∉ (u2uRelayReleases c s d a b).1 := by
  simp [u2uRelayReleases]

/-! ## Uu message transfer (5.8.9.9) -/

structure UuMessageTransfer where
  paging : Bool
  sib1 : Bool
  systemInformation : Bool
  deriving Repr, DecidableEq

/-- What the relay has to pass on to one child. -/
structure Pending where
  pagedIdentity : Bool := false
  sib1Due : Bool := false
  sibsDue : Bool := false

@[req "REQ-38331-5.8.9.9.2-002" "REQ-38331-5.8.9.9.2-003" "REQ-38331-5.8.9.9.2-004"]
def transfer (p : Pending) : UuMessageTransfer := ⟨p.pagedIdentity, p.sib1Due, p.sibsDue⟩

def mayTransfer (p : Pending) : Option UuMessageTransfer :=
  if p.pagedIdentity || p.sib1Due || p.sibsDue then some (transfer p) else none

/-- A submitted transfer is never empty. -/
theorem transfer_nonempty (p : Pending) (m : UuMessageTransfer) (h : mayTransfer p = some m) :
    m.paging || m.sib1 || m.systemInformation := by
  obtain ⟨a, b, c⟩ := p
  cases a <;> cases b <;> cases c <;> simp [mayTransfer, transfer] at h <;> subst h <;> rfl

inductive UuReception where
  | pagingReception
  | systemInformationActions
  | pagingForChild
  | sibsAcquired
  | transferOnward
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.9.3-002" "REQ-38331-5.8.9.9.3-003"]
def remoteReceives (m : UuMessageTransfer) : List UuReception :=
  (if m.paging then [.pagingReception] else [])
    ++ (if m.sib1 || m.systemInformation then [.systemInformationActions] else [])

@[req "REQ-38331-5.8.9.9.4-002" "REQ-38331-5.8.9.9.4-003" "REQ-38331-5.8.9.9.4-004"]
def intermediateReceives (m : UuMessageTransfer) (pagingForChild : Bool) : List UuReception :=
  (if m.paging && pagingForChild then [.pagingForChild, .transferOnward] else [])
    ++ (if m.sib1 || m.systemInformation then [.sibsAcquired] else [])

@[req "REQ-38331-5.8.9.9.4-005"]
def forwardsSystemInformation (m : UuMessageTransfer) : List UuReception :=
  if m.sib1 || m.systemInformation then [.transferOnward] else []

/-! ## Notification messages (5.8.9.10) -/

inductive NotifyCause where
  | uuRlf
  | handover
  | cellReselection
  | rrcConnectionFailure
  | relayReselection
  | cellSelection
  | parentPc5Rlf
  | parentNotification
  | parentLinkRelease
  | childPc5Rlf
  | childLinkRelease
  deriving Repr, DecidableEq

inductive Indication where
  | uuRlf
  | handover
  | cellReselection
  | uuRrcFailure
  | relayReselection
  | cellSelection
  | pc5Rlf
  | parentPc5LinkRelease
  deriving Repr, DecidableEq

/-- The conditions under which each kind of relay may notify. -/
@[req "REQ-38331-5.8.9.10.2-001"]
def mayNotify : RelayRole → NotifyCause → Bool
  | .lastRelay, c =>
    c = .uuRlf || c = .handover || c = .cellReselection || c = .rrcConnectionFailure
  | .intermediateRelay, c =>
    c = .relayReselection || c = .cellSelection || c = .parentPc5Rlf || c = .handover
      || c = .parentNotification || c = .parentLinkRelease || c = .rrcConnectionFailure
  | .u2uRelay, c => c = .childPc5Rlf || c = .childLinkRelease

/-- The indication type set for a cause; a forwarded notification keeps the
indication received. -/
@[req "REQ-38331-5.8.9.10.3-002" "REQ-38331-5.8.9.10.3-003" "REQ-38331-5.8.9.10.3-004"]
def indication (received : Indication) : NotifyCause → Indication
  | .uuRlf => .uuRlf
  | .handover => .handover
  | .cellReselection => .cellReselection
  | .rrcConnectionFailure => .uuRrcFailure
  | .relayReselection => .relayReselection
  | .cellSelection => .cellSelection
  | .parentPc5Rlf => .pc5Rlf
  | .childPc5Rlf | .childLinkRelease => .pc5Rlf
  | .parentNotification => received
  | .parentLinkRelease => .parentPc5LinkRelease

@[req "REQ-38331-5.8.9.10.3-005" "REQ-38331-5.8.9.10.3-007" "REQ-38331-5.8.9.10.3-008"]
def notification (role : RelayRole) (cause : NotifyCause) (received : Indication) :
    Option Indication :=
  if mayNotify role cause then some (indication received cause) else none

@[req "REQ-38331-5.8.9.10.3-011"]
theorem forwarded_unchanged (i : Indication) :
    notification .intermediateRelay .parentNotification i = some i := rfl

/-- The indications of an intermediate relay. -/
@[req "REQ-38331-5.8.9.10.3-009" "REQ-38331-5.8.9.10.3-010" "REQ-38331-5.8.9.10.3-012"
  "REQ-38331-5.8.9.10.3-013"]
theorem multi_hop_indications (i : Indication) :
    notification .intermediateRelay .parentPc5Rlf i = some .pc5Rlf ∧
      notification .intermediateRelay .handover i = some .handover ∧
      notification .intermediateRelay .parentLinkRelease i = some .parentPc5LinkRelease ∧
      notification .intermediateRelay .rrcConnectionFailure i = some .uuRrcFailure :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A U2U relay reports only the loss of a hop. -/
@[req "REQ-38331-5.8.9.10.3-015"]
theorem u2u_only_pc5_rlf (c : NotifyCause) (i j : Indication)
    (h : notification .u2uRelay c i = some j) : j = .pc5Rlf := by
  cases c <;> simp_all [notification, mayNotify, indication]

/-- The destination of the Remote UE goes with a U2U notification. -/
@[req "REQ-38331-5.8.9.10.3-016"]
def u2uNotification (cause : NotifyCause) (received : Indication) (remote : Nat) :
    Option (Indication × Nat) :=
  (notification .u2uRelay cause received).map (·, remote)

structure RemoteCtx where
  state : RrcState
  u2uRemote : Bool := false
  multiPath : Bool := false
  directSuspended : Bool := false
  t301Running : Bool := false
  pc5Released : Bool := false

inductive Reaction where
  | suspendIndirectPath
  | indirectPathFailure
  | reestablishment
  | triggerUnicastRelease
  | cellReselection
  | parentRelayReselection
  | parentCellSelection
  | parentPc5Rlf
  | indicatePc5Rlf
  | endToEndFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.10.4-002" "REQ-38331-5.8.9.10.4-003" "REQ-38331-5.8.9.10.4-004"]
def onNotification (c : RemoteCtx) (i : Indication) : List Reaction :=
  if c.u2uRemote then
    (if i = .pc5Rlf then [.indicatePc5Rlf, .endToEndFailure] else [])
  else if c.state = .connected then
    if c.multiPath && !c.directSuspended then
      (if i = .handover then [.suspendIndirectPath] else [.indirectPathFailure])
    else if !c.t301Running then [.reestablishment] else []
  else if c.pc5Released then [.triggerUnicastRelease]
  else match i with
    | .handover | .cellReselection => [.cellReselection]
    | .relayReselection => [.parentRelayReselection]
    | .cellSelection => [.parentCellSelection]
    | .pc5Rlf => [.parentPc5Rlf]
    | _ => []

/-- Out of connected mode a notification counts as the matching mobility
event. -/
@[req "REQ-38331-5.8.9.10.4-005" "REQ-38331-5.8.9.10.4-006" "REQ-38331-5.8.9.10.4-007"
  "REQ-38331-5.8.9.10.4-008"]
theorem idle_considers_events (c : RemoteCtx) (h : c.state ≠ .connected)
    (u : c.u2uRemote = false) (r : c.pc5Released = false) :
    onNotification c .handover = [.cellReselection] ∧
    onNotification c .relayReselection = [.parentRelayReselection] ∧
    onNotification c .cellSelection = [.parentCellSelection] ∧
    onNotification c .pc5Rlf = [.parentPc5Rlf] := by
  simp [onNotification, h, u, r]

theorem idle_never_reestablishes (c : RemoteCtx) (i : Indication) (h : c.state ≠ .connected) :
    .reestablishment ∉ onNotification c i ∧ .indirectPathFailure ∉ onNotification c i := by
  obtain ⟨s, u, mp, sus, t, rel⟩ := c
  cases s <;> cases u <;> cases rel <;> cases i <;> simp_all [onNotification]

/-- A handover of the relay only suspends the indirect path of a multi-path
UE whose direct path works. -/
theorem handover_keeps_direct (c : RemoteCtx) (h : c.state = .connected) (hu : c.u2uRemote = false)
    (hm : c.multiPath = true) (hd : c.directSuspended = false) :
    onNotification c .handover = [.suspendIndirectPath] := by
  simp [onNotification, h, hu, hm, hd]

/-! ## Sidelink UE information between two ends (5.8.9.11) -/

/-- The delay budget left after the split; the relay chooses the share of the
first hop. -/
structure Split where
  first : Nat
  second : Nat
  deriving Repr, DecidableEq

/-- Split a packet delay budget between the two PC5 hops. -/
@[req "REQ-38331-5.8.9.11.3-002" "REQ-38331-5.8.9.11.3-003"]
def split (pdb share : Nat) : Split := ⟨min share pdb, pdb - min share pdb⟩

/-- The two hops never exceed the end-to-end budget. -/
theorem split_total (pdb share : Nat) : (split pdb share).first + (split pdb share).second = pdb := by
  unfold split
  dsimp only
  have := Nat.min_le_right share pdb
  omega

/-- What follows a QoS split on either hop. -/
inductive SplitStep where
  | reportQos
  | mergePerSlrb
  | deriveRelayChannel
  | configureSrap
  deriving Repr, DecidableEq

/-- The relay merges the split QoS of the second hop; then the network
configures it when connected, else the relay does. -/
@[req "REQ-38331-5.8.9.11.3-005" "REQ-38331-5.8.9.11.3-006" "REQ-38331-5.8.9.11.3-007"
  "REQ-38331-5.8.9.11.3-008"]
def relayNextSteps (connected : Bool) : List SplitStep :=
  .mergePerSlrb :: if connected then [.reportQos] else [.deriveRelayChannel, .configureSrap]

/-- The end-to-end QoS sent towards the peer Remote UE. -/
structure UeInformationRequest where
  destination : Nat
  slrbIndex : Nat
  qos : List Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.9.11.2-002" "REQ-38331-5.8.9.11.2-003" "REQ-38331-5.8.9.11.2-004"]
def ueInformationRequest (destination slrbIndex : Nat) (qos : List Nat) : UeInformationRequest :=
  ⟨destination, slrbIndex, qos⟩

@[req "REQ-38331-5.8.9.11.4-002" "REQ-38331-5.8.9.11.4-003" "REQ-38331-5.8.9.11.4-004"
  "REQ-38331-5.8.9.11.4-005"]
def onResponse (connected : Bool) : List SplitStep :=
  if connected then [.reportQos] else [.mergePerSlrb, .deriveRelayChannel, .configureSrap]

theorem connected_leaves_it_to_network : onResponse true = [.reportQos] := rfl

/-! ## Examples -/

#guard aggregated [(1, [2, 3]), (2, [3, 4])] = [2, 3, 4]
#guard notification .lastRelay .uuRlf .handover = some .uuRlf
#guard notification .lastRelay .childPc5Rlf .handover = none
#guard split 100 60 = ⟨60, 40⟩

end FiveGLean.TS38331.SlRelayMsg
