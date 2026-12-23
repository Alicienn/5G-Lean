/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.2 and 5.8.3: sidelink operation and UE information

When sidelink operation is allowed, when `SidelinkUEInformationNR` is sent
and what it carries.

Clause 5.8.3.2 repeats one pattern for every kind of interest: report it when
it has not been reported since entering RRC_CONNECTED, when a PCell without
the support was visited, or when it changed; report its end once. It is
modelled once, and the theorems show that the pattern never loops: after a
report, nothing more is sent until something changes.
-/

namespace FiveGLean.TS38331.SlUeInfo

open FiveGLean.Spec

/-! ## Conditions for sidelink operation (5.8.2) -/

structure CellCondition where
  hasServingCell : Bool
  suitable : Bool
  /-- The serving cell allows sidelink in limited service state. -/
  limitedServiceAllowed : Bool := false
  /-- The cell of the sidelink frequency meets the conditions on it. -/
  frequencyOk : Bool

@[req "REQ-38331-5.8.2-001"]
def sidelinkAllowed (c : CellCondition) : Bool :=
  !c.hasServingCell || ((c.suitable || c.limitedServiceAllowed) && c.frequencyOk)

/-- A UE with no serving cell may always operate on sidelink. -/
theorem allowed_without_cell (c : CellCondition) (h : c.hasServingCell = false) :
    sidelinkAllowed c = true := by simp [sidelinkAllowed, h]

/-! ## What the procedure is for (5.8.3.2) -/

inductive Purpose where
  | interestInReception
  | transmissionResources
  | linkOrCarrierFailure
  | discoveryResources
  | relayParameters
  | u2uRelayParameters
  | positioning
  | drxFromPeer
  | drxAssistance
  | drxGroupcastOnOff
  | qosFlowFrequenciesGroupcast
  | qosFlowFrequenciesUnicast
  | drxGroupcastInterest
  deriving Repr, DecidableEq

structure Capability where
  communication : Bool := false
  discovery : Bool := false
  u2nRelay : Bool := false
  u2uRelay : Bool := false
  positioning : Bool := false
  scheduledConfig : Bool := false
  connected : Bool := false

@[req "REQ-38331-5.8.3.2-001" "REQ-38331-5.8.3.2-002" "REQ-38331-5.8.3.2-003"
  "REQ-38331-5.8.3.2-004"]
def mayInitiateBasic (c : Capability) : Purpose → Bool
  | .interestInReception | .transmissionResources | .linkOrCarrierFailure => c.communication
  | .discoveryResources => c.discovery
  | .relayParameters => c.u2nRelay
  | .u2uRelayParameters => c.u2uRelay
  | .positioning => c.positioning
  | _ => false

@[req "REQ-38331-5.8.3.2-005" "REQ-38331-5.8.3.2-006" "REQ-38331-5.8.3.2-007"
  "REQ-38331-5.8.3.2-008"]
def mayInitiateDrx (c : Capability) : Purpose → Bool
  | .drxFromPeer | .drxGroupcastInterest => c.communication && c.connected
  | p => mayInitiateBasic c p

@[req "REQ-38331-5.8.3.2-009" "REQ-38331-5.8.3.2-010" "REQ-38331-5.8.3.2-011"
  "REQ-38331-5.8.3.2-012"]
def mayInitiate (c : Capability) : Purpose → Bool
  | .drxAssistance | .drxGroupcastOnOff => c.communication && c.scheduledConfig
  | .qosFlowFrequenciesGroupcast | .qosFlowFrequenciesUnicast => c.communication && c.connected
  | p => mayInitiateDrx c p

@[req "REQ-38331-5.8.3.2-013"]
theorem drx_interest_needs_connection (c : Capability) (h : c.connected = false) :
    mayInitiate c .drxGroupcastInterest = false := by
  simp [mayInitiate, mayInitiateDrx, h]

/-! ## Report and stop (5.8.3.2) -/

/-- What the last `SidelinkUEInformationNR` carried for one field. -/
structure Last (α : Type) where
  sentSinceConnected : Bool := false
  /-- A PCell without the matching SIB support was visited since. -/
  pcellLackedSupport : Bool := false
  field : Option α := none

inductive Send (α : Type) where
  | report (value : α)
  /-- The end of the interest or of the need for resources. -/
  | stop
  deriving Repr, DecidableEq

/-- Whether to initiate a transmission for this field. -/
def due {α : Type} [BEq α] (wanted : Option α) (last : Last α) : Option (Send α) :=
  match wanted with
  | some v =>
    if !last.sentSinceConnected || last.pcellLackedSupport || last.field != some v then
      some (.report v)
    else none
  | none => if last.field.isSome then some .stop else none

/-- The record after a transmission carrying the current wish. -/
def sent {α : Type} (wanted : Option α) : Last α :=
  { sentSinceConnected := true, pcellLackedSupport := false, field := wanted }

/-- Once sent, nothing more is due until something changes. -/
theorem nothing_due_after_send {α : Type} [BEq α] [LawfulBEq α] (wanted : Option α) :
    due wanted (sent wanted) = none := by
  cases wanted <;> simp [due, sent]

/-- A UE that no longer wants anything sends one end indication. -/
theorem stop_once {α : Type} [BEq α] [LawfulBEq α] (v : α) :
    due none (sent (some v)) = some .stop ∧ due (α := α) none (sent none) = none := by
  simp [due, sent]

/-- A UE that never reported anything has nothing to end. -/
theorem nothing_to_stop {α : Type} [BEq α] : due (α := α) none {} = none := rfl

/-- Communication: reception frequencies and transmission resources. -/
@[req "REQ-38331-5.8.3.2-015" "REQ-38331-5.8.3.2-016" "REQ-38331-5.8.3.2-017"]
def communicationReception (hasSib12 : Bool) (wanted : Option (List Nat))
    (last : Last (List Nat)) : Option (Send (List Nat)) :=
  if hasSib12 then due wanted last else none

@[req "REQ-38331-5.8.3.2-018" "REQ-38331-5.8.3.2-019"]
def communicationTransmission {α : Type} [BEq α] (hasSib12 : Bool) (wanted : Option α)
    (last : Last α) : Option (Send α) :=
  if hasSib12 then due wanted last else none

@[req "REQ-38331-5.8.3.2-020" "REQ-38331-5.8.3.2-021" "REQ-38331-5.8.3.2-022"
  "REQ-38331-5.8.3.2-023"]
def discoveryReception (supported : Bool) (wanted : Option (List Nat))
    (last : Last (List Nat)) : Option (Send (List Nat)) :=
  if supported then due wanted last else none

/-- Relay discovery transmission also needs the threshold conditions of the
relay or remote role. -/
@[req "REQ-38331-5.8.3.2-024" "REQ-38331-5.8.3.2-025" "REQ-38331-5.8.3.2-026"
  "REQ-38331-5.8.3.2-027"]
def discoveryTransmission {α : Type} [BEq α] (supported thresholdsMet : Bool) (wanted : Option α)
    (last : Last α) : Option (Send α) :=
  if supported then due (if thresholdsMet then wanted else none) last else none

@[req "REQ-38331-5.8.3.2-028" "REQ-38331-5.8.3.2-029"]
def relayCommunication {α : Type} [BEq α] (supported capableOrSelected : Bool) (wanted : Option α)
    (last : Last α) : Option (Send α) :=
  if supported then due (if capableOrSelected then wanted else none) last else none

/-- Sidelink DRX: the configuration from a peer, the services of interest and
the information from receivers. -/
@[req "REQ-38331-5.8.3.2-030" "REQ-38331-5.8.3.2-031" "REQ-38331-5.8.3.2-032"
  "REQ-38331-5.8.3.2-033"]
def drxReport {α : Type} [BEq α] (drxConfigured : Bool) (wanted : Option α) (last : Last α) :
    Option (Send α) :=
  if drxConfigured then due wanted last else none

@[req "REQ-38331-5.8.3.2-034"]
def drxFromReceivers {α : Type} [BEq α] (hasInformation : Bool) (value : α) (last : Last α) :
    Option (Send α) :=
  if hasInformation then due (some value) last else none

/-- A field whose SIB support is missing is never reported. -/
theorem silent_without_support {α : Type} [BEq α] (wanted : Option α) (last : Last α) (t : Bool) :
    discoveryTransmission false t wanted last = none := rfl

/-! ## Message contents (5.8.3.3) -/

/-- The destinations of one failure list entry. -/
inductive Failure where
  | rlf
  | configFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-011" "REQ-38331-5.8.3.3-012" "REQ-38331-5.8.3.3-013"]
def failureEntry (destination : Nat) (radioLinkFailure reconfigurationFailure : Bool) :
    Option (Nat × Failure) :=
  if radioLinkFailure then some (destination, .rlf)
  else if reconfigurationFailure then some (destination, .configFailure) else none

@[req "REQ-38331-5.8.3.3-014" "REQ-38331-5.8.3.3-015"]
def carrierFailureList (failures : List (Nat × List Nat)) : List (Nat × List Nat) :=
  failures.filter fun f => !f.2.isEmpty

/-- What SIB12 offers and what the upper layers ask for. -/
structure SlCtx where
  hasSib12 : Bool
  receive : Bool := false
  transmit : Bool := false
  relayTransmit : Bool := false
  u2uL3Transmit : Bool := false
  u2uL3Discovery : Bool := false

@[req "REQ-38331-5.8.3.3-002"]
def includesReceptionList (c : SlCtx) : Bool := c.hasSib12 && c.receive

def includesTxResourceList (c : SlCtx) : Bool :=
  c.hasSib12 && (c.transmit || c.relayTransmit || (c.u2uL3Transmit && c.u2uL3Discovery))

/-- One destination for which resources are requested. -/
structure Destination where
  identity : Nat
  cast : Nat
  rlcModes : List Nat := []
  qosProfiles : List Nat := []
  frequencies : List Nat := []
  syncTypes : List Nat := []
  peerCapability : Option Nat := none
  deriving Repr, DecidableEq

/-- What the UE knows about a destination. -/
structure PeerState where
  identity : Nat
  cast : Nat
  frequencies : List Nat := []
  /-- The synchronisation reference type in use on a frequency. -/
  syncReference : Nat → Nat := fun _ => 0
  peerCapability : Option Nat := none
  /-- Bidirectional bearers were set up by `RRCReconfigurationSidelink`. -/
  establishedByPeer : Bool := false
  rlcModes : List Nat := []
  qos : List Nat := []

/-- The entry of a destination: RLC modes only for bearers that the peer set
up, and the reference type in use on each frequency. -/
@[req "REQ-38331-5.8.3.3-003" "REQ-38331-5.8.3.3-004" "REQ-38331-5.8.3.3-005"
  "REQ-38331-5.8.3.3-006"]
def destinationEntry (p : PeerState) : Destination :=
  { identity := p.identity, cast := p.cast,
    rlcModes := if p.establishedByPeer then p.rlcModes else [], qosProfiles := p.qos,
    frequencies := p.frequencies, syncTypes := p.frequencies.map p.syncReference,
    peerCapability := p.peerCapability }

@[req "REQ-38331-5.8.3.3-007" "REQ-38331-5.8.3.3-008" "REQ-38331-5.8.3.3-009"]
theorem entry_frequencies (p : PeerState) :
    (destinationEntry p).frequencies = p.frequencies ∧
      (destinationEntry p).syncTypes = p.frequencies.map p.syncReference ∧
      (destinationEntry p).peerCapability = p.peerCapability :=
  ⟨rfl, rfl, rfl⟩

def txResourceList (c : SlCtx) (peers : List PeerState) : Option (List Destination) :=
  if includesTxResourceList c then some (peers.map destinationEntry) else none

/-- Nothing is requested without the cell's sidelink configuration. -/
theorem no_request_without_sib12 (c : SlCtx) (d : List PeerState) (h : c.hasSib12 = false) :
    txResourceList c d = none := by
  simp [txResourceList, includesTxResourceList, h]

/-- One discovery destination. -/
structure DiscoveryDestination where
  identity : Nat
  sourceRelayIdentity : Option Nat
  cast : Nat
  frequencies : List Nat
  syncTypes : List Nat
  discoveryType : Nat
  u2uRole : Option Bool
  deriving Repr, DecidableEq

structure DiscoveryCtx where
  u2nRelay : Bool := false
  u2uRelay : Bool := false
  u2uRemote : Bool := false

@[req "REQ-38331-5.8.3.3-018" "REQ-38331-5.8.3.3-019" "REQ-38331-5.8.3.3-020"
  "REQ-38331-5.8.3.3-021"]
def discoveryDestination (c : DiscoveryCtx) (identity relaySource cast : Nat)
    (frequencies syncTypes : List Nat) (discoveryType : Nat) : DiscoveryDestination :=
  { identity, cast, frequencies, syncTypes, discoveryType,
    sourceRelayIdentity := if c.u2nRelay then some relaySource else none,
    u2uRole := if c.u2uRelay then some true else if c.u2uRemote then some false else none }

@[req "REQ-38331-5.8.3.3-022" "REQ-38331-5.8.3.3-023"]
theorem discovery_sync_and_type (c : DiscoveryCtx) (identity relaySource cast : Nat)
    (frequencies syncTypes : List Nat) (discoveryType : Nat) :
    let d := discoveryDestination c identity relaySource cast frequencies syncTypes discoveryType
    d.syncTypes = syncTypes ∧ d.discoveryType = discoveryType := ⟨rfl, rfl⟩

@[req "REQ-38331-5.8.3.3-024" "REQ-38331-5.8.3.3-025"]
theorem discovery_u2u_role (c : DiscoveryCtx) (identity relaySource cast : Nat)
    (frequencies syncTypes : List Nat) (discoveryType : Nat) :
    let d := discoveryDestination c identity relaySource cast frequencies syncTypes discoveryType
    (c.u2uRelay = true → d.u2uRole = some true) ∧
      (c.u2uRelay = false → c.u2uRemote = true → d.u2uRole = some false) := by
  refine ⟨fun h => ?_, fun h₁ h₂ => ?_⟩
  · simp [discoveryDestination, h]
  · simp [discoveryDestination, h₁, h₂]

@[req "REQ-38331-5.8.3.3-016"]
def discoveryReceptionContents (receiveDiscovery : Bool) (frequencies : List Nat) :
    Option (List Nat) :=
  if receiveDiscovery then some frequencies else none

@[req "REQ-38331-5.8.3.3-017"]
def remoteSourceIdentity (capableRemote : Bool) (identity : Nat) : Option Nat :=
  if capableRemote then some identity else none

/-- Which part of a U2N relay communication request a UE sends. -/
inductive UeType where
  | relayUE
  | remoteUE
  deriving Repr, DecidableEq

structure RelayRequest where
  destination : Option Nat
  frequencies : List Nat
  syncTypes : List Nat
  localIdRequested : Bool := false
  pagingIdentity : Option Nat := none
  pagingIdentityList : List Nat := []
  peerCapability : Option Nat := none
  ueType : UeType
  deriving Repr, DecidableEq

structure RelayInfo where
  destination : Nat
  frequencies : List Nat
  syncTypes : List Nat
  /-- The destination is a L2 U2N Remote UE moving to or in RRC_CONNECTED. -/
  remoteConnected : Bool := false
  intermediate : Bool := false
  lastRelay : Bool := false
  childPaging : Option Nat := none
  indirectChildPaging : List Nat := []
  peerCapability : Option Nat := none

@[req "REQ-38331-5.8.3.3-026" "REQ-38331-5.8.3.3-027" "REQ-38331-5.8.3.3-028"
  "REQ-38331-5.8.3.3-029"]
def relayRequest (i : RelayInfo) : RelayRequest :=
  { destination := some i.destination, frequencies := i.frequencies, syncTypes := i.syncTypes,
    localIdRequested := i.remoteConnected,
    pagingIdentity := if i.intermediate then none else i.childPaging,
    pagingIdentityList := if i.lastRelay then i.indirectChildPaging else [],
    peerCapability := i.peerCapability, ueType := .relayUE }

/-- An intermediate relay sends no paging identity of its own child, and only
the last relay lists those of indirect children. -/
@[req "REQ-38331-5.8.3.3-030" "REQ-38331-5.8.3.3-031" "REQ-38331-5.8.3.3-032"
  "REQ-38331-5.8.3.3-033"]
theorem relay_request_paging (i : RelayInfo) :
    (relayRequest i).pagingIdentity = (if i.intermediate then none else i.childPaging) ∧
      (relayRequest i).pagingIdentityList = (if i.lastRelay then i.indirectChildPaging else []) ∧
      (relayRequest i).peerCapability = i.peerCapability ∧ (relayRequest i).ueType = .relayUE :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-38331-5.8.3.3-034" "REQ-38331-5.8.3.3-035" "REQ-38331-5.8.3.3-036"
  "REQ-38331-5.8.3.3-037"]
def remoteRequest (frequencies syncTypes : List Nat) (peerCapability : Option Nat) : RelayRequest :=
  { destination := none, frequencies, syncTypes, peerCapability, ueType := .remoteUE }

theorem remote_request_has_no_paging (f s : List Nat) (p : Option Nat) :
    (remoteRequest f s p).pagingIdentity = none ∧ (remoteRequest f s p).destination = none :=
  ⟨rfl, rfl⟩

/-- L3 U2N relay communication destinations. -/
@[req "REQ-38331-5.8.3.3-038" "REQ-38331-5.8.3.3-039" "REQ-38331-5.8.3.3-040"
  "REQ-38331-5.8.3.3-045"]
def l3Entry (p : PeerState) (relay : Bool) : Destination × UeType :=
  (destinationEntry p, if relay then .relayUE else .remoteUE)

@[req "REQ-38331-5.8.3.3-041" "REQ-38331-5.8.3.3-042" "REQ-38331-5.8.3.3-043"
  "REQ-38331-5.8.3.3-044"]
theorem l3_entry_fields (p : PeerState) (relay : Bool) :
    (l3Entry p relay).1.qosProfiles = p.qos ∧ (l3Entry p relay).1.frequencies = p.frequencies ∧
      (l3Entry p relay).1.syncTypes = p.frequencies.map p.syncReference ∧
      (l3Entry p relay).1.peerCapability = p.peerCapability :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The second hop of a L2 U2U relay. -/
structure U2uSecondHop where
  destination : Nat
  frequencies : List Nat
  syncTypes : List Nat
  peerCapability : Option Nat
  sourceUeIdentity : Nat
  /-- End-to-end SLRB index and second-hop QoS. -/
  perSlrbQos : List (Nat × Nat)
  rlcModes : List Nat
  deriving Repr, DecidableEq

/-- What the relay reports for the target Remote UE `p` of the source `source`,
from the end-to-end SLRBs that the source announced. -/
@[req "REQ-38331-5.8.3.3-046" "REQ-38331-5.8.3.3-047" "REQ-38331-5.8.3.3-048"
  "REQ-38331-5.8.3.3-049"]
def u2uRelayRequest (p : PeerState) (source : Nat) (received : List (Nat × Nat))
    (secondHop : Nat → Nat) : U2uSecondHop :=
  { destination := p.identity, frequencies := p.frequencies,
    syncTypes := p.frequencies.map p.syncReference, peerCapability := p.peerCapability,
    sourceUeIdentity := source,
    perSlrbQos := received.map fun r => (r.1, secondHop r.2),
    rlcModes := if p.establishedByPeer then p.rlcModes else [] }

/-- The reported SLRB identities are the end-to-end indices received. -/
@[req "REQ-38331-5.8.3.3-050" "REQ-38331-5.8.3.3-051"]
theorem u2u_relay_identities (p : PeerState) (source : Nat) (received : List (Nat × Nat))
    (f : Nat → Nat) :
    (u2uRelayRequest p source received f).sourceUeIdentity = source ∧
      (u2uRelayRequest p source received f).perSlrbQos.map (·.1) = received.map (·.1) := by
  simp [u2uRelayRequest, Function.comp_def]

@[req "REQ-38331-5.8.3.3-052"]
theorem u2u_relay_rlc_modes (p : PeerState) (source : Nat) (received : List (Nat × Nat))
    (f : Nat → Nat) (h : p.establishedByPeer = false) :
    (u2uRelayRequest p source received f).rlcModes = [] := by
  simp [u2uRelayRequest, h]

/-- The first hop of a L2 U2U remote UE. -/
structure U2uFirstHop where
  destination : Nat
  frequencies : List Nat
  syncTypes : List Nat
  relayCapability : Option Nat
  targetUe : Nat
  endToEndQos : List Nat
  perHopSplit : List Nat
  targetCapability : Option Nat
  deriving Repr, DecidableEq

/-- The request towards the relay, with the first-hop split that the relay
answered for this target. -/
@[req "REQ-38331-5.8.3.3-053" "REQ-38331-5.8.3.3-054" "REQ-38331-5.8.3.3-055"
  "REQ-38331-5.8.3.3-056"]
def u2uRemoteRequest (relay target : PeerState) (split : List (Nat × List Nat)) : U2uFirstHop :=
  { destination := relay.identity, frequencies := relay.frequencies,
    syncTypes := relay.frequencies.map relay.syncReference,
    relayCapability := relay.peerCapability, targetUe := target.identity,
    endToEndQos := target.qos, perHopSplit := (split.lookup target.identity).getD [],
    targetCapability := target.peerCapability }

@[req "REQ-38331-5.8.3.3-057" "REQ-38331-5.8.3.3-058" "REQ-38331-5.8.3.3-059"
  "REQ-38331-5.8.3.3-060"]
theorem u2u_remote_target (relay target : PeerState) (split : List (Nat × List Nat)) :
    (u2uRemoteRequest relay target split).targetUe = target.identity ∧
      (u2uRemoteRequest relay target split).endToEndQos = target.qos ∧
      (u2uRemoteRequest relay target split).perHopSplit =
        (split.lookup target.identity).getD [] ∧
      (u2uRemoteRequest relay target split).targetCapability = target.peerCapability :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A DRX configuration from the peer is reported once accepted. -/
@[req "REQ-38331-5.8.3.3-061"]
def reportedDrxConfig (fromPeer : Option Nat) (accepted : Bool) : Option Nat :=
  if accepted then fromPeer else none

/-- The QoS profiles of the services of interest to which sidelink DRX
applies. -/
@[req "REQ-38331-5.8.3.3-062"]
def drxInterestProfiles (services : List (Nat × Bool)) : List Nat :=
  (services.filter (·.2)).map (·.1)

/-! ## Examples -/

#guard due (some [1]) (sent (some [1])) = none
#guard due (some [2]) (sent (some [1])) = some (.report [2])
#guard due none (sent (some [1])) = some .stop
#guard failureEntry 3 true true = some (3, .rlf)

end FiveGLean.TS38331.SlUeInfo
