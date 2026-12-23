/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clause 10.3: conditional IEs of the PC5 signalling messages

`LinkCtx` gathers the circumstances that the conditions of presence refer to. Every
rule is a Boolean function: `...Shall` when the IE is mandatory under the condition,
`...May` when it is allowed.
-/

namespace FiveGLean.TS24554

/-- Which kind of direct link a signalling message concerns. -/
inductive LinkKind where
  /-- Plain 5G ProSe direct communication. -/
  | direct
  /-- Remote UE and UE-to-network relay UE, layer-2 or layer-3. -/
  | remoteRelayL2 | remoteRelayL3
  /-- Source end UE and UE-to-UE relay UE. -/
  | sourceRelayL2 | sourceRelayL3
  /-- UE-to-UE relay UE and target end UE. -/
  | relayTargetL2 | relayTargetL3
  /-- Source and target end UE across a layer-2 UE-to-UE relay. -/
  | endToEndL2
  /-- Ranging and sidelink positioning. -/
  | ranging
  deriving Repr, DecidableEq

/-- Role of the sending UE. -/
inductive Role where
  | plain | remote | relayU2n | sourceEnd | relayU2u | targetEnd
  | multiHopSourceEnd | multiHopTargetEnd | multiHopU2uRelay
  | multiHopRemote | intermediateU2nRelay | multiHopU2nRelay
  deriving Repr, DecidableEq

/-- Security procedure used for the relay or ranging service (TS 33.503, TS 33.533). -/
inductive SecMode where
  | userPlane | controlPlane | sidelinkPositioning
  deriving Repr, DecidableEq

structure LinkCtx where
  link : LinkKind := .direct
  role : Role := .plain
  /-- The UE PC5 unicast signalling security policy is "required" or "preferred". -/
  sigIntegrityWanted : Bool := false
  /-- A non-null integrity protection algorithm is selected or in use. -/
  nonNullIntegrity : Bool := false
  secMode : SecMode := .userPlane
  hasUpPruk : Bool := false
  hasCpPrukForRsc : Bool := false
  hasSlpk : Bool := false
  prukNotNai : Bool := false
  slpkNotNai : Bool := false
  hasDuik : Bool := false
  ipUsed : Bool := false
  /-- IP address configuration is "address allocation not supported". -/
  noAddressAllocation : Bool := false
  dataUnitIp : Bool := false
  deriving Repr, DecidableEq

namespace LinkCtx

def remoteRelay (c : LinkCtx) : Bool := c.link == .remoteRelayL2 || c.link == .remoteRelayL3
def sourceRelay (c : LinkCtx) : Bool := c.link == .sourceRelayL2 || c.link == .sourceRelayL3
def relayTarget (c : LinkCtx) : Bool := c.link == .relayTargetL2 || c.link == .relayTargetL3
def endRelay (c : LinkCtx) : Bool := c.sourceRelay || c.relayTarget

end LinkCtx

/-! ## Direct link establishment request (10.3.1) -/

namespace Est

@[req "REQ-24554-10.3.1.2-001"]
def targetUserInfoKnownShall (knownFromUpperLayersOrL2 relayDiscovered : Bool) : Bool :=
  knownFromUpperLayersOrL2 || relayDiscovered

@[req "REQ-24554-10.3.1.2-002" "REQ-24554-10.3.1.2-003"]
def targetUserInfoU2uShall (c : LinkCtx) (obtainedByDiscovery obtainedFromSourceRequest : Bool) : Bool :=
  (c.role == .sourceEnd && obtainedByDiscovery) || (c.role == .relayU2u && obtainedFromSourceRequest)

@[req "REQ-24554-10.3.1.3-001"]
def keyEstablishmentContainerShall (c : LinkCtx) : Bool := c.sigIntegrityWanted

@[req "REQ-24554-10.3.1.4-001"]
def nonce1Shall (c : LinkCtx) : Bool :=
  c.sigIntegrityWanted && !(c.remoteRelay || c.endRelay)

@[req "REQ-24554-10.3.1.5-001"]
def msbKnrpSessIdShall (c : LinkCtx) : Bool := c.sigIntegrityWanted

@[req "REQ-24554-10.3.1.6-001"]
def knrpIdMay (existingKnrp : Bool) : Bool := existingKnrp

@[req "REQ-24554-10.3.1.7-001"]
def relayServiceCodeShall (c : LinkCtx) : Bool := c.remoteRelay || c.endRelay

@[req "REQ-24554-10.3.1.8-001"]
def proseIdentifiersShall (c : LinkCtx) : Bool := !c.remoteRelay

@[req "REQ-24554-10.3.1.9-001"]
def ueIdentityShall (c : LinkCtx) : Bool := c.remoteRelay || c.sourceRelay

@[req "REQ-24554-10.3.1.10-001" "REQ-24554-10.3.1.10-002" "REQ-24554-10.3.1.10-003"]
def userSecurityKeyIdRemoteShall (c : LinkCtx) : Bool :=
  c.remoteRelay &&
  ((c.secMode == .userPlane && c.hasUpPruk) || (c.secMode == .controlPlane && c.hasCpPrukForRsc))

@[req "REQ-24554-10.3.1.10-004" "REQ-24554-10.3.1.10-005" "REQ-24554-10.3.1.10-006"]
def userSecurityKeyIdU2uShall (c : LinkCtx) : Bool :=
  c.sourceRelay &&
  ((c.secMode == .userPlane && c.hasUpPruk) || (c.secMode == .controlPlane && c.hasCpPrukForRsc))

@[req "REQ-24554-10.3.1.10-007"]
def userSecurityKeyIdRangingShall (c : LinkCtx) : Bool :=
  c.link == .ranging && c.secMode == .sidelinkPositioning && c.hasSlpk

def userSecurityKeyIdShall (c : LinkCtx) : Bool :=
  userSecurityKeyIdRemoteShall c || userSecurityKeyIdU2uShall c || userSecurityKeyIdRangingShall c

@[req "REQ-24554-10.3.1.11-001"]
def hplmnIdShall (keyIdIncluded : Bool) (c : LinkCtx) : Bool :=
  keyIdIncluded && ((c.hasUpPruk && c.prukNotNai) || (c.hasSlpk && c.slpkNotNai))

@[req "REQ-24554-10.3.1.12-001"]
def utcCounterLsbShall (c : LinkCtx) : Bool := c.remoteRelay || c.endRelay || c.link == .ranging

@[req "REQ-24554-10.3.1.13-001"]
def micShall (c : LinkCtx) : Bool := utcCounterLsbShall c && c.hasDuik

@[req "REQ-24554-10.3.1.14-001" "REQ-24554-10.3.1.14-002" "REQ-24554-10.3.1.14-003"]
def u2uRelayUserInfoShall (c : LinkCtx) (relayInfoDiscovered : Bool) : Bool :=
  (c.sourceRelay && relayInfoDiscovered) || c.role == .relayU2u

@[req "REQ-24554-10.3.1.15-001"]
def targetEndL2IdShall (c : LinkCtx) (knownFromPreviousCommunication : Bool) : Bool :=
  c.sourceRelay && knownFromPreviousCommunication

@[req "REQ-24554-10.3.1.16-001"]
def msbKslpSessIdShall (c : LinkCtx) : Bool := c.sigIntegrityWanted

@[req "REQ-24554-10.3.1.17-001"]
def kslpIdMay (existingKslp : Bool) : Bool := existingKslp

@[req "REQ-24554-10.3.1.18-001"]
def relayIndicationShall (c : LinkCtx) (mayBeForwarded integratedDiscovery : Bool) : Bool :=
  mayBeForwarded && c.sourceRelay && integratedDiscovery

@[req "REQ-24554-10.3.1.19-001" "REQ-24554-10.3.1.19-002"]
def multiHopPathShall (c : LinkCtx) : Bool :=
  !c.dataUnitIp && (c.role == .multiHopSourceEnd || c.role == .multiHopU2uRelay)

@[req "REQ-24554-10.3.1.20-001"]
def hopLimitMay (multiHopEndToRelay : Bool) (required configuredMax : Nat) : Bool :=
  multiHopEndToRelay && required < configuredMax

@[req "REQ-24554-10.3.1.21-001"]
def endToEndQosMay (c : LinkCtx) : Bool :=
  c.role == .multiHopRemote || c.role == .intermediateU2nRelay

@[req "REQ-24554-10.3.1.22-001"]
def multiHopU2nPathShall (c : LinkCtx) : Bool :=
  c.role == .multiHopRemote || c.role == .intermediateU2nRelay

/-- A source end UE that has no DUIK never sends a MIC. -/
theorem micShall_needs_duik (c : LinkCtx) (h : micShall c = true) : c.hasDuik = true := by
  simp [micShall] at h; exact h.2

end Est

/-! ## Establishment accept, reject, release (10.3.2 to 10.3.5) -/

namespace EstAccept

@[req "REQ-24554-10.3.2.2-001"]
def ipAddressConfigShall (c : LinkCtx) : Bool := c.ipUsed

@[req "REQ-24554-10.3.2.3-001"]
def linkLocalIpv6Shall (c : LinkCtx) : Bool := c.ipUsed && c.noAddressAllocation

@[req "REQ-24554-10.3.2.4-001" "REQ-24554-10.3.2.4-002" "REQ-24554-10.3.2.4-003"]
def qosFlowDescriptionsShall (c : LinkCtx) : Bool := !c.remoteRelay || c.link == .remoteRelayL3

@[req "REQ-24554-10.3.2.5-001"]
def qosRulesMay : Bool := true

@[req "REQ-24554-10.3.2.6-001"]
def u2uRelayUserInfoShall (c : LinkCtx) : Bool := c.endRelay

@[req "REQ-24554-10.3.2.7-001"]
def targetMacShall (macNeeded : Bool) : Bool := macNeeded

@[req "REQ-24554-10.3.2.8-001" "REQ-24554-10.3.2.8-002" "REQ-24554-10.3.2.8-003"
  "REQ-24554-10.3.2.8-004"]
def targetIpMay (c : LinkCtx) (addressAvailable : Bool) : Bool :=
  c.link == .sourceRelayL3 && c.role == .relayU2u && c.dataUnitIp && addressAvailable

@[req "REQ-24554-10.3.2.8-005"]
theorem targetIpMay_needs_address (c : LinkCtx) (a : Bool) (h : targetIpMay c a = true) :
    a = true := by
  simp [targetIpMay] at h; exact h.2

@[req "REQ-24554-10.3.2.9-001"]
def multiHopPathShall (c : LinkCtx) : Bool := !c.dataUnitIp && c.role == .multiHopU2uRelay

/-- Every QoS flow description rule excludes only the layer-2 remote/relay link. -/
theorem qosFlowDescriptionsShall_iff (c : LinkCtx) :
    qosFlowDescriptionsShall c = false ↔ c.link = .remoteRelayL2 := by
  cases h : c.link <;> simp [qosFlowDescriptionsShall, LinkCtx.remoteRelay, h]

end EstAccept

namespace EstReject

@[req "REQ-24554-10.3.3.2-001"]
def backOffMay (congestionControl : Bool) : Bool := congestionControl

@[req "REQ-24554-10.3.3.4-001" "REQ-24554-10.3.3.4-002"]
def endUeFailureCauseMay (c : LinkCtx) : Bool := c.role == .relayU2u && c.sourceRelay

/-- Shared condition of the source end UE info, target end UE info and relay user info. -/
def relayedInfoMay (c : LinkCtx) : Bool :=
  (c.role == .targetEnd && c.relayTarget) || (c.role == .relayU2u && c.sourceRelay)

@[req "REQ-24554-10.3.3.5-001" "REQ-24554-10.3.3.5-002" "REQ-24554-10.3.3.5-003"]
def sourceEndInfoMay (c : LinkCtx) : Bool := relayedInfoMay c

@[req "REQ-24554-10.3.3.6-001" "REQ-24554-10.3.3.6-002" "REQ-24554-10.3.3.6-003"]
def targetEndInfoMay (c : LinkCtx) : Bool := relayedInfoMay c

@[req "REQ-24554-10.3.3.7-001" "REQ-24554-10.3.3.7-002" "REQ-24554-10.3.3.7-003"]
def u2uRelayInfoMay (c : LinkCtx) : Bool := relayedInfoMay c

end EstReject

namespace Release

@[req "REQ-24554-10.3.4.2-001"]
def backOffMay (congestionControl : Bool) : Bool := congestionControl

@[req "REQ-24554-10.3.4.3-001" "REQ-24554-10.3.4.3-002"]
def endUeReleaseCauseMay (c : LinkCtx) (peerReleased : Bool) : Bool :=
  c.role == .relayU2u && c.link == .sourceRelayL3 && peerReleased

end Release

/-! ## Link modification request and accept (10.3.6, 10.3.7) -/

/-- The situation of a UE-to-UE relay link shared by several end UEs. -/
inductive SharedLinkEvent where
  | multipleEndUes | additionalEndUe | oneEndUeReleases | additionalEndUeL2 | singleEndUe
  deriving Repr, DecidableEq

def SharedLinkEvent.shared : SharedLinkEvent → Bool
  | .singleEndUe => false
  | _ => true

namespace Mod

@[req "REQ-24554-10.3.6.2-001"]
def qosRulesMay : Bool := true

/-- The relay sends the source end UE user info on the relay-to-target link. -/
@[req "REQ-24554-10.3.6.3-001" "REQ-24554-10.3.6.3-002" "REQ-24554-10.3.6.3-003"
  "REQ-24554-10.3.6.3-004"]
def sourceEndInfoShall (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .relayU2u && c.relayTarget && e.shared

@[req "REQ-24554-10.3.6.3-005" "REQ-24554-10.3.6.3-006" "REQ-24554-10.3.6.3-007"]
def sharedLinkEventCounts (e : SharedLinkEvent) : Bool := e.shared

@[req "REQ-24554-10.3.6.3-008" "REQ-24554-10.3.6.3-009" "REQ-24554-10.3.6.3-010"
  "REQ-24554-10.3.6.3-011"]
def sourceEndInfoMay (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .relayU2u && c.relayTarget && !e.shared

/-- The source end UE sends the target end UE user info on the source-to-relay link. -/
@[req "REQ-24554-10.3.6.4-001" "REQ-24554-10.3.6.4-002" "REQ-24554-10.3.6.4-003"
  "REQ-24554-10.3.6.4-004"]
def targetEndInfoShall (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .sourceEnd && c.sourceRelay && e.shared

@[req "REQ-24554-10.3.6.4-005" "REQ-24554-10.3.6.4-006" "REQ-24554-10.3.6.4-007"]
def targetEndSharedEvent (e : SharedLinkEvent) : Bool := e.shared

@[req "REQ-24554-10.3.6.4-008" "REQ-24554-10.3.6.4-009"]
def targetEndInfoMay (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .sourceEnd && c.sourceRelay && !e.shared

@[req "REQ-24554-10.3.6.4-010" "REQ-24554-10.3.6.4-011"]
def targetEndInfoFromRelayShall (c : LinkCtx) : Bool := c.role == .relayU2u && c.relayTarget

@[req "REQ-24554-10.3.6.5-001" "REQ-24554-10.3.6.5-002"]
def targetEndL2IdMay (c : LinkCtx) : Bool := c.role == .sourceEnd && c.sourceRelay

@[req "REQ-24554-10.3.6.7-001"]
def sourceMacShall (macNeeded : Bool) : Bool := macNeeded

@[req "REQ-24554-10.3.6.8-001"]
def reselectionIndicationShall (triggersReselection : Bool) : Bool := triggersReselection

@[req "REQ-24554-10.3.6.9-001"]
def candidateRelaysShall (reselection : Bool) : Bool := reselection

@[req "REQ-24554-10.3.6.10-001" "REQ-24554-10.3.6.10-002"]
def targetEndIpListShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && c.role == .sourceEnd && c.sourceRelay

@[req "REQ-24554-10.3.6.11-001"]
def candidateRelayL2IdsMay (reselection : Bool) : Bool := reselection

@[req "REQ-24554-10.3.6.12-001" "REQ-24554-10.3.6.12-002"]
def sourceEndIpShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && c.role == .relayU2u && c.link == .relayTargetL3

@[req "REQ-24554-10.3.6.13-001"]
def newMsbKnrpIdShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && c.link == .endToEndL2

@[req "REQ-24554-10.3.6.14-001"]
def remoteUeParametersShall (c : LinkCtx) : Bool := c.role == .intermediateU2nRelay

@[req "REQ-24554-10.3.6.15-001"]
def childUeInfoShall (c : LinkCtx) : Bool := c.role == .intermediateU2nRelay

@[req "REQ-24554-10.3.6.16-001"]
def endToEndQosMay (c : LinkCtx) : Bool :=
  c.role == .multiHopU2nRelay || c.role == .intermediateU2nRelay

@[req "REQ-24554-10.3.6.17-001" "REQ-24554-10.3.6.17-002" "REQ-24554-10.3.6.17-003"
  "REQ-24554-10.3.6.17-004"]
def multiHopPathShall (c : LinkCtx) : Bool :=
  !c.dataUnitIp && (c.role == .multiHopSourceEnd || c.role == .multiHopU2uRelay)

@[req "REQ-24554-10.3.6.18-001"]
def initiatingRelayMacShall (linkBetweenU2uRelays : Bool) : Bool := linkBetweenU2uRelays

@[req "REQ-24554-10.3.6.19-001" "REQ-24554-10.3.6.19-002" "REQ-24554-10.3.6.19-003"]
def multiHopU2nPathShall (c : LinkCtx) (modelB selectedRelay receivedIe : Bool) : Bool :=
  modelB && ((c.role == .multiHopRemote && selectedRelay) ||
    (c.role == .intermediateU2nRelay && receivedIe))

end Mod

namespace ModAccept

/-- What a link modification does to the PC5 QoS flows. -/
inductive FlowChange where
  | addFlows | modifyParameters | associateApps | removeApps
  deriving Repr, DecidableEq

@[req "REQ-24554-10.3.7.2-001" "REQ-24554-10.3.7.2-002" "REQ-24554-10.3.7.2-003"]
def qosFlowDescriptionsShall (changes : List FlowChange) : Bool := !changes.isEmpty

@[req "REQ-24554-10.3.7.2-004" "REQ-24554-10.3.7.2-005"]
def changesApplications (c : FlowChange) : Bool := c == .associateApps || c == .removeApps

@[req "REQ-24554-10.3.7.3-001"]
def qosRulesMay : Bool := true

@[req "REQ-24554-10.3.7.4-001" "REQ-24554-10.3.7.4-002" "REQ-24554-10.3.7.4-003"
  "REQ-24554-10.3.7.4-004"]
def sourceEndInfoShall (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .targetEnd && c.relayTarget && e.shared

@[req "REQ-24554-10.3.7.4-005" "REQ-24554-10.3.7.4-006" "REQ-24554-10.3.7.4-007"]
def sourceEndSharedEvent (e : SharedLinkEvent) : Bool := e.shared

@[req "REQ-24554-10.3.7.4-008" "REQ-24554-10.3.7.4-009" "REQ-24554-10.3.7.4-010"
  "REQ-24554-10.3.7.4-011"]
def sourceEndInfoMay (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .targetEnd && c.relayTarget && !e.shared

@[req "REQ-24554-10.3.7.5-001" "REQ-24554-10.3.7.5-002" "REQ-24554-10.3.7.5-003"
  "REQ-24554-10.3.7.5-004"]
def targetEndInfoShall (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .relayU2u && c.sourceRelay && e.shared

@[req "REQ-24554-10.3.7.5-005" "REQ-24554-10.3.7.5-006" "REQ-24554-10.3.7.5-007"]
def targetEndSharedEvent (e : SharedLinkEvent) : Bool := e.shared

@[req "REQ-24554-10.3.7.5-008" "REQ-24554-10.3.7.5-009" "REQ-24554-10.3.7.5-010"
  "REQ-24554-10.3.7.5-011"]
def targetEndInfoMay (c : LinkCtx) (e : SharedLinkEvent) : Bool :=
  c.role == .relayU2u && c.sourceRelay && !e.shared

@[req "REQ-24554-10.3.7.5-012" "REQ-24554-10.3.7.5-013"]
def targetEndInfoFromTargetShall (c : LinkCtx) : Bool := c.role == .targetEnd && c.relayTarget

@[req "REQ-24554-10.3.7.6-001"]
def targetMacShall (macNeeded : Bool) : Bool := macNeeded

@[req "REQ-24554-10.3.7.7-001"]
def reselectionIndicationShall (reselectionAccepted : Bool) : Bool := reselectionAccepted

@[req "REQ-24554-10.3.7.8-001"]
def newRelayInfoShall (reselection : Bool) : Bool := reselection

@[req "REQ-24554-10.3.7.9-001" "REQ-24554-10.3.7.9-002" "REQ-24554-10.3.7.9-003"]
def sourceEndIpShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && ((c.role == .targetEnd && c.link == .relayTargetL3) ||
    (c.role == .relayU2u && c.link == .sourceRelayL3))

@[req "REQ-24554-10.3.7.10-001" "REQ-24554-10.3.7.10-002" "REQ-24554-10.3.7.10-003"]
def targetEndIpShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && ((c.role == .targetEnd && c.link == .relayTargetL3) ||
    (c.role == .relayU2u && c.link == .sourceRelayL3))

@[req "REQ-24554-10.3.7.10-004" "REQ-24554-10.3.7.10-005" "REQ-24554-10.3.7.10-006"
  "REQ-24554-10.3.7.10-007"]
def additionalTargetIpShall (c : LinkCtx) (addingTarget addressAvailable : Bool) : Bool :=
  addingTarget && c.role == .relayU2u && c.dataUnitIp && addressAvailable

@[req "REQ-24554-10.3.7.10-008"]
theorem additionalTargetIpShall_needs_address (c : LinkCtx) (x a : Bool)
    (h : additionalTargetIpShall c x a = true) : a = true := by
  simp [additionalTargetIpShall] at h; exact h.2

@[req "REQ-24554-10.3.7.11-001" "REQ-24554-10.3.7.11-002" "REQ-24554-10.3.7.11-003"]
def newRelayTargetIpShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && ((c.role == .targetEnd && c.link == .relayTargetL3) ||
    (c.role == .relayU2u && c.link == .sourceRelayL3))

@[req "REQ-24554-10.3.7.12-001"]
def newLsbKnrpIdShall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && c.link == .endToEndL2

@[req "REQ-24554-10.3.7.13-001"]
def endToEndQosMay (c : LinkCtx) : Bool :=
  c.role == .multiHopU2nRelay || c.role == .intermediateU2nRelay

@[req "REQ-24554-10.3.7.14-001" "REQ-24554-10.3.7.14-002" "REQ-24554-10.3.7.14-003"
  "REQ-24554-10.3.7.14-004"]
def multiHopPathShall (c : LinkCtx) : Bool :=
  !c.dataUnitIp && (c.role == .multiHopTargetEnd || c.role == .multiHopU2uRelay)

@[req "REQ-24554-10.3.7.15-001"]
def initiatingRelayMacShall (linkBetweenU2uRelays : Bool) : Bool := linkBetweenU2uRelays

@[req "REQ-24554-10.3.7.15-002" "REQ-24554-10.3.7.15-003"]
def sourceIpForIpShall (c : LinkCtx) : Bool :=
  c.ipUsed && c.role == .relayU2u && c.link == .relayTargetL3

@[req "REQ-24554-10.3.7.15-004" "REQ-24554-10.3.7.15-005"]
def targetIpForIpShall (c : LinkCtx) : Bool :=
  c.ipUsed && c.role == .sourceEnd && c.link == .sourceRelayL3

@[req "REQ-24554-10.3.7.15-006"]
def reselectionL2Shall (c : LinkCtx) (reselection : Bool) : Bool :=
  reselection && c.link == .endToEndL2

end ModAccept

end FiveGLean.TS24554
