/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkRequest

/-!
# TS 24.554 clause 7.2.2.3: the target UE accepts the establishment

The verification of the request, the security procedures that follow, and the content of
the PROSE DIRECT LINK ESTABLISHMENT ACCEPT message.
-/

namespace FiveGLean.TS24554.Link

/-! ## Creating the context and verifying the request -/

structure Context where
  linkId : Nat
  sourceL2Id : Nat
  destinationL2Id : Nat
  deriving Repr, DecidableEq

/-- A PC5 link identifier that no context uses yet. -/
def freshId (cs : List Context) : Nat := (cs.map (·.linkId)).foldl max 0 + 1

private theorem le_foldl_max (l : List Nat) (a x : Nat) (h : x ∈ l ∨ x ≤ a) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa using h.resolve_left (by simp)
  | cons y t ih =>
    refine ih (max a y) ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

@[req "REQ-24554-7.2.2.3-001"]
theorem freshId_unique (cs : List Context) : ∀ c ∈ cs, c.linkId ≠ freshId cs := by
  intro c hc
  have : c.linkId ≤ (cs.map (·.linkId)).foldl max 0 :=
    le_foldl_max _ _ _ (Or.inl (List.mem_map_of_mem hc))
  unfold freshId; omega

/-- What the target UE checks and decrypts in a relay or ranging request. -/
structure Verification where
  micChecked : Bool
  decryptRelayServiceCode : Bool
  decryptPrukId : Bool
  decryptRangingId : Bool
  decryptSlpkId : Bool
  deriving Repr, DecidableEq

structure TargetCtx where
  /-- The kind of link requested, from the point of view of the target. -/
  u2n : Bool := false
  /-- Source end UE to UE-to-UE relay UE. -/
  u2uSource : Bool := false
  /-- UE-to-UE relay UE to target end UE. -/
  u2uTarget : Bool := false
  ranging : Bool := false
  networkAssisted : Bool := false
  integratedDiscovery : Bool := false
  multiHop : Bool := false
  layer2Relay : Bool := false
  layer2U2u : Bool := false
  layer3U2u : Bool := false
  ethernet : Bool := false
  dataIsIp : Bool := false
  ipUsed : Bool := false
  emergencyRsc : Bool := false
  initiatorByPei : Bool := false
  noSecurityForEmergencyConfigured : Bool := false
  securityFailed : Bool := false
  controlPlane : Bool := false
  privacyProfile : Bool := false
  t5090Configured : Bool := false
  ipv4 : Bool := false
  ipv6 : Bool := false
  peerSentLinkLocal : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-002" "REQ-24554-7.2.2.3-003" "REQ-24554-7.2.2.3-004"]
def verifyU2n (c : TargetCtx) (hasDuik hasPrukId : Bool) : Verification :=
  { micChecked := c.u2n && hasDuik, decryptRelayServiceCode := c.u2n,
    decryptPrukId := c.u2n && hasPrukId, decryptRangingId := false, decryptSlpkId := false }

@[req "REQ-24554-7.2.2.3-008" "REQ-24554-7.2.2.3-009" "REQ-24554-7.2.2.3-010"]
def verifyU2u (c : TargetCtx) (hasDuik hasPrukId : Bool) : Verification :=
  let u := c.u2uSource || c.u2uTarget
  { micChecked := u && hasDuik, decryptRelayServiceCode := u,
    decryptPrukId := u && hasPrukId, decryptRangingId := false, decryptSlpkId := false }

@[req "REQ-24554-7.2.2.3-011" "REQ-24554-7.2.2.3-012" "REQ-24554-7.2.2.3-013"]
def verifyRanging (c : TargetCtx) (hasDuik hasSlpkId : Bool) : Verification :=
  { micChecked := c.ranging && hasDuik, decryptRelayServiceCode := false,
    decryptPrukId := false, decryptRangingId := c.ranging, decryptSlpkId := c.ranging && hasSlpkId }

/-- The keys used to verify are found from the destination layer-2 ID, matched against the
source layer-2 ID kept from the discovery procedure. -/
structure DiscoveryAssociation where
  sourceL2Id : Nat
  relayServiceCode : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-005" "REQ-24554-7.2.2.3-006" "REQ-24554-7.2.2.3-007"]
def keyLookup (assoc : List DiscoveryAssociation) (destinationL2Id : Nat) : Option Nat :=
  (assoc.find? fun a => a.sourceL2Id == destinationL2Id).map (·.relayServiceCode)

/-! ## Security procedures that follow -/

/-- The procedures a target starts on an acceptable request. -/
inductive NextStep where
  | optionalAuthentication
  | securityModeControl
  | akaControlPlane
  | keyRequestUserPlane
  | securityRequest
  | slpKeyRequest
  | identification
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-014"]
def plainNext (c : TargetCtx) : List NextStep :=
  if !c.u2n && !(c.u2uSource && c.networkAssisted) && !c.ranging then
    [.optionalAuthentication, .securityModeControl]
  else []

@[req "REQ-24554-7.2.2.3-015" "REQ-24554-7.2.2.3-016" "REQ-24554-7.2.2.3-017"
  "REQ-24554-7.2.2.3-018"]
def relayNext (c : TargetCtx) : List NextStep :=
  if c.u2n || (c.u2uSource && c.networkAssisted) then
    [if c.controlPlane then .akaControlPlane else .keyRequestUserPlane, .securityModeControl]
  else []

@[req "REQ-24554-7.2.2.3-019"]
def relayTargetNext (c : TargetCtx) : List NextStep :=
  if c.u2uTarget && c.networkAssisted then [.securityRequest] else []

@[req "REQ-24554-7.2.2.3-020"]
def rangingNext (c : TargetCtx) : List NextStep :=
  if c.ranging then [.slpKeyRequest, .securityModeControl] else []

@[req "REQ-24554-7.2.2.3-021"]
def emergencyNext (c : TargetCtx) : List NextStep :=
  if c.u2n && c.emergencyRsc && c.initiatorByPei && c.noSecurityForEmergencyConfigured then
    [.securityModeControl]
  else []

/-- Where the long-term key comes from once the request is acceptable. -/
inductive KeySource where
  /-- An existing K_NRP identified by the K_NRP ID. -/
  | existing
  /-- New key derived, possibly after authentication procedures. -/
  | derived
  /-- Implementation defined key for unsecured emergency access. -/
  | emergencyGenerated
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-023" "REQ-24554-7.2.2.3-024" "REQ-24554-7.2.2.3-025"]
def keySource (known : List Nat) (knrpId : Option Nat) : KeySource :=
  if knrpId.any (known.contains ·) then .existing else .derived

/-- A remote UE with an emergency service code is served even when security fails. -/
@[req "REQ-24554-7.2.2.3-026"]
def emergencyFallback (c : TargetCtx) : Bool :=
  c.u2n && c.emergencyRsc && c.securityFailed && c.noSecurityForEmergencyConfigured

/-- Once a key exists, security mode control follows. -/
@[req "REQ-24554-7.2.2.3-027"]
def afterKey (_ : KeySource) : NextStep := .securityModeControl

/-- With unsecured emergency access the relay first asks for the PEI. -/
@[req "REQ-24554-7.2.2.3-028"]
def beforeEmergencyAccept (c : TargetCtx) : List NextStep :=
  if emergencyFallback c then [.identification] else []

/-- The layer-2 IDs stored in the context are those of the request, reversed. -/
@[req "REQ-24554-7.2.2.3-022"]
def createContext (cs : List Context) (peerL2Id ownL2Id : Nat) : Context × List Context :=
  let c := ⟨freshId cs, ownL2Id, peerL2Id⟩
  (c, c :: cs)

/-! ## The accept message -/

inductive IpConfig where
  | dhcpv4Server | ipv6Router | both | notSupported
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-035" "REQ-24554-7.2.2.3-036" "REQ-24554-7.2.2.3-037"
  "REQ-24554-7.2.2.3-038"]
def ipConfigMechanism (c : TargetCtx) : IpConfig :=
  match c.ipv4, c.ipv6 with
  | true, false => .dhcpv4Server
  | false, true => .ipv6Router
  | true, true => .both
  | false, false => .notSupported

@[req "REQ-24554-7.2.2.3-039"]
def ipConfigOf (c : TargetCtx) : Option IpConfig :=
  if c.ipUsed && !c.layer2Relay && !c.layer2U2u && !(c.layer3U2u && c.networkAssisted) then
    some (ipConfigMechanism c)
  else none

@[req "REQ-24554-7.2.2.3-040"]
def linkLocalIncluded (c : TargetCtx) : Bool :=
  ipConfigOf c == some .notSupported && c.peerSentLinkLocal && !c.layer2Relay && !c.u2n

structure Accept where
  sourceUserInfo : List UInt8
  relayUserInfo : Option (List UInt8)
  qosFlows : Bool
  qosRules : Bool
  ipConfig : Option IpConfig
  linkLocalIpv6 : Bool
  userPlaneConfig : Bool
  targetMac : Bool
  targetEndIp : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-029" "REQ-24554-7.2.2.3-030"]
def acceptSource (ownAppId endAppId : List UInt8) (c : TargetCtx) : List UInt8 :=
  if c.u2uTarget then endAppId else ownAppId

@[req "REQ-24554-7.2.2.3-031" "REQ-24554-7.2.2.3-032"]
def acceptRelayInfo (c : TargetCtx) (relayUserInfoId : List UInt8) : Option (List UInt8) :=
  if c.u2uSource then some relayUserInfoId else none

@[req "REQ-24554-7.2.2.3-033" "REQ-24554-7.2.2.3-034"]
def acceptQos (c : TargetCtx) : Bool := !c.layer2Relay && !c.integratedDiscovery

/-- The user plane protection configuration is included; towards a UE-to-network relay with
an emergency service code it is "off" when the security procedure failed or the initiating UE
is identified by a PEI. -/
@[req "REQ-24554-7.2.2.3-041" "REQ-24554-7.2.2.3-042"]
def userPlaneProtectionOn (c : TargetCtx) (agreed : Bool) : Bool :=
  agreed && !(c.u2n && c.emergencyRsc && (c.securityFailed || c.initiatorByPei))

theorem pei_emergency_unprotected (c : TargetCtx) (a : Bool) (h : c.u2n = true)
    (e : c.emergencyRsc = true) (p : c.initiatorByPei = true) :
    userPlaneProtectionOn c a = false := by simp [userPlaneProtectionOn, h, e, p]

@[req "REQ-24554-7.2.2.3-043" "REQ-24554-7.2.2.3-044"]
def acceptTargetMac (c : TargetCtx) : Bool :=
  (c.layer3U2u || c.multiHop) && (c.u2uSource || c.u2uTarget) && c.ethernet

@[req "REQ-24554-7.2.2.3-045"]
def acceptTargetIp (c : TargetCtx) : Bool := c.layer3U2u && c.u2uSource && c.dataIsIp

def buildAccept (c : TargetCtx) (ownAppId endAppId relayId : List UInt8) : Accept :=
  { sourceUserInfo := acceptSource ownAppId endAppId c
    relayUserInfo := acceptRelayInfo c relayId
    qosFlows := acceptQos c
    qosRules := acceptQos c
    ipConfig := ipConfigOf c
    linkLocalIpv6 := linkLocalIncluded c
    userPlaneConfig := true
    targetMac := acceptTargetMac c
    targetEndIp := acceptTargetIp c }

/-- T5090 supervises privacy: started when an identifier asks for privacy or the timer is
configured. -/
@[req "REQ-24554-7.2.2.3-046" "REQ-24554-7.2.2.3-047" "REQ-24554-7.2.2.3-048"]
def startsT5090 (privacyNeeded configured : Bool) : Bool := privacyNeeded || configured

/-- What the target tells its lower layers. -/
structure LowerLayerInfo where
  linkId : Nat
  qosFlows : List Nat
  userPlaneProtection : Bool
  emergency : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.3-049" "REQ-24554-7.2.2.3-050" "REQ-24554-7.2.2.3-051"
  "REQ-24554-7.2.2.3-052"]
def lowerLayerInfo (c : TargetCtx) (ctx : Context) (flows : List Nat) (protection : Bool) :
    LowerLayerInfo :=
  ⟨ctx.linkId, flows, protection, c.u2n && c.emergencyRsc && c.layer2Relay⟩

@[req "REQ-24554-7.2.2.3-053"]
theorem emergency_indication (c : TargetCtx) (x : Context) (f : List Nat) (p : Bool)
    (h : (lowerLayerInfo c x f p).emergency = true) : c.emergencyRsc = true := by
  simp [lowerLayerInfo] at h; exact h.1.2

/-- The target may then set up further PC5 QoS flows, on plain links and on layer-3
relay links. -/
@[req "REQ-24554-7.2.2.3-054" "REQ-24554-7.2.2.3-055" "REQ-24554-7.2.2.3-056"]
def mayEstablishQosFlows (c : TargetCtx) : Bool :=
  (!c.u2n && !c.u2uSource && !c.u2uTarget) || (c.u2n && !c.layer2Relay) || c.layer3U2u

end FiveGLean.TS24554.Link
