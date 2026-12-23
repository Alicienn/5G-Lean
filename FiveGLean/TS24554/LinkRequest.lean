/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.IE
import FiveGLean.TS24554.LinkRules

/-!
# TS 24.554 clauses 7.1 to 7.2.2.2: initiating a 5G ProSe direct link

`InitCtx` gathers what the initiating UE knows. `canInitiate` is the list of
pre-conditions and `buildRequest` fills the PROSE DIRECT LINK ESTABLISHMENT REQUEST.
-/

namespace FiveGLean.TS24554.Link

open IE (Policy)

/-! ## Communication modes and configuration (7.1) -/

inductive Mode where
  | unicast | broadcast | groupcast
  deriving Repr, DecidableEq

/-- The upper layer's request wins; otherwise the mapping rules give the default mode. -/
@[req "REQ-24554-7.1-003" "REQ-24554-7.1-004"]
def chooseMode (upperLayerRequest : Option Mode) (configuredDefault : Mode) : Mode :=
  upperLayerRequest.getD configuredDefault

/-- A UE communicates only once it is configured, and supports securing the link. -/
@[req "REQ-24554-7.1-001" "REQ-24554-7.1-002"]
structure PreparedUe where
  configured : Bool
  supportsLinkSecurity : Bool

def PreparedUe.ready (u : PreparedUe) : Bool := u.configured && u.supportsLinkSecurity

/-- PC5 DRX may be used for broadcast and groupcast outside NG-RAN coverage. -/
@[req "REQ-24554-7.1-005"]
def drxAllowed (m : Mode) (servedByNgRan : Bool) : Bool :=
  (m == .broadcast || m == .groupcast) && !servedByNgRan

/-! ## The direct link context (7.2.1) -/

inductive ContextEvent where
  | established | modified | identifiersUpdated | released | releasedLocally
  deriving Repr, DecidableEq

/-- The context exists from establishment to release, updated in between. -/
@[req "REQ-24554-7.2.1-001"]
def contextExists (before : Bool) : ContextEvent → Bool
  | .established => true
  | .modified | .identifiersUpdated => before
  | .released | .releasedLocally => false

/-! ## Initiating the procedure (7.2.2) -/

inductive Initiator where
  /-- The initiating UE uses the link for itself. -/
  | plain
  | remote
  | sourceEnd
  /-- A UE-to-UE relay UE establishing the second hop. -/
  | relay
  | multiHopEnd
  deriving Repr, DecidableEq

inductive Trigger where
  | upperLayerData | lowerLayers | relayedEstablishmentRequest | relayedModificationRequest
  deriving Repr, DecidableEq

structure InitCtx where
  initiator : Initiator := .plain
  trigger : Trigger := .upperLayerData
  mode : Mode := .unicast
  ownL2IdAvailable : Bool := true
  ownL2IdUsedByOtherLink : Bool := false
  peerL2IdAvailable : Bool := true
  /-- Ranging and sidelink positioning ProSe identifier. -/
  ranging : Bool := false
  /-- Security procedure with network assistance. -/
  networkAssisted : Bool := false
  controlPlane : Bool := false
  userPlane : Bool := false
  hasCpPruk : Bool := false
  hasUpPruk : Bool := false
  upPrukNotNai : Bool := false
  hasSlpk : Bool := false
  hasDuik : Bool := false
  hasKnrpForTarget : Bool := false
  emergencyRsc : Bool := false
  validUsim : Bool := true
  /-- The signalling integrity protection policy configured for the ProSe identifiers. -/
  configuredIntegrity : Policy := .preferred
  integratedDiscovery : Bool := false
  deriving Repr, DecidableEq

namespace InitCtx

def u2n (c : InitCtx) : Bool := c.initiator == .remote
def u2u (c : InitCtx) : Bool := c.initiator == .sourceEnd || c.initiator == .relay

end InitCtx

/-- Counting what is already occupied: the maximum number of links is implementation
specific and is a parameter. -/
@[req "REQ-24554-7.2.2.1-002"]
def withinLinkLimit (limit current : Nat) : Bool := decide (current < limit)

@[req "REQ-24554-7.2.2.2-001" "REQ-24554-7.2.2.2-002" "REQ-24554-7.2.2.2-003"
  "REQ-24554-7.2.2.2-004"]
def triggerAccepted (c : InitCtx) : Bool :=
  match c.trigger with
  | .upperLayerData | .lowerLayers => true
  | _ => c.u2u

@[req "REQ-24554-7.2.2.2-005" "REQ-24554-7.2.2.2-006" "REQ-24554-7.2.2.2-007"]
def modeAllows (c : InitCtx) : Bool := c.mode == .unicast && triggerAccepted c

@[req "REQ-24554-7.2.2.2-008" "REQ-24554-7.2.2.2-009"]
def canInitiate (c : InitCtx) : Bool :=
  modeAllows c && c.ownL2IdAvailable && !c.ownL2IdUsedByOtherLink && c.peerL2IdAvailable

theorem canInitiate_unicast (c : InitCtx) (h : canInitiate c = true) : c.mode = .unicast := by
  simp [canInitiate, modeAllows] at h; exact h.1.1.1.1

/-- A UE that is not a relay derives the PC5 QoS parameters and assigns the PQFIs. -/
@[req "REQ-24554-7.2.2.2-010"]
def derivesQos (actingAsRelayOnLink : Bool) : Bool := !actingAsRelayOnLink

/-! ## Protecting identifiers (DUCK/DUSK and UTC-based counter) -/

/-- Which fields of the request travel encrypted with the discovery keys. -/
structure Protected where
  relayServiceCode : Bool := false
  prukId : Bool := false
  rangingIdentifier : Bool := false
  slpkId : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.2-011" "REQ-24554-7.2.2.2-012" "REQ-24554-7.2.2.2-013"
  "REQ-24554-7.2.2.2-014"]
def protectionU2n (c : InitCtx) : Protected :=
  if c.u2n then { relayServiceCode := true, prukId := c.hasUpPruk || c.hasCpPruk } else {}

@[req "REQ-24554-7.2.2.2-015" "REQ-24554-7.2.2.2-016" "REQ-24554-7.2.2.2-017"
  "REQ-24554-7.2.2.2-018"]
def protectionU2u (c : InitCtx) : Protected :=
  if c.u2u then
    { relayServiceCode := true,
      prukId := (c.hasUpPruk || c.hasCpPruk) && c.initiator != .relay }
  else {}

@[req "REQ-24554-7.2.2.2-019" "REQ-24554-7.2.2.2-020" "REQ-24554-7.2.2.2-021"
  "REQ-24554-7.2.2.2-022"]
def protectionRanging (c : InitCtx) : Protected :=
  if c.ranging then { rangingIdentifier := true, slpkId := c.hasSlpk } else {}

/-! ## The request -/

inductive UeIdentity where
  | suci | imei
  deriving Repr, DecidableEq

/-- The request, by the presence of its fields. -/
structure Request where
  sourceUserInfo : List UInt8
  proseIdentifiers : List (List UInt8)
  targetUserInfo : Option (List UInt8)
  relayUserInfo : Option (List UInt8)
  targetEndL2Id : Option Nat
  keyContainer : Bool
  nonce1 : Bool
  knrpFreshness1 : Bool
  kslpFreshness1 : Bool
  msbKnrpSessId : Bool
  msbKslpSessId : Bool
  knrpId : Bool
  integrityPolicy : Policy
  relayServiceCode : Option Nat
  utcCounterLsb : Option (BitVec 4)
  ueIdentity : Option UeIdentity
  userSecurityKeyId : Bool
  hplmnId : Bool
  mic : Bool
  relayIndication : Bool
  deriving Repr, DecidableEq

/-- What the upper layers and discovery supply. -/
structure Sources where
  ownAppId : List UInt8
  sourceEndAppId : List UInt8 := []
  proseIds : List (List UInt8) := []
  targetAppId : Option (List UInt8) := none
  relayUserInfoId : Option (List UInt8) := none
  previousEndL2Id : Option Nat := none
  rsc : Nat := 0
  utc : Nat := 0

@[req "REQ-24554-7.2.2.2-023" "REQ-24554-7.2.2.2-024"]
def sourceUserInfoOf (c : InitCtx) (s : Sources) : List UInt8 :=
  match c.initiator with
  | .relay | .multiHopEnd => s.sourceEndAppId
  | _ => s.ownAppId

@[req "REQ-24554-7.2.2.2-025"]
def proseIdentifiersOf (c : InitCtx) (s : Sources) : List (List UInt8) :=
  if c.u2n then [] else s.proseIds

/-- The target's application layer ID from upper layers, discovery or the relayed request. -/
@[req "REQ-24554-7.2.2.2-026" "REQ-24554-7.2.2.2-027" "REQ-24554-7.2.2.2-028"]
def targetUserInfoOf (s : Sources) : Option (List UInt8) := s.targetAppId

@[req "REQ-24554-7.2.2.2-029" "REQ-24554-7.2.2.2-031"]
def relayUserInfoOf (c : InitCtx) (s : Sources) : Option (List UInt8) :=
  if c.u2u || c.initiator == .multiHopEnd then s.relayUserInfoId else none

@[req "REQ-24554-7.2.2.2-030"]
def targetEndL2IdOf (c : InitCtx) (s : Sources) : Option Nat :=
  if c.initiator == .sourceEnd then s.previousEndL2Id else none

@[req "REQ-24554-7.2.2.2-032"]
def keyContainerIncluded (c : InitCtx) (p : Policy) (optIn : Bool) : Bool :=
  !(c.u2n || (c.u2u && c.networkAssisted)) && (p != .notNeeded || optIn)

/-- A link to a UE-to-network relay, or a network assisted end UE link, never carries the key
establishment information container. -/
theorem no_key_container_u2n (c : InitCtx) (p : Policy) (o : Bool) (h : c.u2n = true) :
    keyContainerIncluded c p o = false := by simp [keyContainerIncluded, h]

/-- Nonce_1: plain links, or relay links secured over the control plane. -/
@[req "REQ-24554-7.2.2.2-033" "REQ-24554-7.2.2.2-034"]
def nonce1Included (c : InitCtx) : Bool :=
  (!(c.u2n || c.u2u) && !c.ranging) || ((c.u2n || c.initiator == .sourceEnd) && c.controlPlane)

@[req "REQ-24554-7.2.2.2-035"]
def knrpFreshnessIncluded (c : InitCtx) : Bool :=
  (c.u2n || c.initiator == .sourceEnd) && c.userPlane

@[req "REQ-24554-7.2.2.2-036"]
def kslpFreshnessIncluded (c : InitCtx) : Bool := c.ranging

/-- The security capabilities of the initiating UE are always sent. -/
@[req "REQ-24554-7.2.2.2-037"]
structure SecurityCapabilities where
  algorithms : List Nat

@[req "REQ-24554-7.2.2.2-038" "REQ-24554-7.2.2.2-039" "REQ-24554-7.2.2.2-040"
  "REQ-24554-7.2.2.2-041"]
def msbKnrpIncluded (c : InitCtx) (p : Policy) : Bool :=
  !c.ranging && !(c.initiator == .relay && c.networkAssisted) && p != .notNeeded

@[req "REQ-24554-7.2.2.2-042" "REQ-24554-7.2.2.2-043" "REQ-24554-7.2.2.2-044"
  "REQ-24554-7.2.2.2-045"]
def msbKslpIncluded (c : InitCtx) (p : Policy) : Bool :=
  c.ranging && !(c.initiator == .relay && c.networkAssisted) && p != .notNeeded

@[req "REQ-24554-7.2.2.2-046"]
def knrpIdMay (c : InitCtx) : Bool :=
  c.hasKnrpForTarget && !(c.u2n || (c.u2u && c.networkAssisted))

/-- The policy applied: forced for a remote UE, the configured one otherwise. -/
@[req "REQ-24554-7.2.2.2-049" "REQ-24554-7.2.2.2-050" "REQ-24554-7.2.2.2-051"]
def integrityPolicyOf (c : InitCtx) : Policy :=
  if c.u2n then
    if !c.emergencyRsc then .required
    else if c.validUsim then .preferred else .notNeeded
  else c.configuredIntegrity

/-- Two policies are compatible unless one forbids what the other demands. -/
def compatible (a b : Policy) : Bool :=
  !((a == .notNeeded && b == .required) || (a == .required && b == .notNeeded))

/-- One link shared by several applications needs pairwise compatible policies. -/
@[req "REQ-24554-7.2.2.2-047" "REQ-24554-7.2.2.2-048"]
def policiesShareable (ps : List Policy) : Bool :=
  ps.all fun a => ps.all fun b => compatible a b

theorem compatible_symm (a b : Policy) : compatible a b = compatible b a := by
  cases a <;> cases b <;> rfl

@[req "REQ-24554-7.2.2.2-052" "REQ-24554-7.2.2.2-053" "REQ-24554-7.2.2.2-054"]
def relayServiceCodeOf (c : InitCtx) (s : Sources) : Option Nat :=
  if c.u2n || c.u2u then some s.rsc else none

/-- The four least significant bits of the UTC-based counter. -/
@[req "REQ-24554-7.2.2.2-055"]
def utcLsbOf (c : InitCtx) (s : Sources) : Option (BitVec 4) :=
  if c.u2n || c.u2u then some (BitVec.ofNat 4 s.utc) else none

theorem utcLsbOf_value (c : InitCtx) (s : Sources) (v : BitVec 4) (h : utcLsbOf c s = some v) :
    v.toNat = s.utc % 16 := by
  unfold utcLsbOf at h; split at h <;> cases h; simp

@[req "REQ-24554-7.2.2.2-056" "REQ-24554-7.2.2.2-057" "REQ-24554-7.2.2.2-058"
  "REQ-24554-7.2.2.2-059"]
def sendsSuci (c : InitCtx) : Bool :=
  (c.u2n || c.initiator == .sourceEnd) && (!c.emergencyRsc || c.validUsim) &&
  ((c.controlPlane && !c.hasCpPruk) || (c.userPlane && !c.hasUpPruk))

@[req "REQ-24554-7.2.2.2-060" "REQ-24554-7.2.2.2-061" "REQ-24554-7.2.2.2-062"
  "REQ-24554-7.2.2.2-063"]
def sendsImei (c : InitCtx) : Bool := c.u2n && c.emergencyRsc && !c.validUsim

def ueIdentityOf (c : InitCtx) : Option UeIdentity :=
  if sendsImei c then some .imei else if sendsSuci c then some .suci else none

/-- SUCI and IMEI are never both chosen. -/
theorem suci_imei_exclusive (c : InitCtx) : ¬ (sendsSuci c = true ∧ sendsImei c = true) := by
  cases h : c.validUsim <;> cases e : c.emergencyRsc <;> simp [sendsSuci, sendsImei, h, e]

@[req "REQ-24554-7.2.2.2-064" "REQ-24554-7.2.2.2-065" "REQ-24554-7.2.2.2-066"]
def userSecurityKeyIdIncluded (c : InitCtx) : Bool :=
  ((c.u2n || c.initiator == .sourceEnd) &&
    ((c.userPlane && c.hasUpPruk) || (c.controlPlane && c.hasCpPruk))) ||
  (c.ranging && c.hasSlpk)

@[req "REQ-24554-7.2.2.2-067"]
def hplmnIdIncluded (c : InitCtx) : Bool :=
  (c.u2n || c.initiator == .sourceEnd) && c.userPlane && c.hasUpPruk && c.upPrukNotNai

@[req "REQ-24554-7.2.2.2-068" "REQ-24554-7.2.2.2-069"]
def micIncluded (c : InitCtx) : Bool := (c.u2n || c.u2u || c.ranging) && c.hasDuik

@[req "REQ-24554-7.2.2.2-070"]
def relayIndicationIncluded (c : InitCtx) : Bool :=
  c.initiator == .sourceEnd && c.integratedDiscovery

def buildRequest (c : InitCtx) (s : Sources) : Request :=
  let p := integrityPolicyOf c
  { sourceUserInfo := sourceUserInfoOf c s
    proseIdentifiers := proseIdentifiersOf c s
    targetUserInfo := targetUserInfoOf s
    relayUserInfo := relayUserInfoOf c s
    targetEndL2Id := targetEndL2IdOf c s
    keyContainer := keyContainerIncluded c p false
    nonce1 := nonce1Included c
    knrpFreshness1 := knrpFreshnessIncluded c
    kslpFreshness1 := kslpFreshnessIncluded c
    msbKnrpSessId := msbKnrpIncluded c p
    msbKslpSessId := msbKslpIncluded c p
    knrpId := knrpIdMay c
    integrityPolicy := p
    relayServiceCode := relayServiceCodeOf c s
    utcCounterLsb := utcLsbOf c s
    ueIdentity := ueIdentityOf c
    userSecurityKeyId := userSecurityKeyIdIncluded c
    hplmnId := hplmnIdIncluded c
    mic := micIncluded c
    relayIndication := relayIndicationIncluded c }

/-- A remote UE not using an emergency service code protects its signalling. -/
theorem remote_request_protected (c : InitCtx) (s : Sources) (h : c.u2n = true)
    (e : c.emergencyRsc = false) :
    (buildRequest c s).integrityPolicy = .required ∧ (buildRequest c s).keyContainer = false := by
  simp [buildRequest, integrityPolicyOf, keyContainerIncluded, h, e]

/-- The request goes to the lower layers with the source and destination layer-2 IDs. -/
@[req "REQ-24554-7.2.2.2-071"]
structure Transmission where
  request : Request
  sourceL2Id : Nat
  destinationL2Id : Nat

end FiveGLean.TS24554.Link
