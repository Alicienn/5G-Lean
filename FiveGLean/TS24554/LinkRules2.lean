/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkRules

/-!
# TS 24.554 clause 10.3: keep-alive, authentication, security mode, re-keying,
relay update and security establishment messages
-/

namespace FiveGLean.TS24554

namespace Keepalive

@[req "REQ-24554-10.3.8.2-001"]
def maxInactivityPeriodMay : Bool := true

end Keepalive

namespace Smc

@[req "REQ-24554-10.3.13.2-001"]
def nonce2Shall (c : LinkCtx) : Bool := c.nonNullIntegrity

@[req "REQ-24554-10.3.13.3-001"]
def lsbKnrpSessIdShall (c : LinkCtx) : Bool := c.nonNullIntegrity

@[req "REQ-24554-10.3.13.4-001"]
def keyEstablishmentContainerShall (c : LinkCtx) (newKnrp authNeedsInfo : Bool) : Bool :=
  newKnrp && authNeedsInfo && !c.remoteRelay

@[req "REQ-24554-10.3.13.5-001"]
def msbKnrpIdShall (newKnrp : Bool) : Bool := newKnrp

@[req "REQ-24554-10.3.13.6-001"]
def signallingPolicyShall (triggeredByEstablishmentRequest : Bool) : Bool :=
  triggeredByEstablishmentRequest

@[req "REQ-24554-10.3.13.7-001"]
def gpiShall (c : LinkCtx) (receivedFromPkmf : Bool) : Bool :=
  receivedFromPkmf && (c.remoteRelay || c.endRelay)

end Smc

namespace SmcComplete

@[req "REQ-24554-10.3.14.2-001"]
def ipAddressConfigShall (c : LinkCtx) (duringEstablishment : Bool) : Bool :=
  c.ipUsed && duringEstablishment

@[req "REQ-24554-10.3.14.3-001"]
def linkLocalIpv6Shall (c : LinkCtx) (duringEstablishment : Bool) : Bool :=
  c.ipUsed && c.noAddressAllocation && duringEstablishment

@[req "REQ-24554-10.3.14.4-001"]
def lsbKnrpIdShall (newKnrp : Bool) : Bool := newKnrp

@[req "REQ-24554-10.3.14.5-001"]
def qosRulesMay : Bool := true

@[req "REQ-24554-10.3.14.6-001" "REQ-24554-10.3.14.6-002"]
def qosFlowDescriptionsShall (c : LinkCtx) (duringEstablishment : Bool) : Bool :=
  duringEstablishment && !c.remoteRelay

@[req "REQ-24554-10.3.14.6-003" "REQ-24554-10.3.14.6-004"]
def qosFlowDescriptionsMay (c : LinkCtx) (duringEstablishment : Bool) : Bool :=
  duringEstablishment && c.link == .remoteRelayL3

@[req "REQ-24554-10.3.14.7-001"]
def sourceMacShall (macNeeded : Bool) : Bool := macNeeded

/-- The mandatory and optional QoS flow description cases never overlap. -/
theorem qosFlowDescriptions_disjoint (c : LinkCtx) (d : Bool) :
    ¬ (qosFlowDescriptionsShall c d = true ∧ qosFlowDescriptionsMay c d = true) := by
  cases h : c.link <;> cases d <;>
    simp [qosFlowDescriptionsShall, qosFlowDescriptionsMay, LinkCtx.remoteRelay, h]

end SmcComplete

namespace SmcReject

@[req "REQ-24554-10.3.15.2-001"]
def randShall (c : LinkCtx) (syncError : Bool) : Bool := syncError && (c.remoteRelay || c.endRelay)

@[req "REQ-24554-10.3.15.3-001"]
def autsShall (c : LinkCtx) (syncError : Bool) : Bool := syncError && (c.remoteRelay || c.endRelay)

end SmcReject

namespace Rekey

@[req "REQ-24554-10.3.16.2-001"]
def keyEstablishmentContainerShall (c : LinkCtx) : Bool := c.nonNullIntegrity && !c.remoteRelay

@[req "REQ-24554-10.3.16.3-001"]
def nonce1Shall (c : LinkCtx) : Bool := c.nonNullIntegrity

@[req "REQ-24554-10.3.16.4-001"]
def msbKnrpSessIdShall (c : LinkCtx) : Bool := c.nonNullIntegrity

@[req "REQ-24554-10.3.16.5-001"]
def reauthenticationShall (wantsNewKnrp : Bool) : Bool := wantsNewKnrp

@[req "REQ-24554-10.3.16.6-001" "REQ-24554-10.3.16.6-002" "REQ-24554-10.3.16.6-003"]
def userSecurityKeyIdShall (c : LinkCtx) : Bool :=
  (c.remoteRelay || c.endRelay) &&
  ((c.secMode == .userPlane && c.hasUpPruk) || (c.secMode == .controlPlane && c.hasCpPrukForRsc))

@[req "REQ-24554-10.3.16.7-001"]
def hplmnIdShall (c : LinkCtx) : Bool := c.hasUpPruk && c.prukNotNai

end Rekey

namespace RekeyResponse

@[req "REQ-24554-10.3.18.10-001"]
def hopLimitMay (multiHopU2u hopLimitChanged : Bool) : Bool := multiHopU2u && hopLimitChanged

end RekeyResponse

namespace IdentifierUpdate

@[req "REQ-24554-10.3.22.2-001" "REQ-24554-10.3.22.2-002"]
def endUeFailureCauseMay (c : LinkCtx) : Bool := c.role == .relayU2u && c.sourceRelay

@[req "REQ-24554-10.3.22.3-001" "REQ-24554-10.3.22.3-002"]
def sourceEndInfoMay (c : LinkCtx) : Bool := c.role == .targetEnd && c.relayTarget

@[req "REQ-24554-10.3.22.4-001" "REQ-24554-10.3.22.4-002"]
def targetEndInfoMay (c : LinkCtx) : Bool := c.role == .relayU2u && c.sourceRelay

@[req "REQ-24554-10.3.23.2-001"]
def keyEstablishmentContainerShall (providedByUpperLayers : Bool) : Bool := providedByUpperLayers

end IdentifierUpdate

namespace RelayUpdate

@[req "REQ-24554-10.3.28.2-001"]
def oldSourceIpShall (c : LinkCtx) (ipChanged : Bool) : Bool := c.ipUsed && ipChanged

@[req "REQ-24554-10.3.28.3-001"]
def newSourceIpShall (c : LinkCtx) (ipChanged : Bool) : Bool := c.ipUsed && ipChanged

@[req "REQ-24554-10.3.28.4-001"]
def oldSourceUserInfoShall (appIdChanged : Bool) : Bool := appIdChanged

@[req "REQ-24554-10.3.28.5-001"]
def newSourceUserInfoShall (appIdChanged : Bool) : Bool := appIdChanged

/-- Fields a target end UE echoes in the update accept. -/
@[req "REQ-24554-10.3.29.2-001" "REQ-24554-10.3.29.3-001"]
def echoIpShall (requestCarried : Bool) : Bool := requestCarried

@[req "REQ-24554-10.3.29.4-001" "REQ-24554-10.3.29.5-001"]
def echoUserInfoShall (requestCarried : Bool) : Bool := requestCarried

end RelayUpdate

namespace SecurityEstablishment

/-! Security establishment accept (10.3.36) and request (10.3.37). -/

@[req "REQ-24554-10.3.36.2-001"]
def ipAddressConfigShall (c : LinkCtx) : Bool := c.ipUsed

@[req "REQ-24554-10.3.36.3-001"]
def linkLocalIpv6Shall (c : LinkCtx) : Bool := c.ipUsed && c.noAddressAllocation

@[req "REQ-24554-10.3.36.4-001"]
def qosFlowDescriptionsShall (receivedFromSource : Bool) : Bool := receivedFromSource

@[req "REQ-24554-10.3.36.5-001"]
def qosRulesMay (receivedFromSource : Bool) : Bool := receivedFromSource

@[req "REQ-24554-10.3.36.6-001"]
def sourceMacShall (macNeeded : Bool) : Bool := macNeeded

@[req "REQ-24554-10.3.37.2-001"]
def msbKnrpSessIdShall (c : LinkCtx) : Bool := c.sigIntegrityWanted

@[req "REQ-24554-10.3.37.3-001"]
def ueIdentityShall (c : LinkCtx) : Bool :=
  (c.secMode == .controlPlane && !c.hasCpPrukForRsc) || (c.secMode == .userPlane && !c.hasUpPruk)

@[req "REQ-24554-10.3.37.4-001" "REQ-24554-10.3.37.4-002" "REQ-24554-10.3.37.4-003"]
def userSecurityKeyIdShall (c : LinkCtx) : Bool :=
  (c.secMode == .userPlane && c.hasUpPruk) || (c.secMode == .controlPlane && c.hasCpPrukForRsc)

@[req "REQ-24554-10.3.37.5-001"]
def hplmnIdShall (c : LinkCtx) : Bool := c.hasUpPruk && c.prukNotNai

@[req "REQ-24554-10.3.37.6-001"]
def micShall (c : LinkCtx) : Bool := c.hasDuik

/-- Identity and key identifier are exclusive under one security procedure. -/
theorem identity_xor_keyId (c : LinkCtx) (h : c.secMode = .userPlane) :
    ueIdentityShall c = !userSecurityKeyIdShall c := by
  cases hp : c.hasUpPruk <;> simp [ueIdentityShall, userSecurityKeyIdShall, h, hp]

end SecurityEstablishment

end FiveGLean.TS24554
