/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clause 10.2: which PC5 discovery messages carry which IE

Each rule is a Boolean function of the discovery message kind and of the
circumstances named by the specification.
-/

namespace FiveGLean.TS24554

/-- The twenty-four PROSE PC5 DISCOVERY message contents (tables 10.2.1.1 to 10.2.1.24). -/
inductive DiscKind where
  | openAnnouncement | restrictedAnnouncement | restrictedSolicitation | restrictedResponse
  | groupAnnouncement | groupSolicitation | groupResponse
  | u2nAnnouncement | u2nSolicitation | u2nResponse | relayAdditionalInfo
  | u2uAnnouncement | u2uSolicitation | u2uResponse
  | mhU2nAnnouncement | mhU2nAdditionalInfo | mhU2nSolicitation | mhU2nResponse
  | mhU2uAnnouncementIp | mhU2uSolicitationIp | mhU2uResponseIp
  | mhU2uAnnouncementEth | mhU2uSolicitationEth | mhU2uResponseEth
  deriving Repr, DecidableEq

namespace Disc

open DiscKind

/-- The relay TAI IE is optional in the relay discovery additional information message
(for discoveree UEs that support the N3IWF discovery procedure). -/
@[req "REQ-24554-10.2.2-001"]
def relayTaiMay (k : DiscKind) (n3iwfDiscovery : Bool) : Bool :=
  k == relayAdditionalInfo && n3iwfDiscovery

/-- The NCGI IE is mandatory in the UE-to-network relay announcement and response. -/
@[req "REQ-24554-10.2.3-001" "REQ-24554-10.2.3-002" "REQ-24554-10.2.3-003"]
def ncgiShall (k : DiscKind) : Bool := k == u2nAnnouncement || k == u2nResponse

/-- A layer-3 relay UE may add the NCGI to the additional information message. -/
@[req "REQ-24554-10.2.3-004"]
def ncgiMay (k : DiscKind) (actsAsL3Relay : Bool) : Bool :=
  k == relayAdditionalInfo && actsAsL3Relay

@[req "REQ-24554-10.2.4-001"]
def targetUserInfoShall (k : DiscKind) (targetMemberNamed : Bool) : Bool :=
  k == groupSolicitation && targetMemberNamed

/-- Messages in which the metadata IE may be included. -/
@[req "REQ-24554-10.2.5-001" "REQ-24554-10.2.5-002" "REQ-24554-10.2.5-003"
  "REQ-24554-10.2.5-004"]
def metadataMayDirect (k : DiscKind) : Bool :=
  k == openAnnouncement || k == restrictedAnnouncement || k == restrictedResponse

@[req "REQ-24554-10.2.5-005" "REQ-24554-10.2.5-006"]
def metadataMayGroup (k : DiscKind) : Bool := k == groupAnnouncement || k == groupResponse

def metadataMay (k : DiscKind) : Bool := metadataMayDirect k || metadataMayGroup k

@[req "REQ-24554-10.2.6-001" "REQ-24554-10.2.6-002" "REQ-24554-10.2.6-003"]
def rrcContainerShallU2n (k : DiscKind) : Bool := k == u2nAnnouncement || k == u2nResponse

@[req "REQ-24554-10.2.6-004" "REQ-24554-10.2.6-005"]
def rrcContainerShallMultiHop (k : DiscKind) : Bool :=
  k == mhU2nAnnouncement || k == mhU2nResponse

def rrcContainerShall (k : DiscKind) : Bool :=
  rrcContainerShallU2n k || rrcContainerShallMultiHop k

@[req "REQ-24554-10.2.7-001" "REQ-24554-10.2.7-002"]
def targetDiscovereeShall (k : DiscKind) (givenByApplication : Bool) : Bool :=
  (k == u2nSolicitation || k == mhU2uSolicitationEth) && givenByApplication

/-- UE-to-UE relay UE info: mandatory when the relay sends the message. -/
@[req "REQ-24554-10.2.9-001" "REQ-24554-10.2.9-003"]
def u2uRelayInfoShall (k : DiscKind) (sentByRelay relayAnnounces : Bool) : Bool :=
  ((k == u2uSolicitation || k == u2uResponse) && sentByRelay) ||
  (k == u2uAnnouncement && sentByRelay && relayAnnounces)

/-- A source end UE may include it when it has it. -/
@[req "REQ-24554-10.2.9-002"]
def u2uRelayInfoMay (k : DiscKind) (sentBySourceEnd available : Bool) : Bool :=
  k == u2uSolicitation && sentBySourceEnd && available

@[req "REQ-24554-10.2.10-001" "REQ-24554-10.2.10-002"]
def statusIndicatorShall (k : DiscKind) (sentByRelay relayAnnounces : Bool) : Bool :=
  u2uRelayInfoShall k sentByRelay relayAnnounces

/-- "It is prohibited to broadcast the user info" must be carried when an end UE forbids it
(model A). -/
@[req "REQ-24554-10.2.11-001" "REQ-24554-10.2.11-002"]
def announceProhibitedShall (k : DiscKind) (forbidsBroadcast modelA : Bool) : Bool :=
  (k == u2uSolicitation || k == u2uResponse) && forbidsBroadcast && modelA

@[req "REQ-24554-10.2.11-003"]
def discovereeUserInfoShall (k : DiscKind) (discovereeNamed : Bool) : Bool :=
  k == restrictedSolicitation && discovereeNamed

/-- NID: in SNPN, whenever NCGI or relay TAI is carried in an additional information
message. -/
@[req "REQ-24554-10.2.12-001"]
def nidShall (k : DiscKind) (snpn ncgiPresent taiPresent : Bool) : Bool :=
  (k == relayAdditionalInfo || k == mhU2nAdditionalInfo) && snpn && (ncgiPresent || taiPresent)

@[req "REQ-24554-10.2.21-001"]
def accumulatedQosMay (actsAsRelayOrIntermediate : Bool) : Bool := actsAsRelayOrIntermediate

/-- The NCGI requirement is independent of the NID requirement: a message that has to
carry the NCGI in an SNPN relay announcement also needs the NID only in the additional
information message. -/
theorem nidShall_only_additional (k : DiscKind) (a b c : Bool) (h : nidShall k a b c = true) :
    k = relayAdditionalInfo ∨ k = mhU2nAdditionalInfo := by
  cases k <;> simp [nidShall] at h ⊢

theorem rrcContainer_in_announcements (k : DiscKind) (h : rrcContainerShall k = true) :
    k = u2nAnnouncement ∨ k = u2nResponse ∨ k = mhU2nAnnouncement ∨ k = mhU2nResponse := by
  cases k <;> simp [rrcContainerShall, rrcContainerShallU2n, rrcContainerShallMultiHop] at h ⊢

end Disc

end FiveGLean.TS24554
