/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkModification

/-!
# TS 24.554 clause 7.2.6: releasing a direct link

Causes and triggers of the release, the request and accept, the local release, and
retransmission under T5087.
-/

namespace FiveGLean.TS24554.Link

open IE (Cause)

/-! ## General (7.2.6.1) -/

/-- What the lower layers may report about a link. -/
inductive LowerLayerIndication where
  | radioLinkFailure | pc5RrcRelease
  /-- A request to release the link (TS 38.331). -/
  | releaseRequest
  deriving Repr, DecidableEq

inductive LossReaction where
  | localRelease | releaseProcedure | ignore
  deriving Repr, DecidableEq

/-- A radio link failure or a PC5-RRC release releases the link locally, and the K_NRP ID may be
deleted later; a layer-2 relay or remote UE answers a release request of the lower layer with the
release procedure. -/
@[req "REQ-24554-7.2.6.1-001" "REQ-24554-7.2.6.1-002"]
def onLowerLayer (layer2RelayPair : Bool) : LowerLayerIndication → LossReaction
  | .radioLinkFailure | .pc5RrcRelease => .localRelease
  | .releaseRequest => if layer2RelayPair then .releaseProcedure else .ignore

theorem radio_loss_releases_locally (l2 : Bool) :
    onLowerLayer l2 .radioLinkFailure = .localRelease := rfl

/-- A layer-3 relay reports the remote UE, also through intermediate relays. -/
@[req "REQ-24554-7.2.6.1-003" "REQ-24554-7.2.6.1-004"]
def remoteUeReportOnRelease (layer3Relay servedRemote : Bool) : Bool := layer3Relay && servedRemote

/-! ## Initiation (7.2.6.2) -/

/-- Why a UE releases a link. -/
inductive ReleaseTrigger where
  | upperLayers | unresponsivePeer | linkLimit | t5084Expiry
  /-- The authorisation of the relay or remote UE role was revoked. -/
  | serviceLost
  | reactivationRequested
  /-- The PDU session of the relayed traffic was released. -/
  | pduSessionUnavailable
  /-- The relay is outside the LADN service area of that PDU session. -/
  | ladnOutOfArea
  /-- A remote UE with N3IWF support in 5GMM-IDLE mode. -/
  | n3iwfIdle
  /-- The relay prioritises its own emergency services. -/
  | ownEmergency
  | noLongerNeeded | notAllowed | congestion | peerReleased | duplicateMac
  deriving Repr, DecidableEq

structure ReleaseCtx where
  linkExists : Bool := true
  relayL3 : Bool := false
  remoteOnPduSession : Bool := false
  deriving Repr, DecidableEq

inductive Strength where
  | shall | should | may
  deriving Repr, DecidableEq

/-- How strongly each trigger calls for the release. -/
@[req "REQ-24554-7.2.6.2-001" "REQ-24554-7.2.6.2-002" "REQ-24554-7.2.6.2-003"
  "REQ-24554-7.2.6.2-004"]
def releaseStrength (c : ReleaseCtx) : ReleaseTrigger → Strength
  | .upperLayers | .duplicateMac => .shall
  | .unresponsivePeer | .linkLimit | .t5084Expiry => .may
  | .serviceLost | .pduSessionUnavailable => .should
  | .reactivationRequested | .n3iwfIdle => .may
  | .ladnOutOfArea => if c.relayL3 && c.remoteOnPduSession then .should else .may
  | .ownEmergency => .shall
  | .noLongerNeeded | .notAllowed | .congestion => .shall
  | .peerReleased => .may

@[req "REQ-24554-7.2.6.2-005" "REQ-24554-7.2.6.2-009" "REQ-24554-7.2.6.2-012"]
theorem revoked_or_session_lost_should (c : ReleaseCtx) :
    releaseStrength c .serviceLost = .should ∧
    releaseStrength c .pduSessionUnavailable = .should := ⟨rfl, rfl⟩

@[req "REQ-24554-7.2.6.2-006" "REQ-24554-7.2.6.2-008"]
theorem reactivation_or_idle_may (c : ReleaseCtx) :
    releaseStrength c .reactivationRequested = .may ∧ releaseStrength c .n3iwfIdle = .may :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-7.2.6.2-007"]
theorem ladn_should (c : ReleaseCtx) (h : c.relayL3 = true) (r : c.remoteOnPduSession = true) :
    releaseStrength c .ladnOutOfArea = .should := by simp [releaseStrength, h, r]

/-- A relay releasing because its authorisation was revoked, or for its own emergency services,
also releases the PDU session of the relayed traffic. -/
@[req "REQ-24554-7.2.6.2-010" "REQ-24554-7.2.6.2-011"]
def releasesPduSession (relayL3 : Bool) (t : ReleaseTrigger) : Bool :=
  relayL3 && (t == .serviceLost || t == .ownEmergency)

/-- A relay (or layer-2 end UE) whose link to one end UE is gone may release the links whose PC5
QoS flows only serve communication with that UE. Each link is a peer with the end UEs its flows
serve. -/
@[req "REQ-24554-7.2.6.2-013" "REQ-24554-7.2.6.2-014" "REQ-24554-7.2.6.2-015"]
def linksToReleaseWithPeer (links : List (Nat × List Nat)) (releasedEnd : Nat) : List Nat :=
  (links.filter fun l => !l.2.isEmpty && l.2.all (· == releasedEnd)).map (·.1)

/-- A link that also serves another end UE is kept. -/
theorem shared_link_kept (p e other : Nat) (h : other ≠ e) :
    linksToReleaseWithPeer [(p, [e, other])] e = [] := by
  simp [linksToReleaseWithPeer, h]

/-- The cause of the release request. -/
@[req "REQ-24554-7.2.6.2-016" "REQ-24554-7.2.6.2-017" "REQ-24554-7.2.6.2-018"
  "REQ-24554-7.2.6.2-025"]
def releaseCause : ReleaseTrigger → Cause
  | .duplicateMac => .macNotUnique
  | .congestion => .congestion
  | .noLongerNeeded | .upperLayers => .noLongerNeeded
  | .notAllowed | .serviceLost | .ownEmergency => .notAllowed
  | .peerReleased => .endUeFailure
  | .unresponsivePeer => .connectionNotAvailable
  | .linkLimit => .lackOfResources
  | _ => .protocolErrorUnspecified

@[req "REQ-24554-7.2.6.2-019" "REQ-24554-7.2.6.2-022" "REQ-24554-7.2.6.2-024"
  "REQ-24554-7.2.6.2-026"]
theorem releaseCause_congestion_notAllowed :
    releaseCause .congestion = .congestion ∧ releaseCause .notAllowed = .notAllowed := ⟨rfl, rfl⟩

/-- A relay that releases because the peer end UE left says so and may give its cause. -/
@[req "REQ-24554-7.2.6.2-027" "REQ-24554-7.2.6.2-028"]
def relayReleaseCause (peerCause : Cause) : Cause × Option Cause :=
  (.endUeFailure, some peerCause)

structure ReleaseRequest where
  cause : Cause
  backOff : Option Nat := none
  endUeReleaseCause : Option Cause := none
  newMsbKnrpId : BitVec 16
  deriving Repr, DecidableEq

/-- A back-off timer may accompany congestion; a UE whose mobility management back-off
runs accepts no relay establishment request. -/
@[req "REQ-24554-7.2.6.2-020" "REQ-24554-7.2.6.2-023"]
def backOffAllowed (c : Cause) : Bool := c == .congestion

@[req "REQ-24554-7.2.6.2-021"]
def acceptsRelayRequest (mmBackOffRunning : Bool) : Bool := !mmBackOffRunning

/-- The request carries the new 2 most significant octets of the K_NRP ID, T5090 stops and T5087 starts. -/
@[req "REQ-24554-7.2.6.2-029" "REQ-24554-7.2.6.2-030" "REQ-24554-7.2.6.2-031"]
def sendRelease (c : Cause) (msb : BitVec 16) (backOff : Option Nat) :
    ReleaseRequest × Supervision :=
  ({ cause := c, backOff := if backOffAllowed c then backOff else none, newMsbKnrpId := msb },
   .start)

/-! ## Acceptance and completion (7.2.6.3, 7.2.6.4) -/

structure LinkState where
  timersRunning : List Nat := []
  contextPresent : Bool := true
  lowerLayerInformed : Bool := false
  deriving Repr, DecidableEq

/-- The link is released: lower layers are informed and the context is deleted after an
implementation-specific time. -/
def release (_ : LinkState) : LinkState :=
  { timersRunning := [], contextPresent := false, lowerLayerInformed := true }

structure ReleaseAccept where
  newLsbKnrpId : BitVec 16
  deriving Repr, DecidableEq

/-- The target stops the timers, starts T5088 for a congestion back-off, answers, then
releases. -/
@[req "REQ-24554-7.2.6.3-001" "REQ-24554-7.2.6.3-002" "REQ-24554-7.2.6.3-003"
  "REQ-24554-7.2.6.3-004"]
def onReleaseRequest (l : LinkState) (r : ReleaseRequest) (lsb : BitVec 16) :
    LinkState × Option Nat × ReleaseAccept :=
  (release l, if r.cause == .congestion then r.backOff else none, ⟨lsb⟩)

@[req "REQ-24554-7.2.6.3-005" "REQ-24554-7.2.6.3-006" "REQ-24554-7.2.6.3-007"]
theorem onReleaseRequest_releases (l : LinkState) (r : ReleaseRequest) (b : BitVec 16) :
    (onReleaseRequest l r b).1.contextPresent = false ∧
    (onReleaseRequest l r b).1.timersRunning = [] ∧
    (onReleaseRequest l r b).1.lowerLayerInformed = true := by
  simp [onReleaseRequest, release]

/-- The 32-bit K_NRP ID of the release: the 2 most significant octets from the initiator
and the 2 least significant octets from the target (coding in 11.3.16 and 11.3.17). -/
def releaseKnrpId (msb lsb : BitVec 16) : BitVec 32 := msb ++ lsb

@[req "REQ-24554-7.2.6.3-008" "REQ-24554-7.2.6.3-009" "REQ-24554-7.2.6.3-010"
  "REQ-24554-7.2.6.4-004"]
theorem releaseKnrpId_parts (m l : BitVec 16) :
    (releaseKnrpId m l).extractLsb' 16 16 = m ∧ (releaseKnrpId m l).extractLsb' 0 16 = l := by
  unfold releaseKnrpId
  constructor <;> bv_decide

/-- A relay that keeps the link to the other end UE may remove the released flows. -/
@[req "REQ-24554-7.2.6.3-011" "REQ-24554-7.2.6.3-012" "REQ-24554-7.2.6.3-013"]
def removeFlowsOnPeerLink (relay keepLink sourceLinkReleased : Bool) : Bool :=
  relay && keepLink && sourceLinkReleased

@[req "REQ-24554-7.2.6.4-001" "REQ-24554-7.2.6.4-002" "REQ-24554-7.2.6.4-003"]
def onReleaseAccept (l : LinkState) : LinkState × Supervision := (release l, .idle)

@[req "REQ-24554-7.2.6.4-005" "REQ-24554-7.2.6.4-006"]
def newReleaseKnrpId (msb lsb : BitVec 16) : BitVec 32 := releaseKnrpId msb lsb

/-! ## Abnormal cases (7.2.6.5) -/

/-- On T5087 expiry, unreachability or lack of resources releases locally; other causes
retransmit until the maximum, then release locally. -/
@[req "REQ-24554-7.2.6.5.1-001" "REQ-24554-7.2.6.5.1-003" "REQ-24554-7.2.6.5.1-004"]
def onT5087 (max : Nat) (l : LinkState) (s : Supervision) (c : Cause) :
    LinkState × Supervision :=
  if c == .connectionNotAvailable || c == .lackOfResources then (release l, .idle)
  else match s.expire max with
    | .aborted => (release l, .aborted)
    | s' => (l, s')

/-- After the local release nothing is sent or received on the link. -/
def mayUseLink (l : LinkState) : Bool := l.contextPresent

@[req "REQ-24554-7.2.6.5.1-002" "REQ-24554-7.2.6.5.1-005"]
theorem released_link_unused (l : LinkState) : mayUseLink (release l) = false := rfl

end FiveGLean.TS24554.Link
