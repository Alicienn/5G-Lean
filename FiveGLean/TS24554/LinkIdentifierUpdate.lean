/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkModification

/-!
# TS 24.554 clause 7.2.4: the direct link identifier update procedure

Three messages (request, accept, acknowledge) move both ends to new layer-2 IDs. Until
the other side is seen using the new identifiers, the old ones stay in use.
-/

namespace FiveGLean.TS24554.Link

open IE (Cause)

structure LinkIds where
  initiatorL2 : Nat
  targetL2 : Nat
  deriving Repr, DecidableEq

inductive UpdateTrigger where
  | appIdChange | privacyTimer | staticAddress | hopLimitChange
  deriving Repr, DecidableEq

structure UpdateCtx where
  trigger : UpdateTrigger := .appIdChange
  linkWithAppId : Bool := true
  t5091Running : Bool := false
  peerRekeying : Bool := false
  multiHop : Bool := false
  ipUsed : Bool := false
  ipMustChange : Bool := false
  addressByInitiator : Bool := true
  layer2RemoteRelayLink : Bool := false
  targetIsL3U2uRelay : Bool := false
  hopLimitFromUpper : Bool := false
  deriving Repr, DecidableEq

/-- In a layer-2 UE-to-UE relay the end-to-end context keeps the old layer-2 IDs when the
link between the end UEs updates its identifiers. -/
@[req "REQ-24554-7.2.4.1-001"]
def endToEndContextFollows (layer2U2u : Bool) : Bool := !layer2U2u

@[req "REQ-24554-7.2.4.2-001" "REQ-24554-7.2.4.2-002" "REQ-24554-7.2.4.2-003"
  "REQ-24554-7.2.4.2-004"]
def updateTriggered (c : UpdateCtx) : Bool :=
  match c.trigger with
  | .appIdChange => c.linkWithAppId
  | .privacyTimer => true
  | .staticAddress | .hopLimitChange => c.multiHop

@[req "REQ-24554-7.2.4.2-005" "REQ-24554-7.2.4.2-006" "REQ-24554-7.2.4.2-007"
  "REQ-24554-7.2.4.2-008"]
def mayUpdate (c : UpdateCtx) : Bool :=
  updateTriggered c && !c.t5091Running && !c.peerRekeying

structure UpdateRequest where
  newAppId : Option (List UInt8) := none
  appId : Option (List UInt8) := none
  hopLimit : Option Nat := none
  newL2Id : Option Nat := none
  l2Id : Option Nat := none
  newMsbKnrp : Bool := true
  newIp : Option Nat := none
  ipNeeded : Bool := false
  targetIpList : Bool := false
  deriving Repr, DecidableEq

/-- The initiator allocates and sends its new address itself. -/
@[req "REQ-24554-7.2.4.2-014" "REQ-24554-7.2.4.2-015"]
def sendsNewIp (c : UpdateCtx) : Bool :=
  c.ipUsed && c.ipMustChange && c.addressByInitiator &&
  (c.targetIsL3U2uRelay || !c.layer2RemoteRelayLink)

@[req "REQ-24554-7.2.4.2-016"]
def asksForIp (c : UpdateCtx) : Bool :=
  c.ipUsed && c.targetIsL3U2uRelay && c.ipMustChange && !c.addressByInitiator

@[req "REQ-24554-7.2.4.2-017"]
def sendsTargetList (c : UpdateCtx) : Bool := c.ipUsed && c.ipMustChange && c.targetIsL3U2uRelay

@[req "REQ-24554-7.2.4.2-009" "REQ-24554-7.2.4.2-010" "REQ-24554-7.2.4.2-011"
  "REQ-24554-7.2.4.2-012"]
def appIdRequest (c : UpdateCtx) (newAppId : List UInt8) (hop newL2 ip : Nat) : UpdateRequest :=
  { newAppId := some newAppId,
    hopLimit := if c.multiHop && c.hopLimitFromUpper then some hop else none,
    newL2Id := some newL2,
    newIp := if sendsNewIp c then some ip else none,
    ipNeeded := asksForIp c, targetIpList := sendsTargetList c }

@[req "REQ-24554-7.2.4.2-018" "REQ-24554-7.2.4.2-019" "REQ-24554-7.2.4.2-021"
  "REQ-24554-7.2.4.2-022"]
def privacyRequest (c : UpdateCtx) (newAppId : Option (List UInt8)) (hop newL2 ip : Nat) :
    UpdateRequest :=
  { newAppId, newL2Id := some newL2,
    hopLimit := if c.multiHop && c.hopLimitFromUpper then some hop else none,
    newIp := if sendsNewIp c then some ip else none,
    ipNeeded := asksForIp c, targetIpList := sendsTargetList c }

@[req "REQ-24554-7.2.4.2-023" "REQ-24554-7.2.4.2-024" "REQ-24554-7.2.4.2-025"
  "REQ-24554-7.2.4.2-026"]
theorem privacyRequest_address_rules (c : UpdateCtx) (a : Option (List UInt8)) (h l i : Nat) :
    (privacyRequest c a h l i).newIp = (if sendsNewIp c then some i else none) ∧
    (privacyRequest c a h l i).ipNeeded = asksForIp c ∧
    (privacyRequest c a h l i).targetIpList = sendsTargetList c := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-7.2.4.2-027" "REQ-24554-7.2.4.2-028" "REQ-24554-7.2.4.2-029"
  "REQ-24554-7.2.4.2-030"]
def staticAddressRequest (appId : List UInt8) (hop : Option Nat) (l2 ip : Nat) : UpdateRequest :=
  { appId := some appId, hopLimit := hop, l2Id := some l2, newIp := some ip }

@[req "REQ-24554-7.2.4.2-032"]
theorem staticAddressRequest_new_ip (a : List UInt8) (h : Option Nat) (l i : Nat) :
    (staticAddressRequest a h l i).newIp = some i := rfl

@[req "REQ-24554-7.2.4.2-033" "REQ-24554-7.2.4.2-034" "REQ-24554-7.2.4.2-035"
  "REQ-24554-7.2.4.2-036"]
def hopLimitRequest (appId : List UInt8) (hop l2 : Nat) : UpdateRequest :=
  { appId := some appId, hopLimit := some hop, l2Id := some l2 }

/-- Each of the four requests carries a new MSB of the K_NRP-sess ID. -/
@[req "REQ-24554-7.2.4.2-013" "REQ-24554-7.2.4.2-020" "REQ-24554-7.2.4.2-031"
  "REQ-24554-7.2.4.2-037"]
theorem requests_new_key (c : UpdateCtx) (a : List UInt8) (na : Option (List UInt8))
    (oh : Option Nat) (h l i : Nat) :
    (appIdRequest c a h l i).newMsbKnrp = true ∧
    (privacyRequest c na h l i).newMsbKnrp = true ∧
    (staticAddressRequest a oh l i).newMsbKnrp = true ∧
    (hopLimitRequest a h l).newMsbKnrp = true := ⟨rfl, rfl, rfl, rfl⟩

/-- The request goes out with the old layer-2 ID, supervised by T5082, one at a time. -/
@[req "REQ-24554-7.2.4.2-038" "REQ-24554-7.2.4.2-039"]
def sendUpdate (s : Supervision) : Option Supervision :=
  if s.isRunning then none else some .start

/-! ## Acceptance (7.2.4.3) -/

structure UpdateAccept where
  targetNewL2 : Option Nat := none
  lsbKnrp : Bool := true
  echoMsbKnrp : Bool := true
  echoInitiatorL2 : Bool := true
  targetNewAppId : Option (List UInt8) := none
  initiatorNewIp : Option Nat := none
  initiatorNewAppId : Option (List UInt8) := none
  targetNewIp : Option Nat := none
  deriving Repr, DecidableEq

/-- What a relay does before accepting: a layer-3 relay starts the relay update
procedure, a multi-hop one updates its MANET routes. -/
@[req "REQ-24554-7.2.4.3-001" "REQ-24554-7.2.4.3-002"]
def relayPreparation (isL3Relay multiHop : Bool) : List String :=
  (if isL3Relay && !multiHop then ["relay update"] else []) ++
  (if isL3Relay && multiHop then ["manet update"] else [])

@[req "REQ-24554-7.2.4.3-003" "REQ-24554-7.2.4.3-004" "REQ-24554-7.2.4.3-005"
  "REQ-24554-7.2.4.3-006"]
def acceptUpdate (c : UpdateCtx) (r : UpdateRequest) (targetL2 : Nat)
    (targetAppId : Option (List UInt8)) (targetIp : Option Nat) (allocatedInitiatorIp : Nat) :
    UpdateAccept :=
  { targetNewL2 := some targetL2
    targetNewAppId := if c.targetIsL3U2uRelay || c.multiHop then none else targetAppId
    initiatorNewIp :=
      if c.ipUsed then if r.ipNeeded then some allocatedInitiatorIp else r.newIp else none
    initiatorNewAppId := r.newAppId
    targetNewIp :=
      if c.ipUsed && !c.layer2RemoteRelayLink && !c.multiHop then targetIp else none }

@[req "REQ-24554-7.2.4.3-007" "REQ-24554-7.2.4.3-012" "REQ-24554-7.2.4.3-013"
  "REQ-24554-7.2.4.3-014"]
theorem acceptUpdate_key_material (c : UpdateCtx) (r : UpdateRequest) (t : Nat)
    (a : Option (List UInt8)) (ip : Option Nat) (k : Nat) :
    (acceptUpdate c r t a ip k).targetNewL2 = some t ∧
    (acceptUpdate c r t a ip k).lsbKnrp = true ∧ (acceptUpdate c r t a ip k).echoMsbKnrp = true ∧
    (acceptUpdate c r t a ip k).echoInitiatorL2 = true := ⟨rfl, rfl, rfl, rfl⟩

/-- The initiator's identifiers are echoed; a relay or a multi-hop link sends no new
application layer ID of its own. -/
@[req "REQ-24554-7.2.4.3-008" "REQ-24554-7.2.4.3-010" "REQ-24554-7.2.4.3-015"
  "REQ-24554-7.2.4.3-017"]
theorem acceptUpdate_echoes (c : UpdateCtx) (r : UpdateRequest) (t : Nat)
    (a : Option (List UInt8)) (ip : Option Nat) (k : Nat) :
    (acceptUpdate c r t a ip k).initiatorNewAppId = r.newAppId ∧
    (acceptUpdate c r t a ip k).echoInitiatorL2 = true ∧
    (c.targetIsL3U2uRelay = true ∨ c.multiHop = true →
      (acceptUpdate c r t a ip k).targetNewAppId = none) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  cases h with
  | inl h => simp [acceptUpdate, h]
  | inr h => simp [acceptUpdate, h]

/-- The initiator's address is the requested one, or a fresh one when it asked for it; the
target's new address is left out on layer-2 relay and multi-hop links. -/
@[req "REQ-24554-7.2.4.3-009" "REQ-24554-7.2.4.3-011" "REQ-24554-7.2.4.3-016"]
theorem acceptUpdate_address_echo (c : UpdateCtx) (r : UpdateRequest) (t : Nat)
    (a : Option (List UInt8)) (ip : Option Nat) (k : Nat) :
    (c.ipUsed = true → (acceptUpdate c r t a ip k).initiatorNewIp =
      if r.ipNeeded then some k else r.newIp) ∧
    (c.layer2RemoteRelayLink = true ∨ c.multiHop = true →
      (acceptUpdate c r t a ip k).targetNewIp = none) := by
  refine ⟨fun h => by simp [acceptUpdate, h], fun h => ?_⟩
  cases h with
  | inl h => simp [acceptUpdate, h]
  | inr h => simp [acceptUpdate, h]

@[req "REQ-24554-7.2.4.3-018" "REQ-24554-7.2.4.3-019"]
def sendUpdateAccept (s : Supervision) : Option Supervision :=
  if s.isRunning then none else some .start

/-- The layer-2 IDs each side sends and receives on. -/
structure Endpoint where
  old : LinkIds
  new : LinkIds
  sendNew : Bool := false
  acceptOld : Bool := true
  deriving Repr, DecidableEq

def Endpoint.sendIds (e : Endpoint) : LinkIds := if e.sendNew then e.new else e.old

/-- Before the acknowledgement the target keeps sending and receiving with the old IDs. -/
@[req "REQ-24554-7.2.4.3-020" "REQ-24554-7.2.4.3-021"]
def targetWaiting (old new : LinkIds) : Endpoint := { old, new, sendNew := false }

theorem targetWaiting_uses_old (o n : LinkIds) : (targetWaiting o n).sendIds = o := rfl

/-! ## Acknowledgement and completion (7.2.4.4, 7.2.4.5) -/

structure UpdateAck where
  targetNewL2 : Option Nat
  lsbKnrp : Bool := true
  targetNewAppId : Option (List UInt8)
  targetNewIp : Option Nat
  initiatorNewIp : Option Nat
  deriving Repr, DecidableEq

/-- The initiator saves its new address, stops T5082 and acknowledges. -/
@[req "REQ-24554-7.2.4.4-001" "REQ-24554-7.2.4.4-002" "REQ-24554-7.2.4.4-003"
  "REQ-24554-7.2.4.4-004"]
def onUpdateAccept (a : UpdateAccept) : Supervision × UpdateAck :=
  (.idle, { targetNewL2 := a.targetNewL2, targetNewAppId := a.targetNewAppId,
            targetNewIp := a.targetNewIp, initiatorNewIp := a.initiatorNewIp })

@[req "REQ-24554-7.2.4.4-005" "REQ-24554-7.2.4.4-006"]
theorem ack_echoes_addresses (a : UpdateAccept) :
    (onUpdateAccept a).2.targetNewIp = a.targetNewIp ∧
    (onUpdateAccept a).2.initiatorNewIp = a.initiatorNewIp := ⟨rfl, rfl⟩

/-- After the acknowledgement the initiator switches to the new IDs, restarts T5090 if the
application requires privacy, and keeps receiving on the old ones. -/
@[req "REQ-24554-7.2.4.4-007" "REQ-24554-7.2.4.4-008" "REQ-24554-7.2.4.4-009"
  "REQ-24554-7.2.4.4-010"]
def initiatorAfterAck (old new : LinkIds) (privacy : Bool) : Endpoint × Bool :=
  ({ old, new, sendNew := true, acceptOld := true }, privacy)

@[req "REQ-24554-7.2.4.5-001" "REQ-24554-7.2.4.5-002"]
def targetAfterAck (e : Endpoint) (privacy : Bool) : Endpoint × Supervision × Bool :=
  ({ e with sendNew := true }, .idle, privacy)

theorem targetAfterAck_uses_new (e : Endpoint) (p : Bool) :
    (targetAfterAck e p).1.sendIds = e.new := rfl

/-- Traffic on the new IDs ends the use of the old ones. -/
def onNewTraffic (e : Endpoint) : Endpoint := { e with acceptOld := false }

/-! ## Rejection (7.2.4.6) -/

@[req "REQ-24554-7.2.4.6-001" "REQ-24554-7.2.4.6-002" "REQ-24554-7.2.4.6-003"]
def updateRejectCause (l2InUseByOtherUser endUeReportsUnknown otherFailure : Bool) :
    Option Cause :=
  if l2InUseByOtherUser then some .layer2IdConflict
  else if endUeReportsUnknown then some .unknownTarget
  else if otherFailure then some .protocolErrorUnspecified
  else none

@[req "REQ-24554-7.2.4.6-004"]
def onUpdateReject (s : Supervision) : Supervision := s.stop

/-! ## Abnormal cases (7.2.4.7) -/

@[req "REQ-24554-7.2.4.7.1-001" "REQ-24554-7.2.4.7.1-002"]
def onT5082 (max : Nat) (s : Supervision) : Supervision := s.expire max

inductive UpdateCollision where
  | updateRequest | rekeyingRequest | releaseRequest
  deriving Repr, DecidableEq

/-- Another update request aborts the own one; a re-keying request is ignored; a release
aborts and proceeds. -/
@[req "REQ-24554-7.2.4.7.1-003" "REQ-24554-7.2.4.7.1-004" "REQ-24554-7.2.4.7.1-005"]
def onUpdateCollision (s : Supervision) : UpdateCollision → Supervision
  | .rekeyingRequest => s
  | _ => s.stop

theorem rekeying_ignored (s : Supervision) : onUpdateCollision s .rekeyingRequest = s := rfl

/-- A duplicate accept before new-ID traffic is answered again with the old IDs; if the
target never switches, the initiator gives up after longer than T5083 and may release. -/
@[req "REQ-24554-7.2.4.7.1-006"]
def resendAck (e : Endpoint) : Bool := e.acceptOld

@[req "REQ-24554-7.2.4.7.1-007"]
def abortStaleUpdate (waited t5083 limit : Nat) (release : Bool) : Bool × Bool :=
  let abort := decide (t5083 < limit ∧ limit ≤ waited)
  (abort, release && abort)

@[req "REQ-24554-7.2.4.7.2-001" "REQ-24554-7.2.4.7.2-002"]
def onT5083 (max : Nat) (s : Supervision) : Supervision := s.expire max

/-- A new request while T5083 runs aborts the ongoing procedure and is handled; a release
request aborts it and proceeds with the release. -/
@[req "REQ-24554-7.2.4.7.2-003" "REQ-24554-7.2.4.7.2-004" "REQ-24554-7.2.4.7.2-005"]
def onTargetCollision (s : Supervision) (releaseRequested : Bool) : Supervision × String :=
  (s.stop, if releaseRequested then "release" else "handle new request")

end FiveGLean.TS24554.Link
