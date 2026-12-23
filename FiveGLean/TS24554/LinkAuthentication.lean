/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkModification

/-!
# TS 24.554 clauses 7.2.12 to 7.2.14: authentication, relay update and identification
-/

namespace FiveGLean.TS24554.Link

open IE (Cause)

/-! ## Authentication (7.2.12) -/

structure AuthCtx where
  targetInfoMatches : Bool := true
  targetInfoAbsent : Bool := false
  interestedInService : Bool := true
  knrpIdIncluded : Bool := false
  hasKnrpForId : Bool := false
  wantsNewKnrp : Bool := false
  rekeyWithReauth : Bool := false
  /-- The link is to get non-null signalling integrity protection. -/
  nonNullIntegrity : Bool := true
  deriving Repr, DecidableEq

/-- For non-null integrity protection: the request is addressed to this UE and no usable
KNRP exists, or the peer asked for re-authentication. -/
@[req "REQ-24554-7.2.12.2-001" "REQ-24554-7.2.12.2-002" "REQ-24554-7.2.12.2-003"
  "REQ-24554-7.2.12.2-004"]
def mayAuthenticate (c : AuthCtx) : Bool :=
  c.nonNullIntegrity && (c.rekeyWithReauth ||
    ((c.targetInfoMatches || (c.targetInfoAbsent && c.interestedInService)) &&
      (!c.knrpIdIncluded || !c.hasKnrpForId || c.wantsNewKnrp)))

@[req "REQ-24554-7.2.12.2-005"]
theorem reauth_allows (c : AuthCtx) (h : c.rekeyWithReauth = true)
    (n : c.nonNullIntegrity = true) : mayAuthenticate c = true := by
  simp [mayAuthenticate, h, n]

structure AuthRequest where
  keyContainer : Bool := true
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

/-- The request carries the key material, uses a self-assigned source ID towards the
establishment request's source ID, and is supervised by T5092, one at a time. -/
@[req "REQ-24554-7.2.12.2-006" "REQ-24554-7.2.12.2-007" "REQ-24554-7.2.12.2-008"
  "REQ-24554-7.2.12.2-009"]
def sendAuthRequest (s : Supervision) (ownL2 peerSourceL2 : Nat) :
    Option (AuthRequest × Supervision) :=
  if s.isRunning then none
  else some ({ sourceL2 := ownL2, destinationL2 := peerSourceL2 }, .start)

@[req "REQ-24554-7.2.12.2-010" "REQ-24554-7.2.12.2-011"]
theorem sendAuthRequest_once (s : Supervision) (a b : Nat) (h : s.isRunning = true) :
    sendAuthRequest s a b = none := by simp [sendAuthRequest, h]

inductive AuthAnswer where
  | response
  | reject (cause : Cause)
  deriving Repr, DecidableEq

/-- A newly assigned layer-2 ID of the initiating UE replaces the old one. -/
@[req "REQ-24554-7.2.12.3-001"]
def adoptPeerL2 (old : Nat) (new : Option Nat) : Nat := new.getD old

/-- The target answers while it has room for links, and otherwise rejects with cause #5; a
request it cannot accept is rejected with cause #6. -/
@[req "REQ-24554-7.2.12.3-002" "REQ-24554-7.2.12.3-003" "REQ-24554-7.2.12.5-001"
  "REQ-24554-7.2.12.5-002"]
def answerAuth (links maxLinks : Nat) (acceptable : Bool) : AuthAnswer :=
  if maxLinks ≤ links then .reject .lackOfResources
  else if acceptable then .response else .reject .authenticationFailure

@[req "REQ-24554-7.2.12.5-003"]
theorem full_target_rejects (n m : Nat) (a : Bool) (h : m ≤ n) :
    answerAuth n m a = .reject .lackOfResources := by simp [answerAuth, h]

structure AuthResponse where
  keyContainer : Bool := true
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

/-- The response carries the key material and goes back to the initiating UE. -/
@[req "REQ-24554-7.2.12.3-004" "REQ-24554-7.2.12.3-005"]
def buildAuthResponse (ownL2 initiatorL2 : Nat) : AuthResponse :=
  { sourceL2 := ownL2, destinationL2 := initiatorL2 }

@[req "REQ-24554-7.2.12.4-001"]
def onAuthResponse (acceptable : Bool) : Supervision × Bool :=
  (.idle, acceptable)

/-- The reject goes to the lower layers with both layer-2 IDs. -/
@[req "REQ-24554-7.2.12.5-004"]
structure AuthRejectTransmission where
  cause : Cause
  initiatingL2Id : Nat
  targetL2Id : Nat

/-- A rejection aborts the triggering procedure; the target does so only for an
establishment that named it. -/
@[req "REQ-24554-7.2.12.5-005"]
def targetAbortsTrigger (establishment targetNamed : Bool) : Bool := establishment && targetNamed

@[req "REQ-24554-7.2.12.5-006"]
def onAuthReject : Supervision × Bool := (.idle, true)

structure AuthFailure where
  keyContainer : Bool
  deriving Repr, DecidableEq

/-- A response that cannot be accepted stops T5092 and sends a failure, which aborts the
triggering procedure at both ends. -/
@[req "REQ-24554-7.2.12.6-001" "REQ-24554-7.2.12.6-002" "REQ-24554-7.2.12.6-003"
  "REQ-24554-7.2.12.6-004"]
def failAuth (fromUpperLayers : Bool) : AuthFailure × Supervision := (⟨fromUpperLayers⟩, .idle)

@[req "REQ-24554-7.2.12.6-005"]
def onAuthFailure : String × String := ("abort triggering procedure", "authentication failed")

@[req "REQ-24554-7.2.12.7.1-001" "REQ-24554-7.2.12.7.1-002"]
def onT5092 (max : Nat) (s : Supervision) : Supervision := s.expire max

/-- The link is no longer needed: the procedure and the one that triggered it are aborted. -/
@[req "REQ-24554-7.2.12.7.1-003"]
def onLinkNoLongerNeeded : Supervision × Bool := (.idle, true)

@[req "REQ-24554-7.2.12.7.1-004"]
def onReleaseDuringAuth (_timers : List Nat) : List Nat × Supervision := ([], .idle)

/-! ## UE-to-UE relay update (7.2.13) -/

structure EndUeIdentity where
  ip : Option Nat := none
  appId : Option (List UInt8) := none
  deriving Repr, DecidableEq

structure RelayUpdateRequest where
  newL2 : Nat
  newMsbSessId : Bool := true
  oldIp : Option Nat
  oldAppId : Option (List UInt8)
  newAppId : Option (List UInt8)
  newIp : Option Nat
  deriving Repr, DecidableEq

/-- The relay propagates the source end UE's identifier update to the target end UE. -/
@[req "REQ-24554-7.2.13.2-001" "REQ-24554-7.2.13.2-002" "REQ-24554-7.2.13.2-003"
  "REQ-24554-7.2.13.2-004"]
def buildRelayUpdate (ownNewL2 : Nat) (old new : EndUeIdentity) : RelayUpdateRequest :=
  { newL2 := ownNewL2,
    oldIp := if new.ip.isSome then old.ip else none,
    oldAppId := if new.appId.isSome then old.appId else none,
    newAppId := new.appId, newIp := new.ip }

@[req "REQ-24554-7.2.13.2-005" "REQ-24554-7.2.13.2-006" "REQ-24554-7.2.13.2-007"
  "REQ-24554-7.2.13.2-008"]
theorem relayUpdate_old_with_new (l : Nat) (o n : EndUeIdentity) :
    (buildRelayUpdate l o n).oldIp = (if n.ip.isSome then o.ip else none) ∧
    (buildRelayUpdate l o n).oldAppId = (if n.appId.isSome then o.appId else none) ∧
    (buildRelayUpdate l o n).newAppId = n.appId ∧
    (buildRelayUpdate l o n).newIp = n.ip := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24554-7.2.13.2-009" "REQ-24554-7.2.13.2-010"]
def sendRelayUpdate (s : Supervision) : Option Supervision :=
  if s.isRunning then none else some .start

structure RelayUpdateAccept where
  targetNewL2 : Nat
  lsbSessId : Bool := true
  msbSessId : Bool := true
  relayNewL2 : Nat
  echoed : RelayUpdateRequest
  deriving Repr, DecidableEq

/-- The target end UE replaces the source end UE's address and application ID, and echoes
what it received. -/
@[req "REQ-24554-7.2.13.3-001" "REQ-24554-7.2.13.3-002"]
def updateStored (s : EndUeIdentity) (r : RelayUpdateRequest) : EndUeIdentity :=
  { ip := r.newIp.or s.ip, appId := r.newAppId.or s.appId }

@[req "REQ-24554-7.2.13.3-003" "REQ-24554-7.2.13.3-004" "REQ-24554-7.2.13.3-005"
  "REQ-24554-7.2.13.3-006"]
def acceptRelayUpdate (r : RelayUpdateRequest) (ownNewL2 : Nat) : RelayUpdateAccept :=
  { targetNewL2 := ownNewL2, relayNewL2 := r.newL2, echoed := r }

@[req "REQ-24554-7.2.13.3-007"]
theorem accept_relayL2 (r : RelayUpdateRequest) (l : Nat) :
    (acceptRelayUpdate r l).relayNewL2 = r.newL2 := rfl

/-- The old and new addresses and application IDs are sent back as received. -/
@[req "REQ-24554-7.2.13.3-008" "REQ-24554-7.2.13.3-009" "REQ-24554-7.2.13.3-010"
  "REQ-24554-7.2.13.3-011"]
theorem accept_echoes (r : RelayUpdateRequest) (l : Nat) :
    (acceptRelayUpdate r l).echoed = r := rfl

/-- The accept goes to the lower layers with the old layer-2 IDs of both sides. -/
@[req "REQ-24554-7.2.13.3-012"]
structure RelayAcceptTransmission where
  accept : RelayUpdateAccept
  targetOldL2 : Nat
  relayOldL2 : Nat

/-- Until traffic with the new layer-2 ID or address arrives, the old one keeps being
accepted. -/
@[req "REQ-24554-7.2.13.3-013" "REQ-24554-7.2.13.3-014"]
def acceptsOld (seenNewTraffic : Bool) : Bool := !seenNewTraffic

/-- With several target end UEs the relay may wait for all of them before stopping
T5097. -/
@[req "REQ-24554-7.2.13.4-001" "REQ-24554-7.2.13.4-002"]
def stopsT5097 (waitForAll : Bool) (pending : List Nat) (answered : Nat) : Bool :=
  !waitForAll || (pending.filter (· != answered)).isEmpty

inductive RelayUpdateAnswer where
  | accept (a : RelayUpdateAccept)
  | reject (cause : Cause)
  deriving Repr, DecidableEq

/-- The only cause the target end UE gives: #17. -/
@[req "REQ-24554-7.2.13.5-001" "REQ-24554-7.2.13.5-002"]
def rejectRelayUpdate : RelayUpdateAnswer := .reject .unknownInitiator

/-- The reject goes to the lower layers with both layer-2 IDs. -/
@[req "REQ-24554-7.2.13.5-003"]
structure RelayRejectTransmission where
  cause : Cause
  relayL2Id : Nat
  targetL2Id : Nat

/-- The relay stops T5097 and remembers the failing end UE for the source. -/
@[req "REQ-24554-7.2.13.5-004"]
def onRelayUpdateReject (failing : Nat) : Supervision × List Nat := (.idle, [failing])

@[req "REQ-24554-7.2.13.6.1-001" "REQ-24554-7.2.13.6.1-002"]
def onT5097 (max : Nat) (s : Supervision) : Supervision := s.expire max

/-! ## Identification (7.2.14) -/

inductive IdentityType where
  | imei | imeisv
  deriving Repr, DecidableEq

/-- The relay asks a remote UE attempting emergency services for its PEI when security
failed, or was not required and no PEI came. -/
@[req "REQ-24554-7.2.14.2-001" "REQ-24554-7.2.14.2-002" "REQ-24554-7.2.14.2-003"
  "REQ-24554-7.2.14.2-004"]
def mayIdentify (emergency securityFailed securityNotRequired peiReceived : Bool) : Bool :=
  emergency && (securityFailed || (securityNotRequired && !peiReceived))

@[req "REQ-24554-7.2.14.2-005" "REQ-24554-7.2.14.2-006"]
def sendIdentityRequest (s : Supervision) (t : IdentityType) :
    Option (IdentityType × Supervision) :=
  if s.isRunning then none else some (t, .start)

/-- Only a UE attempting emergency services answers; others ignore the request. -/
@[req "REQ-24554-7.2.14.3-001" "REQ-24554-7.2.14.5.2-001"]
def answerIdentity (emergency : Bool) (t : IdentityType) (imei imeisv : List UInt8) :
    Option (List UInt8) :=
  if emergency then some (match t with | .imei => imei | .imeisv => imeisv) else none

theorem answerIdentity_ignores (t : IdentityType) (a b : List UInt8) :
    answerIdentity false t a b = none := rfl

@[req "REQ-24554-7.2.14.4-001"]
def onIdentityResponse : Supervision := .idle

@[req "REQ-24554-7.2.14.5.1-001" "REQ-24554-7.2.14.5.1-002"]
def onT5099 (max : Nat) (s : Supervision) : Supervision := s.expire max

end FiveGLean.TS24554.Link
