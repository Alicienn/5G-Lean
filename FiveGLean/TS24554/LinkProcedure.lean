/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkAccept

/-!
# TS 24.554 clauses 7.2.2.4 to 7.2.2.6: completion, rejection and abnormal cases

The initiating UE is a state machine driven by timer T5080; the target chooses a
PC5 signalling protocol cause when it rejects.
-/

namespace FiveGLean.TS24554.Link

open IE (Cause)

/-! ## The initiating UE -/

inductive Phase where
  | idle
  /-- Waiting for answers while T5080 runs; `attempts` counts retransmissions. -/
  | waiting (attempts : Nat)
  | established
  | aborted
  deriving Repr, DecidableEq

structure Initiating where
  phase : Phase := .idle
  /-- The request names a target user, or a relay user info. -/
  addressed : Bool := true
  t5080 : Bool := false
  t5090 : Bool := false
  links : List Context := []
  /-- Implementation-specific maximum number of retransmissions. -/
  maxAttempts : Nat := 3
  notifiedUnreachable : Bool := false
  /-- Peers that must not be contacted for the moment. -/
  barred : List Nat := []
  /-- The target of the request that runs under T5080. -/
  pending : Option Nat := none
  deriving Repr, DecidableEq

/-- No new request for the same target while T5080 runs. -/
@[req "REQ-24554-7.2.2.2-072" "REQ-24554-7.2.2.2-074"]
def mayStart (s : Initiating) (target : Nat) : Bool :=
  !(s.t5080 && s.pending == some target) && !s.barred.contains target

def start (s : Initiating) (target : Nat) (addressed : Bool) : Option Initiating :=
  if mayStart s target then
    some { s with phase := .waiting 0, t5080 := true, addressed, pending := some target }
  else none

theorem start_blocked (s : Initiating) (t : Nat) (a : Bool) (h : s.t5080 = true)
    (p : s.pending = some t) : start s t a = none := by simp [start, mayStart, h, p]

/-- Each accept creates a new context with a fresh PC5 link identifier and stores the
layer-2 IDs. -/
@[req "REQ-24554-7.2.2.4-006" "REQ-24554-7.2.2.4-007"]
def addLink (s : Initiating) (ownL2 peerL2 : Nat) : Initiating :=
  let c := ⟨freshId s.links, ownL2, peerL2⟩
  { s with links := c :: s.links, phase := .established }

/-- An accept stops T5080 when the request was addressed to one UE; otherwise the timer
keeps running so that further answers can be handled. -/
@[req "REQ-24554-7.2.2.4-001" "REQ-24554-7.2.2.4-002" "REQ-24554-7.2.2.4-003"
  "REQ-24554-7.2.2.4-004"]
def onAccept (s : Initiating) (ownL2 peerL2 : Nat) (keepListening : Bool) : Initiating :=
  match s.phase with
  | .waiting _ =>
    if s.addressed || !keepListening then { addLink s ownL2 peerL2 with t5080 := false }
    else addLink s ownL2 peerL2
  | .established =>
    -- Further answers are only handled while T5080 still runs.
    if !s.t5080 then s
    else if !keepListening then { addLink s ownL2 peerL2 with t5080 := false }
    else addLink s ownL2 peerL2
  | _ => s

@[req "REQ-24554-7.2.2.4-005"]
theorem onAccept_addressed_stops (s : Initiating) (a b : Nat) (k : Bool)
    (h : s.addressed = true) (n : Nat) (hp : s.phase = .waiting n) :
    (onAccept s a b k).t5080 = false := by
  simp [onAccept, hp, h]

/-- Once the link exists it carries the communication and the further signalling. -/
@[req "REQ-24554-7.2.2.4-008"]
def canCommunicate (s : Initiating) (c : Context) : Bool := s.links.contains c

/-- Accepting a relayed request: the relay first secures the source side, then answers
the source end UE; with several answers it may add target end UEs by modifying the link. -/
inductive RelayStep where
  | securityModeWithSource | acceptSource | modifyToAddTarget | acceptModification
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.2.4-009" "REQ-24554-7.2.2.4-010" "REQ-24554-7.2.2.4-011"]
def relayAfterAccept (integratedDiscovery answeredAll moreTargets : Bool) : List RelayStep :=
  (if integratedDiscovery && answeredAll then [.securityModeWithSource, .acceptSource] else []) ++
  (if moreTargets then [.modifyToAddTarget] else [])

@[req "REQ-24554-7.2.2.4-012" "REQ-24554-7.2.2.4-013" "REQ-24554-7.2.2.4-014"
  "REQ-24554-7.2.2.4-015"]
def initiatorLowerLayerInfo (c : Context) (flows : List Nat) (protection : Bool) :
    LowerLayerInfo := ⟨c.linkId, flows, protection, false⟩

@[req "REQ-24554-7.2.2.4-016" "REQ-24554-7.2.2.4-017" "REQ-24554-7.2.2.4-018"]
def initiatorStartsT5090 (s : Initiating) (privacyNeeded configured : Bool) : Initiating :=
  { s with t5090 := startsT5090 privacyNeeded configured }

@[req "REQ-24554-7.2.2.4-019"]
def mayEstablishQosFlowsAsInitiator (established : Bool) : Bool := established

/-- A request triggered by a modification request is answered by a modification accept
to the source end UE. -/
@[req "REQ-24554-7.2.2.4-020"]
def answerToModification (triggeredByModification isL3Relay : Bool) : List RelayStep :=
  if triggeredByModification && isL3Relay then [.acceptModification] else []

/-- A relay learning a duplicate MAC address releases the link. -/
@[req "REQ-24554-7.2.2.4-021" "REQ-24554-7.2.2.4-022"]
def releaseForDuplicateMac (ethernet relay : Bool) (known : List Nat) (mac : Nat) : Bool :=
  ethernet && relay && known.contains mac

/-! ## Rejection by the target UE (7.2.2.5) -/

structure RejectCtx where
  notAllowed : Bool := false
  /-- Layer-3 relay in a non-allowed area whose service code lacks high priority access. -/
  nonAllowedArea : Bool := false
  layer2IdConflict : Bool := false
  resourceLimit : Bool := false
  noLongTermCredentials : Bool := false
  /-- Implementation-specific congestion. -/
  congested : Bool := false
  mmBackOffRunning : Bool := false
  smCongestionForDnn : Bool := false
  needsPduSessionWork : Bool := false
  ladnOutsideArea : Bool := false
  pduSessionFailedCause : Option Nat := none
  duplicateMac : Bool := false
  securityFailedU2n : Bool := false
  securityFailedU2u : Bool := false
  relayOutOfCoverage : Bool := false
  linkExistsForPair : Bool := false
  dataIpOrEthernet : Bool := false
  securityNotPossible : Bool := false
  otherFailure : Bool := false
  deriving Repr, DecidableEq

/-- 5GSM causes of a failed PDU session establishment that are reported as a protocol
error. -/
@[req "REQ-24554-7.2.2.5-016"]
def unspecifiedSmCauses : List Nat := [8, 27, 28, 29, 31, 32, 33, 46, 65]

@[req "REQ-24554-7.2.2.5-001" "REQ-24554-7.2.2.5-002" "REQ-24554-7.2.2.5-003"
  "REQ-24554-7.2.2.5-004"]
def admissionCause (c : RejectCtx) : Option Cause :=
  if c.notAllowed || c.nonAllowedArea then some .notAllowed
  else if c.layer2IdConflict then some .layer2IdConflict
  else if c.resourceLimit then some .lackOfResources
  else none

@[req "REQ-24554-7.2.2.5-005" "REQ-24554-7.2.2.5-006" "REQ-24554-7.2.2.5-008"]
def securityAndLoadCause (c : RejectCtx) : Option Cause :=
  if c.noLongTermCredentials then some .securityProcedureNotPossible
  else if c.congested || c.mmBackOffRunning then some .congestion
  else none

@[req "REQ-24554-7.2.2.5-009" "REQ-24554-7.2.2.5-010"]
def macCause (c : RejectCtx) : Option Cause :=
  if c.duplicateMac then some .macNotUnique else none

/-- With integrated discovery the relay may release the second hop with a protocol error,
and reports a protocol error to the source. -/
@[req "REQ-24554-7.2.2.5-011" "REQ-24554-7.2.2.5-012"]
def macReleaseCause : Cause := .protocolErrorUnspecified

@[req "REQ-24554-7.2.2.5-013" "REQ-24554-7.2.2.5-015" "REQ-24554-7.2.2.5-016"
  "REQ-24554-7.2.2.5-017"]
def sessionCause (c : RejectCtx) : Option Cause :=
  if c.smCongestionForDnn && c.needsPduSessionWork then some .congestion
  else if c.ladnOutsideArea then some .protocolErrorUnspecified
  else if c.pduSessionFailedCause.any (unspecifiedSmCauses.contains ·) then
    some .protocolErrorUnspecified
  else none

@[req "REQ-24554-7.2.2.5-025" "REQ-24554-7.2.2.5-028" "REQ-24554-7.2.2.5-029"
  "REQ-24554-7.2.2.5-031"]
def relayFailureCause (c : RejectCtx) : Option Cause :=
  if c.securityNotPossible then some .securityProcedureNotPossible
  else if c.securityFailedU2n then some .u2nSecurityFailure
  else if c.securityFailedU2u then some .u2uSecurityFailure
  else none

@[req "REQ-24554-7.2.2.5-033" "REQ-24554-7.2.2.5-034" "REQ-24554-7.2.2.5-045"]
def otherCause (c : RejectCtx) : Option Cause :=
  if c.relayOutOfCoverage then some .securityProcedureNotPossible
  else if c.linkExistsForPair && c.dataIpOrEthernet then some .linkAlreadyExists
  else if c.otherFailure then some .protocolErrorUnspecified
  else none

/-- The cause of a rejection, or `none` when the request is acceptable. -/
def rejectCause (c : RejectCtx) : Option Cause :=
  (admissionCause c).or <| (securityAndLoadCause c).or <| (macCause c).or <|
  (sessionCause c).or <| (relayFailureCause c).or (otherCause c)

theorem rejectCause_none_of_clean : rejectCause {} = none := by decide

/-- A back-off timer value may accompany the congestion cause, and the EAP message from
the network accompanies a security failure. -/
@[req "REQ-24554-7.2.2.5-007" "REQ-24554-7.2.2.5-014" "REQ-24554-7.2.2.5-018"
  "REQ-24554-7.2.2.5-026"]
def backOffMayBeIncluded (c : Cause) : Bool := c == .congestion

@[req "REQ-24554-7.2.2.5-030" "REQ-24554-7.2.2.5-032"]
def eapIncluded (controlPlane fromNetwork : Bool) : Bool := controlPlane && fromNetwork

/-- Fields of the reject message. -/
structure Reject where
  cause : Cause
  backOff : Option Nat := none
  endUeFailureCause : Option Cause := none
  sourceEndInfo : Bool := false
  targetEndInfo : Bool := false
  relayInfo : Bool := false
  deriving Repr, DecidableEq

/-- A target end UE rejecting the relay's request may name the three parties. -/
@[req "REQ-24554-7.2.2.5-035" "REQ-24554-7.2.2.5-036" "REQ-24554-7.2.2.5-037"
  "REQ-24554-7.2.2.5-038"]
def targetEndReject (cause : Cause) : Reject :=
  { cause, sourceEndInfo := true, targetEndInfo := true, relayInfo := true }

/-- The relay reports a rejection by the target end UE to the source end UE as cause #20,
with the received cause and back-off value. -/
@[req "REQ-24554-7.2.2.5-019" "REQ-24554-7.2.2.5-039" "REQ-24554-7.2.2.5-040"]
def relayedReject (received : Reject) : Reject :=
  { cause := .endUeFailure, backOff := received.backOff,
    endUeFailureCause := some received.cause }

@[req "REQ-24554-7.2.2.5-041" "REQ-24554-7.2.2.5-042" "REQ-24554-7.2.2.5-043"
  "REQ-24554-7.2.2.5-044"]
def relayedRejectWithInfo (received : Reject) : Reject :=
  { relayedReject received with sourceEndInfo := true, targetEndInfo := true, relayInfo := true }

/-- With retransmissions exhausted the relay may still report the failure: cause #20 with the
failure cause of the target end UE, and possibly its user info. -/
@[req "REQ-24554-7.2.2.5-021" "REQ-24554-7.2.2.5-022" "REQ-24554-7.2.2.5-023"]
def relayedRejectAfterRetries (received : Reject) : Reject :=
  { cause := .endUeFailure, endUeFailureCause := some received.cause, targetEndInfo := true }

theorem relayedReject_keeps_cause (r : Reject) :
    (relayedReject r).endUeFailureCause = some r.cause := rfl

/-- The source end UE waits for the back-off before trying the same target end UE again. -/
@[req "REQ-24554-7.2.2.5-020"]
def mayRetryTarget (now backOffExpiry : Nat) : Bool := decide (backOffExpiry ≤ now)

/-- Behaviour of the source end UE on cause #20 with a congestion failure cause. -/
@[req "REQ-24554-7.2.2.5-024" "REQ-24554-7.2.2.5-027"]
def mayGiveUp (r : Reject) : Bool :=
  (r.cause == .endUeFailure && r.endUeFailureCause == some .congestion) || r.cause == .congestion

/-- What the initiating UE does on a reject. -/
structure RejectReaction where
  state : Initiating
  startT5088 : Option Nat
  reselectRelay : Bool
  mayReselectRelay : Bool
  associateToExistingLink : Bool
  deactivateSecurity : Bool
  deriving Repr, DecidableEq

/-- The initiating UE stops T5080 and aborts. -/
@[req "REQ-24554-7.2.2.5-048" "REQ-24554-7.2.2.5-049"]
def abortOnReject (s : Initiating) (target : Nat) (c : Cause) : Initiating :=
  { s with phase := .aborted, t5080 := false,
           barred := if c == .notAllowed || c == .lackOfResources then target :: s.barred
                     else s.barred }

@[req "REQ-24554-7.2.2.5-050"]
def t5088Value (r : Reject) : Option Nat := if r.cause == .congestion then r.backOff else none

/-- A security procedure failure of a relay leads to reselection: required when the UE
identified itself by SUCI, allowed when it used a PRUK ID. -/
@[req "REQ-24554-7.2.2.5-051" "REQ-24554-7.2.2.5-053"]
def mustReselect (c : Cause) (sentSuci : Bool) : Bool :=
  (c == .u2nSecurityFailure || c == .u2uSecurityFailure) && sentSuci

@[req "REQ-24554-7.2.2.5-052" "REQ-24554-7.2.2.5-054"]
def mayReselect (c : Cause) (sentPrukId : Bool) : Bool :=
  (c == .u2nSecurityFailure || c == .u2uSecurityFailure) && sentPrukId

@[req "REQ-24554-7.2.2.5-055"]
def mayAssociate (relayInitiator : Bool) (c : Cause) : Bool :=
  relayInitiator && c == .linkAlreadyExists

@[req "REQ-24554-7.2.2.5-056" "REQ-24554-7.2.2.5-057" "REQ-24554-7.2.2.5-046"
  "REQ-24554-7.2.2.5-047"]
def deactivatesSecurity (hasSecurityContext : Bool) : Bool := hasSecurityContext

def onReject (s : Initiating) (target : Nat) (r : Reject) (relayInitiator sentSuci sentPrukId
    secured : Bool) : RejectReaction :=
  { state := abortOnReject s target r.cause
    startT5088 := t5088Value r
    reselectRelay := mustReselect r.cause sentSuci
    mayReselectRelay := mayReselect r.cause sentPrukId
    associateToExistingLink := mayAssociate relayInitiator r.cause
    deactivateSecurity := deactivatesSecurity secured }

theorem onReject_stops_timer (s : Initiating) (t : Nat) (r : Reject) (a b c d : Bool) :
    (onReject s t r a b c d).state.t5080 = false := rfl

/-! ## Abnormal cases (7.2.2.6) -/

/-- Expiry of T5080: retransmit while allowed, then give up and possibly tell the upper
layers. -/
@[req "REQ-24554-7.2.2.6.1-001" "REQ-24554-7.2.2.6.1-002"]
def onT5080Expiry (s : Initiating) (notify : Bool) : Initiating :=
  match s.phase with
  | .waiting n =>
    if n < s.maxAttempts then { s with phase := .waiting (n + 1), t5080 := true }
    else { s with phase := .aborted, t5080 := false, notifiedUnreachable := notify }
  | _ => { s with t5080 := false }

/-- A relay that gives up on the second hop rejects the source end UE. -/
@[req "REQ-24554-7.2.2.6.1-003"]
def relayRejectsSourceOnGiveUp (relayInitiator : Bool) (s : Initiating) : Bool :=
  relayInitiator && s.phase == .aborted

/-- For a request without target user info, retransmission is optional while no accept
arrived. -/
@[req "REQ-24554-7.2.2.6.1-004" "REQ-24554-7.2.2.6.1-005"]
def onT5080ExpiryBroadcast (s : Initiating) (retransmit : Bool) (notify : Bool) : Initiating :=
  match s.phase with
  | .waiting n =>
    if retransmit && n < s.maxAttempts then { s with phase := .waiting (n + 1), t5080 := true }
    else { s with phase := .aborted, t5080 := false, notifiedUnreachable := notify }
  | _ => { s with t5080 := false }

@[req "REQ-24554-7.2.2.6.1-006" "REQ-24554-7.2.2.6.1-007" "REQ-24554-7.2.2.6.1-008"]
def abortNoLongerNeeded (s : Initiating) : Initiating :=
  { s with phase := .aborted, t5080 := false, t5090 := false }

theorem onT5080Expiry_bounded (s : Initiating) (x : Bool) (n : Nat) (h : s.phase = .waiting n)
    (hn : s.maxAttempts ≤ n) : (onT5080Expiry s x).phase = .aborted := by
  simp [onT5080Expiry, h, Nat.not_lt.2 hn]

/-- A target with a link to the same UE processes the new request and keeps the old link
until the new one succeeds. -/
@[req "REQ-24554-7.2.2.6.2-001" "REQ-24554-7.2.2.6.2-002"]
def replaceAfterSuccess (old : List Context) (new : Context) (succeeded : Bool) :
    List Context :=
  if succeeded then new :: old.filter (fun c => c.destinationL2Id != new.destinationL2Id)
  else old

/-- A relay request with a mismatched service code or failed integrity is aborted. -/
@[req "REQ-24554-7.2.2.6.2-003" "REQ-24554-7.2.2.6.2-004"]
def abortRelayRequest (u2n : Bool) (advertised received : Nat) (integrityProtected
    integrityOk : Bool) : Bool :=
  u2n && (advertised != received || (integrityProtected && !integrityOk))

/-! ## The request and accept at UE level (7.2.2.1) -/

/-- Without a named target, every responder is handled. -/
@[req "REQ-24554-7.2.2.1-001" "REQ-24554-7.2.2.2-073"]
def handleAllResponses (s : Initiating) (responders : List (Nat × Nat)) : Initiating :=
  responders.foldl (fun s r => onAccept s r.1 r.2 true) s

/-- A layer-3 relay with a PDU session for the relayed traffic reports the remote UE. -/
@[req "REQ-24554-7.2.2.1-003" "REQ-24554-7.2.2.1-004"]
def remoteUeReportDue (layer3Relay established hasPduSession : Bool) : Bool :=
  layer3Relay && established && hasPduSession

end FiveGLean.TS24554.Link
