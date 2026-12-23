/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkModification

/-!
# TS 24.554 clauses 7.2.10 and 7.2.11: security mode control and re-keying

Algorithm selection, the command, the target's checks and answer, the completion or
rejection, and re-keying. Key derivations (TS 33.536 and TS 33.503) are uninterpreted:
only which keys are derived is modelled.
-/

namespace FiveGLean.TS24554.Link

open IE (Cause Policy)

/-! ## Algorithm selection (7.2.10.2) -/

/-- Algorithm identity 0 is the null algorithm. -/
structure Algorithms where
  integrity : Nat
  ciphering : Nat
  deriving Repr, DecidableEq

structure SelectCtx where
  /-- Triggered by a link establishment. -/
  establishment : Bool := true
  ownIntegrity : Policy := .preferred
  peerIntegrity : Policy := .preferred
  current : Option Algorithms := none
  deriving Repr, DecidableEq

/-- Which selections are allowed: no null integrity if either side requires integrity at
establishment, and the null / non-null nature of the algorithms in use is kept. -/
@[req "REQ-24554-7.2.10.2-005" "REQ-24554-7.2.10.2-006" "REQ-24554-7.2.10.2-007"
  "REQ-24554-7.2.10.2-008"]
def selectionAllowed (c : SelectCtx) (a : Algorithms) : Bool :=
  !(c.establishment && a.integrity == 0 &&
      (c.ownIntegrity == .required || c.peerIntegrity == .required)) &&
  c.current.all fun cur =>
    (a.integrity == 0) == (cur.integrity == 0) && (a.ciphering == 0) == (cur.ciphering == 0)

@[req "REQ-24554-7.2.10.2-009" "REQ-24554-7.2.10.2-010"]
theorem null_kept (c : SelectCtx) (a cur : Algorithms) (h : c.current = some cur)
    (s : selectionAllowed c a = true) :
    (cur.integrity = 0 → a.integrity = 0) ∧ (cur.ciphering = 0 → a.ciphering = 0) := by
  simp [selectionAllowed, h] at s
  constructor
  · intro hc; simpa [hc] using s.2.1
  · intro hc; simpa [hc] using s.2.2

/-! ## Initiation (7.2.10.2) -/

structure SmcStart where
  targetInfoMatches : Bool := true
  targetInfoAbsent : Bool := false
  interestedInService : Bool := true
  deriving Repr, DecidableEq

/-- The initiating UE (the target of the establishment) is addressed by the request. -/
@[req "REQ-24554-7.2.10.2-001" "REQ-24554-7.2.10.2-002" "REQ-24554-7.2.10.2-003"]
def smcPrecondition (s : SmcStart) : Bool :=
  s.targetInfoMatches || (s.targetInfoAbsent && s.interestedInService)

/-- Where the keys come from. -/
inductive KeyPath where
  /-- Direct communication outside relays, or relays with network-assisted security. -/
  | direct
  /-- Relay link, security over the control plane (KNR_ProSe). -/
  | relayControlPlane
  /-- Relay link, security over the user plane. -/
  | relayUserPlane
  deriving Repr, DecidableEq

inductive Key where
  | nonce2 | knrpSess | nrpek | nrpik | krelaySess | krelayEnc | krelayInt
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.10.2-011" "REQ-24554-7.2.10.2-012" "REQ-24554-7.2.10.2-013"
  "REQ-24554-7.2.10.2-014"]
def initiatorKeys : KeyPath → List Key
  | .direct => [.nonce2, .knrpSess, .nrpek, .nrpik]
  | .relayControlPlane => [.krelaySess, .krelayEnc, .krelayInt]
  | .relayUserPlane => [.knrpSess, .nrpek, .nrpik]

@[req "REQ-24554-7.2.10.2-015" "REQ-24554-7.2.10.2-016" "REQ-24554-7.2.10.2-017"
  "REQ-24554-7.2.10.2-018"]
theorem relay_keys :
    Key.krelaySess ∈ initiatorKeys .relayControlPlane ∧
    Key.knrpSess ∈ initiatorKeys .relayUserPlane := by decide

structure SmcCommand where
  keyContainer : Bool
  msbKnrpId : Bool
  nonce2 : Option Nat
  algorithms : Algorithms
  replayedCapabilities : Nat
  replayedPolicy : Option Policy
  lsbSessId : Option Nat
  gpi : Bool
  eap : Bool
  deriving Repr, DecidableEq

structure SmcInput where
  path : KeyPath := .direct
  newKnrp : Bool := true
  receivedKey : Bool := false
  nonce : Nat := 0
  freshness2 : Nat := 0
  algorithms : Algorithms := ⟨2, 2⟩
  capabilities : Nat := 0
  policy : Option Policy := none
  lsbSessId : Nat := 0
  gpi : Bool := false
  eap : Bool := false
  /-- The Nonce_2 received from the network over the control plane. -/
  receivedNonce2 : Nat := 0
  /-- The authentication method needs information sent to the peer. -/
  authNeedsInfo : Bool := true
  /-- Emergency service over a relay without security (security failed or peer known by PEI). -/
  emergencyNull : Bool := false
  deriving Repr, DecidableEq

/-- The algorithms the command indicates: null ones for unsecured emergency access. -/
def commandAlgorithms (i : SmcInput) : Algorithms :=
  if i.emergencyNull then ⟨0, 0⟩ else i.algorithms

@[req "REQ-24554-7.2.10.2-019" "REQ-24554-7.2.10.2-020" "REQ-24554-7.2.10.2-021"
  "REQ-24554-7.2.10.2-022"]
def buildCommand (i : SmcInput) : SmcCommand :=
  { keyContainer := i.path == .direct && i.newKnrp && i.authNeedsInfo,
    msbKnrpId := i.newKnrp || i.receivedKey,
    nonce2 := if (commandAlgorithms i).integrity == 0 then none
      else some (match i.path with
        | .direct => i.nonce
        | .relayUserPlane => i.freshness2
        | .relayControlPlane => i.receivedNonce2),
    algorithms := commandAlgorithms i, replayedCapabilities := i.capabilities,
    replayedPolicy := i.policy,
    lsbSessId := if (commandAlgorithms i).integrity == 0 then none else some i.lsbSessId,
    gpi := i.gpi && i.path == .relayUserPlane, eap := i.eap && i.path == .relayControlPlane }

@[req "REQ-24554-7.2.10.2-023" "REQ-24554-7.2.10.2-024" "REQ-24554-7.2.10.2-025"
  "REQ-24554-7.2.10.2-026"]
theorem command_key_fields (i : SmcInput) :
    ((buildCommand i).msbKnrpId = (i.newKnrp || i.receivedKey)) ∧
    (i.path = .relayUserPlane → (commandAlgorithms i).integrity ≠ 0 →
      (buildCommand i).nonce2 = some i.freshness2) := by
  refine ⟨rfl, fun h n => ?_⟩
  simp [buildCommand, h, n]

@[req "REQ-24554-7.2.10.2-027" "REQ-24554-7.2.10.2-029" "REQ-24554-7.2.10.2-030"]
theorem command_replays (i : SmcInput) :
    (buildCommand i).algorithms = commandAlgorithms i ∧
    (buildCommand i).replayedCapabilities = i.capabilities ∧
    (buildCommand i).replayedPolicy = i.policy := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-7.2.10.2-028"]
theorem command_emergency_null (i : SmcInput) (h : i.emergencyNull = true) :
    (buildCommand i).algorithms = ⟨0, 0⟩ := by simp [buildCommand, commandAlgorithms, h]

@[req "REQ-24554-7.2.10.2-031" "REQ-24554-7.2.10.2-032" "REQ-24554-7.2.10.2-033"]
theorem command_optional_fields (i : SmcInput) (h : (commandAlgorithms i).integrity = 0) :
    (buildCommand i).lsbSessId = none := by simp [buildCommand, h]

/-- The 2 most significant octets of the K_NRP ID are chosen so that the identifier is unused
in the initiator. -/
@[req "REQ-24554-7.2.10.2-004"]
def freeMsb (used : List (BitVec 16)) : Option (BitVec 16) :=
  ((List.range (used.length + 1)).map (BitVec.ofNat 16)).find? fun b => !used.contains b

theorem freeMsb_fresh (used : List (BitVec 16)) (b : BitVec 16) (h : freeMsb used = some b) :
    used.contains b = false := by
  have := List.find?_some h
  simpa using this

/-- The KNRP-sess ID is formed from the MSB received in the request and the own LSB, only
when protection is not null. -/
@[req "REQ-24554-7.2.10.2-034" "REQ-24554-7.2.10.2-035"]
def initiatorSessId (a : Algorithms) (msb lsb : BitVec 8) : Option (BitVec 16) :=
  if a.integrity != 0 || a.ciphering != 0 then some (msb ++ lsb) else none

/-- Send with the layer-2 IDs and keys, supervise with T5089, one command at a time; after
a re-keying, user plane protection is activated. -/
@[req "REQ-24554-7.2.10.2-036" "REQ-24554-7.2.10.2-037" "REQ-24554-7.2.10.2-038"
  "REQ-24554-7.2.10.2-039"]
def sendCommand (s : Supervision) (rekeying : Bool) : Option (Supervision × Bool) :=
  if s.isRunning then none else some (.start, rekeying)

/-! ## Acceptance by the target (7.2.10.3) -/

/-- A newly assigned layer-2 ID of the peer replaces the old one unless authentication
already ran. -/
@[req "REQ-24554-7.2.10.3-001"]
def peerL2Id (old : Nat) (new : Option Nat) (authenticated : Bool) : Nat :=
  if authenticated then old else new.getD old

structure TargetSec where
  requireIntegrity : Bool := false
  integrityCheckOk : Bool := true
  sentCapabilities : Nat := 0
  sentPolicy : Option Policy := none
  usedLsbIds : List Nat := []
  currentIntegrity : Option Nat := none
  maxLinksReached : Bool := false
  establishment : Bool := true
  emergencyRsc : Bool := false
  authSyncFailure : Bool := false
  deriving Repr, DecidableEq

/-- The check of the command: the cause of rejection, if any. -/
@[req "REQ-24554-7.2.10.3-002" "REQ-24554-7.2.10.3-003" "REQ-24554-7.2.10.3-012"
  "REQ-24554-7.2.10.3-013"]
def checkCommand (t : TargetSec) (m : SmcCommand) : Option Cause :=
  if t.maxLinksReached && t.establishment then some .lackOfResources
  else if m.algorithms.integrity == 0 && t.requireIntegrity && t.establishment then
    some .signallingPolicyMismatch
  else if m.algorithms.integrity == 0 && t.currentIntegrity.any (· != 0) then
    some .signallingPolicyMismatch
  else if m.algorithms.integrity != 0 && !t.integrityCheckOk then some .integrityFailure
  else if m.replayedCapabilities != t.sentCapabilities then some .securityCapabilitiesMismatch
  else if t.establishment && m.replayedPolicy != t.sentPolicy then
    some .securityCapabilitiesMismatch
  else if t.establishment && m.lsbSessId.any (t.usedLsbIds.contains ·) then
    some .knrpSessIdConflict
  else if t.authSyncFailure then some .synchronisationError
  else none

@[req "REQ-24554-7.2.10.3-014" "REQ-24554-7.2.10.3-015" "REQ-24554-7.2.10.3-016"
  "REQ-24554-7.2.10.3-017"]
theorem accepted_command (t : TargetSec) (m : SmcCommand) (h : checkCommand t m = none) :
    m.replayedCapabilities = t.sentCapabilities ∧
    (t.establishment = true → m.replayedPolicy = t.sentPolicy ∧
      m.lsbSessId.any (t.usedLsbIds.contains ·) = false) ∧
    (m.algorithms.integrity ≠ 0 → t.integrityCheckOk = true) := by
  unfold checkCommand at h
  repeat' split at h
  all_goals try contradiction
  refine ⟨by simp_all, fun e => ⟨by simp_all, by simp_all⟩, fun n => by simp_all⟩

@[req "REQ-24554-7.2.10.5-005" "REQ-24554-7.2.10.5-006"]
theorem altered_or_conflicting_rejected (t : TargetSec) (m : SmcCommand)
    (h : checkCommand t m = some .securityCapabilitiesMismatch ∨
      checkCommand t m = some .knrpSessIdConflict) :
    m.replayedCapabilities ≠ t.sentCapabilities ∨ m.replayedPolicy ≠ t.sentPolicy ∨
      m.lsbSessId.any (t.usedLsbIds.contains ·) = true := by
  unfold checkCommand at h
  repeat' split at h
  all_goals simp_all

/-- The keys the target derives once integrity is not null. -/
@[req "REQ-24554-7.2.10.3-004" "REQ-24554-7.2.10.3-005" "REQ-24554-7.2.10.3-006"
  "REQ-24554-7.2.10.3-007"]
def targetKeys (p : KeyPath) (a : Algorithms) : List Key :=
  if a.integrity == 0 then []
  else match p with
    | .relayControlPlane =>
      [.krelaySess, .krelayInt] ++ (if a.ciphering != 0 then [.krelayEnc] else [])
    | _ => [.knrpSess, .nrpik] ++ (if a.ciphering != 0 then [.nrpek] else [])

/-- Over a relay, an emergency service code allows the null algorithm; otherwise integrity
must be protected. -/
@[req "REQ-24554-7.2.10.3-008" "REQ-24554-7.2.10.3-009"]
def relayNullAllowed (emergencyRsc : Bool) (a : Algorithms) : Bool :=
  a.integrity != 0 || emergencyRsc

@[req "REQ-24554-7.2.10.3-010" "REQ-24554-7.2.10.3-011"]
theorem cipher_key_needs_ciphering (p : KeyPath) (a : Algorithms) (h : a.ciphering = 0) :
    Key.nrpek ∉ targetKeys p a ∧ Key.krelayEnc ∉ targetKeys p a := by
  unfold targetKeys
  cases p <;> split <;> simp [h]

/-- A new root key is derived per path, and its identifier completed with two LSBs unique in
the target. -/
@[req "REQ-24554-7.2.10.3-018" "REQ-24554-7.2.10.3-019" "REQ-24554-7.2.10.3-020"]
def rootKey : KeyPath → String
  | .relayControlPlane => "KNR_ProSe"
  | _ => "KNRP"

/-- A GPI in the command, over a relay link, gives the target its UP-PRUK and UP-PRUK ID. -/
@[req "REQ-24554-7.2.10.3-023"]
def derivesUpPruk (relayLink : Bool) (m : SmcCommand) : Bool := relayLink && m.gpi

def freeLsb (used : List (BitVec 16)) : Option (BitVec 16) :=
  ((List.range (used.length + 1)).map (BitVec.ofNat 16)).find? fun b => !used.contains b

@[req "REQ-24554-7.2.10.3-021" "REQ-24554-7.2.10.3-022"]
def knrpIdOf (msb : BitVec 16) (used : List (BitVec 16)) : Option (BitVec 32) :=
  (freeLsb used).map (msb ++ ·)

theorem freeLsb_fresh (used : List (BitVec 16)) (b : BitVec 16) (h : freeLsb used = some b) :
    used.contains b = false := by
  have := List.find?_some h
  simpa using this

structure SmcComplete where
  qos : Option (Nat × Nat) := none
  ipConfig : Option IpConfig := none
  linkLocalIp : Bool := false
  lsbKnrpId : Bool := false
  userPlanePolicy : Option (Policy × Policy) := none
  macAddress : Bool := false
  deriving Repr, DecidableEq

structure CompleteCtx where
  relayLink : Bool := false
  l3U2nPair : Bool := false
  qos : Nat × Nat := (1, 1)
  ipUsed : Bool := false
  establishment : Bool := true
  l2RelayPair : Bool := false
  ipv4 : Bool := false
  ipv6 : Bool := false
  newKey : Bool := true
  emergencyNull : Bool := false
  userPlane : Policy × Policy := (.preferred, .preferred)
  ethernetU2uEnd : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.10.3-028" "REQ-24554-7.2.10.3-029" "REQ-24554-7.2.10.3-030"
  "REQ-24554-7.2.10.3-031"]
def ipConfigFor (ipv4 ipv6 : Bool) : IpConfig :=
  match ipv4, ipv6 with
  | false, true => .ipv6Router
  | true, false => .dhcpv4Server
  | true, true => .both
  | false, false => .notSupported

/-- The QoS of a link outside a relay is mandatory; on a layer-3 UE-to-network relay link
it may be sent. -/
@[req "REQ-24554-7.2.10.3-024" "REQ-24554-7.2.10.3-025" "REQ-24554-7.2.10.3-026"
  "REQ-24554-7.2.10.3-027"]
def buildComplete (c : CompleteCtx) : SmcComplete :=
  let ip := c.ipUsed && c.establishment && !c.l2RelayPair
  { qos := if !c.relayLink || c.l3U2nPair then some c.qos else none,
    ipConfig := if ip then some (ipConfigFor c.ipv4 c.ipv6) else none,
    linkLocalIp := ip && ipConfigFor c.ipv4 c.ipv6 == .notSupported,
    lsbKnrpId := c.newKey,
    userPlanePolicy := if !c.establishment then none
      else some (if c.emergencyNull then (.notNeeded, .notNeeded) else c.userPlane),
    macAddress := c.establishment && c.ethernetU2uEnd }

@[req "REQ-24554-7.2.10.3-032" "REQ-24554-7.2.10.3-033" "REQ-24554-7.2.10.3-034"
  "REQ-24554-7.2.10.3-037"]
theorem complete_fields (c : CompleteCtx) :
    (buildComplete c).lsbKnrpId = c.newKey ∧
    ((buildComplete c).userPlanePolicy.isSome = c.establishment) ∧
    (buildComplete c).macAddress = (c.establishment && c.ethernetU2uEnd) := by
  refine ⟨rfl, ?_, rfl⟩
  cases h : c.establishment <;> simp [buildComplete, h]

/-- When several ProSe services are requested their user plane policies must be
compatible: "not needed" and "required" do not combine. -/
@[req "REQ-24554-7.2.10.3-035"]
def compatiblePolicies (l : List Policy) : Bool :=
  !(l.contains .notNeeded && l.contains .required)

@[req "REQ-24554-7.2.10.3-036"]
theorem emergency_null_policies (c : CompleteCtx) (h : c.establishment = true)
    (e : c.emergencyNull = true) :
    (buildComplete c).userPlanePolicy = some (.notNeeded, .notNeeded) := by
  simp [buildComplete, h, e]

@[req "REQ-24554-7.2.10.3-038" "REQ-24554-7.2.10.3-039" "REQ-24554-7.2.10.3-040"
  "REQ-24554-7.2.10.3-041"]
def targetSessId (a : Algorithms) (msb lsb : BitVec 8) : Option (BitVec 16) :=
  if a.integrity != 0 then some (msb ++ lsb) else none

/-- Both ends compute the same session identifier when integrity is protected. -/
theorem sessId_agree (a : Algorithms) (msb lsb : BitVec 8) (h : a.integrity ≠ 0) :
    targetSessId a msb lsb = initiatorSessId a msb lsb := by
  simp [targetSessId, initiatorSessId, h]

/-! ## Completion and rejection (7.2.10.4, 7.2.10.5) -/

/-- What the initiator does on the COMPLETE message. -/
structure SmcDone where
  timer : Supervision
  /-- The procedure that triggered security mode control goes on. -/
  proceed : Bool
  /-- The old security context of the target UE is deleted. -/
  dropOldContext : Bool
  deriving Repr, DecidableEq

/-- T5089 stops; with a null integrity algorithm the message is not checked, otherwise it must
pass the integrity check. -/
@[req "REQ-24554-7.2.10.4-001" "REQ-24554-7.2.10.4-002" "REQ-24554-7.2.10.4-003"]
def onComplete (a : Algorithms) (integrityOk : Bool) : SmcDone :=
  let ok := a.integrity == 0 || integrityOk
  { timer := .idle, proceed := ok, dropOldContext := ok }

theorem null_integrity_proceeds (a : Algorithms) (b : Bool) (h : a.integrity = 0) :
    (onComplete a b).proceed = true := by simp [onComplete, h]

structure SmcReject where
  cause : Cause
  randAuts : Bool := false
  deriving Repr, DecidableEq

/-- The reject carries RAND and AUTS for a synchronisation failure; the triggering
procedure is aborted unless it is an establishment with no target user information. -/
@[req "REQ-24554-7.2.10.5-001" "REQ-24554-7.2.10.5-002" "REQ-24554-7.2.10.5-003"
  "REQ-24554-7.2.10.5-004"]
def rejectCommand (c : Cause) (establishment noTargetInfo : Bool) : SmcReject × Bool :=
  ({ cause := c, randAuts := c == .synchronisationError },
   !(establishment && noTargetInfo))

@[req "REQ-24554-7.2.10.5-007"]
theorem reject_sync (e n : Bool) :
    (rejectCommand .synchronisationError e n).1.randAuts = true := rfl

/-- The reject goes to the lower layers with the initiating UE's and the target UE's
layer-2 IDs. -/
@[req "REQ-24554-7.2.10.5-008"]
structure RejectTransmission where
  reject : SmcReject
  initiatingL2Id : Nat
  targetL2Id : Nat

/-- What the initiator does on a reject. -/
structure SmcRejectReaction where
  timer : Supervision
  deactivateSecurity : Bool := true
  /-- The command is sent again with another LSB of the K_NRP-sess ID. -/
  retransmitWithNewLsb : Bool := false
  mayFetchGpi : Bool := false
  abortTriggering : Bool := false
  deriving Repr, DecidableEq

/-- T5089 stops and security is deactivated; cause #9 retransmits the command (T5089
restarts), cause #14 with RAND and AUTS over a relay link allows a fresh GPI, any other cause
aborts the triggering procedure. -/
@[req "REQ-24554-7.2.10.5-009" "REQ-24554-7.2.10.5-010"]
def onSmcReject (r : SmcReject) (relayLink : Bool) : SmcRejectReaction :=
  if r.cause == .knrpSessIdConflict then { timer := .start, retransmitWithNewLsb := true }
  else if r.cause == .synchronisationError && r.randAuts && relayLink then
    { timer := .idle, mayFetchGpi := true }
  else { timer := .idle, abortTriggering := true }

theorem lsb_conflict_retries (r : SmcReject) (b : Bool) (h : r.cause = .knrpSessIdConflict) :
    (onSmcReject r b).abortTriggering = false ∧ (onSmcReject r b).timer = .start := by
  simp [onSmcReject, h]

@[req "REQ-24554-7.2.10.6.1-001" "REQ-24554-7.2.10.6.1-002" "REQ-24554-7.2.10.6.1-003"]
def onT5089 (max : Nat) (s : Supervision) : Supervision := s.expire max

/-- While T5089 runs, modification and identifier update requests are discarded; a release
aborts the procedure and proceeds. -/
@[req "REQ-24554-7.2.10.6.1-004" "REQ-24554-7.2.10.6.1-005"]
def duringSmc (s : Supervision) (release : Bool) : Supervision := if release then s.stop else s

/-! ## Re-keying (7.2.11) -/

structure RekeyRequest where
  keyContainer : Bool
  nonce1 : Bool
  capabilities : Nat
  msbSessId : Bool
  reauthentication : Bool
  userKeyId : Bool
  hplmn : Bool
  deriving Repr, DecidableEq

structure RekeyCtx where
  linkExists : Bool := true
  path : KeyPath := .direct
  nullIntegrity : Bool := false
  wantNewKnrp : Bool := false
  relayLink : Bool := false
  /-- The link is between a remote UE and a UE-to-network relay UE. -/
  u2n : Bool := false
  networkAssisted : Bool := false
  validUpPruk : Bool := false
  prukIdIsNai : Bool := true
  capabilities : Nat := 0
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.11.2-001" "REQ-24554-7.2.11.2-002"]
def mayRekey (c : RekeyCtx) : Bool := c.linkExists

@[req "REQ-24554-7.2.11.2-003" "REQ-24554-7.2.11.2-004" "REQ-24554-7.2.11.2-005"
  "REQ-24554-7.2.11.2-006"]
def buildRekey (c : RekeyCtx) : RekeyRequest :=
  let relayed := c.u2n || (c.relayLink && c.networkAssisted)
  let pruk := c.validUpPruk && relayed
  { keyContainer := !relayed && !c.nullIntegrity,
    nonce1 := !c.nullIntegrity, capabilities := c.capabilities,
    msbSessId := !c.nullIntegrity,
    reauthentication := c.wantNewKnrp && !relayed,
    userKeyId := pruk, hplmn := pruk && !c.prukIdIsNai }

@[req "REQ-24554-7.2.11.2-007" "REQ-24554-7.2.11.2-008" "REQ-24554-7.2.11.2-009"
  "REQ-24554-7.2.11.2-010"]
theorem rekey_null_integrity (c : RekeyCtx) (h : c.nullIntegrity = true) :
    (buildRekey c).msbSessId = false ∧ (buildRekey c).nonce1 = false ∧
    (buildRekey c).keyContainer = false := by simp [buildRekey, h]

@[req "REQ-24554-7.2.11.2-011" "REQ-24554-7.2.11.2-012"]
theorem rekey_hplmn_needs_key_id (c : RekeyCtx) (h : (buildRekey c).hplmn = true) :
    (buildRekey c).userKeyId = true := by
  simp [buildRekey] at h ⊢
  exact h.1

@[req "REQ-24554-7.2.11.2-013" "REQ-24554-7.2.11.2-014"]
def sendRekey (s : Supervision) : Option Supervision := if s.isRunning then none else some .start

/-- The target re-authenticates if asked, runs security mode control, and then answers. -/
@[req "REQ-24554-7.2.11.3-001" "REQ-24554-7.2.11.3-002" "REQ-24554-7.2.11.3-003"
  "REQ-24554-7.2.11.3-004"]
def targetRekeySteps (r : RekeyRequest) : List String :=
  (if r.reauthentication then ["authentication"] else []) ++
  ["security mode control", "rekeying response"]

@[req "REQ-24554-7.2.11.3-005"]
theorem rekey_response_last (r : RekeyRequest) :
    (targetRekeySteps r).getLast? = some "rekeying response" := by
  unfold targetRekeySteps; split <;> rfl

/-- A response that passes the integrity check deletes the old context. -/
@[req "REQ-24554-7.2.11.4-001" "REQ-24554-7.2.11.4-002"]
def onRekeyResponse (integrityOk : Bool) : Supervision × Bool := (.idle, integrityOk)

@[req "REQ-24554-7.2.11.5-001" "REQ-24554-7.2.11.5-002" "REQ-24554-7.2.11.5-003"]
def onT5091 (max : Nat) (s : Supervision) : Supervision := s.expire max

/-- An identifier update request from the peer takes precedence over an own re-keying. -/
@[req "REQ-24554-7.2.11.5-004"]
def onUpdateDuringRekey (s : Supervision) : Supervision := s.stop

end FiveGLean.TS24554.Link
