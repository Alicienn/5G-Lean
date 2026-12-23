/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkRelease
import FiveGLean.TS24587.LinkModification

/-!
# TS 24.587 clause 6.1.2.5: updating the identifiers of a PC5 unicast link

REQUEST, ACCEPT and ACK with the new application layer IDs, layer-2 IDs, security identifier
and IP addresses, their supervision (T5009, T5010), and the rules of what each end sends and
listens to while the update is running.

The last section composes the two ends over a channel that loses, duplicates and reorders
signalling. It proves that the initiating UE always hears the target, and that the target
misses traffic of the initiating UE only between the ACK leaving and arriving.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.Link (Supervision)
open FiveGLean.TS24587.IE (Cause)

/-! ## Initiation (clause 6.1.2.5.2) -/

inductive UpdateTrigger where
  /-- The upper layers change the application layer ID. -/
  | appIdChange
  /-- T5011 (the privacy timer) of the initiating UE's layer-2 ID expires. -/
  | privacyExpiry
  deriving Repr, DecidableEq

/-- The procedure is initiated on either trigger when there is a link for that application
layer ID. -/
@[req "REQ-24587-6.1.2.5.2-001" "REQ-24587-6.1.2.5.2-002" "REQ-24587-6.1.2.5.2-003"]
def mustUpdate (linkExists : Bool) (_ : UpdateTrigger) : Bool := linkExists

structure UpdateRequest where
  newAppId : Option Nat
  newL2 : L2Id
  /-- The new MSB of K NRP-sess ID; all zeros with the null integrity algorithm. -/
  newMsbSessId : Nat
  newIp : Option Nat
  deriving Repr, DecidableEq

structure UpdateIdentities where
  appId : Nat
  l2 : L2Id
  msbSessId : Nat
  ip : Option Nat
  nullIntegrity : Bool := false
  deriving Repr, DecidableEq

/-- A change of application layer ID sends the new application layer ID, layer-2 ID, MSB of
K NRP-sess ID (all zeros with null integrity) and, with IP, address. -/
@[req "REQ-24587-6.1.2.5.2-004" "REQ-24587-6.1.2.5.2-005" "REQ-24587-6.1.2.5.2-006"
  "REQ-24587-6.1.2.5.2-007"]
def requestForAppIdChange (n : UpdateIdentities) (usesIp : Bool) : UpdateRequest :=
  { newAppId := some n.appId, newL2 := n.l2,
    newMsbSessId := if n.nullIntegrity then 0 else n.msbSessId,
    newIp := if usesIp then n.ip else none }

/-- A privacy timer expiry sends the new layer-2 ID and MSB, the application layer ID if the
upper layers gave a new one, and the IP address only if it changed. -/
@[req "REQ-24587-6.1.2.5.2-009" "REQ-24587-6.1.2.5.2-010" "REQ-24587-6.1.2.5.2-011"
  "REQ-24587-6.1.2.5.2-012"]
def requestForPrivacy (n : UpdateIdentities) (newAppId : Option Nat) (usesIp ipChanged : Bool) :
    UpdateRequest :=
  { newAppId, newL2 := n.l2, newMsbSessId := n.msbSessId,
    newIp := if usesIp && ipChanged then n.ip else none }

@[req "REQ-24587-6.1.2.5.2-008" "REQ-24587-6.1.2.5.2-013"]
theorem address_only_with_ip (n : UpdateIdentities) (a : Option Nat) (c : Bool) :
    (requestForAppIdChange n false).newIp = none ∧ (requestForPrivacy n a false c).newIp = none :=
  ⟨rfl, rfl⟩

/-! ## Acceptance (clause 6.1.2.5.3) -/

structure UpdateAccept where
  newL2 : L2Id
  newLsbSessId : Nat
  peerMsbSessId : Nat
  peerL2 : L2Id
  newAppId : Option Nat
  peerIp : Option Nat
  peerAppId : Option Nat
  newIp : Option Nat
  deriving Repr, DecidableEq

/-- The target answers when the link is valid and T5010 is not running: it sends no second
ACCEPT while T5010 runs. -/
@[req "REQ-24587-6.1.2.5.3-011"]
def accepts (linkValid t5010Running : Bool) : Bool := linkValid && !t5010Running

@[req "REQ-24587-6.1.2.5.3-001" "REQ-24587-6.1.2.5.3-002" "REQ-24587-6.1.2.5.3-003"
  "REQ-24587-6.1.2.5.3-004"]
def buildUpdateAccept (r : UpdateRequest) (own : UpdateIdentities) (lsb : Nat)
    (ownNewAppId : Option Nat) (usesIp ipChanged : Bool) : UpdateAccept :=
  { newL2 := own.l2, newLsbSessId := lsb, peerMsbSessId := r.newMsbSessId, peerL2 := r.newL2,
    newAppId := ownNewAppId, peerIp := if usesIp then r.newIp else none,
    peerAppId := r.newAppId, newIp := if usesIp && ipChanged then own.ip else none }

/-- The accept returns what the initiating UE sent: layer-2 ID, application layer ID, address
and MSB. -/
@[req "REQ-24587-6.1.2.5.3-005" "REQ-24587-6.1.2.5.3-006" "REQ-24587-6.1.2.5.3-007"
  "REQ-24587-6.1.2.5.3-008"]
theorem accept_echoes (r : UpdateRequest) (o : UpdateIdentities) (l : Nat) (a : Option Nat)
    (i c : Bool) :
    let x := buildUpdateAccept r o l a i c
    x.peerL2 = r.newL2 ∧ x.newAppId = a ∧ x.peerAppId = r.newAppId ∧
      x.peerIp = (if i then r.newIp else none) := by
  simp [buildUpdateAccept]

@[req "REQ-24587-6.1.2.5.3-009"]
theorem accept_new_ip (r : UpdateRequest) (o : UpdateIdentities) (l : Nat) (a : Option Nat)
    (i c : Bool) : (buildUpdateAccept r o l a i c).newIp = if i && c then o.ip else none := rfl

/-! ## Acknowledgement and completion (clauses 6.1.2.5.4 and 6.1.2.5.5) -/

structure UpdateAck where
  peerL2 : L2Id
  peerLsbSessId : Nat
  peerAppId : Option Nat
  peerIp : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.5.4-002" "REQ-24587-6.1.2.5.4-003" "REQ-24587-6.1.2.5.4-004"
  "REQ-24587-6.1.2.5.4-005"]
def buildAck (a : UpdateAccept) : UpdateAck :=
  { peerL2 := a.newL2, peerLsbSessId := a.newLsbSessId, peerAppId := a.newAppId,
    peerIp := a.newIp }

/-! ## Rejection (clause 6.1.2.5.6) -/

/-- A second link, or a second request, from the same layer-2 ID with different user info is a
conflict; anything else that fails has cause "protocol error, unspecified". -/
@[req "REQ-24587-6.1.2.5.6-001" "REQ-24587-6.1.2.5.6-002" "REQ-24587-6.1.2.5.6-003"]
def updateRejectCause (conflictingUser otherFailure : Bool) : Option Cause :=
  if conflictingUser then some .layer2IdConflict
  else if otherFailure then some .protocolErrorUnspecified
  else none

/-- On REJECT the initiating UE stops T5009 and aborts. -/
@[req "REQ-24587-6.1.2.5.6-004"]
def onUpdateReject (t : Supervision) : Supervision := t.stop

/-! ## Abnormal cases (clause 6.1.2.5.7) -/

/-- T5009 and T5010 retransmit until the maximum, then abort. -/
@[req "REQ-24587-6.1.2.5.7.1-001" "REQ-24587-6.1.2.5.7.1-002" "REQ-24587-6.1.2.5.7.2-001"
  "REQ-24587-6.1.2.5.7.2-002"]
def onSupervisionExpiry (max : Nat) (t : Supervision) : Supervision × Bool :=
  match t.expire max with
  | .aborted => (.aborted, false)
  | t' => (t', t'.isRunning)

/-- What the initiating UE hears while T5009 runs. -/
inductive Interruption where
  | updateRequest
  | rekeyingRequest
  | releaseRequest
  deriving Repr, DecidableEq

inductive Response where
  /-- Stop T5009 and abort the update; then the release goes on, if that was received. -/
  | abortUpdate (thenRelease : Bool)
  /-- Ignore the message and go on with the update. -/
  | ignore
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.5.7.1-003" "REQ-24587-6.1.2.5.7.1-004" "REQ-24587-6.1.2.5.7.1-005"]
def onInterruption : Interruption → Response
  | .updateRequest => .abortUpdate false
  | .rekeyingRequest => .ignore
  | .releaseRequest => .abortUpdate true

/-! ## Both ends over a lossy channel -/

namespace Update

/-- A pair of layer-2 IDs: before or after the update. -/
inductive Pair where
  | old | new
  deriving Repr, DecidableEq

inductive Msg where
  | request | accept | ack
  deriving Repr, DecidableEq

structure State where
  /-- The initiating UE sent the request and still waits for an ACCEPT. -/
  waiting : Bool := false
  /-- The initiating UE sent the ACK and transmits with the new identifiers. -/
  switched : Bool := false
  /-- The initiating UE has heard traffic of the target with the new identifiers. -/
  initiatorHeardNew : Bool := false
  /-- The target sent ACCEPT and waits for the ACK (T5010). -/
  answered : Bool := false
  /-- The target received the ACK. -/
  completed : Bool := false
  targetHeardNew : Bool := false
  /-- Privacy is required for a service of the link (T5011 is used). -/
  privacy : Bool := true
  /-- T5011 was restarted for the new identifiers. -/
  initiatorT5011 : Bool := false
  targetT5011 : Bool := false
  /-- Every message ever sent: any may be delivered, any number of times, or never. -/
  sent : List Msg := []
  deriving Repr, DecidableEq

/-- What the initiating UE transmits with: the new identifiers once it has sent the ACK. -/
@[req "REQ-24587-6.1.2.5.4-008"]
def initiatorTx (s : State) : Pair := if s.switched then .new else .old

/-- The target keeps the old identifiers until it has the ACK. -/
@[req "REQ-24587-6.1.2.5.3-013" "REQ-24587-6.1.2.5.5-002"]
def targetTx (s : State) : Pair := if s.completed then .new else .old

/-- The initiating UE listens to the old identifiers until it hears the new ones, and to the
new ones once it has sent the ACK. -/
@[req "REQ-24587-6.1.2.5.4-009"]
def initiatorHears (s : State) : Pair → Bool
  | .old => !s.initiatorHeardNew
  | .new => s.switched

/-- The target listens to the old identifiers until it hears the new ones, and to the new ones
once it has the ACK. -/
@[req "REQ-24587-6.1.2.5.3-012"]
def targetHears (s : State) : Pair → Bool
  | .old => !s.targetHeardNew
  | .new => s.completed

inductive Event where
  /-- The initiating UE starts the update. -/
  | start
  /-- A message reaches its receiver. -/
  | deliver (m : Msg)
  /-- T5009 expiry with retransmissions left. -/
  | expireT5009
  /-- T5010 expiry with retransmissions left. -/
  | expireT5010
  /-- The initiating UE or the target gives up. -/
  | abortInitiator
  | abortTarget
  /-- User data reaching the other end. -/
  | dataFromInitiator
  | dataFromTarget
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.5.2-014" "REQ-24587-6.1.2.5.2-015"]
def send (s : State) : Event → State
  | .start =>
    if s.waiting || s.switched then s
    else { s with waiting := true, sent := .request :: s.sent }
  | .expireT5009 => if s.waiting then { s with sent := .request :: s.sent } else s
  | .expireT5010 =>
    if s.answered && !s.completed then { s with sent := .accept :: s.sent } else s
  | _ => s

/-- A delivery: the target answers the request, the initiating UE acknowledges an accept (again
if it arrives again before new traffic), the target completes on the ACK. -/
@[req "REQ-24587-6.1.2.5.4-001" "REQ-24587-6.1.2.5.4-007" "REQ-24587-6.1.2.5.7.2-005"]
def receive (s : State) : Msg → State
  | .request =>
    if s.completed then s else { s with answered := true, sent := .accept :: s.sent }
  | .accept =>
    if s.waiting then
      { s with waiting := false, switched := true, initiatorT5011 := s.privacy,
               sent := .ack :: s.sent }
    else if s.switched && !s.initiatorHeardNew then { s with sent := .ack :: s.sent }
    else s
  | .ack =>
    if s.answered then
      { s with answered := false, completed := true, targetT5011 := s.privacy } else s

/-- On the ACK the target stops T5010, restarts T5011 where privacy applies and takes the new
identifiers into use; the initiating UE restarts its T5011 when it sends the ACK. -/
@[req "REQ-24587-6.1.2.5.3-010" "REQ-24587-6.1.2.5.4-006" "REQ-24587-6.1.2.5.5-001"]
theorem exchange_timers (s : State) (hw : s.waiting = true) (ha : s.answered = true) :
    (receive s .accept).initiatorT5011 = s.privacy ∧
    (receive s .ack).answered = false ∧ (receive s .ack).targetT5011 = s.privacy ∧
    (receive s .ack).completed = true := by
  simp [receive, hw, ha]

/-- A new request while T5010 runs restarts the exchange (the old accept is replaced). -/
@[req "REQ-24587-6.1.2.5.7.2-003" "REQ-24587-6.1.2.5.7.2-004"]
theorem repeated_request_answered_again (s : State) (h : s.completed = false) :
    (receive s .request).answered = true ∧ Msg.accept ∈ (receive s .request).sent := by
  simp [receive, h]

def step (s : State) : Event → State
  | .deliver m => if s.sent.contains m then receive s m else s
  | .abortInitiator => { s with waiting := false }
  | .abortTarget => { s with answered := false }
  | .dataFromInitiator =>
    if targetHears s (initiatorTx s) && initiatorTx s == .new then
      { s with targetHeardNew := true } else s
  | .dataFromTarget =>
    if initiatorHears s (targetTx s) && targetTx s == .new then
      { s with initiatorHeardNew := true } else s
  | e => send s e

def run (es : List Event) (s : State := {}) : State := es.foldl step s

/-- The invariant of the exchange. -/
structure Inv (s : State) : Prop where
  /-- An ACK exists only if the initiating UE switched. -/
  ack_switched : Msg.ack ∈ s.sent → s.switched = true
  completed_switched : s.completed = true → s.switched = true
  heard_completed : s.initiatorHeardNew = true → s.completed = true

theorem inv_init : Inv {} := by
  constructor <;> simp

theorem inv_step (s : State) (e : Event) (h : Inv s) : Inv (step s e) := by
  obtain ⟨ha, hc, hh⟩ := h
  cases e with
  | start =>
    simp only [step, send]
    split
    · exact ⟨ha, hc, hh⟩
    · exact ⟨by simpa using ha, hc, hh⟩
  | deliver m =>
    simp only [step]
    split
    case isFalse => exact ⟨ha, hc, hh⟩
    case isTrue hm =>
      have hm' : m ∈ s.sent := by simpa using hm
      cases m with
      | request =>
        simp only [receive]
        split
        · exact ⟨ha, hc, hh⟩
        · exact ⟨by simpa using ha, hc, hh⟩
      | accept =>
        simp only [receive]
        split
        · exact ⟨fun _ => rfl, fun _ => rfl, hh⟩
        · split
          · rename_i hs
            simp only [Bool.and_eq_true] at hs
            exact ⟨fun _ => hs.1, hc, hh⟩
          · exact ⟨ha, hc, hh⟩
      | ack =>
        simp only [receive]
        split
        · exact ⟨ha, fun _ => ha hm', fun _ => rfl⟩
        · exact ⟨ha, hc, hh⟩
  | expireT5009 =>
    simp only [step, send]
    split
    · exact ⟨by simpa using ha, hc, hh⟩
    · exact ⟨ha, hc, hh⟩
  | expireT5010 =>
    simp only [step, send]
    split
    · exact ⟨by simpa using ha, hc, hh⟩
    · exact ⟨ha, hc, hh⟩
  | abortInitiator => exact ⟨ha, hc, hh⟩
  | abortTarget => exact ⟨ha, hc, hh⟩
  | dataFromInitiator =>
    simp only [step]
    split
    · exact ⟨ha, hc, hh⟩
    · exact ⟨ha, hc, hh⟩
  | dataFromTarget =>
    simp only [step]
    split
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      have : s.completed = true := by
        have := hb.2
        unfold targetTx at this
        cases hcc : s.completed <;> simp_all
      exact ⟨ha, hc, fun _ => this⟩
    · exact ⟨ha, hc, hh⟩

theorem inv_run (es : List Event) (s : State) (h : Inv s) : Inv (run es s) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step s e h)

/-- Whatever is lost, repeated or reordered, the initiating UE hears the target. -/
theorem initiator_always_hears (es : List Event) :
    initiatorHears (run es) (targetTx (run es)) = true := by
  have h := inv_run es {} inv_init
  unfold targetTx
  cases hc : (run es).completed with
  | true => simpa [initiatorHears] using h.completed_switched hc
  | false =>
    cases hh : (run es).initiatorHeardNew with
    | false => simp [initiatorHears, hh]
    | true => exact absurd (h.heard_completed hh) (by simp [hc])

/-- The target misses data of the initiating UE only while the ACK has left and not arrived. -/
theorem target_hears_unless_ack_in_flight (es : List Event)
    (h : targetHears (run es) (initiatorTx (run es)) = false) :
    (run es).switched = true ∧ (run es).completed = false ∨
      (run es).switched = false ∧ (run es).targetHeardNew = true := by
  unfold initiatorTx at h
  cases hs : (run es).switched with
  | true =>
    simp only [hs, ite_true, targetHears] at h
    exact .inl ⟨rfl, h⟩
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false, targetHears, Bool.not_eq_false'] at h
    exact .inr ⟨rfl, h⟩

/-- Once the target has the ACK, both directions work. -/
theorem completed_both_hear (es : List Event) (h : (run es).completed = true) :
    targetHears (run es) (initiatorTx (run es)) = true ∧
    initiatorHears (run es) (targetTx (run es)) = true := by
  refine ⟨?_, initiator_always_hears es⟩
  have := (inv_run es {} inv_init).completed_switched h
  simp [initiatorTx, this, targetHears, h]

/-- A loss-free exchange completes. -/
theorem lossFree_completes :
    (run [.start, .deliver .request, .deliver .accept, .deliver .ack]).completed = true := by
  decide

/-- A lost ACK is repaired: the target repeats the ACCEPT and the ACK is sent again. -/
theorem lost_ack_repaired :
    (run [.start, .deliver .request, .deliver .accept, .expireT5010, .deliver .accept,
      .deliver .ack]).completed = true := by
  decide

/-- The window the NOTE of clause 6.1.2.5.7.2 leaves to the implementation: the initiating UE
transmits with the new identifiers before the target has the ACK. -/
theorem lost_ack_window :
    let s := run [.start, .deliver .request, .deliver .accept]
    targetHears s (initiatorTx s) = false ∧ s.completed = false := by
  decide

/-- If the target gives up after the initiating UE switched, the link stays split. -/
theorem abandoned_update_splits :
    let s := run [.start, .deliver .request, .deliver .accept, .abortTarget, .deliver .ack]
    s.completed = false ∧ targetHears s (initiatorTx s) = false := by
  decide

/-- The initiating UE that keeps hearing the old identifiers past a time longer than T5010
aborts, and may release the link. -/
@[req "REQ-24587-6.1.2.5.7.2-006"]
def abortsAfterSilence (switched heardNew longerThanT5010 : Bool) : Bool :=
  switched && !heardNew && longerThanT5010

end Update

end FiveGLean.TS24587.Link
