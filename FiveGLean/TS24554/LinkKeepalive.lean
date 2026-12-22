/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.LinkModification

/-!
# TS 24.554 clause 7.2.5: the direct link keep-alive procedure

The initiator runs T5084 (idle link) and T5085 (awaiting the response) with a counter;
the target runs T5086 for the maximum inactivity period the initiator announced.
-/

namespace FiveGLean.TS24554.Link

structure Keepalive where
  linkExists : Bool := true
  counter : Nat := 0
  t5084 : Bool := true
  t5085 : Supervision := .idle
  deriving Repr, DecidableEq

/-- The procedure needs a link, and the initiator manages T5084 and the counter. -/
@[req "REQ-24554-7.2.5.2-001" "REQ-24554-7.2.5.2-002" "REQ-24554-7.2.5.2-003"]
def mayKeepalive (k : Keepalive) : Bool := k.linkExists

/-- Any signalling or user data from the peer restarts T5084. -/
@[req "REQ-24554-7.2.5.2-004"]
def onPeerTraffic (k : Keepalive) : Keepalive := { k with t5084 := true }

@[req "REQ-24554-7.2.5.2-005"]
def afterEstablishment : Keepalive := { counter := 0 }

@[req "REQ-24554-7.2.5.2-006" "REQ-24554-7.2.5.2-007" "REQ-24554-7.2.5.2-008"]
def keepaliveDue (t5084Expired lowerLayerAsks : Bool) : Bool := t5084Expired || lowerLayerAsks

structure KeepaliveRequest where
  counter : Nat
  maxInactivity : Option Nat := none
  deriving Repr, DecidableEq

/-- Stop T5084, send the counter and optionally the inactivity period, start T5085; no
second request while T5085 runs. -/
@[req "REQ-24554-7.2.5.2-009" "REQ-24554-7.2.5.2-010" "REQ-24554-7.2.5.2-011"
  "REQ-24554-7.2.5.2-012"]
def sendKeepalive (k : Keepalive) (inactivity : Option Nat) :
    Option (Keepalive × KeepaliveRequest) :=
  if k.t5085.isRunning then none
  else some ({ k with t5084 := false, t5085 := .start }, ⟨k.counter, inactivity⟩)

@[req "REQ-24554-7.2.5.2-013"]
theorem sendKeepalive_one_at_a_time (k : Keepalive) (i : Option Nat)
    (h : k.t5085.isRunning = true) : sendKeepalive k i = none := by simp [sendKeepalive, h]

structure KeepaliveResponse where
  counter : Nat
  deriving Repr, DecidableEq

/-- The target answers with the received counter and restarts its inactivity timer. -/
@[req "REQ-24554-7.2.5.3-001" "REQ-24554-7.2.5.3-002" "REQ-24554-7.2.5.3-003"]
def answerKeepalive (r : KeepaliveRequest) : KeepaliveResponse := ⟨r.counter⟩

structure TargetTimers where
  /-- The value T5086 is started with. -/
  t5086 : Option Nat := none
  /-- Time left before T5086 expires. -/
  remaining : Option Nat := none
  deriving Repr, DecidableEq

/-- The announced maximum inactivity period starts or restarts T5086. -/
@[req "REQ-24554-7.2.5.3-004" "REQ-24554-7.2.5.5.2-007"]
def onInactivity (t : TargetTimers) (r : KeepaliveRequest) : TargetTimers :=
  match r.maxInactivity with
  | some v => { t5086 := some v, remaining := some v }
  | none => t

/-- Any signalling or user data from the initiator restarts a running T5086 with the
announced period. -/
@[req "REQ-24554-7.2.5.3-005"]
def onInitiatorTraffic (t : TargetTimers) : TargetTimers :=
  { t with remaining := t.t5086 }

theorem onInitiatorTraffic_restarts (t : TargetTimers) :
    (onInitiatorTraffic t).remaining = (onInitiatorTraffic t).t5086 := rfl

/-- A matching response stops T5085, restarts T5084 and increments the counter. -/
@[req "REQ-24554-7.2.5.4-001"]
def onKeepaliveResponse (k : Keepalive) (r : KeepaliveResponse) : Keepalive :=
  if r.counter = k.counter ∧ k.t5085.isRunning then
    { k with t5085 := .idle, t5084 := true, counter := k.counter + 1 }
  else k

theorem keepalive_round (k : Keepalive) (i : Option Nat) (k' : Keepalive)
    (m : KeepaliveRequest) (h : sendKeepalive k i = some (k', m)) :
    (onKeepaliveResponse k' (answerKeepalive m)).counter = k.counter + 1 := by
  unfold sendKeepalive at h
  split at h
  · cases h
  · cases h
    simp [onKeepaliveResponse, answerKeepalive, Supervision.start, Supervision.isRunning]

/-! ## Abnormal cases (7.2.5.5) -/

/-- T5085 expiry retransmits with the same counter; after the maximum the link is released
locally. -/
@[req "REQ-24554-7.2.5.5.1-001" "REQ-24554-7.2.5.5.1-002"]
def onT5085 (max : Nat) (k : Keepalive) : Keepalive × Option KeepaliveRequest :=
  match k.t5085.expire max with
  | .aborted => ({ k with t5085 := .aborted, linkExists := false }, none)
  | s => ({ k with t5085 := s }, some ⟨k.counter, none⟩)

theorem onT5085_same_counter (max : Nat) (k : Keepalive) (r : KeepaliveRequest)
    (h : (onT5085 max k).2 = some r) : r.counter = k.counter := by
  unfold onT5085 at h; split at h <;> cases h <;> rfl

inductive Disturbance where
  /-- A condition calling for release arises during the procedure. -/
  | releaseNeeded
  /-- The response arrives after the procedure ended, or does not match. -/
  | unexpectedResponse
  /-- Other traffic from the peer during the procedure shows the link is alive. -/
  | peerTraffic
  deriving Repr, DecidableEq

@[req "REQ-24554-7.2.5.5.1-003" "REQ-24554-7.2.5.5.1-004" "REQ-24554-7.2.5.5.1-005"
  "REQ-24554-7.2.5.5.1-006"]
def onDisturbance (k : Keepalive) : Disturbance → Keepalive × Bool
  | .releaseNeeded => ({ k with t5085 := .idle }, true)
  | .unexpectedResponse => (k, false)
  | .peerTraffic => ({ k with t5085 := .idle, t5084 := true, counter := k.counter + 1 }, false)

/-- A target whose T5086 expires checks the link or releases it. -/
@[req "REQ-24554-7.2.5.5.2-001" "REQ-24554-7.2.5.5.2-002" "REQ-24554-7.2.5.5.2-003"]
def onT5086 (check : Bool) : String := if check then "keep-alive" else "release"

/-- A request on a link that is being released is discarded. -/
@[req "REQ-24554-7.2.5.5.2-004"]
def discardRequest (releasing : Bool) : Bool := releasing

/-- Signalling or data already queued may stand for the response, which is then skipped. -/
@[req "REQ-24554-7.2.5.5.2-005" "REQ-24554-7.2.5.5.2-006"]
def implicitResponse (hasPendingTraffic : Bool) : Bool := hasPendingTraffic

end FiveGLean.TS24554.Link
