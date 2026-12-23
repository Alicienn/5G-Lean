/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkRelease

/-!
# TS 24.587 clause 6.1.2.8: keeping a PC5 unicast link alive

The initiating UE checks the link with a counter under T5003 and T5004; the target UE answers,
may use pending data as an implicit answer, and supervises the peer's inactivity with T5005.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.Link (Supervision)

structure KeepaliveRequest where
  counter : Nat
  maxInactivity : Option Nat
  deriving Repr, DecidableEq

structure KeepaliveResponse where
  counter : Nat
  deriving Repr, DecidableEq

structure Keepalive where
  linkExists : Bool := true
  counter : Nat := 0
  t5003 : Bool := false
  /-- T5004, with the counter value last sent. -/
  t5004 : Option Supervision := none
  /-- The link was released locally. -/
  released : Bool := false
  deriving Repr, DecidableEq

/-- After establishment the counter is zero and T5003 runs. -/
@[req "REQ-24587-6.1.2.8.2-005"]
def afterEstablishment : Keepalive := { t5003 := true }

theorem afterEstablishment_zero : afterEstablishment.counter = 0 := rfl

/-- Anything received from the peer (re)starts T5003. -/
@[req "REQ-24587-6.1.2.8.2-004"]
def onReception (s : Keepalive) : Keepalive := { s with t5003 := true }

/-- Why the procedure starts. -/
inductive KeepaliveTrigger where
  | t5003Expiry
  /-- A request of the lower layers to check the link. -/
  | lowerLayers
  | upperLayers
  deriving Repr, DecidableEq

/-- There must be a link, and no request outstanding. -/
@[req "REQ-24587-6.1.2.8.2-001" "REQ-24587-6.1.2.8.2-002" "REQ-24587-6.1.2.8.2-006"
  "REQ-24587-6.1.2.8.2-013"]
def mayStartKeepalive (s : Keepalive) (_ : KeepaliveTrigger) : Bool :=
  s.linkExists && !s.t5004.any (·.isRunning)

/-- The triggers of the procedure: T5003 expiry always, lower and upper layer requests
optionally. -/
@[req "REQ-24587-6.1.2.8.2-007" "REQ-24587-6.1.2.8.2-008" "REQ-24587-6.1.2.8.2-014"]
def triggerAccepted (lowerSupported upperSupported : Bool) : KeepaliveTrigger → Bool
  | .t5003Expiry => true
  | .lowerLayers => lowerSupported
  | .upperLayers => upperSupported

/-- The keep-alive counter and, optionally, the maximum inactivity period of the sender; T5003
stops and T5004 starts. -/
@[req "REQ-24587-6.1.2.8.2-009" "REQ-24587-6.1.2.8.2-010" "REQ-24587-6.1.2.8.2-011"
  "REQ-24587-6.1.2.8.2-012"]
def startKeepalive (s : Keepalive) (maxInactivity : Option Nat) (t : KeepaliveTrigger) :
    Option (Keepalive × KeepaliveRequest) :=
  if mayStartKeepalive s t then
    some ({ s with t5003 := false, t5004 := some .start }, ⟨s.counter, maxInactivity⟩)
  else none

/-- T5003 also manages the periodic initiation. -/
@[req "REQ-24587-6.1.2.8.2-003"]
theorem t5003_stops_on_request (s s' : Keepalive) (m : Option Nat) (t : KeepaliveTrigger)
    (r : KeepaliveRequest) (h : startKeepalive s m t = some (s', r)) :
    s'.t5003 = false ∧ r.counter = s.counter := by
  unfold startKeepalive at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp at h

/-! ## The target (clause 6.1.2.8.3) -/

structure KeepaliveTarget where
  /-- T5005 with its value. -/
  t5005 : Option Nat := none
  /-- The counter of the last response. -/
  lastCounter : Nat := 0
  /-- A signalling message or user data waits to be sent to the peer. -/
  pendingData : Bool := false
  deriving Repr, DecidableEq

inductive TargetAction where
  | respond (r : KeepaliveResponse)
  /-- The pending message or data is sent and counts as the response. -/
  | sendPending
  | discard
  deriving Repr, DecidableEq

/-- A request with an older counter is discarded. A maximum inactivity period (re)starts T5005
with it. Pending data is sent and counts as the answer; otherwise the response echoes the
counter. -/
@[req "REQ-24587-6.1.2.8.3-001" "REQ-24587-6.1.2.8.3-002" "REQ-24587-6.1.2.8.3-003"
  "REQ-24587-6.1.2.8.3-004"]
def onKeepaliveRequest (s : KeepaliveTarget) (r : KeepaliveRequest) :
    KeepaliveTarget × TargetAction :=
  if r.counter < s.lastCounter then (s, .discard)
  else
    let s' := { s with t5005 := r.maxInactivity <|> s.t5005, lastCounter := r.counter }
    if s.pendingData then ({ s' with pendingData := false }, .sendPending)
    else (s', .respond ⟨r.counter⟩)

@[req "REQ-24587-6.1.2.8.5.2-004"]
theorem stale_request_discarded (s : KeepaliveTarget) (r : KeepaliveRequest)
    (h : r.counter < s.lastCounter) : onKeepaliveRequest s r = (s, .discard) := by
  simp [onKeepaliveRequest, h]

@[req "REQ-24587-6.1.2.8.5.2-005" "REQ-24587-6.1.2.8.5.2-006" "REQ-24587-6.1.2.8.5.2-007"]
theorem pending_data_answers (s : KeepaliveTarget) (r : KeepaliveRequest)
    (h : ¬ r.counter < s.lastCounter) (hp : s.pendingData = true) :
    (onKeepaliveRequest s r).2 = .sendPending ∧
    (onKeepaliveRequest s r).1.t5005 = (r.maxInactivity <|> s.t5005) := by
  simp [onKeepaliveRequest, h, hp]

/-- Anything received from the initiating UE restarts T5005 with the period in force. -/
@[req "REQ-24587-6.1.2.8.3-005"]
def onTargetReception (s : KeepaliveTarget) : Option Nat := s.t5005

/-- On T5005 expiry the target checks the link itself or releases it. -/
inductive Inactivity where
  | keepalive | release
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.8.5.2-001" "REQ-24587-6.1.2.8.5.2-002" "REQ-24587-6.1.2.8.5.2-003"]
def onT5005 (checkFirst : Bool) : Inactivity := if checkFirst then .keepalive else .release

/-! ## Completion and abnormal cases at the initiator (clauses 6.1.2.8.4 and 6.1.2.8.5.1) -/

/-- A response with the counter sent stops T5004, starts T5003 and increments the counter. A
response with another counter, or with T5004 not running, is discarded. -/
@[req "REQ-24587-6.1.2.8.4-001" "REQ-24587-6.1.2.8.5.1-004" "REQ-24587-6.1.2.8.5.1-006"]
def onKeepaliveResponse (s : Keepalive) (r : KeepaliveResponse) : Keepalive :=
  if !s.t5004.any (·.isRunning) then s
  else if r.counter != s.counter then s
  else { s with t5004 := none, t5003 := true, counter := s.counter + 1 }

theorem wrong_counter_discarded (s : Keepalive) (r : KeepaliveResponse)
    (h : r.counter ≠ s.counter) : onKeepaliveResponse s r = s := by
  simp [onKeepaliveResponse, h]

/-- Another message from the peer while T5004 runs counts as the answer. -/
@[req "REQ-24587-6.1.2.8.5.1-005"]
def onOtherMessage (s : Keepalive) : Keepalive :=
  if s.t5004.any (·.isRunning) then
    { s with t5004 := none, t5003 := true, counter := s.counter + 1 }
  else s

/-- T5004 expiry: retransmit with the same counter; after the maximum the procedure is aborted
and the link released locally. -/
@[req "REQ-24587-6.1.2.8.5.1-001" "REQ-24587-6.1.2.8.5.1-002"]
def onT5004 (max : Nat) (s : Keepalive) : Keepalive × Option KeepaliveRequest :=
  match s.t5004 with
  | some t =>
    match t.expire max with
    | .aborted => ({ s with t5004 := none, released := true, linkExists := false }, none)
    | t' => ({ s with t5004 := some t' }, some ⟨s.counter, none⟩)
  | none => (s, none)

/-- When the link is no longer needed the procedure is aborted and the link released. -/
@[req "REQ-24587-6.1.2.8.5.1-003"]
def onKeepaliveNeedGone (s : Keepalive) : Keepalive × Bool :=
  ({ s with t5004 := none }, true)

/-- `n` expiries of T5004. -/
def t5004Expiries (max : Nat) : Nat → Keepalive → Keepalive
  | 0, s => s
  | n + 1, s => t5004Expiries max n (onT5004 max s).1

/-- An unanswered keep-alive ends with the link released. -/
theorem unanswered_keepalive_releases (max : Nat) (s : Keepalive) (k : Nat)
    (h : s.t5004 = some (.running k)) (hk : k ≤ max) :
    (t5004Expiries max (max - k + 1) s).released = true := by
  generalize hm : max - k = m
  induction m generalizing s k with
  | zero =>
    have : ¬ k < max := by omega
    simp [t5004Expiries, onT5004, h, Supervision.expire, this]
  | succ m ih =>
    have hlt : k < max := by omega
    have step : (onT5004 max s).1 = { s with t5004 := some (.running (k + 1)) } := by
      simp [onT5004, h, Supervision.expire, hlt]
    rw [t5004Expiries, step]
    exact ih _ (k + 1) rfl (by omega) (by omega)

/-- A loss-free round keeps the link and advances the counter on both sides. -/
theorem keepalive_round (s : Keepalive) (t : KeepaliveTarget) (m : Option Nat)
    (s' : Keepalive) (r : KeepaliveRequest) (h : startKeepalive s m .t5003Expiry = some (s', r))
    (ht : t.lastCounter ≤ s.counter) (hp : t.pendingData = false) :
    ∃ t' resp, onKeepaliveRequest t r = (t', .respond resp) ∧
      (onKeepaliveResponse s' resp).counter = s.counter + 1 ∧
      (onKeepaliveResponse s' resp).t5003 = true := by
  unfold startKeepalive at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨{ t with t5005 := m <|> t.t5005, lastCounter := s.counter }, ⟨s.counter⟩, ?_, ?_, ?_⟩
    · simp [onKeepaliveRequest, Nat.not_lt.2 ht, hp]
    · simp [onKeepaliveResponse, Supervision.start, Supervision.isRunning]
    · simp [onKeepaliveResponse, Supervision.start, Supervision.isRunning]
  · simp at h

end FiveGLean.TS24587.Link
