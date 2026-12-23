/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkEstablishment

/-!
# TS 24.587 clause 6.1.2.4: releasing a PC5 unicast link

The request with its cause and the new MSBs of the K NRP ID, the accept with the new LSBs,
the retransmission under T5002, and the local release after a radio link failure.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.Link (Supervision)
open FiveGLean.TS24587.IE (Cause)

/-- A UE's side of one link. -/
structure Endpoint where
  /-- The link context exists. -/
  alive : Bool := true
  /-- The lower layer was told that the link is released. -/
  lowerInformed : Bool := false
  /-- Running timers of this link. -/
  timers : List Nat := []
  /-- The K NRP ID in use. -/
  knrpId : Option (BitVec 32) := none
  deriving Repr, DecidableEq

/-- Local release: all timers of the link stop, the lower layer is informed and the context
is deleted after an implementation specific time. -/
def Endpoint.release (e : Endpoint) : Endpoint :=
  { e with alive := false, lowerInformed := true, timers := [] }

/-- After a radio link failure the link is released locally and the K NRP ID may be deleted
later. -/
@[req "REQ-24587-6.1.2.4.1-001"]
def onRadioLinkFailure (e : Endpoint) (deleteKnrpId : Bool) : Endpoint :=
  { e.release with knrpId := if deleteKnrpId then none else e.knrpId }

theorem radio_failure_releases (e : Endpoint) (d : Bool) :
    (onRadioLinkFailure e d).alive = false := rfl

/-! ## Initiation (clause 6.1.2.4.2) -/

inductive ReleaseTrigger where
  | upperLayers
  /-- No response in the modification, identifier update, re-keying or keep-alive. -/
  | unresponsivePeer
  | linkLimit
  | t5005Expiry
  deriving Repr, DecidableEq

inductive Strength where
  | shall | may
  deriving Repr, DecidableEq

/-- The upper layers' request for a known layer-2 ID with a link must be served; the other
triggers may. -/
@[req "REQ-24587-6.1.2.4.2-001" "REQ-24587-6.1.2.4.2-002" "REQ-24587-6.1.2.4.2-003"
  "REQ-24587-6.1.2.4.2-004"]
def releaseStrength : ReleaseTrigger → Strength
  | .upperLayers => .shall
  | .unresponsivePeer | .linkLimit | .t5005Expiry => .may

/-- The causes a release request may carry: #1, #2, #4, #5 and #111. -/
def releaseCauses : List Cause :=
  [.notAllowed, .noLongerNeeded, .connectionNotAvailable, .lackOfResources,
   .protocolErrorUnspecified]

structure ReleaseRequest where
  cause : Cause
  /-- The two most significant octets of the new K NRP ID. -/
  newMsb : BitVec 16
  deriving Repr, DecidableEq

structure ReleaseAccept where
  /-- The two least significant octets of the new K NRP ID. -/
  newLsb : BitVec 16
  deriving Repr, DecidableEq

structure ReleaseInitiator where
  ep : Endpoint := {}
  /-- The request in progress, with T5002. -/
  pending : Option (ReleaseRequest × Supervision) := none
  privacyRunning : Bool := false
  deriving Repr, DecidableEq

/-- The request: a cause among those allowed, the new MSBs of the K NRP ID; T5011 stops and
T5002 starts. -/
@[req "REQ-24587-6.1.2.4.2-005" "REQ-24587-6.1.2.4.2-006" "REQ-24587-6.1.2.4.2-007"
  "REQ-24587-6.1.2.4.2-008"]
def startRelease (s : ReleaseInitiator) (c : Cause) (msb : BitVec 16) :
    Option (ReleaseInitiator × ReleaseRequest) :=
  if s.ep.alive && s.pending.isNone && releaseCauses.contains c then
    some ({ s with pending := some (⟨c, msb⟩, .start), privacyRunning := false }, ⟨c, msb⟩)
  else none

theorem startRelease_cause (s s' : ReleaseInitiator) (c : Cause) (m : BitVec 16)
    (r : ReleaseRequest) (h : startRelease s c m = some (s', r)) : r.cause ∈ releaseCauses := by
  unfold startRelease at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    exact hc.2
  · simp at h

/-- The new K NRP ID: the MSBs chosen by the releasing UE and the LSBs chosen by its peer. -/
def newKnrpId (msb lsb : BitVec 16) : BitVec 32 := msb ++ lsb

/-! ## Acceptance and completion (clauses 6.1.2.4.3 and 6.1.2.4.4) -/

/-- The target stops the timers and other procedures of the link, answers with the new LSBs,
releases, and replaces the K NRP ID. -/
@[req "REQ-24587-6.1.2.4.3-001" "REQ-24587-6.1.2.4.3-002" "REQ-24587-6.1.2.4.3-003"
  "REQ-24587-6.1.2.4.3-004"]
def onReleaseRequest (e : Endpoint) (r : ReleaseRequest) (lsb : BitVec 16) :
    Endpoint × ReleaseAccept :=
  ({ e.release with knrpId := some (newKnrpId r.newMsb lsb) }, ⟨lsb⟩)

/-- The released link: lower layer informed, context deleted. -/
@[req "REQ-24587-6.1.2.4.3-005" "REQ-24587-6.1.2.4.3-006"]
theorem released_after_request (e : Endpoint) (r : ReleaseRequest) (l : BitVec 16) :
    (onReleaseRequest e r l).1.alive = false ∧
    (onReleaseRequest e r l).1.lowerInformed = true ∧
    (onReleaseRequest e r l).1.timers = [] := ⟨rfl, rfl, rfl⟩

/-- The target forms the new K NRP ID from the received MSBs and its own LSBs and replaces
the old one; it may use it in the next establishment. -/
@[req "REQ-24587-6.1.2.4.3-007" "REQ-24587-6.1.2.4.3-008" "REQ-24587-6.1.2.4.3-009"]
theorem target_knrpId (e : Endpoint) (r : ReleaseRequest) (l : BitVec 16) :
    (onReleaseRequest e r l).1.knrpId = some (newKnrpId r.newMsb l) := rfl

/-- On ACCEPT the initiating UE stops T5002, releases the link and forms the same new K NRP
ID. -/
@[req "REQ-24587-6.1.2.4.4-001" "REQ-24587-6.1.2.4.4-002" "REQ-24587-6.1.2.4.4-003"
  "REQ-24587-6.1.2.4.4-004"]
def onReleaseAccept (s : ReleaseInitiator) (a : ReleaseAccept) : ReleaseInitiator :=
  match s.pending with
  | some (r, _) =>
    { s with ep := { s.ep.release with knrpId := some (newKnrpId r.newMsb a.newLsb) },
             pending := none }
  | none => s

/-- A completed release leaves both ends released with the same new K NRP ID, which either may
send in a later establishment request. -/
@[req "REQ-24587-6.1.2.4.4-005" "REQ-24587-6.1.2.4.4-006"]
theorem release_agrees (s : ReleaseInitiator) (peer : Endpoint) (c : Cause) (msb lsb : BitVec 16)
    (s' : ReleaseInitiator) (r : ReleaseRequest) (h : startRelease s c msb = some (s', r)) :
    let t := onReleaseRequest peer r lsb
    let i := onReleaseAccept s' t.2
    i.ep.alive = false ∧ t.1.alive = false ∧ i.ep.knrpId = t.1.knrpId := by
  unfold startRelease at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · simp at h

/-! ## Abnormal cases (clause 6.1.2.4.5) -/

/-- T5002 expiry. With cause #4 the link is released locally at once; otherwise the request is
sent again until the maximum, then the link is released locally and the K NRP ID deleted. -/
@[req "REQ-24587-6.1.2.4.5.1-001" "REQ-24587-6.1.2.4.5.1-003" "REQ-24587-6.1.2.4.5.1-004"]
def onT5002 (max : Nat) (s : ReleaseInitiator) : ReleaseInitiator × Option ReleaseRequest :=
  match s.pending with
  | some (r, t) =>
    if r.cause == .connectionNotAvailable then
      ({ s with ep := { s.ep.release with knrpId := none }, pending := none }, none)
    else match t.expire max with
      | .aborted => ({ s with ep := { s.ep.release with knrpId := none }, pending := none }, none)
      | t' => ({ s with pending := some (r, t') }, some r)
  | none => (s, none)

/-- Whether a UE may send or receive on the link. -/
def mayUseLink (e : Endpoint) : Bool := e.alive

/-- After the local release nothing is sent or received on the link. -/
@[req "REQ-24587-6.1.2.4.5.1-002" "REQ-24587-6.1.2.4.5.1-005"]
theorem locally_released_unused (e : Endpoint) : mayUseLink e.release = false := rfl

/-- `n` expiries of T5002. -/
def t5002Expiries (max : Nat) : Nat → ReleaseInitiator → ReleaseInitiator
  | 0, s => s
  | n + 1, s => t5002Expiries max n (onT5002 max s).1

/-- An unanswered release still releases the link at the initiating UE. -/
theorem unanswered_release_releases (max : Nat) (s : ReleaseInitiator) (r : ReleaseRequest)
    (k : Nat) (hp : s.pending = some (r, .running k)) (hk : k ≤ max) :
    (t5002Expiries max (max - k + 1) s).ep.alive = false := by
  generalize hm : max - k = m
  induction m generalizing s k with
  | zero =>
    have hlt : ¬ k < max := by omega
    by_cases hc : r.cause = .connectionNotAvailable
    · simp [t5002Expiries, onT5002, hp, hc, Endpoint.release]
    · simp [t5002Expiries, onT5002, hp, hc, Supervision.expire, hlt, Endpoint.release]
  | succ m ih =>
    have hlt : k < max := by omega
    rw [t5002Expiries]
    by_cases hc : r.cause = .connectionNotAvailable
    · have step : (onT5002 max s).1 =
          { s with ep := { s.ep.release with knrpId := none }, pending := none } := by
        simp [onT5002, hp, hc]
      have gone : ∀ n (x : ReleaseInitiator), x.pending = none →
          (t5002Expiries max n x) = x := by
        intro n
        induction n with
        | zero => intro x _; rfl
        | succ n ih => intro x hx; rw [t5002Expiries]; simp [onT5002, hx, ih x hx]
      rw [step, gone _ _ rfl]
      rfl
    · have step : (onT5002 max s).1 = { s with pending := some (r, .running (k + 1)) } := by
        simp [onT5002, hp, hc, Supervision.expire, hlt]
      rw [step]
      exact ih _ (k + 1) rfl (by omega) (by omega)

end FiveGLean.TS24587.Link
