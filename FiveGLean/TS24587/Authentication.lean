/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkEstablishment

/-!
# TS 24.587 clause 6.1.2.6: authentication over a PC5 unicast link

Mutual authentication of the two UEs, deriving a new K NRP, during establishment or
re-keying. The authentication method and its containers come from the upper layers and are
uninterpreted. The initiating UE of this procedure is the target of the establishment.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.Link (Supervision)
open FiveGLean.TS24587.IE (Cause)

/-! ## Initiation (clause 6.1.2.6.2) -/

/-- Why the authentication is started. -/
structure AuthTrigger where
  /-- A DIRECT LINK ESTABLISHMENT REQUEST from the peer. -/
  fromEstablishment : Bool := true
  /-- It names the UE, or names nobody and the UE is interested in the service. -/
  namesMe : Bool := true
  noTarget : Bool := false
  interested : Bool := false
  /-- The request has no K NRP ID the UE holds, or the UE derives a new K NRP. -/
  noUsableKnrp : Bool := true
  /-- A DIRECT LINK REKEYING REQUEST with a Re-authentication indication. -/
  reauthentication : Bool := false
  deriving Repr, DecidableEq

/-- The preconditions, when the UE decided on non-null integrity protection. -/
@[req "REQ-24587-6.1.2.6.2-001" "REQ-24587-6.1.2.6.2-002" "REQ-24587-6.1.2.6.2-003"
  "REQ-24587-6.1.2.6.2-004"]
def mayAuthenticate (t : AuthTrigger) : Bool :=
  if t.fromEstablishment then
    (t.namesMe || (t.noTarget && t.interested)) && t.noUsableKnrp
  else t.reauthentication

@[req "REQ-24587-6.1.2.6.2-005"]
theorem rekeying_authentication (t : AuthTrigger) (h : t.fromEstablishment = false) :
    mayAuthenticate t = t.reauthentication := by
  simp [mayAuthenticate, h]

structure AuthRequest where
  keyContainer : List UInt8
  deriving Repr, DecidableEq

structure AuthResponse where
  keyContainer : List UInt8
  deriving Repr, DecidableEq

structure AuthInitiator where
  t5006 : Option Supervision := none
  /-- The procedure that triggered the authentication is still going. -/
  outer : Bool := true
  deriving Repr, DecidableEq

/-- The request with the key establishment information container; T5006 starts, and no second
request while it runs. -/
@[req "REQ-24587-6.1.2.6.2-006" "REQ-24587-6.1.2.6.2-007" "REQ-24587-6.1.2.6.2-008"
  "REQ-24587-6.1.2.6.2-009"]
def startAuthentication (s : AuthInitiator) (container : List UInt8) :
    Option (AuthInitiator × AuthRequest) :=
  if s.t5006.any (·.isRunning) then none
  else some ({ s with t5006 := some .start }, ⟨container⟩)

@[req "REQ-24587-6.1.2.6.2-010"]
theorem no_second_request (s : AuthInitiator) (c : List UInt8) (n : Nat)
    (h : s.t5006 = some (.running n)) : startAuthentication s c = none := by
  simp [startAuthentication, h, Supervision.isRunning]

/-! ## Acceptance, rejection and failure (clauses 6.1.2.6.3 to 6.1.2.6.5A) -/

structure AuthTarget where
  /-- The initiating UE's layer-2 ID in use. -/
  peerL2 : L2Id
  links : Nat := 0
  maxLinks : Nat := 8
  outer : Bool := true
  /-- The upper layers were told that authentication failed. -/
  failureReported : Bool := false
  deriving Repr, DecidableEq

inductive AuthAnswer where
  | response (r : AuthResponse)
  | reject (cause : Cause)
  deriving Repr, DecidableEq

/-- A newly assigned layer-2 ID of the initiating UE replaces the old one. -/
@[req "REQ-24587-6.1.2.6.3-001"]
def onNewL2 (s : AuthTarget) (l2 : Option L2Id) : AuthTarget :=
  { s with peerL2 := l2.getD s.peerL2 }

/-- The target answers with a response holding its container when it accepts the request and
has room for one more link; when the establishment would exceed the maximum it rejects with
"lack of resources", else with "authentication failure". -/
@[req "REQ-24587-6.1.2.6.3-002" "REQ-24587-6.1.2.6.3-003" "REQ-24587-6.1.2.6.3-004"
  "REQ-24587-6.1.2.6.3-005"]
def onAuthRequest (s : AuthTarget) (acceptable : Bool) (duringEstablishment : Bool)
    (container : List UInt8) : AuthAnswer :=
  if duringEstablishment && decide (s.maxLinks ≤ s.links) then .reject .lackOfResources
  else if acceptable then .response ⟨container⟩
  else .reject .authenticationFailure

@[req "REQ-24587-6.1.2.6.5-001" "REQ-24587-6.1.2.6.5-002" "REQ-24587-6.1.2.6.5-003"
  "REQ-24587-6.1.2.6.5-004"]
theorem reject_causes (s : AuthTarget) (a d : Bool) (c : List UInt8) (k : Cause)
    (h : onAuthRequest s a d c = .reject k) :
    k = .authenticationFailure ∨ k = .lackOfResources := by
  unfold onAuthRequest at h
  split at h
  · exact .inr (by injection h with h; exact h.symm)
  split at h
  · simp at h
  · exact .inl (by injection h with h; exact h.symm)

/-- After rejecting, the target aborts the establishment if it was addressed to it. -/
@[req "REQ-24587-6.1.2.6.5-005"]
def targetAbortsAfterReject (duringEstablishment targetInfo : Bool) : Bool :=
  duringEstablishment && targetInfo

/-- The initiating UE stops T5006; on a reject it aborts the triggering procedure. -/
@[req "REQ-24587-6.1.2.6.4-001" "REQ-24587-6.1.2.6.5-006"]
def onAuthAnswer (s : AuthInitiator) : AuthAnswer → AuthInitiator
  | .response _ => { s with t5006 := s.t5006.map (·.stop) }
  | .reject _ => { s with t5006 := s.t5006.map (·.stop), outer := false }

structure AuthFailure where
  keyContainer : Option (List UInt8)
  deriving Repr, DecidableEq

/-- A response the initiating UE cannot accept: stop T5006, send AUTHENTICATION FAILURE with
the container if the upper layers give one, and abort the triggering procedure. -/
@[req "REQ-24587-6.1.2.6.5A-001" "REQ-24587-6.1.2.6.5A-002" "REQ-24587-6.1.2.6.5A-003"
  "REQ-24587-6.1.2.6.5A-004"]
def onBadResponse (s : AuthInitiator) (container : Option (List UInt8)) :
    AuthInitiator × AuthFailure :=
  ({ s with t5006 := s.t5006.map (·.stop), outer := false }, ⟨container⟩)

/-- The target, on AUTHENTICATION FAILURE during an establishment addressed to it, aborts it
and tells the upper layers that authentication failed. -/
@[req "REQ-24587-6.1.2.6.5A-005"]
def onAuthFailure (s : AuthTarget) (duringEstablishment targetInfo : Bool) : AuthTarget :=
  if duringEstablishment && targetInfo then { s with outer := false, failureReported := true }
  else s

/-! ## Abnormal cases (clause 6.1.2.6.6) -/

/-- T5006 expiry: retransmit until the maximum, then abort the authentication and the
procedure that triggered it. -/
@[req "REQ-24587-6.1.2.6.6.1-001" "REQ-24587-6.1.2.6.6.1-002"]
def onT5006 (max : Nat) (s : AuthInitiator) : AuthInitiator × Bool :=
  match s.t5006 with
  | some t =>
    match t.expire max with
    | .aborted => ({ t5006 := some .aborted, outer := false }, false)
    | t' => ({ s with t5006 := some t' }, t'.isRunning)
  | none => (s, false)

@[req "REQ-24587-6.1.2.6.6.1-003"]
def onAuthNeedGone (s : AuthInitiator) : AuthInitiator := { s with t5006 := none, outer := false }

theorem authentication_ends (max : Nat) (s : AuthInitiator) (h : s.t5006 = some (.running max)) :
    (onT5006 max s).1.outer = false := by
  simp [onT5006, h, Supervision.expire]

end FiveGLean.TS24587.Link
