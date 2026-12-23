/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.SecurityMode

/-!
# TS 24.587 clauses 6.1.2.10 and 6.1.2.11: re-keying and security handling

A re-keying derives a new session key (and possibly a new K NRP) for an existing link. The old
context stays in use until the UE that received the request runs security mode control. The
checks of clause 6.1.2.11.3 decide which received messages are processed at all.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.Link (Supervision)

/-! ## Initiation and response (clauses 6.1.2.10.2 to 6.1.2.10.4) -/

structure RekeyState where
  linkExists : Bool := true
  t5007 : Bool := false
  t5008 : Option Supervision := none
  /-- Algorithms in use: whether integrity protection is the null algorithm. -/
  nullIntegrity : Bool := false
  deriving Repr, DecidableEq

inductive RekeyTrigger where
  | refreshSessionKey
  | refreshKnrp
  | lowerLayers
  deriving Repr, DecidableEq

/-- There is a link, and for a refresh wished by the UE neither T5007 nor T5008 runs. -/
@[req "REQ-24587-6.1.2.10.2-001" "REQ-24587-6.1.2.10.2-002"]
def mayRekey (s : RekeyState) (t : RekeyTrigger) : Bool :=
  s.linkExists &&
  match t with
  | .lowerLayers => true
  | _ => !s.t5007 && !s.t5008.any (·.isRunning)

structure RekeyRequest where
  keyContainer : Bool
  nonce1 : Option Nat
  capabilities : Nat
  msbSessId : Option Nat
  reauthentication : Bool
  deriving Repr, DecidableEq

/-- The key material goes only when the null integrity algorithm is not in use; the
capabilities always; a re-authentication indication when a new K NRP is wanted. -/
@[req "REQ-24587-6.1.2.10.2-003" "REQ-24587-6.1.2.10.2-004" "REQ-24587-6.1.2.10.2-005"
  "REQ-24587-6.1.2.10.2-006"]
def buildRekeyRequest (s : RekeyState) (capabilities nonce msb : Nat) (newKnrp : Bool) :
    RekeyRequest :=
  { keyContainer := !s.nullIntegrity
    nonce1 := if s.nullIntegrity then none else some nonce
    capabilities := capabilities
    msbSessId := if s.nullIntegrity then none else some msb
    reauthentication := newKnrp }

@[req "REQ-24587-6.1.2.10.2-007" "REQ-24587-6.1.2.10.2-008"]
theorem rekey_request_contents (s : RekeyState) (c n m : Nat) (k : Bool) :
    ((buildRekeyRequest s c n m k).msbSessId.isSome = true ↔ s.nullIntegrity = false) ∧
    (buildRekeyRequest s c n m k).reauthentication = k := by
  refine ⟨?_, rfl⟩
  simp only [buildRekeyRequest]
  split <;> simp_all

/-- The request is sent and T5008 starts; no second request while it runs. -/
@[req "REQ-24587-6.1.2.10.2-009" "REQ-24587-6.1.2.10.2-010"]
def startRekey (s : RekeyState) (t : RekeyTrigger) (capabilities nonce msb : Nat)
    (newKnrp : Bool) : Option (RekeyState × RekeyRequest) :=
  if mayRekey s t && !s.t5008.any (·.isRunning) then
    some ({ s with t5008 := some .start }, buildRekeyRequest s capabilities nonce msb newKnrp)
  else none

theorem no_second_rekey (s : RekeyState) (t : RekeyTrigger) (c n m : Nat) (k : Bool) (j : Nat)
    (h : s.t5008 = some (.running j)) : startRekey s t c n m k = none := by
  simp [startRekey, h, Supervision.isRunning]

/-- What the target does on a re-keying request, in order. -/
inductive RekeyStep where
  | deriveKnrp
  | authenticate
  | securityModeControl
  | respond
  deriving Repr, DecidableEq

/-- A re-authentication indication asks for a new K NRP, possibly with authentications; then
security mode control; then the response. -/
@[req "REQ-24587-6.1.2.10.3-001" "REQ-24587-6.1.2.10.3-002" "REQ-24587-6.1.2.10.3-003"
  "REQ-24587-6.1.2.10.3-004"]
def rekeyPlan (r : RekeyRequest) (authentications : Nat) : List RekeyStep :=
  (if r.reauthentication then
    .deriveKnrp :: List.replicate authentications .authenticate
  else []) ++ [.securityModeControl, .respond]

theorem rekey_responds_after_smc (r : RekeyRequest) (n : Nat) :
    ∃ pre, rekeyPlan r n = pre ++ [.securityModeControl, .respond] := ⟨_, rfl⟩

structure RekeyResponse where
  integrity : Option Nrpik
  deriving Repr, DecidableEq

/-- The response goes to the lower layers protected with the new context. -/
@[req "REQ-24587-6.1.2.10.3-005"]
def rekeyResponse (newKeys : Keys) : RekeyResponse := ⟨newKeys.nrpik⟩

structure RekeyInitiator where
  t5008 : Option Supervision
  oldKeys : Option Keys
  newKeys : Keys
  deriving Repr, DecidableEq

/-- The initiator stops T5008, checks the response with the new NRPIK and deletes the old
context. -/
@[req "REQ-24587-6.1.2.10.4-001" "REQ-24587-6.1.2.10.4-002"]
def onRekeyResponse (s : RekeyInitiator) (r : RekeyResponse) : RekeyInitiator × Bool :=
  if r.integrity != s.newKeys.nrpik then (s, false)
  else ({ s with t5008 := s.t5008.map (·.stop), oldKeys := none }, true)

theorem rekey_deletes_old (s : RekeyInitiator) :
    (onRekeyResponse s (rekeyResponse s.newKeys)).1.oldKeys = none := by
  simp [onRekeyResponse, rekeyResponse]

/-! ## Abnormal cases (clause 6.1.2.10.5) -/

structure RekeyPending where
  t5008 : Option Supervision
  request : RekeyRequest
  /-- The lower layer holds a security context for the link. -/
  protection : Bool := true
  mayRelease : Bool := false
  deriving Repr, DecidableEq

/-- T5008 expiry: retransmit, after the maximum abort, deactivate the protection and possibly
release the link. -/
@[req "REQ-24587-6.1.2.10.5-001" "REQ-24587-6.1.2.10.5-002"]
def onT5008 (max : Nat) (s : RekeyPending) : RekeyPending × Option RekeyRequest :=
  match s.t5008 with
  | some t =>
    match t.expire max with
    | .aborted => ({ s with t5008 := some .aborted, protection := false, mayRelease := true },
        none)
    | t' => ({ s with t5008 := some t' }, some s.request)
  | none => (s, none)

@[req "REQ-24587-6.1.2.10.5-003"]
def onRekeyNeedGone (s : RekeyPending) : RekeyPending :=
  { s with t5008 := none, protection := false }

/-- An identifier update request received during a re-keying takes precedence. -/
@[req "REQ-24587-6.1.2.10.5-004"]
def onIdentifierUpdateDuringRekey (s : RekeyPending) : RekeyPending :=
  { s with t5008 := s.t5008.map (·.stop) }

theorem unanswered_rekey_ends (max : Nat) (s : RekeyPending) (h : s.t5008 = some (.running max)) :
    (onT5008 max s).1.protection = false := by
  simp [onT5008, h, Supervision.expire]

/-! ## Change of security keys (clause 6.1.2.11.2.3) -/

/-- Which context protects a message during a re-keying. -/
inductive KeyUse where
  | old
  /-- Integrity protected with the new context, not ciphered. -/
  | newUnciphered
  | new
  deriving Repr, DecidableEq

inductive Phase where
  /-- Before the security mode command of the re-keying. -/
  | beforeSmc
  | command
  | afterCommand
  deriving Repr, DecidableEq

/-- Both UEs use the old context until security mode control starts; the command is new but
unciphered; the complete and everything after is new. -/
@[req "REQ-24587-6.1.2.11.2.3-001" "REQ-24587-6.1.2.11.2.3-002" "REQ-24587-6.1.2.11.2.3-003"]
def keyUse : Phase → KeyUse
  | .beforeSmc => .old
  | .command => .newUnciphered
  | .afterCommand => .new

/-! ## Checking of received messages (clause 6.1.2.11.3) -/

inductive MsgKind where
  | establishmentRequest
  | establishmentReject
  | authenticationRequest
  | authenticationResponse
  | authenticationReject
  | securityModeReject
  | authenticationFailure
  | securityModeCommand
  | other
  deriving Repr, DecidableEq

/-- The messages that may arrive before security is activated. -/
def MsgKind.unprotectedAllowed : MsgKind → Bool
  | .establishmentRequest | .establishmentReject | .authenticationRequest
  | .authenticationResponse | .authenticationReject | .securityModeReject
  | .authenticationFailure => true
  | .securityModeCommand | .other => false

structure Protection where
  /-- Non-null integrity protection is activated for the link. -/
  integrityActive : Bool
  cipheringActive : Bool
  deriving Repr, DecidableEq

structure Received where
  kind : MsgKind
  integrityProtected : Bool
  ciphered : Bool
  /-- The result of the integrity check. -/
  integrityOk : Bool
  deriving Repr, DecidableEq

/-- Whether a received PC5 signalling message is processed. The security mode command is
checked by the security mode control procedure itself. -/
@[req "REQ-24587-6.1.2.11.3-001" "REQ-24587-6.1.2.11.3-009" "REQ-24587-6.1.2.11.3-010"
  "REQ-24587-6.1.2.11.3-011"]
def processed (p : Protection) (m : Received) : Bool :=
  if !p.integrityActive then true
  else if m.kind == .securityModeCommand then true
  else if m.integrityProtected then m.integrityOk
  else m.kind.unprotectedAllowed

/-- Without integrity protection every message is processed. -/
theorem processed_unprotected_link (p : Protection) (m : Received)
    (h : p.integrityActive = false) : processed p m = true := by
  simp [processed, h]

@[req "REQ-24587-6.1.2.11.3-002" "REQ-24587-6.1.2.11.3-003" "REQ-24587-6.1.2.11.3-004"
  "REQ-24587-6.1.2.11.3-005"]
theorem early_messages_accepted (p : Protection) (m : Received) (h : m.integrityProtected = false)
    (hk : m.kind = .establishmentRequest ∨ m.kind = .establishmentReject ∨
      m.kind = .authenticationRequest ∨ m.kind = .authenticationResponse) :
    processed p m = true := by
  rcases hk with hk | hk | hk | hk <;> simp [processed, h, hk, MsgKind.unprotectedAllowed]

@[req "REQ-24587-6.1.2.11.3-006" "REQ-24587-6.1.2.11.3-007" "REQ-24587-6.1.2.11.3-008"]
theorem late_rejects_accepted (p : Protection) (m : Received) (h : m.integrityProtected = false)
    (hk : m.kind = .authenticationReject ∨ m.kind = .securityModeReject ∨
      m.kind = .authenticationFailure) : processed p m = true := by
  rcases hk with hk | hk | hk <;> simp [processed, h, hk, MsgKind.unprotectedAllowed]

/-- On a protected link, an unprotected message of any other kind is dropped. -/
theorem forged_unprotected_dropped (p : Protection) (m : Received) (h : p.integrityActive = true)
    (hm : m.integrityProtected = false) (hk : m.kind = .other) : processed p m = false := by
  simp [processed, h, hm, hk, MsgKind.unprotectedAllowed]

end FiveGLean.TS24587.Link
