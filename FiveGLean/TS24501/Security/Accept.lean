/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Protect

/-!
# TS 24.501 clauses 4.4.4.2, 4.4.4.3, 4.4.5: which received messages are processed

Before the secure exchange of NAS messages is established for a NAS signalling
connection, the receiving 5GMM entity processes only a short list of messages
that may arrive without (valid) integrity protection. Once it is established,
every message must pass the integrity check, and every message that should be
ciphered must be ciphered; anything else is discarded.

The plain 5GMM message is described here by the few facts these rules look at
(`MsgView`): its type and, for some types, the requested identity, the 5GMM
cause or the switch-off indication. The message codecs of clause 8 and 9
provide the `classify` function that computes it.

Theorems (the brief's "no unprotected message is accepted after security
activation except those 4.4.4.x allows"):

* `ueReceive_unchecked`: a message the UE processes without a successful
  integrity check was received before the secure exchange was established and
  is in the list of clause 4.4.4.2.
* `ueReceive_established`: once the secure exchange is established, every
  processed message passed the integrity check and was ciphered.
* `amfReceive_unchecked`, `amfReceive_plain`, `amfReceive_established`: the same
  for the AMF with the lists of clause 4.4.4.3.
* `send_established`: once the secure exchange is established, every message
  sent with the current context (other than the SECURITY MODE COMMAND, which the
  procedure of clause 5.4.2 builds itself) is integrity protected and ciphered.
* `send_release_uplink`: when the UE releases the connection instead of letting
  the NAS COUNT wrap around, it deletes the ngKSI first.
-/

namespace FiveGLean.TS24501.Security

open FiveGLean.Core

/-- The 5GMM message types the security rules name, and `other`. -/
inductive MsgKind where
  | registrationRequest | registrationReject
  | deregistrationRequest | deregistrationAccept
  | serviceRequest | serviceReject | controlPlaneServiceRequest
  | identityRequest | identityResponse
  | authenticationRequest | authenticationResponse | authenticationReject
  | authenticationFailure | authenticationResult
  | securityModeCommand | securityModeComplete | securityModeReject
  | other
  deriving DecidableEq, Repr

/-- What the security rules need to know about a plain 5GMM message. -/
structure MsgView where
  kind : MsgKind
  /-- IDENTITY REQUEST / IDENTITY RESPONSE: the requested identification
  parameter is the SUCI. -/
  identitySuci : Bool := false
  /-- The 5GMM cause, for REGISTRATION REJECT and SERVICE REJECT. -/
  cause : Option Nat := none
  /-- DEREGISTRATION ACCEPT: it answers a deregistration due to switch off. -/
  forSwitchOff : Bool := false
  deriving DecidableEq, Repr

/-- Clause 4.4.4.2: the messages the UE processes even though the network has
not established the secure exchange of NAS messages. -/
@[req "REQ-24501-4.4.4.2-002" "REQ-24501-4.4.4.2-003" "REQ-24501-4.4.4.2-004"
  "REQ-24501-4.4.4.2-005" "REQ-24501-4.4.4.2-006" "REQ-24501-4.4.4.2-007"
  "REQ-24501-4.4.4.2-008"]
def ueMayProcessUnprotected (v : MsgView) : Bool :=
  match v.kind with
  | .identityRequest => v.identitySuci
  | .authenticationRequest | .authenticationResult | .authenticationReject => true
  | .registrationReject => !(v.cause ∈ [some 76, some 78, some 81, some 82] : Bool)
  | .deregistrationAccept => !v.forSwitchOff
  | .serviceReject => !(v.cause ∈ [some 76, some 78] : Bool)
  | _ => false

/-- Clause 4.4.4.3, first list: the messages the AMF processes even though the
secure exchange of NAS messages is not established. -/
@[req "REQ-24501-4.4.4.3-002" "REQ-24501-4.4.4.3-003" "REQ-24501-4.4.4.3-004"
  "REQ-24501-4.4.4.3-005" "REQ-24501-4.4.4.3-006" "REQ-24501-4.4.4.3-007"
  "REQ-24501-4.4.4.3-008"]
def amfMayProcessUnprotected (v : MsgView) : Bool :=
  match v.kind with
  | .registrationRequest => true
  | .identityResponse => v.identitySuci
  | .authenticationResponse | .authenticationFailure | .securityModeReject
  | .deregistrationRequest | .deregistrationAccept => true
  | _ => false

/-- Clause 4.4.4.3, second list: the messages the AMF processes when a current
security context exists, before the secure exchange is established, even if
their MAC fails the integrity check or cannot be verified. -/
@[req "REQ-24501-4.4.4.3-010" "REQ-24501-4.4.4.3-011" "REQ-24501-4.4.4.3-012"
  "REQ-24501-4.4.4.3-013" "REQ-24501-4.4.4.3-014" "REQ-24501-4.4.4.3-015"
  "REQ-24501-4.4.4.3-016" "REQ-24501-4.4.4.3-017" "REQ-24501-4.4.4.3-018"]
def amfProcessDespiteMacFailure (v : MsgView) : Bool :=
  amfMayProcessUnprotected v || v.kind == .serviceRequest || v.kind == .controlPlaneServiceRequest

theorem amfMayProcessUnprotected_despite {v : MsgView} (h : amfMayProcessUnprotected v) :
    amfProcessDespiteMacFailure v := by simp [amfProcessDespiteMacFailure, h]

/-- What the receiving 5GMM entity does with a NAS PDU. -/
inductive Verdict where
  /-- Process the plain message; `checked` tells whether it passed the
  integrity check (the procedures need it, e.g. clause 4.4.4.3). -/
  | process (msg : Bytes) (checked : Bool)
  /-- A message protected with a new 5G NAS security context: handled by the
  security mode control procedure (clause 5.4.2). -/
  | newContext (s : Sealed)
  | discard
  deriving DecidableEq, Repr

/-- The receiving side of a NAS signalling connection: the store of security
contexts and whether the secure exchange of NAS messages is established. -/
structure RxSide where
  store : Store
  established : Bool
  deriving DecidableEq, Repr

/-- Parameters of the integrity check of one received message: BEARER and the
receiver's implementation choices for the estimate of the NAS COUNT. -/
structure CheckParams where
  bearer : Fin 32
  guaranteed : Bool := false
  choice : Estimate := .higher
  deriving DecidableEq, Repr

/-- Check a protected message with the current context of the store. -/
def checkCurrent (A : Algorithms) (st : Store) (p : CheckParams) (dir : Direction) (s : Sealed) :
    Option (Bytes × Store) :=
  match st.current with
  | none => none
  | some c =>
    match check A c p.bearer dir p.guaranteed p.choice s with
    | .ok m _ c' => some (m, { st with current := some c' })
    | .fail => none

/-- The UE's handling of a downlink NAS PDU (clauses 4.4.4.2 and 4.4.5).

* A plain message is discarded once the secure exchange is established;
  before, it is processed only if clause 4.4.4.2 lists it.
* A message protected with a new context goes to the security mode control
  procedure.
* Another protected message is checked with the current context. If the check
  succeeds, the message is processed and the secure exchange is (re-)established
  (the network re-establishes it by sending a message protected with the
  current context, clause 4.4.2.5); once ciphering has started, an unciphered
  message is discarded (only the SECURITY MODE COMMAND is sent unciphered).
  If the check fails, the message is discarded once the secure exchange is
  established; before, it is processed only if it is readable and listed.
See AMB-0122. -/
@[req "REQ-24501-4.4.4.2-001" "REQ-24501-4.4.4.2-009" "REQ-24501-4.4.4.2-010"
  "REQ-24501-4.4.4.2-011" "REQ-24501-4.4.5-004" "REQ-24501-4.4.5-009"
  "REQ-24501-4.4.4.1-002"]
def ueReceive (A : Algorithms) (classify : Bytes → MsgView) (p : CheckParams) (r : RxSide) :
    Pdu → Verdict × RxSide
  | .plain m =>
    if r.established then (.discard, r)
    else if ueMayProcessUnprotected (classify m) then (.process m false, r)
    else (.discard, r)
  | .sealed s =>
    if s.sht.newContext then (.newContext s, r)
    else match checkCurrent A r.store p .downlink s with
      | some (m, st') =>
        if r.established && !s.sht.ciphered then (.discard, r)
        else (.process m true, ⟨st', true⟩)
      | none =>
        if r.established || s.sht.ciphered then (.discard, r)
        else if ueMayProcessUnprotected (classify s.body) then (.process s.body false, r)
        else (.discard, r)

/-- The AMF's handling of an uplink NAS PDU (clauses 4.4.4.3 and 4.4.5). Same
structure as `ueReceive`, with the lists of clause 4.4.4.3; a message that
fails the check before the secure exchange is established is processed (with
`checked = false`) if it is in the second list of clause 4.4.4.3. The secure
exchange is established by the AMF itself (security mode control, or reply
protected with the current context, clause 4.4.2.5), not by receiving. See
AMB-0123. -/
@[req "REQ-24501-4.4.4.3-001" "REQ-24501-4.4.4.3-009" "REQ-24501-4.4.4.3-033"
  "REQ-24501-4.4.4.3-034" "REQ-24501-4.4.4.3-035" "REQ-24501-4.4.5-009"
  "REQ-24501-4.4.4.1-002"]
def amfReceive (A : Algorithms) (classify : Bytes → MsgView) (p : CheckParams) (r : RxSide) :
    Pdu → Verdict × RxSide
  | .plain m =>
    if r.established then (.discard, r)
    else if amfMayProcessUnprotected (classify m) then (.process m false, r)
    else (.discard, r)
  | .sealed s =>
    if s.sht.newContext then (.newContext s, r)
    else match checkCurrent A r.store p .uplink s with
      | some (m, st') =>
        if r.established && !s.sht.ciphered then (.discard, r)
        else (.process m true, { r with store := st' })
      | none =>
        if r.established || s.sht.ciphered then (.discard, r)
        else if amfProcessDespiteMacFailure (classify s.body) then (.process s.body false, r)
        else (.discard, r)

/-! ## Safety theorems -/

variable {A : Algorithms} {classify : Bytes → MsgView} {p : CheckParams} {r r' : RxSide}
  {pdu : Pdu} {m m' : Bytes} {c : Bool}

/-- A message processed by the UE without a successful integrity check arrived
before the secure exchange was established and is listed in clause 4.4.4.2. -/
theorem ueReceive_unchecked (h : ueReceive A classify p r pdu = (.process m false, r')) :
    r.established = false ∧ ueMayProcessUnprotected (classify m) = true := by
  cases pdu with
  | plain x =>
    simp only [ueReceive] at h
    split at h
    · cases h
    · split at h
      · cases h; simp_all
      · cases h
  | sealed s =>
    simp only [ueReceive] at h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · split at h
          · cases h; simp_all
          · cases h

/-- Once the secure exchange is established, every message the UE processes
passed the integrity check with the current context and was ciphered. -/
theorem ueReceive_established (he : r.established = true)
    (h : ueReceive A classify p r pdu = (.process m false, r') ∨
      (∃ s, pdu = .sealed s ∧ s.sht.ciphered = false ∧
        ueReceive A classify p r pdu = (.process m true, r'))) : False := by
  rcases h with h | ⟨s, rfl, hc, h⟩
  · have := (ueReceive_unchecked h).1; simp_all
  · simp only [ueReceive, he, hc] at h
    split at h
    · cases h
    · split at h
      · simp at h
      · simp at h

/-- A message processed by the AMF without a successful integrity check arrived
before the secure exchange was established and is in the second list of clause
4.4.4.3. -/
theorem amfReceive_unchecked (h : amfReceive A classify p r pdu = (.process m false, r')) :
    r.established = false ∧ amfProcessDespiteMacFailure (classify m) = true := by
  cases pdu with
  | plain x =>
    simp only [amfReceive] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨by simp_all, amfMayProcessUnprotected_despite (by assumption)⟩
      · cases h
  | sealed s =>
    simp only [amfReceive] at h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · split at h
          · cases h; simp_all
          · cases h

/-- A plain (unprotected) message processed by the AMF is in the first list of
clause 4.4.4.3 and arrived before the secure exchange was established. -/
theorem amfReceive_plain (h : amfReceive A classify p r (.plain m) = (.process m' c, r')) :
    m' = m ∧ c = false ∧ r.established = false ∧ amfMayProcessUnprotected (classify m) = true := by
  simp only [amfReceive] at h
  split at h
  · cases h
  · split at h
    · cases h; simp_all
    · cases h

/-- Once the secure exchange is established, the AMF processes only messages
that passed the integrity check and were ciphered. -/
theorem amfReceive_established (he : r.established = true)
    (h : amfReceive A classify p r pdu = (.process m c, r')) :
    c = true ∧ ∃ s, pdu = .sealed s ∧ s.sht.ciphered = true := by
  cases pdu with
  | plain x => simp [amfReceive, he] at h
  | sealed s =>
    simp only [amfReceive] at h
    split at h
    · cases h
    · split at h
      · rename_i hcheck
        split at h
        · cases h
        · cases h
          refine ⟨rfl, s, rfl, ?_⟩
          simp_all
      · split at h
        · cases h
        · simp_all

/-! ## Sending (clauses 4.4.3.5 and 4.4.5) -/

/-- The security header type of an outbound message. Once the secure exchange of
NAS messages is established, every message is integrity protected and ciphered,
whatever the ciphering algorithm (5G-EA0 included), unless the procedure that
sends it explicitly defines otherwise (`exempt`, for instance the SECURITY MODE
COMMAND); before, or for an exempt message, the procedure decides
(`requested`). The SECURITY MODE COMMAND, SECURITY MODE COMPLETE and SECURITY
MODE REJECT messages are built by the procedure of clause 5.4.2. -/
@[req "REQ-24501-4.4.5-002" "REQ-24501-4.4.5-004" "REQ-24501-4.4.5-005"
  "REQ-24501-4.4.5-007" "REQ-24501-5.4.2.3-027" "REQ-24501-5.4.2.4-002"]
def outboundSht (established : Bool) (requested : Sht) (exempt : Bool := false) : Sht :=
  if established && !exempt then .integrityCiphered else requested

/-- Result of sending a message with the current context. -/
inductive SendOutcome where
  /-- No current context: the message is sent without protection. -/
  | plain (m : Bytes)
  /-- The protected message and the store with its sending NAS COUNT increased. -/
  | sent (s : Sealed) (st : Store)
  /-- The NAS COUNT would wrap around with a non-null integrity algorithm: the
  NAS signalling connection is released. -/
  | release (st : Store)
  deriving Repr

/-- Send a message with the current context of the store. On a release instead
of a NAS COUNT wrap-around, the UE (uplink direction) deletes the ngKSI of the
current context before its next uplink message, so that the next initial NAS
message triggers a new primary authentication. -/
@[req "REQ-24501-4.4.3.5-003" "REQ-24501-4.4.3.5-004"]
def send (A : Algorithms) (st : Store) (bearer : Fin 32) (dir : Direction)
    (established : Bool) (requested : Sht) (m : Bytes) (exempt : Bool := false) : SendOutcome :=
  match st.current with
  | none => .plain m
  | some c =>
    match protect A c bearer dir (outboundSht established requested exempt) m with
    | .ok s c' => .sent s { st with current := some c' }
    | .release => .release (if dir = .uplink then st.deleteKsi else st)

theorem protect_sht {c c' : SecCtx} {bearer : Fin 32} {dir : Direction} {sht : Sht}
    {s : Sealed} (h : protect A c bearer dir sht m = .ok s c') : s.sht = sht := by
  unfold protect at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem send_established {established : Bool} {st st' : Store} {bearer : Fin 32} {dir : Direction} {req : Sht}
    {s : Sealed} (he : established = true)
    (h : send A st bearer dir established req m = .sent s st') :
    s.sht = .integrityCiphered ∧ s.sht.ciphered = true := by
  unfold send at h
  split at h
  · cases h
  · split at h
    · rename_i hp
      cases h
      have := protect_sht hp
      simp [this, outboundSht, he, Sht.ciphered]
    · cases h

theorem send_release_uplink {st st' : Store} {bearer : Fin 32} {req : Sht} {e : Bool}
    (h : send A st bearer .uplink e req m = .release st') : st'.current = none := by
  unfold send at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

end FiveGLean.TS24501.Security
