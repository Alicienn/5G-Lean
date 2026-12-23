/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeReregister

/-!
# TS 24.229 clause 5.1.1.5: authentication of the UE

The UE answers a 401 (Unauthorized) challenge. With IMS AKA (TS 33.203) the outcome of the
checks on AUTN (MAC and SQN) and on Security-Server is an input; the key derivation is not
modelled here. The abandon rules, the temporary security associations, the content of the
second REGISTER request, the limit of two consecutive invalid challenges and network-initiated
re-authentication are.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- One WWW-Authenticate challenge of a 401 (Unauthorized) response. -/
structure Challenge where
  algorithm : String
  realm : String
  nonce : String
  deriving DecidableEq, Repr

/-- The algorithms the UE supports with IMS AKA. -/
def akaAlgorithms : List String := ["AKAv2-SHA-256", "AKAv1-MD5"]

/-- The algorithms of SIP digest. -/
def digestAlgorithms : List String := ["SHA-256", "SHA-512-256", "MD5"]

/-- The topmost challenge whose algorithm the UE supports. -/
@[req "REQ-24229-5.1.1.5.1-001" "REQ-24229-5.1.1.5.4-001"]
def selectChallenge (supported : List String) (cs : List Challenge) : Option Challenge :=
  cs.find? fun c => supported.contains c.algorithm

/-- A Security-Server header field, with whether it has the parameters for the setup of the
security associations. -/
structure SecurityServer where
  mechanisms : List String
  hasSaParameters : Bool
  mediaSec : List String := []
  deriving DecidableEq, Repr

/-- The result of checking the challenge (TS 33.203): the MAC of AUTN and its SQN. -/
inductive AutnCheck where
  | valid | badMac | badSqn
  deriving DecidableEq, Repr

/-- What the UE does on a 401 (Unauthorized) with IMS AKA. -/
inductive AkaAction where
  /-- No usable challenge. -/
  | ignore
  /-- Abandon and send a new REGISTER with a new Call-ID. -/
  | abandon
  /-- Answer: set up temporary associations and send the protected REGISTER. -/
  | answer (c : Challenge)
  /-- The challenge is invalid: report it (with "auts" for a sequence number failure). -/
  | reject (c : Challenge) (auts : Bool)
  deriving DecidableEq, Repr

/-- The decision on a 401 (Unauthorized) with IMS AKA. -/
@[req "REQ-24229-5.1.1.5.1-026" "REQ-24229-5.1.1.5.3-001"]
def onAkaChallenge (cs : List Challenge) (server : Option SecurityServer)
    (check : AutnCheck) : AkaAction :=
  match selectChallenge akaAlgorithms cs with
  | none => .ignore
  | some c =>
    if (server.map (·.hasSaParameters)).getD false then
      match check with
      | .valid => .answer c
      | .badMac => .reject c false
      | .badSqn => .reject c true
    else .abandon

/-- The temporary set of security associations set up for an answered challenge. -/
structure TempSa where
  mechanism : String
  /-- Present only when encryption is enabled. -/
  ck : Bool
  ik : Bool
  /-- SIP level lifetime, the reg-await-auth timer. -/
  lifetime : Nat
  port : Nat
  deriving DecidableEq, Repr

/-- The mechanism used is the most preferred one of the P-CSCF list that the UE supports, keyed
with IK (and CK if encryption is enabled), with the reg-await-auth lifetime. -/
@[req "REQ-24229-5.1.1.5.1-005" "REQ-24229-5.1.1.5.1-006" "REQ-24229-5.1.1.5.1-008"]
def temporarySa (server : SecurityServer) (supported : List String) (encrypt : Bool)
    (awaitAuth port : Nat) : Option TempSa :=
  (server.mechanisms.find? supported.contains).map fun m =>
    { mechanism := m, ck := encrypt, ik := true, lifetime := awaitAuth, port := port }

@[req "REQ-24229-5.1.1.5.1-009" "REQ-24229-5.1.1.5.6-004"]
def rememberedMediaSec (server : SecurityServer) : List String := server.mediaSec

/-- The Authorization header field that answers an AKA challenge: realm, algorithm and nonce as
received, response carrying RES. -/
@[req "REQ-24229-5.1.1.5.1-011" "REQ-24229-5.1.1.5.1-012" "REQ-24229-5.1.1.5.1-013"
  "REQ-24229-5.1.1.5.1-014"]
def answerAuthorization (ids : Identities) (c : Challenge) (res : String) : Header :=
  { name := "Authorization", value := "Digest",
    params := [pv "realm" c.realm, pv "username" ids.privateId, pv "response" res,
      pv "uri" ("sip:" ++ ids.homeDomain), pv "algorithm" c.algorithm, pv "nonce" c.nonce] }

/-- The protected REGISTER that carries the response: the fields of the challenged request, the
same Security-Client, a Security-Verify mirroring the Security-Server, and the Call-ID of the
401. -/
@[req "REQ-24229-5.1.1.5.1-010" "REQ-24229-5.1.1.5.1-018"]
def answerRegister (challenged : Msg) (auth : Header) (serverValues : List String)
    (callId : String) : Msg :=
  let base := ((challenged.remove "Authorization").remove "Call-ID").remove "Security-Verify"
  base.add ([auth] ++ serverValues.map (hdr "Security-Verify") ++ [hdr "Call-ID" callId])

@[req "REQ-24229-5.1.1.5.1-015" "REQ-24229-5.1.1.5.1-016"]
theorem answerAuthorization_params (ids : Identities) (c : Challenge) (res : String) :
    (answerAuthorization ids c res).paramValue? "algorithm" = some c.algorithm ∧
      (answerAuthorization ids c res).paramValue? "nonce" = some c.nonce := ⟨rfl, rfl⟩

/-- What happens to the temporary security associations. -/
inductive TempSaOutcome where
  /-- They become the established set, with the given SIP level lifetime. -/
  | established (lifetime : Nat)
  /-- The registration failed: delete them and keep the old set. -/
  | failed
  | pending
  deriving DecidableEq, Repr

/-- The 200 (OK) makes the temporary set established; the reg-await-auth timer or a 403 make
the registration fail. -/
@[req "REQ-24229-5.1.1.5.1-021" "REQ-24229-5.1.1.5.1-023" "REQ-24229-F.2.1.2.5.1-008"
  "REQ-24229-K.2.1.2.5.1-009"]
def onAnswerOutcome (code : Option Nat) (now deadline : Nat) (previous : Option Nat)
    (registration : Nat) : TempSaOutcome :=
  if code = some 403 then .failed
  else if code = some 200 then .established (sessionLifetime previous registration)
  else if deadline ≤ now then .failed
  else .pending

/-- The old set is deleted once the first message protected with the new one arrives or the old
lifetime ends, after the transactions using it have completed. -/
@[req "REQ-24229-5.1.1.5.1-022"]
def mayDeleteOld (newUsed oldExpired : Bool) (openTransactions : Nat) : Bool :=
  (newUsed || oldExpired) && openTransactions == 0

/-- After a failure, an old set considered inactive is replaced by a new unprotected
registration. -/
def reregisterUnprotected (oldActive : Bool) : Bool := !oldActive

/-- The Authorization header field reporting an invalid challenge: an empty response, and
"auts" only for a sequence number failure. -/
@[req "REQ-24229-5.1.1.5.3-002" "REQ-24229-5.1.1.5.3-003"]
def rejectionAuthorization (ids : Identities) (c : Challenge) (auts : Option String) : Header :=
  { name := "Authorization", value := "Digest",
    params := [pv "username" ids.privateId, pv "realm" c.realm, pv "nonce" c.nonce,
      pv "response" ""] ++ (auts.map (pv "auts")).toList }

/-- Security parameters of a new Security-Client header field. -/
structure SecurityClientParams where
  spiUc : Nat
  spiUs : Nat
  portUc : Nat
  deriving DecidableEq, Repr

/-- After an invalid challenge the parameters are all new. -/
@[req "REQ-24229-5.1.1.5.3-007"]
def freshParams (old new : SecurityClientParams) : Bool :=
  old.spiUc != new.spiUc && old.spiUs != new.spiUs && old.portUc != new.portUc

/-- The rejection is sent over an existing set of security associations, if there is one. -/
@[req "REQ-24229-5.1.1.5.3-005"]
def rejectionRoute (existing : Option Nat) : RegisterRoute := registerRoute existing

/-- A 420 (Bad Extension) with Unsupported "sec-agree" makes a UE that supports
GPRS-IMS-Bundled authentication try it. -/
@[req "REQ-24229-5.1.1.5.3-009"]
def fallbackToGprsBundled (resp : Msg) (supportsBundled : Bool) : Bool :=
  resp.code? == some 420 && resp.hasValue "Unsupported" "sec-agree" && supportsBundled

/-! ## SIP digest (clauses 5.1.1.5.4 to 5.1.1.5.7) -/

/-- The second REGISTER of SIP digest: header fields of the initial request plus the computed
credentials, with the Call-ID of the 401. Without TLS there are no RFC 3329 header fields. -/
@[req "REQ-24229-5.1.1.5.4-004" "REQ-24229-5.1.1.5.4-010"]
def digestAnswer (initial : Msg) (ids : Identities) (c : Challenge) (response : String)
    (callId : String) : Msg :=
  let auth := { digestAuthorization ids (some c.nonce) with
    params := (digestAuthorization ids (some c.nonce)).params ++
      [pv "response" response, pv "algorithm" c.algorithm] }
  let base := (((initial.remove "Authorization").remove "Call-ID").remove
    "Security-Client").remove "Security-Verify"
  base.add [auth, hdr "Call-ID" callId]

/-- The S-CSCF is authenticated with "rspauth" for the digest algorithms. -/
@[req "REQ-24229-5.1.1.5.4-005"]
def mustCheckRspauth (algorithm : String) : Bool := digestAlgorithms.contains algorithm

/-- A 403 (Forbidden) means the registration failed. -/
@[req "REQ-24229-5.1.1.5.5-001" "REQ-24229-5.1.1.5.7-001"]
def registrationFailed (code : Nat) : Bool := code == 403

/-- SIP digest with TLS: without a Security-Server offering "tls" the UE abandons and starts
again. -/
@[req "REQ-24229-5.1.1.5.6-001" "REQ-24229-5.1.1.5.6-002"]
def onTlsChallenge (cs : List Challenge) (server : Option SecurityServer) : AkaAction :=
  match selectChallenge digestAlgorithms cs with
  | none => .ignore
  | some c =>
    if (server.map (·.mechanisms.contains "tls")).getD false then .answer c else .abandon

/-- The answer of SIP digest with TLS: digest credentials, the same Security-Client, a
Security-Verify mirroring Security-Server, and the same Call-ID. -/
@[req "REQ-24229-5.1.1.5.6-007"]
def tlsAnswer (challenged : Msg) (ids : Identities) (c : Challenge)
    (serverValues : List String) (callId : String) : Msg :=
  answerRegister challenged (digestAuthorization ids (some c.nonce)) serverValues callId

/-- A valid challenge is followed by the TLS session, used for all later messages to the
protected server port. -/
@[req "REQ-24229-5.1.1.5.6-010"]
def laterMessagePort (tlsActive : Bool) (protectedServer unprotected : Nat) : Nat :=
  if tlsActive then protectedServer else unprotected

/-! ## All mechanisms (clauses 5.1.1.5.12, 5.1.1.5A, 5.1.1.5B) -/

/-- The UE answers at most two consecutive invalid challenges. -/
@[req "REQ-24229-5.1.1.5.12-001"]
def mayAnswerInvalid (consecutive : Nat) : Bool := decide (consecutive < 2)

/-- It may try again after an implementation specific time, `delay`. -/
def retryAfterInvalid (now delay : Nat) : Nat := now + delay

/-- One contact element of a reg event NOTIFY (RFC 3680). -/
structure RegContact where
  aor : String
  regActive : Bool
  uri : String
  event : String
  expires : Nat
  deriving DecidableEq, Repr

/-- A "shortened" event for the UE contact gives the new expiration time. -/
@[req "REQ-24229-5.1.1.5A-002"]
def onShortened (myContact : String) (now : Nat) (c : RegContact) : Option (String × Nat) :=
  if c.regActive ∧ c.uri = myContact ∧ c.event = "shortened" then
    some (c.aor, now + c.expires)
  else none

/-- What a UE does when it changes its IPv6 address for privacy. -/
inductive AddressStep where
  | terminateDialogs | deregister | newAddress | initialRegistration
  | subscribeReg | resubscribeOthers
  deriving DecidableEq, Repr

/-- The order of the steps of an IPv6 address change; transferring the dialogs (TS 24.237) is
preferred to terminating them. -/
@[req "REQ-24229-5.1.1.5B-002" "REQ-24229-5.1.1.5B-003" "REQ-24229-5.1.1.5B-004"
  "REQ-24229-5.1.1.5B-006"]
def addressChangeSteps (change : Bool) : List AddressStep :=
  if change then [.terminateDialogs, .deregister, .newAddress, .initialRegistration,
    .subscribeReg, .resubscribeOthers]
  else []

theorem addressChange_deregisters_first :
    (addressChangeSteps true).takeWhile (· != AddressStep.newAddress) =
      [.terminateDialogs, .deregister] := by decide

def preferTransfer (transferAvailable : Bool) : Bool := transferAvailable

/-- A bad MAC never produces "auts". -/
theorem badMac_no_auts (cs : List Challenge) (s : SecurityServer) (c : Challenge)
    (h : onAkaChallenge cs (some s) .badMac = .reject c true) : False := by
  unfold onAkaChallenge at h
  split at h
  · cases h
  · split at h <;> cases h

/-- Without the security association parameters the UE never answers. -/
theorem abandon_without_server (cs : List Challenge) (k : AutnCheck) (c : Challenge) :
    onAkaChallenge cs none k ≠ .answer c := by
  unfold onAkaChallenge
  split <;> simp

/-- The third consecutive invalid challenge is not answered. -/
theorem third_invalid_ignored : mayAnswerInvalid 2 = false := rfl

#guard onAkaChallenge [⟨"MD5", "r", "n"⟩, ⟨"AKAv1-MD5", "r", "n"⟩] (some ⟨["ipsec-3gpp"], true, []⟩)
  .valid = .answer ⟨"AKAv1-MD5", "r", "n"⟩
#guard onAnswerOutcome (some 200) 0 10 (some 100) 600 = .established 630
#guard onShortened "c" 5 ⟨"a", true, "c", "shortened", 100⟩ = some ("a", 105)

/-- The UE answers only a challenge whose AUTN passes the MAC and sequence number checks and
that comes with a Security-Server header field carrying the association parameters. -/
@[req "REQ-24229-5.1.1.5.1-029"]
theorem aka_answer_needs_checks (cs : List Challenge) (s : Option SecurityServer)
    (check : AutnCheck) (c : Challenge) (h : onAkaChallenge cs s check = .answer c) :
    check = .valid ∧ (s.map (·.hasSaParameters)).getD false = true := by
  unfold onAkaChallenge at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      refine ⟨?_, hs⟩
      cases check
      · rfl
      all_goals cases h
    · cases h

/-! ## Where the answering REGISTER goes -/

/-- The protection of the REGISTER that answers the challenge. -/
inductive AnswerTransport where
  | temporarySa (protectedServerPort : Nat)
  | tlsSession
  deriving DecidableEq, Repr

/-- With IMS AKA the temporary set of security associations and the port it names, with SIP
digest the TLS session. -/
def answerTransport (sa : Option TempSa) : AnswerTransport :=
  sa.elim .tlsSession fun a => .temporarySa a.port

@[req "REQ-24229-5.1.1.5.1-030"]
theorem answer_over_temporarySa (a : TempSa) :
    answerTransport (some a) = .temporarySa a.port := rfl

@[req "REQ-24229-5.1.1.5.6-011"]
theorem answer_over_tls : answerTransport none = .tlsSession := rfl

/-- An IPv6 address change builds a new address, subscribes to "reg" and to the other events again. -/
@[req "REQ-24229-5.1.1.5B-005" "REQ-24229-5.1.1.5B-007" "REQ-24229-5.1.1.5B-008"]
theorem addressChange_renews :
    AddressStep.newAddress ∈ addressChangeSteps true ∧
    AddressStep.subscribeReg ∈ addressChangeSteps true ∧
    AddressStep.resubscribeOthers ∈ addressChangeSteps true := by decide

/-- The Call-ID of the REGISTER request that answers a challenge: the one of the 401
(Unauthorized) response that carried the challenge. -/
@[req "REQ-24229-5.1.1.5.1-019" "REQ-24229-5.1.1.5.4-003" "REQ-24229-5.1.1.5.6-008"]
def answerCallId (unauthorized : Msg) : String :=
  ((unauthorized.header? "Call-ID").map (·.value)).getD ""

/-- The answer to a challenge keeps the Security-Client header field of the challenged REGISTER
request unchanged. -/
@[req "REQ-24229-5.1.1.5.1-017" "REQ-24229-5.1.1.5.6-006"]
theorem answer_keeps_security_client (challenged : Msg) (auth : Header) (sv : List String)
    (callId : String) (h : auth.name ≠ "Security-Client") :
    (answerRegister challenged auth sv callId).all "Security-Client" =
      challenged.all "Security-Client" := by
  have hv : (sv.map (hdr "Security-Verify")).filter (·.name == "Security-Client") = [] := by
    simp [List.filter_eq_nil_iff, hdr]
  have key : ∀ x : Header, (x.name != "Authorization" && x.name != "Call-ID" &&
      x.name != "Security-Verify" && x.name == "Security-Client") =
      (x.name == "Security-Client") := by
    intro x
    by_cases hx : x.name = "Security-Client" <;> simp [hx]
  simp [answerRegister, Msg.all, Msg.add, Msg.remove, List.filter_append, hv, h,
    List.filter_filter, Bool.and_comm, hdr]
  exact List.filter_congr fun x _ => by
    by_cases hx : x.name = "Security-Client" <;> simp [hx]

/-- When the registration is shortened by the network, the UE adjusts the expiration time and
starts the re-authentication by a reregistration, if required. -/
@[req "REQ-24229-5.1.1.5A-001" "REQ-24229-5.1.1.5A-003"]
def onNetworkReauth (myContact : String) (now : Nat) (c : RegContact) (required : Bool) :
    Option (String × Nat) × Option String :=
  (onShortened myContact now c, if required then some "reregister" else none)

end FiveGLean.TS24229
