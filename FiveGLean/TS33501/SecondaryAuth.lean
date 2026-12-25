/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Emergency
import FiveGLean.TS23003.Nai
import FiveGLean.TS24501.IE.SmE
import FiveGLean.TS29571.Subscription
import FiveGLean.TS24501.SM.NetAuthMachine

/-!
# TS 33.501 clause 11: secondary authentication with an external data network

The SMF is the EAP authenticator between the UE and the DN-AAA server. EAP
method contents are opaque; the model records which entity plays which role and
the state of the authorization of a PDU session.
-/

namespace FiveGLean.TS33501

inductive Deployment where
  | nonRoaming
  | localBreakout
  | homeRouted
  deriving DecidableEq, Repr

inductive SmfRole where
  | smf
  | vSmf
  | hSmf
  deriving DecidableEq, Repr

/-- Which SMF is the EAP authenticator. -/
@[req "REQ-33501-11.1.1-002" "REQ-33501-11.1.1-003" "REQ-33501-11.1.1-004"]
def eapAuthenticator : Deployment → SmfRole
  | .nonRoaming => .smf
  | .localBreakout => .vSmf
  | .homeRouted => .hSmf

/-- EAP travels in SM NAS messages; in home routed roaming the V-SMF proxies
between the AMF and the H-SMF. -/
@[req "REQ-33501-11.1.2-001" "REQ-33501-11.1.3-001"]
def eapPath : Deployment → List String
  | .homeRouted => ["UE", "AMF", "V-SMF", "H-SMF", "UPF", "DN-AAA"]
  | _ => ["UE", "AMF", "SMF", "UPF", "DN-AAA"]

/-- The SMFs that an EAP message crosses from the UE side to the EAP authenticator. In home
routed roaming the V-SMF transports it to the H-SMF, which is the authenticator. -/
def eapSmfHops (d : Deployment) : List SmfRole :=
  if d = .homeRouted then [.vSmf, eapAuthenticator d] else [eapAuthenticator d]

/-- In home routed roaming the H-SMF is the EAP authenticator, and an EAP message of the UE goes
through the V-SMF, which transports it to the H-SMF. -/
@[req "REQ-33501-11.1.1-005"]
theorem home_routed_h_smf_authenticates_v_smf_transports :
    eapAuthenticator .homeRouted = .hSmf ∧ eapSmfHops .homeRouted = [.vSmf, .hSmf] :=
  ⟨rfl, rfl⟩

/-- Previously successful (DN-specific identity, DN) pairs, kept by the SMF or
UDM. -/
abbrev AuthorizedList := List (String × String)

/-- An SMF that checks the list of earlier authorizations and skips the exchange when the pair
is in it, both of which it may do. -/
def needsSecondaryAuth (required : Bool) (known : AuthorizedList) (id dn : String) : Bool :=
  required && !known.contains (id, dn)

/-- Step 7: when secondary authentication is required, the SMF may check (`checks`) whether the
UE was authenticated before by the same DN or DN-AAA server (`dn` is the DNN or the server
identifier), and may skip (`skips`) steps 8 to 15 if so. -/
@[req "REQ-33501-11.1.2-003" "REQ-33501-11.1.2-004"]
def skipsEapExchange (required checks skips : Bool) (known : AuthorizedList) (id dn : String) :
    Bool :=
  required && checks && known.contains (id, dn) && skips

#guard skipsEapExchange true true true [("u", "d")] "u" "d"
#guard !skipsEapExchange true true false [("u", "d")] "u" "d"
#guard !skipsEapExchange true true true [] "u" "d"

/-- A PDU Session Establishment Request, as far as the external DN is concerned: the SM PDU DN
Request Container IE may be there, with information for authorization by the DN. -/
@[req "REQ-33501-11.1.2-002"]
structure DnEstablishmentRequest where
  dnContainer : Option TS24501.IE.Sm.SmPduDnRequestContainer
  deriving DecidableEq, Repr

/-- Step 4: the UE may already send its DN-specific identity in the establishment request. -/
@[req "REQ-33501-11.1.2-009"]
def ueEstablishmentRequest (sendsIdentity : Bool) (identity : List UInt8) :
    DnEstablishmentRequest :=
  ⟨if sendsIdentity then some ⟨identity⟩ else none⟩

/-- The EAP identity messages of the exchange. -/
inductive EapIdentityMsg where
  | request
  | response (identity : List UInt8)
  deriving DecidableEq, Repr

/-- A NAS message carrying an EAP message. -/
structure NasEap where
  eap : EapIdentityMsg
  deriving DecidableEq, Repr

/-- Step 10: the UE may answer an EAP Request/Identity with an EAP Response/Identity inside a
NAS message. -/
@[req "REQ-33501-11.1.2-007"]
def ueAnswersIdentity (answers : Bool) (identity : List UInt8) : EapIdentityMsg → Option NasEap
  | .request => if answers then some ⟨.response identity⟩ else none
  | .response _ => none

/-- A Network Access Identifier (RFC 7542 clause 2.2): a username, a realm introduced by `@`,
or both. The username is a dot-separated list of non-empty strings of `utf8-atext`; the realm
has at least two labels. -/
@[req "REQ-33501-11.1.2-008"]
def isNai (id : String) : Bool :=
  let realmOk (r : String) : Bool :=
    let labels := r.splitOn "."
    decide (2 ≤ labels.length) && labels.all fun l => TS23003.Nai.isNaiLabel l.toList
  match id.splitOn "@" with
  | [user] => TS29571.isValidNaiUsername user
  | [user, realm] => (user.isEmpty || TS29571.isValidNaiUsername user) && realmOk realm
  | _ => false

/-- On EAP-Success the SMF saves the pair and accepts the session, forwarding
EAP-Success to the UE; otherwise nothing is recorded. -/
def onDnResult (success : Bool) (known : AuthorizedList) (id dn : String) :
    Bool × AuthorizedList :=
  if success then (true, (id, dn) :: known) else (false, known)

theorem success_is_remembered (k : AuthorizedList) (i d : String) :
    needsSecondaryAuth true (onDnResult true k i d).2 i d = false := by
  simp [needsSecondaryAuth, onDnResult]

/-- Step 15: after a successful authorization the SMF may save (`saves`) the DN-specific identity
with the DNN, or the DN-AAA server identifier, in its list. -/
@[req "REQ-33501-11.1.2-014"]
def smfSavesAuthorization (success saves : Bool) (known : AuthorizedList) (id dn : String) :
    AuthorizedList :=
  if success && saves then (id, dn) :: known else known

/-- Re-authentication may be started by the SMF or the DN-AAA. -/
inductive ReauthInitiator where
  | smf
  | dnAaa
  deriving DecidableEq, Repr

/-- The DN-AAA may revoke at any time; the SMF may then release the session. -/
def onRevocation (known : AuthorizedList) (id dn : String) : AuthorizedList :=
  known.filter (· != (id, dn))

theorem revoked_needs_auth (k : AuthorizedList) (i d : String) :
    needsSecondaryAuth true (onRevocation k i d) i d = true := by
  simp [needsSecondaryAuth, onRevocation]

/-! ## The SMF as EAP authenticator, executable (clauses 11.1.2 to 11.1.4) -/

/-- State of the secondary authentication of one PDU session at the SMF. -/
inductive SaState where
  | idle
  /-- EAP Request/Identity sent (step 9); the DN is the requested one. -/
  | awaitIdentity (dn : String)
  /-- The DN-specific identity went to the DN-AAA server and the EAP exchange runs
  (steps 12 and 13). -/
  | exchanging (id dn : String)
  /-- EAP-Success received or the pair already authorized; the session proceeds. -/
  | established (id dn : String)
  /-- No secondary authentication is required. -/
  | plain
  /-- EAP-Failure: the establishment is rejected. -/
  | refused
  deriving DecidableEq, Repr

structure Sa where
  st : SaState := .idle
  known : AuthorizedList := []
  deriving DecidableEq, Repr

inductive SaInput where
  /-- The PDU session establishment request, with whether the subscription requires
  secondary authentication, the DNN and the identity if the UE sent it with the
  request (step 4). -/
  | request (required : Bool) (dn : String) (identity : Option String)
  | identity (id : String)
  | success
  | failure
  | revoke
  /-- Secondary re-authentication, decided by the SMF or requested by the DN-AAA server
  (through the UPF). -/
  | reauth (initiator : ReauthInitiator)
  deriving DecidableEq, Repr

inductive SaOut where
  | sendEapRequestIdentity
  | forwardToAaa (id : String)
  /-- Accept the session; `eapSuccess` tells whether EAP-Success goes to the UE. -/
  | acceptSession (eapSuccess : Bool)
  | rejectSession
  | releaseSession
  deriving DecidableEq, Repr

/-- The transition function. The SMF skips the EAP exchange only when the
subscription does not require it or the pair was authorized before (step 7); it
accepts a session needing authentication only on EAP-Success; a failure rejects
and records nothing; a revocation releases the session and forgets the pair. -/
def saStep (s : Sa) : SaInput → Sa × List SaOut
  | .request required dn identity =>
    match s.st with
    | .idle =>
      if required then
        match identity with
        | some id =>
          if s.known.contains (id, dn) then ({ s with st := .established id dn }, [.acceptSession false])
          else ({ s with st := .exchanging id dn }, [.forwardToAaa id])
        | none => ({ s with st := .awaitIdentity dn }, [.sendEapRequestIdentity])
      else ({ s with st := .plain }, [.acceptSession false])
    | _ => (s, [])
  | .identity id =>
    match s.st with
    | .awaitIdentity dn => ({ s with st := .exchanging id dn }, [.forwardToAaa id])
    | _ => (s, [])
  | .success =>
    match s.st with
    | .exchanging id dn => ({ st := .established id dn, known := (id, dn) :: s.known }, [.acceptSession true])
    | _ => (s, [])
  | .failure =>
    match s.st with
    | .exchanging _ _ => ({ s with st := .refused }, [.rejectSession])
    | _ => (s, [])
  | .revoke =>
    match s.st with
    | .established id dn => ({ st := .idle, known := s.known.filter (· != (id, dn)) }, [.releaseSession])
    | _ => (s, [])
  | .reauth _ =>
    match s.st with
    | .established _ dn => ({ s with st := .awaitIdentity dn }, [.sendEapRequestIdentity])
    | _ => (s, [])

/-- The nodes that the DN-specific identity reaches. -/
inductive EapNode where
  | ue
  | upf
  | dnAaa
  deriving DecidableEq, Repr

/-- Step 12 of the authentication and step 8 of the re-authentication: the UPF forwards the
DN-specific identity to the DN-AAA server, inside an EAP Response/Identity message. The result
is the sender, the receiver and the message. -/
@[req "REQ-33501-11.1.2-010" "REQ-33501-11.1.3-006"]
def upfForwardsIdentity (identity : List UInt8) : EapNode × EapNode × EapIdentityMsg :=
  (.upf, .dnAaa, .response identity)

/-- Step 8: when secondary authentication is required and not skipped, the SMF triggers EAP:
with the identity that the UE already sent it goes to the DN-AAA server over the UPF, and
otherwise the SMF asks the UE for it. -/
@[req "REQ-33501-11.1.2-005"]
def smfTriggersEap (required skipped : Bool) (identity : Option (List UInt8)) :
    Option (EapNode × EapIdentityMsg) :=
  if required && !skipped then
    some (match identity with
      | some i => (.upf, .response i)
      | none => (.ue, .request))
  else none

#guard smfTriggersEap true false none = some (.ue, .request)
#guard smfTriggersEap true true none = none

/-- The result of the EAP exchange. -/
inductive EapResult where
  | success
  | failure
  deriving DecidableEq, Repr

/-- Step 14: the DN-AAA server sends EAP Success to the H-SMF after a successful
authentication. -/
@[req "REQ-33501-11.1.2-013"]
def dnAaaCompletes (successful : Bool) : Option (SmfRole × EapResult) :=
  if successful then some (.hSmf, .success) else none

/-- The NAS SM PDU Session Establishment Accept, as far as EAP is concerned. -/
structure EstablishmentAccept where
  eap : Option EapResult
  deriving DecidableEq, Repr

/-- Step 18: the message towards the AMF carries, within the PDU Session Establishment Accept,
the EAP Success for the UE. -/
@[req "REQ-33501-11.1.2-017"]
def acceptAfterAuthorization (authorized : Bool) : Option EstablishmentAccept :=
  if authorized then some ⟨some .success⟩ else none

/-- Re-authentication: the result of a successful one is sent on to the UE. -/
def smfSendsReauthResult (r : EapResult) : EapNode × EapResult := (.ue, r)

/-- Re-authentication: when the authentication is successful, EAP-Success is sent to the UE. -/
@[req "REQ-33501-11.1.3-008"]
theorem successful_reauthentication_sends_eap_success_to_ue :
    smfSendsReauthResult .success = (.ue, .success) := rfl

/-- A revocation by the DN-AAA server, which may come in any state of the session. The SMF
forgets the authorization; it may release the PDU session as the server asks (`releases`). -/
@[req "REQ-33501-11.1.4-001"]
def onDnRevocation (releases : Bool) (known : AuthorizedList) (id dn : String) (st : SaState) :
    Sa × List SaOut :=
  (⟨if releases then .idle else st, known.filter (· != (id, dn))⟩,
    if releases then [.releaseSession] else [])

#guard (onDnRevocation true [("u", "d")] "u" "d" (.exchanging "u" "d")).2 = [.releaseSession]
#guard (onDnRevocation false [("u", "d")] "u" "d" (.established "u" "d")).2 = []

#guard isNai "user@example.com" && isNai "user" && isNai "@example.com"
#guard !isNai "a b@example.com" && !isNai ".user@example.com" && !isNai "user@com"

/-- EAP-Success makes the session proceed and records the pair. -/
theorem sa_success (id dn : String) (k : AuthorizedList) :
    saStep ⟨.exchanging id dn, k⟩ .success = (⟨.established id dn, (id, dn) :: k⟩, [.acceptSession true]) :=
  rfl

/-- EAP-Failure rejects the establishment and records nothing. -/
theorem sa_failure (id dn : String) (k : AuthorizedList) :
    saStep ⟨.exchanging id dn, k⟩ .failure = (⟨.refused, k⟩, [.rejectSession]) := rfl

/-- A session that requires authentication and carries no identity is not accepted:
the SMF asks for the identity first. -/
@[req "REQ-33501-11.1.2-006"]
theorem sa_asks_identity (dn : String) (k : AuthorizedList) :
    saStep ⟨.idle, k⟩ (.request true dn none) = (⟨.awaitIdentity dn, k⟩, [.sendEapRequestIdentity]) :=
  rfl

/-- An identity not authorized before goes to the DN-AAA server, with no accept. -/
theorem sa_unknown_identity_forwarded (id dn : String) (k : AuthorizedList)
    (h : k.contains (id, dn) = false) :
    saStep ⟨.idle, k⟩ (.request true dn (some id)) = (⟨.exchanging id dn, k⟩, [.forwardToAaa id]) := by
  have h' : (id, dn) ∉ k := by simpa using h
  simp [saStep, h']

/-- A pair authorized before skips the exchange. -/
theorem sa_known_skips (id dn : String) (k : AuthorizedList) (h : k.contains (id, dn) = true) :
    saStep ⟨.idle, k⟩ (.request true dn (some id)) = (⟨.established id dn, k⟩, [.acceptSession false]) := by
  have h' : (id, dn) ∈ k := by simpa using h
  simp [saStep, h']

/-- A session is accepted only if no authentication is required, the pair was
authorized before, or the DN-AAA server sent EAP-Success. -/
@[req "REQ-33501-11.1.1-006"]
theorem sa_accept_justified (s : Sa) (i : SaInput) (b : Bool)
    (h : SaOut.acceptSession b ∈ (saStep s i).2) :
    (∃ dn identity, i = .request false dn identity ∧ s.st = .idle) ∨
    (∃ id dn, i = .request true dn (some id) ∧ s.st = .idle ∧ s.known.contains (id, dn) = true) ∨
    (∃ id dn, i = .success ∧ s.st = .exchanging id dn) := by
  obtain ⟨st, known⟩ := s
  cases i with
  | request required dn identity =>
    cases st with
    | idle =>
      cases required with
      | false => exact Or.inl ⟨dn, identity, rfl, rfl⟩
      | true =>
        cases identity with
        | none => simp [saStep] at h
        | some id =>
          by_cases hk : known.contains (id, dn) = true
          · exact Or.inr (Or.inl ⟨id, dn, rfl, rfl, hk⟩)
          · have hk' : (id, dn) ∉ known := by simpa using hk
            simp [saStep, hk'] at h
    | awaitIdentity _ => simp [saStep] at h
    | exchanging _ _ => simp [saStep] at h
    | established _ _ => simp [saStep] at h
    | plain => simp [saStep] at h
    | refused => simp [saStep] at h
  | identity id => cases st <;> simp [saStep] at h
  | success =>
    cases st <;> first
      | exact Or.inr (Or.inr ⟨_, _, rfl, rfl⟩)
      | simp [saStep] at h
  | failure => cases st <;> simp [saStep] at h
  | revoke => cases st <;> simp [saStep] at h
  | reauth _ => cases st <;> simp [saStep] at h

/-- A revocation releases the session and the pair has to be authenticated again. -/
theorem sa_revoke_releases (id dn : String) (k : AuthorizedList) :
    (saStep ⟨.established id dn, k⟩ .revoke).2 = [.releaseSession] ∧
    ((saStep ⟨.established id dn, k⟩ .revoke).1.known.contains (id, dn)) = false := by
  refine ⟨rfl, ?_⟩
  simp [saStep]

/-! ## Secondary re-authentication (clause 11.1.3) -/

/-- The SMF or the DN-AAA server may start a re-authentication of an established session:
the SMF sends an EAP Request/Identity to the UE. -/
@[req "REQ-33501-11.1.3-002" "REQ-33501-11.1.3-004"]
theorem sa_reauth_asks_identity (by_ : ReauthInitiator) (id dn : String) (k : AuthorizedList) :
    saStep ⟨.established id dn, k⟩ (.reauth by_) =
      (⟨.awaitIdentity dn, k⟩, [.sendEapRequestIdentity]) :=
  rfl

/-- The identity of the response goes to the DN-AAA server over the UPF. -/
theorem sa_identity_forwarded (id dn : String) (k : AuthorizedList) :
    saStep ⟨.awaitIdentity dn, k⟩ (.identity id) = (⟨.exchanging id dn, k⟩, [.forwardToAaa id]) :=
  rfl

/-! ## EAP over SM NAS messages (clause 11.1.1) -/

section
open FiveGLean.TS24501.SM FiveGLean.TS24501.SM.NetAuth

/-- The SMF, as authenticator, carries the EAP message to the UE in a PDU SESSION
AUTHENTICATION COMMAND, and passes the UE's EAP answer on to the DN. -/
@[req "REQ-33501-11.1.1-001" "REQ-33501-11.1.1-007"]
theorem eap_in_sm_nas (cfg : SmfConfig) (st : SmfSt) (eap answer : Payload) (ty : Option Nat)
    (ph : Phase) (hs : phaseOf st.sess = some ph) (ha : aaAllowed st.emergency = true)
    (hp : st.proc = none) :
    (smfStart cfg st .eap eap ty).2.2 = [.sendCommand .eap st.psi commandPti eap none false] ∧
      (smfRxComplete (smfStart cfg st .eap eap ty).1 .eap answer).2.2 = [.toDn .eap answer] := by
  simp [smfStart, smfRxComplete, hs, ha, hp]

end

end FiveGLean.TS33501
