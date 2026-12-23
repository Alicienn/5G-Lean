/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeRegisterAuth
import FiveGLean.TS24229.UeSubscribe

/-!
# TS 24.229 clause 5.1.1.4: reregistration and registration of additional identities
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- How an additional public user identity is registered. -/
@[req "REQ-24229-5.1.1.4.1-001" "REQ-24229-5.1.1.4.1-002" "REQ-24229-5.1.1.4.1-003"]
def additionalRoute (appropriate : Bool) (existing : Option Nat) : RegisterRoute :=
  match existing with
  | some s => if appropriate then .protectedBy s else .newInitial
  | none => .newInitial

/-- The reasons to reregister an already registered identity. -/
structure ReregisterCause where
  now : Nat
  start : Nat
  interval : Nat
  capabilitiesChanged : Bool := false
  icsiIariChanged : Bool := false
  /-- The user or application decided that no continued registration is needed. -/
  notNeeded : Bool := false
  deriving DecidableEq, Repr

/-- Whether the UE shall reregister now: 600 s before expiry for intervals above 1200 s, half
way otherwise, or when capabilities or ICSI/IARI values change. -/
@[req "REQ-24229-5.1.1.4.1-004"]
def mustReregister (c : ReregisterCause) : Bool :=
  !c.notNeeded &&
    (decide (c.start + refreshAfter c.interval ≤ c.now) || c.capabilitiesChanged ||
      c.icsiIariChanged)

/-- The protected REGISTER is sent over an association or session of the contact or flow used,
set up by an earlier initial registration. -/
@[req "REQ-24229-5.1.1.4.1-005"]
def sessionFor (bs : List Binding) (contact : String) : Option Nat :=
  (bs.find? (·.contact == contact)).map (·.session)

/-- A reregistration request without challenge response. The user part is the one used to
create the binding; "keep" repeats an earlier negotiation. -/
@[req "REQ-24229-5.1.1.4.1-006" "REQ-24229-5.1.1.4.1-007" "REQ-24229-5.1.1.4.1-009"
  "REQ-24229-5.1.1.4.1-018"]
def buildReregister (c : UeConfig) (ids : Identities) (impu : String)
    (previousUserPart : Option String) (keepNegotiated protectedSession : Bool) : Msg :=
  let c := { c with userPart := previousUserPart.or c.userPart,
                    keepAlives := keepNegotiated, noNatAccess := false }
  buildRegister c ids impu protectedSession

/-- The content of a reregistration: instance ID, registration ID, feature tags and bulk
contacts as at initial registration. -/
@[req "REQ-24229-5.1.1.4.1-010" "REQ-24229-5.1.1.4.1-011" "REQ-24229-5.1.1.4.1-012"
  "REQ-24229-5.1.1.4.1-013"]
def reregisterContact (c : UeConfig) : Header := contactHeader c

@[req "REQ-24229-5.1.1.4.1-014" "REQ-24229-5.1.1.4.1-015" "REQ-24229-5.1.1.4.1-016"
  "REQ-24229-5.1.1.4.1-017"]
def reregisterFeatures (c : UeConfig) : List Param := (reregisterContact c).params

/-- The keep parameter of Via repeats an earlier negotiation of keep-alives. -/
@[req "REQ-24229-5.1.1.4.1-019"]
def reregisterAnnouncesKeep (keepNegotiated : Bool) : List Param :=
  if keepNegotiated then [flag "keep"] else []

/-- A bulk reregistration requires "gin". -/
@[req "REQ-24229-5.1.1.4.1-020" "REQ-24229-5.1.1.4.1-021"]
def reregisterGin (c : UeConfig) : List Header := ginHeaders c

/-- Nonce received in Authentication-Info; a new one replaces any stored value. -/
@[req "REQ-24229-5.1.1.4.1-025"]
def storeNextNonce (stored : Option String) (nextnonce : Option String) : Option String :=
  nextnonce.or stored

/-- Process the 200 (OK) response to a reregistration: the new expiry is bound to the contact
or flow and the service route, GRUUs and media security announcement are updated. -/
@[req "REQ-24229-5.1.1.4.1-022" "REQ-24229-5.1.1.4.1-023" "REQ-24229-5.1.1.4.1-024"
  "REQ-24229-5.1.1.4.1-026"]
def onReregisterOk (old : RegistrationState) (req resp : Msg) (bulk : Bool) (impu : String)
    (now expiresSeconds : Nat) (behindNat verstat : Bool) : RegistrationState :=
  let new := onRegisterOk req resp bulk impu now expiresSeconds behindNat verstat
  { new with defaultIdentity := old.defaultIdentity, barred := old.barred }

/-- The clause handling a 401 (Unauthorized) response to a reregistration. -/
@[req "REQ-24229-5.1.1.4.1-027"]
def reregisterChallenge (s : SecurityScheme) : Option ChallengeClause := challengeClause s

/-- What the UE does on a failed reregistration. -/
inductive ReregisterAction where
  | retryWithExpires (expires : Nat)
  | initialRegistration
  | redirect (next : Option String)
  | none
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.4.1-028" "REQ-24229-5.1.1.4.1-029" "REQ-24229-5.1.1.4.1-030"
  "REQ-24229-5.1.1.4.1-031"]
def onReregisterFailure (l : PcscfList) (current : String) (code : Nat)
    (minExpires : Option Nat) : ReregisterAction :=
  if code = 423 then .retryWithExpires (expiresAfter423 (minExpires.getD 0))
  else if [408, 500, 504, 403].contains code then .initialRegistration
  else if code = 305 then .redirect (onUseProxy l current)
  else .none

@[req "REQ-24229-5.1.1.4.1-032"]
def redirectIgnoresContact : ReregisterAction → Bool
  | .redirect _ => true
  | _ => false

/-- What happens when timer F expires on a flow. -/
structure TimerFOutcome where
  /-- Dialogs and transactions on the flow that are stopped. -/
  stopped : List Nat
  /-- Another P-CSCF that may be used. -/
  alternative : Option String
  /-- No P-CSCF known has answered: discovery may be run again. -/
  mayDiscover : Bool
  /-- A new flow has to be formed (multiple registrations). -/
  formNewFlow : Bool
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.4.1-033" "REQ-24229-5.1.1.4.1-034" "REQ-24229-5.1.1.4.1-035"
  "REQ-24229-5.1.1.4.1-036"]
def onTimerF (dialogs : List (Nat × Nat)) (flow : Nat) (l : PcscfList) (current : String)
    (noneAnswered multiple : Bool) : TimerFOutcome :=
  { stopped := stoppedOnLoss dialogs flow
    alternative := onUseProxy l current
    mayDiscover := noneAnswered
    formNewFlow := multiple }

@[req "REQ-24229-5.1.1.4.1-037" "REQ-24229-5.1.1.4.1-038" "REQ-24229-5.1.1.4.1-039"
  "REQ-24229-5.1.1.4.1-040"]
def flowRecoveryDelay (network : Option (Nat × Nat)) (failures draw : Nat) : Nat :=
  let (base, maxTime) := retryTimes network rfc5626Defaults
  retryDelay base maxTime failures draw

/-- 503 with Retry-After: a long delay allows marking the P-CSCF unavailable and trying
another; a short one allows trying the same one again, by reregistration while the
subscription has not expired, else by initial registration. -/
inductive Unavailable503 where
  | switch (list : PcscfList) (next : NextStep)
  | reregisterSame (at_ : Nat)
  | initialRegistration (at_ : Nat)
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.4.1-041" "REQ-24229-5.1.1.4.1-042" "REQ-24229-5.1.1.4.1-043"]
def on503Long (l : PcscfList) (now retryAfter : Nat) (current : String) : Unavailable503 :=
  let l' := l.markUnavailable current (now + retryAfter)
  .switch l' (nextPcscf l' now current)

@[req "REQ-24229-5.1.1.4.1-044" "REQ-24229-5.1.1.4.1-045"]
def on503Short (now retryAfter subscriptionExpiry : Nat) : Unavailable503 :=
  if now + retryAfter < subscriptionExpiry then .reregisterSame (now + retryAfter)
  else .initialRegistration (now + retryAfter)

def on503 (l : PcscfList) (now retryAfter timerF subscriptionExpiry : Nat) (current : String) :
    Unavailable503 :=
  if timerF < retryAfter then on503Long l now retryAfter current
  else on503Short now retryAfter subscriptionExpiry

/-! ## Security mechanism specific header fields (clauses 5.1.1.4.2 to 5.1.1.4.6) -/

/-- What the UE remembers of the last challenge. -/
structure ChallengeMemory where
  realm : String := ""
  nonce : String := ""
  response : String := ""
  /-- Security-Server values of the 401 of the last successful authentication. -/
  securityServer : List String := []
  deriving DecidableEq, Repr

/-- Authorization of a protected request with IMS AKA: realm, nonce and response come from the
last challenge. -/
@[req "REQ-24229-5.1.1.4.2-001" "REQ-24229-5.1.1.4.2-002" "REQ-24229-5.1.1.4.2-003"
  "REQ-24229-5.1.1.4.2-004"]
def akaAuthorization (ids : Identities) (m : ChallengeMemory) : Header :=
  { name := "Authorization", value := "Digest",
    params := [pv "username" ids.privateId, pv "realm" m.realm,
      pv "uri" ("sip:" ++ ids.homeDomain), pv "nonce" m.nonce, pv "response" m.response] }

/-- Security-Verify mirrors the Security-Server of the last successful authentication. -/
@[req "REQ-24229-5.1.1.4.2-005" "REQ-24229-5.1.1.4.2-006" "REQ-24229-5.1.1.4.4-007"]
def securityVerify (m : ChallengeMemory) : List Header :=
  m.securityServer.map (hdr "Security-Verify")

/-- SIP digest: the stored nonce is used, or left empty when none is stored. -/
@[req "REQ-24229-5.1.1.4.3-001" "REQ-24229-5.1.1.4.3-002" "REQ-24229-5.1.1.4.3-003"
  "REQ-24229-5.1.1.4.3-004"]
def digestAuthorization (ids : Identities) (nonce : Option String) : Header :=
  { name := "Authorization", value := "Digest",
    params := [pv "username" ids.privateId, pv "realm" ids.homeDomain,
      pv "uri" ("sip:" ++ ids.homeDomain), pv "nonce" (nonce.getD "")] }

/-- Header fields added to a reregistration by mechanism. -/
@[req "REQ-24229-5.1.1.4.3-005" "REQ-24229-5.1.1.4.4-001" "REQ-24229-5.1.1.4.4-002"
  "REQ-24229-5.1.1.4.4-003"]
def reregisterSecurity (s : SecurityScheme) (ids : Identities) (m : ChallengeMemory)
    (nonce : Option String) : List Header :=
  match s with
  | .imsAka => [akaAuthorization ids m] ++ securityClientSignalling s ++ securityVerify m
  | .sipDigestNoTls => [digestAuthorization ids nonce]
  | .sipDigestTls =>
    [digestAuthorization ids nonce] ++ securityClientSignalling s ++ securityVerify m
  | .nassBundled => authorizationFor s ids
  | .gprsBundled => []

/-- A TLS reregistration needs the same support as the initial registration. -/
@[req "REQ-24229-5.1.1.4.4-004" "REQ-24229-5.1.1.4.4-005" "REQ-24229-5.1.1.4.4-006"]
def reregisterSupported (u : SecuritySupport) : Bool := supportsMechanism .sipDigestTls u

/-- On the 200 (OK) the IPsec lifetime grows as at initial registration; a TLS session gets the
configured lifetime. -/
@[req "REQ-24229-5.1.1.4.2-007" "REQ-24229-5.1.1.4.2-008" "REQ-24229-5.1.1.4.4-008"
  "REQ-24229-5.1.1.4.4-009"]
def reregisterLifetime (s : SecurityScheme) (previous : Option Nat)
    (registration configured : Nat) : Option Nat :=
  match s with
  | .imsAka => some (sessionLifetime previous registration)
  | .sipDigestTls => some configured
  | _ => previous

@[req "REQ-24229-5.1.1.4.5-001" "REQ-24229-5.1.1.4.5-002" "REQ-24229-5.1.1.4.6-001"
  "REQ-24229-5.1.1.4.6-002"]
def bundledReregisterAuthorization (s : SecurityScheme) (ids : Identities) : List Header :=
  if s = .nassBundled ∨ s = .gprsBundled then authorizationFor s ids else []

/-- GPRS-IMS-Bundled: no signalling plane security, temporary identity in From and To, and
unprotected ports. -/
@[req "REQ-24229-5.1.1.4.6-003" "REQ-24229-5.1.1.4.6-004" "REQ-24229-5.1.1.4.6-005"
  "REQ-24229-5.1.1.4.6-006"]
def gprsReregister (c : UeConfig) (ids : Identities) (temporary : String)
    (keep : Bool) : Msg :=
  buildReregister { c with scheme := .gprsBundled } ids temporary none keep false

@[req "REQ-24229-5.1.1.4.6-007"]
def gprsPorts (unprotected : Nat) : Ports := ⟨unprotected, unprotected⟩

theorem gprs_reregister_no_security (ids : Identities) (m : ChallengeMemory) (n : Option String) :
    reregisterSecurity .gprsBundled ids m n = [] := rfl

/-- From and To of a reregistration name the same identity. -/
@[req "REQ-24229-5.1.1.4.1-008"]
theorem reregister_from_to (c : UeConfig) (ids : Identities) (impu : String)
    (u : Option String) (k p : Bool) :
    ((buildReregister c ids impu u k p).header? "From").map (·.value) =
      ((buildReregister c ids impu u k p).header? "To").map (·.value) := rfl

/-- With IMS AKA the response of a protected request mirrors the stored Security-Server. -/
theorem securityVerify_mirrors (m : ChallengeMemory) :
    (securityVerify m).map (·.value) = m.securityServer := by
  simp [securityVerify, hdr, Function.comp_def]

#guard mustReregister { now := 599400, start := 0, interval := 600000 }
#guard !mustReregister { now := 599399, start := 0, interval := 600000 }
#guard on503 ⟨["a", "b"], []⟩ 0 30 128 100 "a" = .reregisterSame 30

/-- The 200 (OK) of a reregistration replaces the service route and the announced media
security. -/
@[req "REQ-24229-5.1.1.4.1-046" "REQ-24229-5.1.1.4.1-047"]
theorem onReregisterOk_route (old : RegistrationState) (req resp : Msg) (bulk : Bool)
    (impu : String) (now e : Nat) (nat v : Bool) :
    (onReregisterOk old req resp bulk impu now e nat v).serviceRoute =
        resp.values "Service-Route" ∧
      (onReregisterOk old req resp bulk impu now e nat v).mediaSecurity =
        storedMediaSecurity resp := ⟨rfl, rfl⟩

/-- A protected reregistration with IMS AKA uses the protected server port in Contact and
Via. -/
@[req "REQ-24229-5.1.1.4.2-009" "REQ-24229-5.1.1.4.2-010"]
theorem reregister_protected_ports (ps u : Nat) :
    registerPorts .imsAka ps u true = some ⟨ps, ps⟩ := rfl

/-- It offers new security association parameters and mirrors the Security-Server of the
last successful authentication. -/
@[req "REQ-24229-5.1.1.4.2-011" "REQ-24229-5.1.1.4.2-012"]
theorem reregister_security_headers (ids : Identities) (m : ChallengeMemory)
    (n : Option String) :
    hdr "Security-Client" "ipsec-3gpp" ∈ reregisterSecurity .imsAka ids m n ∧
      securityVerify m <:+ reregisterSecurity .imsAka ids m n := by
  refine ⟨?_, List.suffix_append _ _⟩
  simp [reregisterSecurity, securityClientSignalling, signallingMechanism]

/-- The digest answer of a reregistration: the challenge response from the stored nonce, with
"algorithm", "cnonce", "qop" and "nc". -/
def digestAnswerAuthorization (ids : Identities) (nonce : Option String)
    (response algorithm cnonce qop nc : String) : Header :=
  let base := digestAuthorization ids nonce
  { base with params := base.params ++
      [pv "response" response, pv "algorithm" algorithm, pv "cnonce" cnonce, pv "qop" qop,
       pv "nc" nc] }

@[req "REQ-24229-5.1.1.4.3-006"]
theorem digestAnswer_params (ids : Identities) (n r a c q k : String) :
    (digestAnswerAuthorization ids (some n) r a c q k).paramValue? "nonce" = some n ∧
      (digestAnswerAuthorization ids (some n) r a c q k).paramValue? "response" = some r ∧
      (digestAnswerAuthorization ids (some n) r a c q k).paramValue? "nc" = some k :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-5.1.1.4.3-007" "REQ-24229-5.1.1.4.3-008"]
theorem digest_unprotected_ports (ps u : Nat) (p : Bool) :
    registerPorts .sipDigestNoTls ps u p = some ⟨u, u⟩ := rfl

/-- On a digest challenge the UE takes the nonce of the 401, replaces the stored one and
answers with an Authorization header field. -/
def onDigestNonce (ids : Identities) (m : ChallengeMemory) (wwwAuthenticate : Header)
    (response cnonce nc : String) : ChallengeMemory × Header :=
  let nonce := (wwwAuthenticate.paramValue? "nonce").getD ""
  ({ m with nonce := nonce, response := response },
    digestAnswerAuthorization ids (some nonce) response
      ((wwwAuthenticate.paramValue? "algorithm").getD "") cnonce
      ((wwwAuthenticate.paramValue? "qop").getD "") nc)

@[req "REQ-24229-5.1.1.5.4-007" "REQ-24229-5.1.1.5.4-008"]
theorem onDigestNonce_stores (ids : Identities) (m : ChallengeMemory) (w : Header)
    (r c k : String) :
    (onDigestNonce ids m w r c k).1.nonce = (w.paramValue? "nonce").getD "" := rfl

@[req "REQ-24229-5.1.1.5.4-009" "REQ-24229-5.1.1.5.4-010"]
theorem onDigestNonce_answers (ids : Identities) (m : ChallengeMemory) (w : Header)
    (r c k : String) :
    (onDigestNonce ids m w r c k).2.name = "Authorization" ∧
      (onDigestNonce ids m w r c k).2.paramValue? "response" = some r := ⟨rfl, rfl⟩

end FiveGLean.TS24229
